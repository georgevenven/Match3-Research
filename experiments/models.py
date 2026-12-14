"""Minimal PyTorch models for the Match / CoT vs Loop isolated study.

Provides ``MatchModel`` with three architectural kinds:
  - ``'two'``:  two independent bidirectional Pre-LN Transformer blocks.
  - ``'loop'``: one shared bidirectional Pre-LN Transformer block repeated
                ``L = steps`` times (default ``2``).
  - ``'cot'``:  two independent bidirectional Pre-LN Transformer blocks shared
                across ``T = steps`` (default ``0``) fresh generation passes
                (emitting one discrete visible symbol per pass via deterministic
                hard argmax, with straight-through gradients during training)
                followed by one final fresh pass returning ``n`` scalar logits.
"""

from __future__ import annotations

import math
from typing import Literal

import torch
import torch.nn as nn
import torch.nn.functional as F
from torch import Tensor

ModelKind = Literal["two", "loop", "cot"]
_VALID_KINDS = ("two", "loop", "cot")
_INTEGER_DTYPES = (
    torch.uint8,
    torch.int8,
    torch.int16,
    torch.int32,
    torch.int64,
)


def _sinusoidal_positions(
    length: int,
    dim: int,
    inv_freq: Tensor,
    dtype: torch.dtype,
) -> Tensor:
    """Deterministic Vaswani sinusoidal encoding for indices ``0 .. length - 1``."""
    if length == 0:
        return torch.empty((0, dim), device=inv_freq.device, dtype=dtype)
    pos = torch.arange(length, device=inv_freq.device, dtype=torch.float32)
    angles = pos.unsqueeze(-1) * inv_freq.unsqueeze(0)  # [length, half]
    emb = torch.cat((torch.sin(angles), torch.cos(angles)), dim=-1)
    if emb.shape[-1] < dim:
        pad = torch.zeros(
            (length, dim - emb.shape[-1]),
            device=inv_freq.device,
            dtype=torch.float32,
        )
        emb = torch.cat((emb, pad), dim=-1)
    return emb.to(dtype=dtype)


class TransformerBlock(nn.Module):
    """Bidirectional Pre-LN Transformer block without dropout.

    Uses ``nn.functional.scaled_dot_product_attention``, GELU, FF multiplier 2,
    and small normal initialization on residual output projections so deep
    shared-weight loops (up to ``L = 128`` and beyond) remain stable.
    """

    def __init__(self, width: int, heads: int, ff_mult: int = 2) -> None:
        super().__init__()
        if width <= 0:
            raise ValueError(f"width must be positive, got {width}")
        if heads <= 0 or width % heads != 0:
            raise ValueError(
                f"width ({width}) must be a positive multiple of heads ({heads})"
            )
        if ff_mult <= 0:
            raise ValueError(f"ff_mult must be positive, got {ff_mult}")

        self.width = width
        self.heads = heads
        self.head_dim = width // heads
        self.ff_dim = width * ff_mult

        self.ln1 = nn.LayerNorm(width)
        self.qkv = nn.Linear(width, 3 * width)
        self.out_proj = nn.Linear(width, width)

        self.ln2 = nn.LayerNorm(width)
        self.fc1 = nn.Linear(width, self.ff_dim)
        self.act = nn.GELU()
        self.fc2 = nn.Linear(self.ff_dim, width)

        self._init_parameters()

    def _init_parameters(self) -> None:
        nn.init.zeros_(self.qkv.bias)
        nn.init.normal_(self.out_proj.weight, mean=0.0, std=0.05 / math.sqrt(self.width))
        nn.init.zeros_(self.out_proj.bias)

        nn.init.zeros_(self.fc1.bias)
        nn.init.normal_(self.fc2.weight, mean=0.0, std=0.05 / math.sqrt(self.ff_dim))
        nn.init.zeros_(self.fc2.bias)

    def _attention(self, x: Tensor) -> Tensor:
        bsz, seq_len, width = x.shape
        qkv = self.qkv(x).view(bsz, seq_len, 3, self.heads, self.head_dim)
        q, k, v = qkv.unbind(dim=2)
        q = q.transpose(1, 2)  # [B, H, S, D]
        k = k.transpose(1, 2)
        v = v.transpose(1, 2)
        attn_out = F.scaled_dot_product_attention(
            q,
            k,
            v,
            attn_mask=None,
            dropout_p=0.0,
            is_causal=False,
        )
        attn_out = attn_out.transpose(1, 2).contiguous().view(bsz, seq_len, width)
        return self.out_proj(attn_out)

    def forward(self, x: Tensor) -> Tensor:
        x = x + self._attention(self.ln1(x))
        x = x + self.fc2(self.act(self.fc1(self.ln2(x))))
        return x


class MatchModel(nn.Module):
    """Bidirectional Transformer model for ``two``, ``loop``, and ``cot`` variants.

    Parameters
    ----------
    n : int
        Sequence length (number of integer inputs and output logits).
    modulus : int
        Input modulus ``M``. Only used to normalize integers into the dyadic
        grid ``Q = n ** 4``; no ``O(M)`` parameter table exists.
    width : int
        Model hidden width ``d``.
    kind : {'two', 'loop', 'cot'}, default='two'
        Architectural variant.
    positional : bool, default=False
        If False, original input rows receive no positional encoding and are
        strictly permutation-equivariant. If True, learned positional embeddings
        are added to the ``n`` input rows.
    heads : int, default=4
        Number of attention heads (must divide ``width``).
    vocab : int, default=16
        Size of the discrete visible alphabet for ``kind='cot'``.
    """

    STEP_ENCODING_SCALE: float = 0.25

    def __init__(
        self,
        n: int,
        modulus: int,
        width: int,
        kind: ModelKind = "two",
        positional: bool = False,
        heads: int = 4,
        vocab: int = 16,
    ) -> None:
        super().__init__()
        if not isinstance(n, int) or isinstance(n, bool) or n < 1:
            raise ValueError(f"n must be a positive int, got {n!r}")
        if not isinstance(modulus, int) or isinstance(modulus, bool) or modulus < 1:
            raise ValueError(f"modulus must be a positive int, got {modulus!r}")
        if not isinstance(width, int) or isinstance(width, bool) or width < 1:
            raise ValueError(f"width must be a positive int, got {width!r}")
        if kind not in _VALID_KINDS:
            raise ValueError(f"kind must be one of {_VALID_KINDS}, got {kind!r}")
        if not isinstance(heads, int) or isinstance(heads, bool) or heads < 1:
            raise ValueError(f"heads must be a positive int, got {heads!r}")
        if width % heads != 0:
            raise ValueError(f"width ({width}) must be divisible by heads ({heads})")
        if not isinstance(vocab, int) or isinstance(vocab, bool) or vocab < 1:
            raise ValueError(f"vocab must be a positive int, got {vocab!r}")

        grid_size = n ** 4
        if grid_size >= (1 << 62):
            raise ValueError(f"n**4 = {grid_size} exceeds safe int64 range")

        self.n = n
        self.modulus = modulus
        self.width = width
        self.kind: ModelKind = kind
        self.positional = bool(positional)
        self.heads = heads
        self.vocab = vocab

        # Static dyadic-grid input encoding configuration (depends only on n, never M).
        self.grid_size = grid_size
        self.num_bits = max(1, (grid_size - 1).bit_length())
        linear_harmonics = range(1, 17)
        dyadic_harmonics = (1 << j for j in range(self.num_bits))
        self.harmonics: tuple[int, ...] = tuple(
            sorted(set(linear_harmonics) | set(dyadic_harmonics))
        )
        self.input_feature_dim = self.num_bits + 2 * len(self.harmonics)
        self._direct_harmonic_mul = (max(self.harmonics) * self.grid_size) < (1 << 62)

        self.register_buffer(
            "_bit_shifts",
            torch.arange(self.num_bits - 1, -1, -1, dtype=torch.int64),
            persistent=False,
        )
        self.register_buffer(
            "_harmonics_tensor",
            torch.tensor(self.harmonics, dtype=torch.int64),
            persistent=False,
        )
        if not self._direct_harmonic_mul:
            self.register_buffer(
                "_linear_harmonics_tensor",
                torch.arange(1, 17, dtype=torch.int64),
                persistent=False,
            )

        # Shared core modules (registered in identical order for 'two' and 'cot'
        # so aligned seeds produce identical weights and identical T=0 logits).
        self.input_proj = nn.Linear(self.input_feature_dim, width)
        if self.positional:
            self.input_pos_embed: nn.Embedding | None = nn.Embedding(n, width)
            nn.init.normal_(self.input_pos_embed.weight, mean=0.0, std=0.02)
        else:
            self.input_pos_embed = None

        num_blocks = 1 if kind == "loop" else 2
        self.blocks = nn.ModuleList(
            [TransformerBlock(width=width, heads=heads, ff_mult=2) for _ in range(num_blocks)]
        )
        self.final_norm = nn.LayerNorm(width)
        self.answer_head = nn.Linear(width, 1)
        nn.init.normal_(self.answer_head.weight, mean=0.0, std=0.02)
        nn.init.zeros_(self.answer_head.bias)

        # CoT-only modules (registered after shared core so 'two' and 'cot' share
        # identical RNG consumption for every shared parameter).
        if kind == "cot":
            self.code_embed: nn.Embedding | None = nn.Embedding(vocab, width)
            nn.init.normal_(self.code_embed.weight, mean=0.0, std=0.5)
            self.readout_token: nn.Parameter | None = nn.Parameter(
                torch.empty(1, 1, width)
            )
            nn.init.normal_(self.readout_token, mean=0.0, std=0.5)
            self.symbol_head: nn.Linear | None = nn.Linear(width, vocab)
            nn.init.normal_(self.symbol_head.weight, mean=0.0, std=0.02)
            nn.init.zeros_(self.symbol_head.bias)

            half = width // 2
            if half > 0:
                inv_freq = torch.exp(
                    -math.log(10000.0) * torch.arange(half, dtype=torch.float32) / half
                )
            else:
                inv_freq = torch.empty(0, dtype=torch.float32)
            self.register_buffer("_step_inv_freq", inv_freq, persistent=False)
        else:
            self.code_embed = None
            self.readout_token = None
            self.symbol_head = None

    def _validate_x(self, x: Tensor) -> Tensor:
        if x.ndim != 2 or x.shape[1] != self.n:
            raise ValueError(
                f"Expected x of shape [B, {self.n}], got {tuple(x.shape)}"
            )
        if x.dtype not in _INTEGER_DTYPES:
            raise TypeError(
                f"Expected integer tensor for x, got dtype {x.dtype}"
            )
        return x.to(dtype=torch.int64)

    def _to_grid_integers(self, x_long: Tensor) -> Tensor:
        """Map integer inputs modulo ``M`` onto grid integers ``u in [0, n**4)``.

        When ``M <= n**4`` (including all dyadic divisors such as ``M = 2*n``
        and ``M = n**4``), computes ``u = (x mod M) * (n**4 // M)``.
        Thus lifting ``x`` by ``n**4 // (2*n)`` from ``M = 2*n`` to ``M = n**4``
        yields the exact same integer ``u``.
        When ``M > n**4``, quantizes to ``floor(((x mod M) * n**4) / M)``.
        """
        x_mod = torch.remainder(x_long, self.modulus)
        if self.modulus <= self.grid_size:
            scale = self.grid_size // self.modulus
            return x_mod * scale
        # Fallback for M > n**4: exact integer floor when safe, else float64.
        if self.modulus < ((1 << 62) // self.grid_size):
            return torch.div(x_mod * self.grid_size, self.modulus, rounding_mode="floor")
        with torch.autocast(device_type=x_mod.device.type, enabled=False):
            scaled = torch.floor(
                x_mod.to(torch.float64) * (float(self.grid_size) / float(self.modulus))
            )
            return scaled.to(torch.int64).clamp(0, self.grid_size - 1)

    def _harmonic_remainders(self, u: Tensor) -> Tensor:
        """Compute exact integer ``(u * k) mod n**4`` before float conversion."""
        q = self.grid_size
        if self._direct_harmonic_mul:
            return torch.remainder(u.unsqueeze(-1) * self._harmonics_tensor, q)

        # Overflow-safe path for very large n (n > 256): linear 1..16 + repeated doubling.
        lin_r = torch.remainder(u.unsqueeze(-1) * self._linear_harmonics_tensor, q)
        if self.num_bits <= 5:
            return lin_r
        r = torch.remainder(u * 16, q)
        dyadic_list = []
        for _ in range(5, self.num_bits):
            r = torch.remainder(r + r, q)
            dyadic_list.append(r)
        dyadic_r = torch.stack(dyadic_list, dim=-1)
        return torch.cat((lin_r, dyadic_r), dim=-1)

    def static_input_features(self, x: Tensor) -> Tensor:
        """Return deterministic normalized input features of shape ``[B, n, D_in]``."""
        x_long = self._validate_x(x)
        u = self._to_grid_integers(x_long)

        with torch.autocast(device_type=x_long.device.type, enabled=False):
            bits = ((u.unsqueeze(-1) >> self._bit_shifts) & 1).to(torch.float32)
            bits = bits * 2.0 - 1.0  # {-1.0, +1.0}

            rem = self._harmonic_remainders(u)  # exact int64 in [0, n**4)
            angles = rem.to(torch.float64) * (2.0 * math.pi / float(self.grid_size))
            cos_f = torch.cos(angles).to(torch.float32)
            sin_f = torch.sin(angles).to(torch.float32)
            return torch.cat((bits, cos_f, sin_f), dim=-1)

    def encode_inputs(self, x: Tensor) -> Tensor:
        """Map integer inputs ``[B, n]`` to static token embeddings ``[B, n, width]``."""
        feats = self.static_input_features(x)
        feats = feats.to(dtype=self.input_proj.weight.dtype)
        h = self.input_proj(feats)
        if self.input_pos_embed is not None:
            pos_idx = torch.arange(self.n, device=h.device, dtype=torch.long)
            h = h + self.input_pos_embed(pos_idx).unsqueeze(0)
        return h

    def _run_two_blocks(self, h: Tensor) -> Tensor:
        h = self.blocks[0](h)
        h = self.blocks[1](h)
        return self.final_norm(h)

    def _scratch_step_encodings(
        self,
        num_steps: int,
        dtype: torch.dtype,
    ) -> Tensor:
        return self.STEP_ENCODING_SCALE * _sinusoidal_positions(
            length=num_steps,
            dim=self.width,
            inv_freq=self._step_inv_freq,
            dtype=dtype,
        )

    def _select_visible_symbol(
        self,
        sym_logits: Tensor,
        use_ste: bool,
    ) -> tuple[Tensor, Tensor]:
        """Deterministic hard argmax with optional straight-through gradient.

        Returns ``(token_id [B] long, sym_emb [B, width])``.
        Forward ``sym_emb`` is bit-for-bit identical to ``code_embed(token_id)``
        whether ``use_ste`` is True or False.
        """
        assert self.code_embed is not None
        logits_f = sym_logits.float()
        token_id = logits_f.argmax(dim=-1)  # [B], torch.long
        hard_emb = self.code_embed(token_id)
        if use_ste:
            probs = F.softmax(logits_f, dim=-1)
            w_detached = self.code_embed.weight.detach().float()
            soft_emb = (probs @ w_detached).to(dtype=hard_emb.dtype)
            sym_emb = hard_emb + (soft_emb - soft_emb.detach())
        else:
            sym_emb = hard_emb
        return token_id, sym_emb

    def _cot_rollout(
        self,
        h_in: Tensor,
        steps: int,
        use_ste: bool,
    ) -> tuple[list[Tensor], list[Tensor]]:
        """Run ``steps`` fresh two-block calls, returning token ids and scratch rows."""
        assert self.readout_token is not None
        assert self.symbol_head is not None
        bsz = h_in.shape[0]
        if steps == 0:
            return [], []

        step_enc = self._scratch_step_encodings(steps, dtype=h_in.dtype)  # [T, W]
        readout_base = self.readout_token.to(dtype=h_in.dtype).expand(bsz, 1, -1)

        token_ids: list[Tensor] = []
        scratch_rows: list[Tensor] = []
        for t in range(steps):
            enc_t = step_enc[t].view(1, 1, self.width)
            readout_t = readout_base + enc_t
            if t == 0:
                seq = torch.cat((h_in, readout_t), dim=1)
            else:
                seq = torch.cat((h_in, *scratch_rows, readout_t), dim=1)

            h = self._run_two_blocks(seq)
            sym_logits = self.symbol_head(h[:, -1, :])
            tok_id, sym_emb = self._select_visible_symbol(sym_logits, use_ste=use_ste)
            token_ids.append(tok_id)
            scratch_rows.append(sym_emb.to(dtype=h_in.dtype).unsqueeze(1) + enc_t)

        return token_ids, scratch_rows

    @torch.no_grad()
    def generate(self, x: Tensor, steps: int | None = None) -> Tensor:
        """Generate ``T = steps`` discrete visible CoT token ids of shape ``[B, T]``."""
        if self.kind != "cot":
            raise ValueError(f"generate() is only supported for kind='cot', got {self.kind!r}")
        num_steps = 0 if steps is None else int(steps)
        if num_steps < 0:
            raise ValueError(f"steps must be non-negative, got {num_steps}")

        h_in = self.encode_inputs(x)
        if num_steps == 0:
            return torch.empty((h_in.shape[0], 0), dtype=torch.long, device=x.device)

        token_ids, _ = self._cot_rollout(h_in, num_steps, use_ste=False)
        return torch.stack(token_ids, dim=1)

    def replay(self, x: Tensor, ids: Tensor) -> Tensor:
        """Run the final fresh CoT answer pass conditioned on visible ``ids [B, T]``."""
        if self.kind != "cot":
            raise ValueError(f"replay() is only supported for kind='cot', got {self.kind!r}")
        assert self.code_embed is not None

        h_in = self.encode_inputs(x)
        if ids.ndim != 2 or ids.shape[0] != h_in.shape[0]:
            raise ValueError(
                f"Expected ids of shape [{h_in.shape[0]}, T], got {tuple(ids.shape)}"
            )
        if ids.dtype not in _INTEGER_DTYPES:
            raise TypeError(f"Expected integer tensor for ids, got dtype {ids.dtype}")

        num_steps = ids.shape[1]
        if num_steps == 0:
            final_seq = h_in
        else:
            ids_long = ids.to(device=h_in.device, dtype=torch.long)
            step_enc = self._scratch_step_encodings(num_steps, dtype=h_in.dtype)
            scratch = self.code_embed(ids_long).to(dtype=h_in.dtype) + step_enc.unsqueeze(0)
            final_seq = torch.cat((h_in, scratch), dim=1)

        h = self._run_two_blocks(final_seq)
        return self.answer_head(h[:, : self.n, :]).squeeze(-1)

    def forward(self, x: Tensor, steps: int | None = None) -> Tensor:
        """Map integer inputs ``[B, n]`` to scalar logits ``[B, n]``.

        ``steps`` semantics:
          - ``kind='two'``: ignored (always evaluates the 2 independent blocks).
          - ``kind='loop'``: ``L = 2`` if ``steps is None`` else ``int(steps)``.
          - ``kind='cot'``: ``T = 0`` if ``steps is None`` else ``int(steps)``.
        """
        h_in = self.encode_inputs(x)

        if self.kind == "two":
            h = self._run_two_blocks(h_in)
            return self.answer_head(h).squeeze(-1)

        if self.kind == "loop":
            num_steps = 2 if steps is None else int(steps)
            if num_steps < 0:
                raise ValueError(f"steps must be non-negative for kind='loop', got {num_steps}")
            h = h_in
            block = self.blocks[0]
            for _ in range(num_steps):
                h = block(h)
            h = self.final_norm(h)
            return self.answer_head(h).squeeze(-1)

        # kind == "cot"
        num_steps = 0 if steps is None else int(steps)
        if num_steps < 0:
            raise ValueError(f"steps must be non-negative for kind='cot', got {num_steps}")
        if num_steps == 0:
            final_seq = h_in
        else:
            use_ste = self.training and torch.is_grad_enabled()
            _, scratch_rows = self._cot_rollout(h_in, num_steps, use_ste=use_ste)
            final_seq = torch.cat((h_in, *scratch_rows), dim=1)

        h = self._run_two_blocks(final_seq)
        return self.answer_head(h[:, : self.n, :]).squeeze(-1)
