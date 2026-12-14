"""Single-run training and evaluation engine for cot_loops experiments.

Public API:
    fit_one(cfg: dict, device: str, out_dir: Path) -> dict

This module owns single-model fitting, bounded deterministic split construction
with disjoint sorted train/eval supports, evaluation across `eval_steps`,
CoT discrete-id generation / replay verification / zeroed-history ablation,
and compressed `predictions.npz` persistence.
"""

from __future__ import annotations

import contextlib
import hashlib
import importlib
import importlib.util
import math
import os
import random
import threading
import time
from collections import OrderedDict
from pathlib import Path
from types import ModuleType
from typing import Any

import numpy as np
import torch
import torch.nn.functional as F

# Optional top-level resolution of sibling `data` and `models` modules.
# If those modules have not been created yet (or are injected in tests),
# `_resolve_modules()` resolves them dynamically on first call.
data: ModuleType | None = None
models: ModuleType | None = None

try:
    if __package__:
        data = importlib.import_module(".data", package=__package__)
    else:
        data = importlib.import_module("data")
except ImportError:
    data = None

try:
    if __package__:
        models = importlib.import_module(".models", package=__package__)
    else:
        models = importlib.import_module("models")
except ImportError:
    models = None


# ---------------------------------------------------------------------------
# Constants and schema constraints
# ---------------------------------------------------------------------------

VALID_NS = frozenset({16, 32, 64, 128})
VALID_WIDTHS = frozenset({16, 32, 64, 128})
VALID_KINDS = frozenset({"two", "cot", "loop"})
VALID_FAMILIES = frozenset({"small", "large", "matched_large", "lift"})
VALID_PRECISIONS = frozenset({"fp32", "bf16"})

REQUIRED_CFG_KEYS = frozenset(
    {
        "n",
        "width",
        "kind",
        "steps",
        "positional",
        "family",
        "seed",
        "split_seed",
        "updates",
        "batch",
        "train_size",
        "test_size",
        "lr",
        "precision",
        "eval_steps",
        "vocab",
    }
)

# Bounded host CPU split cache budgets (conservative to keep RSS small).
DEFAULT_RAW_CACHE_MAX_ENTRIES = 32
DEFAULT_RAW_CACHE_MAX_BYTES = 128 * 1024 * 1024  # 128 MiB
DEFAULT_PAIR_CACHE_MAX_ENTRIES = 16
DEFAULT_PAIR_CACHE_MAX_BYTES = 128 * 1024 * 1024  # 128 MiB

# Bounded eval minibatch token-step budget for memory safety at N=128, L=128.
EVAL_MAX_TOKEN_STEPS = 524_288  # e.g. at N=128, L=128 -> eval_batch <= 32
EVAL_MAX_BATCH = 256
DEFAULT_TRAIN_EVAL_CAP = 2048
DEFAULT_COT_REPLAY_SAMPLE = 64
MAX_TEST_REFILL_ROUNDS = 8
ORACLE_CHECK_SAMPLE = 32


# ---------------------------------------------------------------------------
# Bounded LRU CPU split cache
# ---------------------------------------------------------------------------


class _BoundedLRUCache:
    """Thread-safe LRU cache bounded by both entry count and total byte size."""

    def __init__(self, max_entries: int, max_bytes: int) -> None:
        self.max_entries = max_entries
        self.max_bytes = max_bytes
        self._lock = threading.Lock()
        self._data: OrderedDict[Any, tuple[Any, int]] = OrderedDict()
        self._bytes = 0
        self.hits = 0
        self.misses = 0

    def get(self, key: Any) -> Any | None:
        with self._lock:
            entry = self._data.get(key)
            if entry is None:
                self.misses += 1
                return None
            self._data.move_to_end(key)
            self.hits += 1
            return entry[0]

    def put(self, key: Any, value: Any, nbytes: int) -> bool:
        if nbytes > self.max_bytes or self.max_entries <= 0:
            return False
        with self._lock:
            if key in self._data:
                _, old_bytes = self._data.pop(key)
                self._bytes -= old_bytes
            while self._data and (
                len(self._data) >= self.max_entries
                or self._bytes + nbytes > self.max_bytes
            ):
                _, (_, evicted_bytes) = self._data.popitem(last=False)
                self._bytes -= evicted_bytes
            self._data[key] = (value, nbytes)
            self._bytes += nbytes
            return True

    def clear(self) -> None:
        with self._lock:
            self._data.clear()
            self._bytes = 0
            self.hits = 0
            self.misses = 0

    def stats(self) -> dict[str, int]:
        with self._lock:
            return {
                "entries": len(self._data),
                "bytes": self._bytes,
                "max_entries": self.max_entries,
                "max_bytes": self.max_bytes,
                "hits": self.hits,
                "misses": self.misses,
            }


_RAW_SPLIT_CACHE = _BoundedLRUCache(
    max_entries=DEFAULT_RAW_CACHE_MAX_ENTRIES,
    max_bytes=DEFAULT_RAW_CACHE_MAX_BYTES,
)
_PAIR_SPLIT_CACHE = _BoundedLRUCache(
    max_entries=DEFAULT_PAIR_CACHE_MAX_ENTRIES,
    max_bytes=DEFAULT_PAIR_CACHE_MAX_BYTES,
)


def clear_split_cache() -> None:
    """Clear all cached CPU dataset splits."""
    _RAW_SPLIT_CACHE.clear()
    _PAIR_SPLIT_CACHE.clear()


def get_split_cache_stats() -> dict[str, dict[str, int]]:
    """Return current entry counts, bytes, hits, and misses for split caches."""
    return {
        "raw": _RAW_SPLIT_CACHE.stats(),
        "pair": _PAIR_SPLIT_CACHE.stats(),
    }


# ---------------------------------------------------------------------------
# Module resolution & seed helpers
# ---------------------------------------------------------------------------


def _load_sibling_module(name: str) -> ModuleType:
    if __package__:
        try:
            return importlib.import_module(f".{name}", package=__package__)
        except ImportError:
            pass
    try:
        return importlib.import_module(name)
    except ImportError:
        pass
    sibling_path = Path(__file__).resolve().parent / f"{name}.py"
    if sibling_path.is_file():
        spec = importlib.util.spec_from_file_location(name, sibling_path)
        if spec is not None and spec.loader is not None:
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            return mod
    raise ImportError(
        f"Could not import local module '{name}' (expected sibling {sibling_path})."
    )


def _resolve_modules() -> tuple[ModuleType, ModuleType]:
    data_mod = data if data is not None else _load_sibling_module("data")
    models_mod = models if models is not None else _load_sibling_module("models")
    return data_mod, models_mod


def _derive_seed(base_seed: int, *parts: Any) -> int:
    """Derive a deterministic 31-bit non-negative integer seed."""
    h = hashlib.blake2b(digest_size=8)
    h.update(str(int(base_seed)).encode("utf-8"))
    for p in parts:
        h.update(b"|")
        h.update(str(p).encode("utf-8"))
    val = int.from_bytes(h.digest(), "little") & 0x7FFFFFFF
    return val if val != 0 else 1


def _seed_all(seed: int, dev: torch.device) -> None:
    random.seed(seed)
    np.random.seed(seed & 0xFFFFFFFF)
    torch.manual_seed(seed)
    if dev.type == "cuda":
        torch.cuda.manual_seed_all(seed)


# ---------------------------------------------------------------------------
# Config & device validation
# ---------------------------------------------------------------------------


def _is_strict_int(v: Any) -> bool:
    return isinstance(v, (int, np.integer)) and not isinstance(v, bool)


def _validate_cfg_and_device(
    cfg: dict[str, Any], device: str
) -> tuple[dict[str, Any], torch.device, str]:
    if not isinstance(cfg, dict):
        raise TypeError(f"cfg must be a dict, got {type(cfg).__name__}")

    missing = REQUIRED_CFG_KEYS - set(cfg.keys())
    if missing:
        raise ValueError(f"cfg missing required keys: {sorted(missing)}")

    n = cfg["n"]
    if not _is_strict_int(n) or int(n) not in VALID_NS:
        raise ValueError(f"cfg['n'] must be in {sorted(VALID_NS)}, got {n!r}")
    n = int(n)

    width = cfg["width"]
    if not _is_strict_int(width) or int(width) not in VALID_WIDTHS:
        raise ValueError(
            f"cfg['width'] must be in {sorted(VALID_WIDTHS)}, got {width!r}"
        )
    width = int(width)

    kind = cfg["kind"]
    if kind not in VALID_KINDS:
        raise ValueError(f"cfg['kind'] must be in {sorted(VALID_KINDS)}, got {kind!r}")

    steps = cfg["steps"]
    if not _is_strict_int(steps):
        raise ValueError(f"cfg['steps'] must be an int, got {steps!r}")
    steps = int(steps)
    if kind == "two" and steps != 2:
        raise ValueError(f"cfg['steps'] must be 2 for kind='two', got {steps}")
    if kind == "loop" and steps < 1:
        raise ValueError(f"cfg['steps'] must be >= 1 for kind='loop', got {steps}")
    if kind == "cot" and steps < 0:
        raise ValueError(f"cfg['steps'] must be >= 0 for kind='cot', got {steps}")

    positional = cfg["positional"]
    if not isinstance(positional, (bool, np.bool_)):
        raise ValueError(f"cfg['positional'] must be a bool, got {positional!r}")
    positional = bool(positional)

    family = cfg["family"]
    if family not in VALID_FAMILIES:
        raise ValueError(
            f"cfg['family'] must be in {sorted(VALID_FAMILIES)}, got {family!r}"
        )

    for int_key in ("seed", "split_seed", "updates", "batch", "train_size", "test_size", "vocab"):
        val = cfg[int_key]
        if not _is_strict_int(val):
            raise ValueError(f"cfg[{int_key!r}] must be an int, got {val!r}")

    updates = int(cfg["updates"])
    batch = int(cfg["batch"])
    train_size = int(cfg["train_size"])
    test_size = int(cfg["test_size"])
    vocab = int(cfg["vocab"])

    if updates < 0:
        raise ValueError(f"cfg['updates'] must be >= 0, got {updates}")
    if batch < 1:
        raise ValueError(f"cfg['batch'] must be >= 1, got {batch}")
    if train_size < 1:
        raise ValueError(f"cfg['train_size'] must be >= 1, got {train_size}")
    if test_size < 1:
        raise ValueError(f"cfg['test_size'] must be >= 1, got {test_size}")
    if vocab < 2:
        raise ValueError(f"cfg['vocab'] must be >= 2, got {vocab}")

    lr = cfg["lr"]
    if isinstance(lr, bool) or not isinstance(lr, (int, float, np.floating)):
        raise ValueError(f"cfg['lr'] must be a float, got {lr!r}")
    lr = float(lr)
    if not math.isfinite(lr) or lr <= 0.0:
        raise ValueError(f"cfg['lr'] must be finite and > 0, got {lr!r}")

    precision = cfg["precision"]
    if precision not in VALID_PRECISIONS:
        raise ValueError(
            f"cfg['precision'] must be in {sorted(VALID_PRECISIONS)}, got {precision!r}"
        )

    eval_steps_raw = cfg["eval_steps"]
    if not isinstance(eval_steps_raw, (list, tuple)) or len(eval_steps_raw) == 0:
        raise ValueError("cfg['eval_steps'] must be a non-empty list[int]")
    eval_steps: list[int] = []
    seen_eval_steps: set[int] = set()
    for s in eval_steps_raw:
        if not _is_strict_int(s):
            raise ValueError(f"cfg['eval_steps'] entries must be ints, got {s!r}")
        si = int(s)
        if kind == "cot" and si < 0:
            raise ValueError(f"eval_steps entry must be >= 0 for cot, got {si}")
        if kind != "cot" and si < 1:
            raise ValueError(f"eval_steps entry must be >= 1 for {kind}, got {si}")
        if si in seen_eval_steps:
            raise ValueError(f"cfg['eval_steps'] contains duplicate step {si}")
        seen_eval_steps.add(si)
        eval_steps.append(si)

    if steps not in seen_eval_steps:
        raise ValueError(
            f"cfg['eval_steps'] ({eval_steps}) must include training steps ({steps})"
        )

    # Validate device
    if not isinstance(device, str):
        raise TypeError(f"device must be str ('cpu' or 'cuda:0'), got {type(device).__name__}")
    dev = torch.device(device)
    if dev.type not in ("cpu", "cuda"):
        raise ValueError(f"Unsupported device {device!r}; expected 'cpu' or 'cuda:0'")
    if dev.type == "cuda":
        if not torch.cuda.is_available():
            raise RuntimeError(f"CUDA device {device!r} requested but CUDA is not available")
        idx = 0 if dev.index is None else dev.index
        if idx < 0 or idx >= torch.cuda.device_count():
            raise ValueError(f"CUDA device index {idx} out of range")
        dev = torch.device(f"cuda:{idx}")
        canonical_device = f"cuda:{idx}"
    else:
        canonical_device = "cpu"

    if precision == "bf16":
        if dev.type != "cuda":
            raise ValueError("precision='bf16' autocast is only supported on CUDA devices")
        if hasattr(torch.cuda, "is_bf16_supported") and not torch.cuda.is_bf16_supported():
            raise RuntimeError("precision='bf16' requested but CUDA device does not support bf16")

    norm_cfg = dict(cfg)
    norm_cfg.update(
        {
            "n": n,
            "width": width,
            "kind": kind,
            "steps": steps,
            "positional": positional,
            "family": family,
            "seed": int(cfg["seed"]),
            "split_seed": int(cfg["split_seed"]),
            "updates": updates,
            "batch": batch,
            "train_size": train_size,
            "test_size": test_size,
            "lr": lr,
            "precision": precision,
            "eval_steps": eval_steps,
            "vocab": vocab,
        }
    )
    return norm_cfg, dev, canonical_device


# ---------------------------------------------------------------------------
# Split generation, disjoint sorted supports, and bounded CPU cache
# ---------------------------------------------------------------------------


def _sorted_support_keys(x: np.ndarray) -> list[bytes]:
    """Return canonical sorted unique support key (set of distinct residues, sorted) per row.

    Two rows have the same key iff they have the same set of distinct symbols,
    even under arbitrary row permutations or different repeat multiplicities.
    """
    if x.shape[0] == 0:
        return []
    s = np.sort(x, axis=1)
    s = np.ascontiguousarray(s, dtype=np.int64)
    keep = np.empty(s.shape, dtype=np.bool_)
    keep[:, 0] = True
    if s.shape[1] > 1:
        keep[:, 1:] = s[:, 1:] != s[:, :-1]
    return [s[i, keep[i]].tobytes() for i in range(s.shape[0])]


def _row_keys(x: np.ndarray, *, sort_rows: bool) -> np.ndarray:
    """Return a 1D np.void view where each element is the canonical byte key of a row."""
    arr = np.sort(x, axis=1) if sort_rows else x
    if sort_rows:
        # Canonical support discards multiplicity, even when extra copies are
        # assigned to different symbols in otherwise equivalent examples.
        keep = np.ones_like(arr, dtype=bool)
        keep[:, 1:] = arr[:, 1:] != arr[:, :-1]
        arr = np.sort(np.where(keep, arr, -1), axis=1)
    arr = np.ascontiguousarray(arr, dtype=np.int64)
    if arr.shape[0] == 0:
        return np.empty(0, dtype=np.dtype((np.void, arr.shape[1] * arr.dtype.itemsize)))
    return arr.view(np.dtype((np.void, arr.shape[1] * arr.dtype.itemsize))).ravel()


def _isin_sorted(keys: np.ndarray, sorted_unique_ref: np.ndarray) -> np.ndarray:
    """Vectorized membership check of `keys` against sorted 1D unique array."""
    if keys.size == 0 or sorted_unique_ref.size == 0:
        return np.zeros(keys.shape, dtype=np.bool_)
    pos = np.searchsorted(sorted_unique_ref, keys)
    in_bounds = pos < sorted_unique_ref.size
    safe_pos = np.minimum(pos, sorted_unique_ref.size - 1)
    return in_bounds & (sorted_unique_ref[safe_pos] == keys)


def _cached_raw_split(
    data_mod: ModuleType,
    n: int,
    family: str,
    size: int,
    seed: int,
) -> tuple[np.ndarray, np.ndarray, int, bool]:
    mod_key = (id(data_mod), getattr(data_mod, "__file__", None))
    cache_key = (mod_key, n, family, size, seed)
    cached = _RAW_SPLIT_CACHE.get(cache_key)
    if cached is not None and cached[3] is data_mod:
        x_arr, y_arr, modulus, _ = cached
        return x_arr, y_arr, modulus, True

    x_raw, y_raw, modulus_raw = data_mod.make_split(n, family, size, seed)
    x_arr = np.ascontiguousarray(x_raw, dtype=np.int64)
    y_arr = np.ascontiguousarray(y_raw, dtype=np.bool_)
    modulus = int(modulus_raw)

    if x_arr.ndim != 2 or x_arr.shape != (size, n):
        raise ValueError(
            f"data.make_split returned X with shape {x_arr.shape}, expected {(size, n)}"
        )
    if y_arr.ndim != 2 or y_arr.shape != (size, n):
        raise ValueError(
            f"data.make_split returned Y with shape {y_arr.shape}, expected {(size, n)}"
        )
    if modulus < 1:
        raise ValueError(f"data.make_split returned invalid modulus {modulus}")

    x_arr.setflags(write=False)
    y_arr.setflags(write=False)
    _RAW_SPLIT_CACHE.put(
        cache_key,
        (x_arr, y_arr, modulus, data_mod),
        nbytes=x_arr.nbytes + y_arr.nbytes,
    )
    return x_arr, y_arr, modulus, False


def _verify_oracle_sample(
    data_mod: ModuleType,
    x: np.ndarray,
    y: np.ndarray,
    modulus: int,
    max_rows: int = ORACLE_CHECK_SAMPLE,
) -> bool:
    oracle_fn = getattr(data_mod, "oracle", None)
    if oracle_fn is None:
        return False
    k = min(int(x.shape[0]), max_rows)
    if k == 0:
        return True
    x_sub = np.array(x[:k], dtype=np.int64, copy=True)
    y_sub = y[:k]
    try:
        out = oracle_fn(x_sub, modulus)
        out_arr = np.asarray(out, dtype=np.bool_)
        if out_arr.shape != y_sub.shape:
            raise ValueError("shape_mismatch")
    except Exception:
        rows = [np.asarray(oracle_fn(x_sub[i], modulus), dtype=np.bool_) for i in range(k)]
        out_arr = np.stack(rows, axis=0)

    if out_arr.shape != y_sub.shape or not np.array_equal(out_arr, y_sub):
        raise ValueError(
            "data.oracle(x, modulus) disagrees with Y from data.make_split; "
            "check dataset generation or x/y pairing."
        )
    return True


def _get_disjoint_splits(
    data_mod: ModuleType,
    n: int,
    family: str,
    train_size: int,
    test_size: int,
    split_seed: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, int, dict[str, Any]]:
    """Build or retrieve cached train/test splits with disjoint sorted supports."""
    mod_key = (id(data_mod), getattr(data_mod, "__file__", None))
    pair_key = (mod_key, n, family, train_size, test_size, split_seed)
    cached = _PAIR_SPLIT_CACHE.get(pair_key)
    if cached is not None and cached[6] is data_mod:
        x_tr, y_tr, x_te, y_te, modulus, meta, _ = cached
        meta_copy = dict(meta)
        meta_copy["cache_hit"] = True
        return x_tr, y_tr, x_te, y_te, modulus, meta_copy

    train_seed = int(split_seed)
    x_train, y_train, modulus, raw_train_hit = _cached_raw_split(
        data_mod, n, family, train_size, train_seed
    )

    train_support_set = set(_sorted_support_keys(x_train))
    train_sorted_keys = np.unique(_row_keys(x_train, sort_rows=True))
    train_exact_keys = np.unique(_row_keys(x_train, sort_rows=False))

    kept_x_chunks: list[np.ndarray] = []
    kept_y_chunks: list[np.ndarray] = []
    kept_support_set: set[bytes] = set()
    collected = 0
    filtered_out_overlap = 0
    filtered_out_dup = 0
    refill_rounds = 0
    consecutive_empty_rounds = 0

    for round_idx in range(MAX_TEST_REFILL_ROUNDS):
        remaining = test_size - collected
        if remaining <= 0:
            break
        if round_idx == 0:
            draw_size = test_size
        else:
            refill_rounds += 1
            draw_size = min(test_size, max(remaining * 2, min(test_size, 128)))

        test_seed = _derive_seed(split_seed, "test_split", round_idx)
        if test_seed == train_seed:
            test_seed = (test_seed + 1) & 0x7FFFFFFF

        x_cand, y_cand, m_test, _ = _cached_raw_split(
            data_mod, n, family, draw_size, test_seed
        )
        if m_test != modulus:
            raise ValueError(
                f"Modulus mismatch between train ({modulus}) and test ({m_test})"
            )

        cand_supports = _sorted_support_keys(x_cand)
        chosen_indices: list[int] = []
        for idx_i, sup_key in enumerate(cand_supports):
            if sup_key in train_support_set:
                filtered_out_overlap += 1
                continue
            if sup_key in kept_support_set:
                filtered_out_dup += 1
                continue
            kept_support_set.add(sup_key)
            chosen_indices.append(idx_i)
            if len(chosen_indices) >= remaining:
                break

        if not chosen_indices:
            consecutive_empty_rounds += 1
            if consecutive_empty_rounds >= 2:
                break
            continue

        consecutive_empty_rounds = 0
        chosen = np.asarray(chosen_indices, dtype=np.int64)
        kept_x_chunks.append(x_cand[chosen])
        kept_y_chunks.append(y_cand[chosen])
        collected += int(chosen.size)

    if collected == 0:
        raise RuntimeError(
            "Unable to construct non-empty disjoint test split after "
            f"{MAX_TEST_REFILL_ROUNDS} rounds (n={n}, family={family!r}, "
            f"train_size={train_size}, test_size={test_size}, split_seed={split_seed})."
        )

    x_test = np.ascontiguousarray(np.concatenate(kept_x_chunks, axis=0), dtype=np.int64)
    y_test = np.ascontiguousarray(np.concatenate(kept_y_chunks, axis=0), dtype=np.bool_)
    x_test.setflags(write=False)
    y_test.setflags(write=False)

    # Verify strict disjointness and deduplication across support, multiset, and exact keys
    test_supports = _sorted_support_keys(x_test)
    support_overlap = sum(1 for k in test_supports if k in train_support_set)
    eval_unique_supports = len(set(test_supports))
    test_sorted_keys = _row_keys(x_test, sort_rows=True)
    test_exact_keys = _row_keys(x_test, sort_rows=False)
    sorted_overlap = int(np.sum(_isin_sorted(test_sorted_keys, train_sorted_keys)))
    exact_overlap = int(np.sum(_isin_sorted(test_exact_keys, train_exact_keys)))
    eval_unique_sorted = int(np.unique(test_sorted_keys).size)
    eval_unique_exact = int(np.unique(test_exact_keys).size)

    if support_overlap != 0 or sorted_overlap != 0 or exact_overlap != 0:
        raise RuntimeError(
            f"Disjoint support invariant violated: support_overlap={support_overlap}, "
            f"sorted_overlap={sorted_overlap}, exact_overlap={exact_overlap}"
        )
    if eval_unique_supports != x_test.shape[0]:
        raise RuntimeError(
            f"Eval deduplication invariant violated: unique_supports={eval_unique_supports}, "
            f"eval_size={x_test.shape[0]}"
        )

    oracle_ok_tr = _verify_oracle_sample(data_mod, x_train, y_train, modulus)
    oracle_ok_te = _verify_oracle_sample(data_mod, x_test, y_test, modulus)
    oracle_verified = bool(oracle_ok_tr and oracle_ok_te)

    meta: dict[str, Any] = {
        "train_size": int(x_train.shape[0]),
        "requested_test_size": int(test_size),
        "eval_size": int(x_test.shape[0]),
        "train_prevalence": float(np.mean(y_train)),
        "eval_prevalence": float(np.mean(y_test)),
        "train_eval_support_overlap": int(support_overlap),
        "train_eval_exact_overlap": exact_overlap,
        "train_eval_sorted_overlap": sorted_overlap,
        "eval_unique_supports": int(eval_unique_supports),
        "eval_unique_exact": eval_unique_exact,
        "eval_unique_sorted": eval_unique_sorted,
        "filtered_out_overlap": int(filtered_out_overlap),
        "filtered_out_dup": int(filtered_out_dup),
        "refill_rounds": int(refill_rounds),
        "oracle_verified": oracle_verified,
        "cache_hit": bool(raw_train_hit),
    }

    pair_bytes = x_train.nbytes + y_train.nbytes + x_test.nbytes + y_test.nbytes
    _PAIR_SPLIT_CACHE.put(
        pair_key,
        (x_train, y_train, x_test, y_test, modulus, meta, data_mod),
        nbytes=pair_bytes,
    )
    return x_train, y_train, x_test, y_test, modulus, dict(meta)


# ---------------------------------------------------------------------------
# Metrics, model output extraction, and atomic persistence
# ---------------------------------------------------------------------------


def _json_float(val: float) -> float | None:
    f = float(val)
    return f if math.isfinite(f) else None


def _compute_metrics(logits: np.ndarray, y: np.ndarray) -> dict[str, Any]:
    """Compute token accuracy, balanced accuracy, exact sequence match, BCE, prevalence."""
    logits64 = np.asarray(logits, dtype=np.float64)
    y_bool = np.asarray(y, dtype=np.bool_)
    logits_finite = bool(np.all(np.isfinite(logits64)))

    preds = logits64 > 0.0
    correct = preds == y_bool
    accuracy = float(np.mean(correct))
    exact = float(np.mean(np.all(correct, axis=1)))
    prevalence = float(np.mean(y_bool))

    pos_mask = y_bool
    neg_mask = ~y_bool
    n_pos = int(np.sum(pos_mask))
    n_neg = int(np.sum(neg_mask))

    tp = int(np.sum(preds & pos_mask))
    tn = int(np.sum((~preds) & neg_mask))

    recall: float | None = (tp / n_pos) if n_pos > 0 else None
    specificity: float | None = (tn / n_neg) if n_neg > 0 else None
    if recall is not None and specificity is not None:
        balanced_accuracy = 0.5 * (recall + specificity)
    else:
        balanced_accuracy = accuracy

    if logits_finite:
        # Numerically stable BCE with logits in float64:
        # max(z, 0) - z * y + log1p(exp(-|z|))
        y_f = y_bool.astype(np.float64)
        abs_z = np.abs(logits64)
        bce_val = float(
            np.mean(np.maximum(logits64, 0.0) - logits64 * y_f + np.log1p(np.exp(-abs_z)))
        )
        bce = _json_float(bce_val)
    else:
        bce = None

    return {
        "accuracy": float(accuracy),
        "balanced_accuracy": float(balanced_accuracy),
        "exact": float(exact),
        "bce": bce,
        "prevalence": float(prevalence),
        "recall": float(recall) if recall is not None else None,
        "specificity": float(specificity) if specificity is not None else None,
        "logits_finite": logits_finite,
    }


def _choose_eval_batch(
    cfg: dict[str, Any], n: int, step: int, total_size: int
) -> int:
    override = cfg.get("eval_batch")
    if override is not None:
        if not _is_strict_int(override) or int(override) < 1:
            raise ValueError(f"cfg['eval_batch'] must be a positive int, got {override!r}")
        return min(int(override), total_size)
    denom = max(1, n * max(1, step))
    budget_batch = max(1, EVAL_MAX_TOKEN_STEPS // denom)
    cap = min(EVAL_MAX_BATCH, max(int(cfg["batch"]), 64))
    return max(1, min(total_size, cap, budget_batch))


def _extract_answer_logits(
    out: Any, batch_size: int, n: int, *, source: str
) -> torch.Tensor:
    """Normalize output of `forward` or `replay` to a [B, N] float tensor."""
    if isinstance(out, dict):
        for key in ("logits", "answer_logits", "out_logits", "y_logits"):
            if key in out:
                return _extract_answer_logits(out[key], batch_size, n, source=source)
        raise ValueError(
            f"{source} returned dict without recognized logits key: {list(out.keys())}"
        )

    if isinstance(out, (tuple, list)):
        # Prefer exact 2D [B, N] tensor (disambiguates from [B, T, vocab]).
        for item in out:
            if isinstance(item, torch.Tensor) and item.shape == (batch_size, n):
                return item
        for item in out:
            if (
                isinstance(item, torch.Tensor)
                and item.ndim == 3
                and item.shape[0] == batch_size
                and item.shape[2] == n
            ):
                return item[:, -1, :]
        shapes = [
            tuple(item.shape) if isinstance(item, torch.Tensor) else type(item).__name__
            for item in out
        ]
        raise ValueError(
            f"{source} returned sequence with no [B={batch_size}, N={n}] logits tensor: {shapes}"
        )

    if not isinstance(out, torch.Tensor):
        raise TypeError(f"{source} must return a Tensor, got {type(out).__name__}")

    if out.shape == (batch_size, n):
        return out
    if out.ndim == 3 and out.shape[0] == batch_size and out.shape[2] == n:
        return out[:, -1, :]
    if out.ndim == 3 and out.shape == (batch_size, n, 1):
        return out.squeeze(-1)

    raise ValueError(
        f"{source} returned tensor of shape {tuple(out.shape)}, expected {(batch_size, n)}"
    )


def _extract_cot_ids(
    out: Any, batch_size: int, expected_steps: int
) -> torch.Tensor:
    """Normalize output of `model.generate(x, steps)` to a [B, T] int64 tensor."""
    if isinstance(out, dict):
        for key in ("ids", "cot_ids", "tokens"):
            if key in out:
                return _extract_cot_ids(out[key], batch_size, expected_steps)
        raise ValueError(
            f"model.generate returned dict without recognized ids key: {list(out.keys())}"
        )
    if isinstance(out, (tuple, list)):
        for item in out:
            if isinstance(item, torch.Tensor) and not item.is_floating_point():
                return _extract_cot_ids(item, batch_size, expected_steps)
        if len(out) > 0:
            return _extract_cot_ids(out[0], batch_size, expected_steps)
        raise ValueError("model.generate returned empty sequence")

    if not isinstance(out, torch.Tensor):
        raise TypeError(f"model.generate must return a Tensor, got {type(out).__name__}")
    if out.ndim != 2 or out.shape[0] != batch_size or out.shape[1] != expected_steps:
        raise ValueError(
            f"model.generate returned shape {tuple(out.shape)}, "
            f"expected {(batch_size, expected_steps)}"
        )
    if out.is_floating_point():
        raise TypeError(
            f"model.generate must return discrete integer token ids, got dtype {out.dtype}"
        )
    return out.to(dtype=torch.long)


def _eval_logits_minibatched(
    model: torch.nn.Module,
    x_np: np.ndarray,
    *,
    step: int,
    eval_batch: int,
    dev: torch.device,
    use_bf16: bool,
) -> np.ndarray:
    """Evaluate `model(xb, steps=step)` in bounded minibatches, returning CPU float32 [B, N]."""
    total, n = x_np.shape
    out = np.empty((total, n), dtype=np.float32)
    autocast_ctx = (
        torch.amp.autocast(device_type="cuda", dtype=torch.bfloat16)
        if use_bf16
        else contextlib.nullcontext()
    )
    with torch.inference_mode():
        for start in range(0, total, eval_batch):
            end = min(start + eval_batch, total)
            xb = torch.from_numpy(
                np.array(x_np[start:end], dtype=np.int64, copy=True)
            ).to(device=dev)
            with autocast_ctx:
                raw_logits = model(xb, steps=step)
            logits_b = _extract_answer_logits(
                raw_logits, end - start, n, source="model.forward"
            )
            out[start:end] = logits_b.detach().to(device="cpu", dtype=torch.float32).numpy()
    return out


def _save_npz_atomic(path: Path, arrays: dict[str, np.ndarray]) -> None:
    tmp_path = path.parent / f".{path.stem}.tmp.{os.getpid()}.npz"
    try:
        np.savez_compressed(tmp_path, **arrays)
        os.replace(tmp_path, path)
    finally:
        if tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass


def _save_checkpoint_atomic(path: Path, payload: dict[str, Any]) -> None:
    tmp_path = path.parent / f".{path.stem}.tmp.{os.getpid()}.pt"
    try:
        torch.save(payload, tmp_path)
        os.replace(tmp_path, path)
    finally:
        if tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass


# ---------------------------------------------------------------------------
# LR Schedule (linear warmup + cosine decay)
# ---------------------------------------------------------------------------


def _build_warmup_cosine_lambda(
    updates: int, warmup_steps: int, min_lr_ratio: float = 0.01
):
    def lr_lambda(step: int) -> float:
        if updates <= 0:
            return 1.0
        if warmup_steps > 0 and step < warmup_steps:
            return float(step + 1) / float(warmup_steps)
        decay_steps = max(1, updates - warmup_steps)
        progress = min(1.0, float(step - warmup_steps + 1) / float(decay_steps))
        cosine = 0.5 * (1.0 + math.cos(math.pi * progress))
        return min_lr_ratio + (1.0 - min_lr_ratio) * cosine

    return lr_lambda


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------


def fit_one(cfg: dict[str, Any], device: str, out_dir: Path) -> dict[str, Any]:
    """Train one MatchModel configuration, evaluate across `eval_steps`, save predictions.

    Args:
        cfg: Configuration dict containing all required experiment keys.
        device: Target device string ('cpu' or 'cuda:0').
        out_dir: Output directory where `predictions.npz` (and final checkpoint) are written.

    Returns:
        JSON-serializable summary dict.
    """
    norm_cfg, dev, canonical_device = _validate_cfg_and_device(cfg, device)
    out_path = Path(out_dir)
    out_path.mkdir(parents=True, exist_ok=True)

    data_mod, models_mod = _resolve_modules()

    n = norm_cfg["n"]
    width = norm_cfg["width"]
    kind = norm_cfg["kind"]
    train_steps = norm_cfg["steps"]
    positional = norm_cfg["positional"]
    family = norm_cfg["family"]
    seed = norm_cfg["seed"]
    split_seed = norm_cfg["split_seed"]
    updates = norm_cfg["updates"]
    batch_size = norm_cfg["batch"]
    train_size = norm_cfg["train_size"]
    test_size = norm_cfg["test_size"]
    lr = norm_cfg["lr"]
    precision = norm_cfg["precision"]
    eval_steps = norm_cfg["eval_steps"]
    vocab = norm_cfg["vocab"]

    heads = int(norm_cfg.get("heads", 4))
    weight_decay = float(norm_cfg.get("weight_decay", 0.01))
    grad_clip = float(norm_cfg.get("grad_clip", 1.0))
    save_checkpoint = bool(norm_cfg.get("save_checkpoint", True))
    use_bf16 = precision == "bf16"

    # 1. Deterministic disjoint train/test splits (depends ONLY on split_seed + data specs)
    x_train, y_train, x_test, y_test, modulus, split_meta = _get_disjoint_splits(
        data_mod=data_mod,
        n=n,
        family=family,
        train_size=train_size,
        test_size=test_size,
        split_seed=split_seed,
    )

    if dev.type == "cuda":
        torch.cuda.reset_peak_memory_stats(dev)

    # 2. Seed model initialization & training deterministically from cfg["seed"]
    _seed_all(seed, dev)

    model = models_mod.MatchModel(
        n,
        modulus,
        width,
        kind=kind,
        positional=positional,
        heads=heads,
        vocab=vocab,
    )
    model = model.to(dev)

    trainable_params = sum(p.numel() for p in model.parameters() if p.requires_grad)
    total_params = sum(p.numel() for p in model.parameters())

    # 3. Optimizer + warmup+cosine scheduler
    optimizer = torch.optim.AdamW(
        (p for p in model.parameters() if p.requires_grad),
        lr=lr,
        weight_decay=weight_decay,
    )
    if "warmup_steps" in norm_cfg and norm_cfg["warmup_steps"] is not None:
        warmup_steps = max(0, min(updates, int(norm_cfg["warmup_steps"])))
    elif updates <= 1:
        warmup_steps = updates
    else:
        warmup_steps = min(updates, max(1, int(round(0.05 * updates))))

    scheduler = torch.optim.lr_scheduler.LambdaLR(
        optimizer, _build_warmup_cosine_lambda(updates, warmup_steps)
    )

    # 4. Stage training tensors on device for sync-free sampling with replacement
    # Keep X in int32 when values fit to halve resident memory; Y as bool (1 byte/elem).
    use_int32_storage = bool(
        x_train.size > 0
        and int(x_train.min()) >= 0
        and int(x_train.max()) < (1 << 31)
    )
    x_train_dev = torch.from_numpy(
        np.array(
            x_train,
            dtype=np.int32 if use_int32_storage else np.int64,
            copy=True,
        )
    ).to(device=dev)
    y_train_dev = torch.from_numpy(
        np.array(y_train, dtype=np.bool_, copy=True)
    ).to(device=dev)

    batch_gen = torch.Generator(device=dev)
    batch_gen.manual_seed(_derive_seed(seed, "train_batches"))

    quarter_loss_sum = torch.zeros(4, dtype=torch.float64, device=dev)
    quarter_counts = [0, 0, 0, 0]
    loss_finite_dev = torch.tensor(True, dtype=torch.bool, device=dev)
    grad_finite_dev = torch.tensor(True, dtype=torch.bool, device=dev)
    max_grad_norm_dev = torch.tensor(0.0, dtype=torch.float32, device=dev)

    autocast_ctx_factory = (
        (lambda: torch.amp.autocast(device_type="cuda", dtype=torch.bfloat16))
        if use_bf16
        else contextlib.nullcontext
    )

    # 5. Training loop (NO labels in forward, NO per-step GPU sync, final checkpoint only)
    model.train()
    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
    t_train_start = time.perf_counter()

    for step in range(updates):
        idx = torch.randint(
            0, train_size, (batch_size,), generator=batch_gen, device=dev
        )
        xb = x_train_dev[idx].to(dtype=torch.long) if use_int32_storage else x_train_dev[idx]
        yb = y_train_dev[idx].to(dtype=torch.float32)

        optimizer.zero_grad(set_to_none=True)
        with autocast_ctx_factory():
            raw_logits = model(xb, steps=train_steps)
            logits = _extract_answer_logits(
                raw_logits, batch_size, n, source="model.forward"
            )
            loss = F.binary_cross_entropy_with_logits(logits.float(), yb)

        loss.backward()
        grad_norm = torch.nn.utils.clip_grad_norm_(
            model.parameters(), max_norm=grad_clip
        )

        # Device-side stats accumulation (zero host-device synchronization per step)
        q = min(3, (step * 4) // updates)
        loss_det = loss.detach()
        quarter_loss_sum[q] += loss_det.to(dtype=torch.float64)
        quarter_counts[q] += 1
        loss_finite_dev &= torch.isfinite(loss_det)
        grad_norm_det = grad_norm.detach().to(dtype=torch.float32)
        grad_finite_dev &= torch.isfinite(grad_norm_det)
        max_grad_norm_dev = torch.maximum(
            max_grad_norm_dev,
            torch.nan_to_num(grad_norm_det, nan=float("inf")),
        )

        optimizer.step()
        scheduler.step()

    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
    train_seconds = float(time.perf_counter() - t_train_start)

    # Free training buffers before evaluation to bound peak host/GPU memory
    optimizer.zero_grad(set_to_none=True)
    del x_train_dev, y_train_dev
    quarter_loss_cpu = quarter_loss_sum.to(device="cpu").tolist()
    loss_finite = bool(loss_finite_dev.item())
    gradients_finite = bool(grad_finite_dev.item())
    max_grad_norm = _json_float(float(max_grad_norm_dev.item()))
    final_lr = float(optimizer.param_groups[0]["lr"])
    params_finite = all(
        bool(torch.isfinite(p.detach()).all().item()) for p in model.parameters()
    )

    quarter_losses: list[float | None] = []
    for q in range(4):
        if quarter_counts[q] > 0:
            quarter_losses.append(_json_float(quarter_loss_cpu[q] / quarter_counts[q]))
        else:
            quarter_losses.append(None)

    # 6. Final checkpoint persistence (final checkpoint only)
    checkpoint_path_str: str | None = None
    if save_checkpoint:
        ckpt_path = out_path / "final.pt"
        cpu_state = {k: v.detach().to(device="cpu") for k, v in model.state_dict().items()}
        _save_checkpoint_atomic(
            ckpt_path,
            {
                "state_dict": cpu_state,
                "config": norm_cfg,
                "modulus": modulus,
                "updates": updates,
            },
        )
        checkpoint_path_str = str(ckpt_path)

    # 7. Evaluation in bounded minibatches
    model.eval()
    _seed_all(_derive_seed(seed, "eval"), dev)
    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
    t_eval_start = time.perf_counter()

    eval_size = int(x_test.shape[0])
    num_eval_steps = len(eval_steps)
    logits_all = np.empty((num_eval_steps, eval_size, n), dtype=np.float32)
    eval_results: list[dict[str, Any]] = []

    for s_idx, eval_step in enumerate(eval_steps):
        eb = _choose_eval_batch(norm_cfg, n, eval_step, eval_size)
        step_logits = _eval_logits_minibatched(
            model,
            x_test,
            step=eval_step,
            eval_batch=eb,
            dev=dev,
            use_bf16=use_bf16,
        )
        logits_all[s_idx] = step_logits
        metrics = _compute_metrics(step_logits, y_test)
        eval_results.append({"steps": int(eval_step), **metrics})

    # Train-subset metrics at training steps for interpolation tracking
    train_eval_cap = int(norm_cfg.get("train_eval_size", DEFAULT_TRAIN_EVAL_CAP))
    train_eval_n = min(train_size, max(eval_size, min(train_size, 256)), train_eval_cap)
    train_sub_rng = np.random.default_rng(_derive_seed(split_seed, "train_eval_subset"))
    if train_eval_n == train_size:
        train_sub_idx = np.arange(train_size, dtype=np.int64)
    else:
        train_sub_idx = np.sort(
            train_sub_rng.choice(train_size, size=train_eval_n, replace=False)
        )
    x_train_sub = np.ascontiguousarray(x_train[train_sub_idx], dtype=np.int64)
    y_train_sub = np.ascontiguousarray(y_train[train_sub_idx], dtype=np.bool_)
    eb_train = _choose_eval_batch(norm_cfg, n, train_steps, train_eval_n)
    train_sub_logits = _eval_logits_minibatched(
        model,
        x_train_sub,
        step=train_steps,
        eval_batch=eb_train,
        dev=dev,
        use_bf16=use_bf16,
    )
    train_eval_metrics = {
        "steps": int(train_steps),
        "size": int(train_eval_n),
        **_compute_metrics(train_sub_logits, y_train_sub),
    }

    # Prepare compressed predictions.npz payload
    npz_payload: dict[str, np.ndarray] = {
        "x": np.asarray(x_test, dtype=np.int64),
        "y": np.asarray(y_test, dtype=np.bool_),
        "logits": logits_all,
        "eval_steps": np.asarray(eval_steps, dtype=np.int64),
    }

    cot_ablation_summary: dict[str, Any] | None = None
    cot_replay_summary: dict[str, Any] | None = None

    # 8. CoT-specific artifacts: train-length discrete ids, zeroed-history ablation, replay check
    if kind == "cot":
        train_step_eval_idx = eval_steps.index(train_steps)
        eb_cot = _choose_eval_batch(norm_cfg, n, train_steps, eval_size)
        cot_ids = np.empty((eval_size, train_steps), dtype=np.int64)
        zero_history_logits = np.empty((eval_size, n), dtype=np.float32)

        with torch.inference_mode():
            for start in range(0, eval_size, eb_cot):
                end = min(start + eb_cot, eval_size)
                bsz = end - start
                xb = torch.from_numpy(
                    np.array(x_test[start:end], dtype=np.int64, copy=True)
                ).to(device=dev)
                with autocast_ctx_factory():
                    gen_raw = model.generate(xb, train_steps)
                ids_b = _extract_cot_ids(gen_raw, bsz, train_steps)
                cot_ids[start:end] = ids_b.detach().to(device="cpu", dtype=torch.int64).numpy()

                zero_ids_b = torch.zeros(
                    (bsz, train_steps), dtype=torch.long, device=dev
                )
                with autocast_ctx_factory():
                    abl_raw = model.replay(xb, zero_ids_b)
                abl_logits_b = _extract_answer_logits(
                    abl_raw, bsz, n, source="model.replay(zero_history)"
                )
                zero_history_logits[start:end] = (
                    abl_logits_b.detach().to(device="cpu", dtype=torch.float32).numpy()
                )

            # Verify eval replay on deterministic sample against forward logits at train_steps
            sample_n = min(eval_size, DEFAULT_COT_REPLAY_SAMPLE)
            replay_sample_logits = np.empty((sample_n, n), dtype=np.float32)
            for start in range(0, sample_n, eb_cot):
                end = min(start + eb_cot, sample_n)
                bsz = end - start
                xb = torch.from_numpy(
                    np.array(x_test[start:end], dtype=np.int64, copy=True)
                ).to(device=dev)
                ids_b = torch.from_numpy(
                    np.array(cot_ids[start:end], dtype=np.int64, copy=True)
                ).to(device=dev)
                with autocast_ctx_factory():
                    rep_raw = model.replay(xb, ids_b)
                rep_logits_b = _extract_answer_logits(
                    rep_raw, bsz, n, source="model.replay(sample)"
                )
                replay_sample_logits[start:end] = (
                    rep_logits_b.detach().to(device="cpu", dtype=torch.float32).numpy()
                )

        fwd_sample_logits = logits_all[train_step_eval_idx, :sample_n, :]
        diff = np.abs(
            replay_sample_logits.astype(np.float64) - fwd_sample_logits.astype(np.float64)
        )
        max_abs_diff = _json_float(float(np.max(diff))) if diff.size > 0 else 0.0
        mean_abs_diff = _json_float(float(np.mean(diff))) if diff.size > 0 else 0.0
        pred_agreement = (
            float(np.mean((replay_sample_logits > 0.0) == (fwd_sample_logits > 0.0)))
            if diff.size > 0
            else 1.0
        )
        replay_tol = 2e-2 if use_bf16 else 1e-4
        replay_verified = bool(
            max_abs_diff is not None and max_abs_diff <= replay_tol
        )

        cot_replay_summary = {
            "sample_size": int(sample_n),
            "max_abs_diff": max_abs_diff,
            "mean_abs_diff": mean_abs_diff,
            "pred_agreement": pred_agreement,
            "tolerance": float(replay_tol),
            "verified": replay_verified,
        }

        abl_metrics = _compute_metrics(zero_history_logits, y_test)
        base_eval = eval_results[train_step_eval_idx]
        delta_bce: float | None = None
        if abl_metrics["bce"] is not None and base_eval["bce"] is not None:
            delta_bce = _json_float(abl_metrics["bce"] - base_eval["bce"])

        if train_steps > 0 and eval_size > 0:
            unique_traces = int(
                np.unique(_row_keys(cot_ids, sort_rows=False)).size
            )
            active_symbols = int(np.unique(cot_ids).size)
        else:
            unique_traces = 1 if eval_size > 0 else 0
            active_symbols = 0

        cot_ablation_summary = {
            "steps": int(train_steps),
            **abl_metrics,
            "delta_accuracy": float(base_eval["accuracy"] - abl_metrics["accuracy"]),
            "delta_balanced_accuracy": float(
                base_eval["balanced_accuracy"] - abl_metrics["balanced_accuracy"]
            ),
            "delta_exact": float(base_eval["exact"] - abl_metrics["exact"]),
            "delta_bce": delta_bce,
            "unique_traces": unique_traces,
            "unique_trace_frac": float(unique_traces / eval_size) if eval_size > 0 else 0.0,
            "active_symbols": active_symbols,
        }

        npz_payload["cot_ids"] = cot_ids
        npz_payload["zero_history_logits"] = zero_history_logits

    predictions_path = out_path / "predictions.npz"
    _save_npz_atomic(predictions_path, npz_payload)

    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
    eval_seconds = float(time.perf_counter() - t_eval_start)

    peak_gpu_mem_bytes = (
        int(torch.cuda.max_memory_allocated(dev)) if dev.type == "cuda" else 0
    )

    summary: dict[str, Any] = {
        "config": dict(norm_cfg),
        "params": int(trainable_params),
        "train_seconds": train_seconds,
        "eval_seconds": eval_seconds,
        "device": canonical_device,
        "eval": eval_results,
        "modulus": int(modulus),
        "total_params": int(total_params),
        "peak_gpu_mem_bytes": peak_gpu_mem_bytes,
        "peak_gpu_mem_mb": float(peak_gpu_mem_bytes / (1024.0 * 1024.0)),
        "split": split_meta,
        "training": {
            "updates": int(updates),
            "warmup_steps": int(warmup_steps),
            "weight_decay": weight_decay,
            "grad_clip": grad_clip,
            "quarter_losses": quarter_losses,
            "loss_finite": loss_finite,
            "gradients_finite": gradients_finite,
            "params_finite": params_finite,
            "max_grad_norm": max_grad_norm,
            "final_lr": final_lr,
        },
        "train_eval": train_eval_metrics,
        "artifacts": {
            "predictions_path": str(predictions_path),
            "predictions_keys": sorted(npz_payload.keys()),
            "checkpoint_path": checkpoint_path_str,
        },
    }
    if cot_ablation_summary is not None:
        summary["cot_ablation"] = cot_ablation_summary
    if cot_replay_summary is not None:
        summary["cot_replay_check"] = cot_replay_summary

    return summary
