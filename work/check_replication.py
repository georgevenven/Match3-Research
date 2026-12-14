#!/usr/bin/env python3
"""Deterministic verification suite for row-replication invariance, fixed-grid
coarsening (GridReplication.lean), and same-length count-solver compression.

Part (i): Position-free normalized ratios & fixed-floor grid replication
  - Exact position-free normalized ratios with coordinate rounding (PosFree.outputGrid)
    are exactly invariant when all n rows are replicated r times under any uniform
    r-to-1 map pi : Fin (n*r) -> Fin n (block, interleaved, reversed, random
    permutations), across multi-layer random toy networks with multiple heads,
    nonlinear coordinate-wise activations, and repeated symbols.
  - Fixed-floor analog (GridReplication.lean): FullHead.head on grid 1/S over n*r
    replicated rows equals GridReplication.compact on n rows, where exp stays on
    grid 1/S while normalized probabilities and weighted value products round via
    each(r, S, x) = r * q_S(x / r) = floor(x * (S/r)) / (S/r) (grid r/S).
  - Uncorrected grid 1/S on the compact side fails to match the replicated network.
  - Pure exact Fraction / integer arithmetic throughout (zero floating-point).

Part (ii): Same-length compression of a hypothetical no-position count solver
  - Length T = n * r, alphabet B = T + 1, r = 9 * n^3, moduli M in {n^3, n^4}.
  - Three transforms y_j = (3 * x_j - w * M) % B for w in {0, 1, 2}.
  - For each target i and one fixed replica a in pi^{-1}(i), count all ORDERED
    witness pairs (b, c) with (Y_a + Y_b + Y_c) % B == 0 on the replicated array,
    for both reuse (all pairs) and pairwise-distinct indices (a != b, a != c, b != c).
  - Verify (sum_{w=0..2} R_policy^{(w)}(a)) % (r - 1) == C_policy(x, M, i) for both.
  - Independent genuine double-loop brute enumeration on genuinely replicated arrays
    for small cases (including exact r = 9*n^3 for n in {1, 2, 3} and multi-distinct
    cases for n in {4, 5, 6}), plus exact value-multiplicity evaluation for big sizes
    up to n = 150 (T = 4.55625e9).
  - Verify reuse Boolean OR exactness and explicit failure of naive distinct Boolean
    OR (self triples 3*x_i = w*M and partial-reuse triples 2*x_i + x_k = w*M,
    x_i + 2*x_j = w*M).
  - Adverse controls: B < 9*M (small r and boundary B = 9*M - 9), r - 1 <= C_orig,
    missing wrap w = 2, wrong extraction (// r^2 and % r), non-uniform replication.

Standard library only. Writes deterministic work/replication_results.txt with no
transient environment details.
"""

from __future__ import annotations

import os
import random
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Dict, List, Sequence, Tuple

sys.dont_write_bytecode = True


# ===========================================================================
# Part (i): Exact Fraction grid primitives & PosFree toy networks
# ===========================================================================

def floor_frac(x: Fraction) -> int:
    """Exact integer floor of a Fraction (rounds toward -infinity)."""
    return x.numerator // x.denominator


def q_grid(S: int, x: Fraction) -> Fraction:
    """Grid.q analog on grid step 1/S: floor(x * S) / S."""
    return Fraction(floor_frac(x * S), S)


def each_grid(r: int, S: int, x: Fraction) -> Fraction:
    """GridReplication.each: r * q_S(x / r), rounding to step r/S."""
    return r * q_grid(S, x / r)


def each_grid_scale(r: int, S: int, x: Fraction) -> Fraction:
    """GridReplication.scale RHS: floor(x * (S / r)) / (S / r)."""
    scale = Fraction(S, r)
    return Fraction(floor_frac(x * scale), 1) / scale


LN2_RAT = Fraction(11, 16)


@lru_cache(maxsize=8192)
def exp_rat(t: Fraction) -> Fraction:
    """Pure exact-Fraction strictly positive exponential surrogate.

    Uses range reduction t = m * LN2_RAT + u (|m| <= 8) and Padé [2/2]
    (12 + 6u + u^2) / (12 - 6u + u^2), which is strictly positive for all real u
    since u^2 +/- 6u + 12 = (u +/- 3)^2 + 3 >= 3.
    """
    m = floor_frac(t / LN2_RAT + Fraction(1, 2))
    if m > 8:
        m = 8
    elif m < -8:
        m = -8
    u = t - m * LN2_RAT
    num = Fraction(12) + Fraction(6) * u + u * u
    den = Fraction(12) - Fraction(6) * u + u * u
    base = num / den
    if m >= 0:
        return base * (1 << m)
    return base / (1 << (-m))


def head_exact_ratio_from_es(es: Sequence[Fraction], Z: Fraction, v: Sequence[Fraction]) -> Fraction:
    num = Fraction(0)
    for ej, vj in zip(es, v):
        num += ej * vj
    return num / Z


def head_exact_ratio(t: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    """Exact unrounded normalized ratio (sum_j exp_rat(t_j) * v_j) / (sum_j exp_rat(t_j))."""
    es = [exp_rat(tj) for tj in t]
    Z = sum(es, Fraction(0))
    assert Z > 0
    return head_exact_ratio_from_es(es, Z, v)


def head_output_grid(S: int, t: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    """PosFree.outputGrid / RealHead.head: coordinate rounding on exact ratio."""
    return q_grid(S, head_exact_ratio(t, v))


def head_fixed_from_probs(S: int, ps: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    total = Fraction(0)
    for pj, vj in zip(ps, v):
        total += q_grid(S, pj * vj)
    return total


def head_fixed(S: int, t: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    """FullHead.head: e_j = q_S(exp(t_j)), Z = sum e_j, sum_j q_S(q_S(e_j / Z) * v_j)."""
    es = [q_grid(S, exp_rat(tj)) for tj in t]
    Z = sum(es, Fraction(0))
    assert Z > 0
    ps = [q_grid(S, ej / Z) for ej in es]
    return head_fixed_from_probs(S, ps, v)


def head_compact_from_probs(r: int, S: int, ps: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    total = Fraction(0)
    for pj, vj in zip(ps, v):
        total += each_grid(r, S, pj * vj)
    return total


def head_compact(r: int, S: int, t: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    """GridReplication.compact: exp on grid 1/S, prob & product via each(r, S, .)."""
    es = [q_grid(S, exp_rat(tj)) for tj in t]
    Z = sum(es, Fraction(0))
    assert Z > 0
    ps = [each_grid(r, S, ej / Z) for ej in es]
    return head_compact_from_probs(r, S, ps, v)


Row = Tuple[Fraction, ...]


@dataclass(frozen=True)
class ToyBlock:
    # Q[h][a][f], K[h][a][f], V[h][o][f]
    Q: Tuple[Tuple[Row, ...], ...]
    K: Tuple[Tuple[Row, ...], ...]
    V: Tuple[Tuple[Row, ...], ...]
    bias: Row


@dataclass(frozen=True)
class ToyModel:
    num_features: int
    num_heads: int
    embed_table: Tuple[Row, ...]
    blocks: Tuple[ToyBlock, ...]

    def embed(self, sym: int) -> Row:
        return self.embed_table[sym]

    def read(self, row: Row, S: int) -> int:
        # Deterministic integer readout sensitive to coordinate changes
        acc = Fraction(0)
        for idx, val in enumerate(row):
            acc += (idx + 1) * val
        return floor_frac(acc * S)


def dot_row(u: Row, w: Row) -> Fraction:
    acc = Fraction(0)
    for a, b in zip(u, w):
        acc += a * b
    return acc


def block_act(raw: Row, bias: Row) -> Row:
    """Position-free nonlinear activation (clamped leaky-ReLU + bias) in exact Fraction."""
    out: List[Fraction] = []
    lo = Fraction(-2)
    hi = Fraction(2)
    half = Fraction(1, 2)
    for val, b in zip(raw, bias):
        z = val + b
        if z < 0:
            z = z * half
        if z < lo:
            z = lo
        elif z > hi:
            z = hi
        out.append(z)
    return tuple(out)


def make_random_toy_model(
    rng: random.Random,
    vocab: int,
    num_features: int,
    num_heads: int,
    num_layers: int,
    S: int,
) -> ToyModel:
    def rand_small_frac() -> Fraction:
        return Fraction(rng.randint(-3, 3), 4)

    def rand_bias() -> Fraction:
        return Fraction(rng.randint(-S // 2, S // 2), S)

    embed_table = tuple(
        tuple(Fraction(rng.randint(-4, 4), 4) for _ in range(num_features))
        for _ in range(vocab)
    )
    blocks: List[ToyBlock] = []
    for _ in range(num_layers):
        Q = tuple(
            tuple(tuple(rand_small_frac() for _ in range(num_features)) for _ in range(num_features))
            for _ in range(num_heads)
        )
        K = tuple(
            tuple(tuple(rand_small_frac() for _ in range(num_features)) for _ in range(num_features))
            for _ in range(num_heads)
        )
        V = tuple(
            tuple(tuple(rand_small_frac() for _ in range(num_features)) for _ in range(num_features))
            for _ in range(num_heads)
        )
        bias = tuple(rand_bias() for _ in range(num_features))
        blocks.append(ToyBlock(Q=Q, K=K, V=V, bias=bias))
    return ToyModel(
        num_features=num_features,
        num_heads=num_heads,
        embed_table=embed_table,
        blocks=tuple(blocks),
    )


def run_toy_model(
    model: ToyModel,
    syms: Sequence[int],
    mode: str,
    S: int,
    r: int = 1,
) -> Tuple[List[List[Row]], List[int]]:
    """Run PosFree.run layer by layer, returning all layer states and integer readouts.

    mode in {'output_grid', 'fixed', 'compact'}.
    """
    X: List[Row] = [model.embed(s) for s in syms]
    history: List[List[Row]] = [list(X)]
    F = model.num_features
    H = model.num_heads
    N = len(X)

    for blk in model.blocks:
        # Precompute V projections per head/output to stay fast in exact Fraction
        v_proj = [
            [[dot_row(X[j], blk.V[h][o]) for j in range(N)] for o in range(F)]
            for h in range(H)
        ]
        # Precompute Q and K projections per head
        q_proj = [
            [[dot_row(X[i], blk.Q[h][a]) for a in range(F)] for i in range(N)]
            for h in range(H)
        ]
        k_proj = [
            [[dot_row(X[j], blk.K[h][a]) for a in range(F)] for j in range(N)]
            for h in range(H)
        ]

        next_X: List[Row] = []
        for i in range(N):
            # Cache head scores for row i across all heads
            raw_coords = [Fraction(0)] * F
            for h in range(H):
                qi = q_proj[h][i]
                t_vec = [
                    sum((qi[a] * k_proj[h][j][a] for a in range(F)), Fraction(0))
                    for j in range(N)
                ]
                if mode == "output_grid":
                    es = [exp_rat(tj) for tj in t_vec]
                    Z = sum(es, Fraction(0))
                    assert Z > 0
                    for o in range(F):
                        raw_coords[o] += q_grid(S, head_exact_ratio_from_es(es, Z, v_proj[h][o]))
                elif mode == "fixed":
                    es = [q_grid(S, exp_rat(tj)) for tj in t_vec]
                    Z = sum(es, Fraction(0))
                    assert Z > 0
                    ps = [q_grid(S, ej / Z) for ej in es]
                    for o in range(F):
                        raw_coords[o] += head_fixed_from_probs(S, ps, v_proj[h][o])
                elif mode == "compact":
                    es = [q_grid(S, exp_rat(tj)) for tj in t_vec]
                    Z = sum(es, Fraction(0))
                    assert Z > 0
                    ps = [each_grid(r, S, ej / Z) for ej in es]
                    for o in range(F):
                        raw_coords[o] += head_compact_from_probs(r, S, ps, v_proj[h][o])
                else:
                    raise ValueError(f"unknown mode: {mode}")
            next_X.append(block_act(tuple(raw_coords), blk.bias))
        X = next_X
        history.append(list(X))

    readouts = [model.read(row, S) for row in X]
    return history, readouts


def make_replication_maps(n: int, r: int, rng: random.Random) -> List[Tuple[str, List[int]]]:
    """Build uniform r-to-1 projections pi : {0..n*r-1} -> {0..n-1}."""
    block = [i for i in range(n) for _ in range(r)]
    interleaved = [i for _ in range(r) for i in range(n)]
    reversed_map = list(reversed(block))
    rand1 = list(block)
    rng.shuffle(rand1)
    rand2 = list(interleaved)
    rng.shuffle(rand2)
    return [
        ("block", block),
        ("interleaved", interleaved),
        ("reversed", reversed_map),
        ("rand_perm_1", rand1),
        ("rand_perm_2", rand2),
    ]


def run_part1_suite() -> Tuple[List[str], Dict[str, int]]:
    lines: List[str] = []
    stats = {
        "scale_checks": 0,
        "single_head_checks": 0,
        "exact_net_runs": 0,
        "exact_net_perm_checks": 0,
        "fixed_net_runs": 0,
        "fixed_net_perm_checks": 0,
        "uncorrected_failures": 0,
    }

    # --- 1A. GridReplication.scale & single-head checks ---
    lines.append("1A. GridReplication.each / scale identities and single-head exact checks")
    scale_cases = 0
    for r in (1, 2, 3, 5, 7, 12):
        for S in (16, 60, 100, 120, 256):
            test_xs = [
                Fraction(0),
                Fraction(1, S),
                Fraction(-1, S),
                Fraction(r, S),
                Fraction(-r, S),
                Fraction(r, S) - Fraction(1, 3 * S),
                Fraction(r, S) + Fraction(1, 3 * S),
                Fraction(-r, S) - Fraction(1, 3 * S),
                Fraction(-r, S) + Fraction(1, 3 * S),
                Fraction(17, 29),
                Fraction(-23, 37),
                Fraction(5, 3),
                Fraction(-11, 7),
            ]
            for x in test_xs:
                lhs = each_grid(r, S, x)
                rhs = each_grid_scale(r, S, x)
                assert lhs == rhs, f"scale mismatch r={r}, S={S}, x={x}: {lhs} != {rhs}"
                scale_cases += 1
    stats["scale_checks"] = scale_cases

    # Explicit minimal single-head failure example for uncorrected grid
    t_min = [Fraction(0), Fraction(1, 2), Fraction(-1, 2)]
    v_min = [Fraction(1), Fraction(-2), Fraction(3, 2)]
    r_min, S_min = 3, 20
    pi_min = [0, 1, 2, 2, 0, 1, 1, 2, 0]  # non-trivial uniform 3-to-1 permutation
    rep_exact_ratio = head_exact_ratio([t_min[j] for j in pi_min], [v_min[j] for j in pi_min])
    cmp_exact_ratio = head_exact_ratio(t_min, v_min)
    assert rep_exact_ratio == cmp_exact_ratio
    assert head_output_grid(S_min, [t_min[j] for j in pi_min], [v_min[j] for j in pi_min]) == head_output_grid(S_min, t_min, v_min)

    rep_fixed = head_fixed(S_min, [t_min[j] for j in pi_min], [v_min[j] for j in pi_min])
    cmp_corrected = head_compact(r_min, S_min, t_min, v_min)
    cmp_uncorrected = head_fixed(S_min, t_min, v_min)
    assert rep_fixed == cmp_corrected
    assert rep_fixed != cmp_uncorrected
    stats["single_head_checks"] += 1
    stats["uncorrected_failures"] += 1

    # Also test a case with large negative score where q_S(exp_rat(t_j)) == 0 for one entry
    t_zero_e = [Fraction(0), Fraction(-8), Fraction(1, 4)]
    v_zero_e = [Fraction(1, 3), Fraction(5), Fraction(-1, 2)]
    r_ze, S_ze = 5, 64  # r does not divide S
    pi_ze = [j for _ in range(r_ze) for j in range(3)]
    assert head_exact_ratio([t_zero_e[j] for j in pi_ze], [v_zero_e[j] for j in pi_ze]) == head_exact_ratio(t_zero_e, v_zero_e)
    rep_ze = head_fixed(S_ze, [t_zero_e[j] for j in pi_ze], [v_zero_e[j] for j in pi_ze])
    cmp_ze = head_compact(r_ze, S_ze, t_zero_e, v_zero_e)
    unc_ze = head_fixed(S_ze, t_zero_e, v_zero_e)
    assert rep_ze == cmp_ze and rep_ze != unc_ze
    stats["single_head_checks"] += 1
    stats["uncorrected_failures"] += 1

    lines.append(
        f"  - each(r, S, x) == floor(x*(S/r))/(S/r) verified on {scale_cases} exact Fraction cases "
        f"(both r|S and r!|S, pos/neg/zero/boundaries): 0 mismatches."
    )
    lines.append(
        f"  - Minimal 1-head example (n=3, r={r_min}, S={S_min}, permuted pi): "
        f"exact_ratio={cmp_exact_ratio} (replicated==compact), "
        f"fixed_replicated={rep_fixed} == compact_corrected={cmp_corrected}, "
        f"compact_uncorrected={cmp_uncorrected} (FAILS, diff={rep_fixed - cmp_uncorrected})."
    )
    lines.append(
        f"  - Zero-exp-entry 1-head example (n=3, r={r_ze}, S={S_ze}, r!|S): "
        f"fixed_replicated={rep_ze} == compact_corrected={cmp_ze}, "
        f"compact_uncorrected={unc_ze} (FAILS, diff={rep_ze - unc_ze})."
    )

    # --- 1B & 1C. Multi-layer random toy networks (outputGrid vs fixed vs compact vs uncorrected) ---
    lines.append("")
    lines.append("1B. Multi-layer position-free toy networks: exact normalized ratios (PosFree.outputGrid) & fixed floor (GridReplication.lean)")

    configs = [
        # (name, seed, n, r, S, vocab, F, H, L, base_syms)
        ("net1_divS_3L", 101, 4, 3, 60, 3, 3, 2, 3, [0, 1, 0, 2]),
        ("net2_ndivS_3L", 202, 5, 4, 75, 3, 3, 2, 3, [2, 0, 1, 2, 0]),
        ("net3_primeR_4L", 303, 4, 5, 64, 3, 3, 2, 4, [1, 1, 2, 0]),
        ("net4_largeF_3L", 404, 6, 3, 90, 4, 4, 3, 3, [0, 3, 1, 3, 2, 0]),
        ("net5_r7_ndivS_3L", 505, 4, 7, 100, 3, 3, 2, 3, [0, 2, 2, 1]),
    ]

    for name, seed, n, r, S, vocab, F, H, L, base_syms in configs:
        rng = random.Random(seed)
        model = make_random_toy_model(rng, vocab=vocab, num_features=F, num_heads=H, num_layers=L, S=S)
        assert len(base_syms) == n
        # Confirm repeated symbols exist in base_syms
        assert len(set(base_syms)) < n

        # Compact runs
        hist_og_cmp, read_og_cmp = run_toy_model(model, base_syms, mode="output_grid", S=S)
        hist_fx_cmp_corr, read_fx_cmp_corr = run_toy_model(model, base_syms, mode="compact", S=S, r=r)
        hist_fx_cmp_uncorr, read_fx_cmp_uncorr = run_toy_model(model, base_syms, mode="fixed", S=S)

        # Verify repeated symbols in base_syms produce identical rows at every layer
        for ell in range(L + 1):
            for i in range(n):
                for j in range(i + 1, n):
                    if base_syms[i] == base_syms[j]:
                        assert hist_og_cmp[ell][i] == hist_og_cmp[ell][j]
                        assert hist_fx_cmp_corr[ell][i] == hist_fx_cmp_corr[ell][j]
                        assert hist_fx_cmp_uncorr[ell][i] == hist_fx_cmp_uncorr[ell][j]

        # Base-row permutation equivariance check
        base_perm = list(range(n))
        rng.shuffle(base_perm)
        perm_syms = [base_syms[p] for p in base_perm]
        hist_og_bp, read_og_bp = run_toy_model(model, perm_syms, mode="output_grid", S=S)
        hist_fx_bp, read_fx_bp = run_toy_model(model, perm_syms, mode="compact", S=S, r=r)
        for ell in range(L + 1):
            for idx, orig_i in enumerate(base_perm):
                assert hist_og_bp[ell][idx] == hist_og_cmp[ell][orig_i]
                assert hist_fx_bp[ell][idx] == hist_fx_cmp_corr[ell][orig_i]
        assert read_og_bp == [read_og_cmp[orig_i] for orig_i in base_perm]
        assert read_fx_bp == [read_fx_cmp_corr[orig_i] for orig_i in base_perm]

        # Check all 5 replication maps pi (block, interleaved, reversed, 2 random perms)
        rep_maps = make_replication_maps(n, r, rng)
        for map_name, pi in rep_maps:
            rep_syms = [base_syms[j] for j in pi]
            hist_og_rep, read_og_rep = run_toy_model(model, rep_syms, mode="output_grid", S=S)
            hist_fx_rep, read_fx_rep = run_toy_model(model, rep_syms, mode="fixed", S=S)

            for ell in range(L + 1):
                for a, orig_i in enumerate(pi):
                    assert hist_og_rep[ell][a] == hist_og_cmp[ell][orig_i], (
                        f"{name}/{map_name} outputGrid mismatch at layer {ell}, a={a}"
                    )
                    assert hist_fx_rep[ell][a] == hist_fx_cmp_corr[ell][orig_i], (
                        f"{name}/{map_name} fixed vs compact mismatch at layer {ell}, a={a}"
                    )
            assert read_og_rep == [read_og_cmp[orig_i] for orig_i in pi]
            assert read_fx_rep == [read_fx_cmp_corr[orig_i] for orig_i in pi]
            stats["exact_net_perm_checks"] += 1
            stats["fixed_net_perm_checks"] += 1

        # Quantify failure of uncorrected 1/S grid on compact side
        coord_mismatches_by_layer: List[int] = []
        max_abs_err = Fraction(0)
        for ell in range(1, L + 1):
            mm = 0
            for i in range(n):
                for o in range(F):
                    diff = abs(hist_fx_cmp_corr[ell][i][o] - hist_fx_cmp_uncorr[ell][i][o])
                    if diff != 0:
                        mm += 1
                        if diff > max_abs_err:
                            max_abs_err = diff
            coord_mismatches_by_layer.append(mm)
        read_mismatches = sum(
            1 for i in range(n) if read_fx_cmp_corr[i] != read_fx_cmp_uncorr[i]
        )
        assert sum(coord_mismatches_by_layer) > 0, f"{name}: expected uncorrected grid to fail"
        stats["exact_net_runs"] += 1
        stats["fixed_net_runs"] += 1
        stats["uncorrected_failures"] += 1

        div_tag = "r|S" if S % r == 0 else "r!|S"
        lines.append(
            f"  - {name} (n={n}, r={r}, S={S} [{div_tag}], F={F}, H={H}, L={L}, syms={base_syms}): "
            f"outputGrid_exact=PASS(5 perms+base_perm), "
            f"fixed_vs_compact_r/S=PASS(5 perms+base_perm), "
            f"uncorrected_1/S=FAIL(layer_coord_mm={coord_mismatches_by_layer}, "
            f"max_err={max_abs_err}, readout_mm={read_mismatches}/{n})."
        )

    # --- 1C. Adverse control for Part (i): non-uniform replication breaks invariance ---
    rng_nu = random.Random(909)
    n_nu, r_nu, S_nu = 4, 3, 60
    syms_nu = [0, 1, 2, 0]
    model_nu = make_random_toy_model(rng_nu, vocab=3, num_features=3, num_heads=2, num_layers=2, S=S_nu)
    hist_og_base, _ = run_toy_model(model_nu, syms_nu, mode="output_grid", S=S_nu)
    hist_fx_base, _ = run_toy_model(model_nu, syms_nu, mode="compact", S=S_nu, r=r_nu)
    # Row 0 replicated r+1=4 times, rows 1..3 replicated r=3 times
    pi_nu = [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3]
    hist_og_nu, _ = run_toy_model(model_nu, [syms_nu[j] for j in pi_nu], mode="output_grid", S=S_nu)
    hist_fx_nu, _ = run_toy_model(model_nu, [syms_nu[j] for j in pi_nu], mode="fixed", S=S_nu)
    og_nu_mm = sum(
        1 for a, oi in enumerate(pi_nu) for o in range(3) if hist_og_nu[-1][a][o] != hist_og_base[-1][oi][o]
    )
    fx_nu_mm = sum(
        1 for a, oi in enumerate(pi_nu) for o in range(3) if hist_fx_nu[-1][a][o] != hist_fx_base[-1][oi][o]
    )
    assert og_nu_mm > 0 and fx_nu_mm > 0
    lines.append(
        f"  - neg_part1_nonuniform (n={n_nu}, row0 copied {r_nu + 1}x vs others {r_nu}x, S={S_nu}): "
        f"breaks BOTH outputGrid (final_coord_mm={og_nu_mm}/{len(pi_nu)*3}) "
        f"and GridReplication.compact (final_coord_mm={fx_nu_mm}/{len(pi_nu)*3})."
    )

    return lines, stats


# ===========================================================================
# Part (ii): Same-length compression of hypothetical no-position count solver
# ===========================================================================

def transform_symbols(x: Sequence[int], w: int, M: int, B: int) -> List[int]:
    """TargetShift transform y_j = (3 * x_j - w * M) % B."""
    ys = [(3 * xj - w * M) % B for xj in x]
    if w * M <= B:
        # Cross-check exact equivalence with Lean Nat formula (3*x + B - w*M) % B
        for xj, yj in zip(x, ys):
            assert yj == (3 * xj + B - w * M) % B
    return ys


def original_counts_brute_triple(x: Sequence[int], M: int) -> Tuple[List[int], List[int]]:
    """Direct O(n^3) ground truth on original array of length n."""
    n = len(x)
    c_reuse = [0] * n
    c_dist = [0] * n
    for i in range(n):
        xi = x[i]
        cr = 0
        cd = 0
        for j in range(n):
            sij = xi + x[j]
            for k in range(n):
                if (sij + x[k]) % M == 0:
                    cr += 1
                    if i != j and i != k and j != k:
                        cd += 1
        c_reuse[i] = cr
        c_dist[i] = cd
    return c_reuse, c_dist


def original_counts_hist(x: Sequence[int], M: int) -> Tuple[List[int], List[int]]:
    """Exact O(n^2) ground truth via residue multiplicities mod M."""
    n = len(x)
    mods = [v % M for v in x]
    cnt = Counter(mods)
    keys = list(cnt.keys())
    c_reuse: List[int] = []
    c_dist: List[int] = []
    for i in range(n):
        xi = mods[i]
        # Reuse: sum_u cnt[u] * cnt[(-xi - u) % M]
        cr = 0
        for u in keys:
            v = (-xi - u) % M
            cv = cnt.get(v, 0)
            if cv:
                cr += cnt[u] * cv
        # Pairwise distinct: exclude index i first, then exclude j when v == u
        cd = 0
        for u in keys:
            mu = cnt[u] - (1 if u == xi else 0)
            if mu <= 0:
                continue
            v = (-xi - u) % M
            mv = cnt.get(v, 0) - (1 if v == xi else 0)
            if mv <= 0:
                continue
            if u == v:
                cd += mu * (mu - 1)
            else:
                cd += mu * mv
        c_reuse.append(cr)
        c_dist.append(cd)
    return c_reuse, c_dist


def replicated_counts_brute_genuine(
    Y: Sequence[int], B: int, target_replica: int
) -> Tuple[int, int]:
    """Completely independent O(T^2) brute enumeration over a genuinely replicated array Y.

    Iterates over all ordered pairs (b, c) in {0..T-1}^2 with no multiplicity algebra.
    """
    T = len(Y)
    ya = Y[target_replica]
    cr = 0
    cd = 0
    for b in range(T):
        sab = ya + Y[b]
        b_ne_a = b != target_replica
        for c in range(T):
            if (sab + Y[c]) % B == 0:
                cr += 1
                if b_ne_a and c != target_replica and b != c:
                    cd += 1
    return cr, cd


def replicated_counts_multiplicity(
    y: Sequence[int], r: int, B: int
) -> Tuple[List[int], List[int]]:
    """Exact O(n^2) count of ordered pairs (b, c) mod B on the r-replicated array.

    Uses ONLY the multiset of replicated values m(v) = r * count(y_j == v) modulo B;
    does NOT assume TargetShift or 9*M <= B.
    """
    base_cnt = Counter(y)
    # Multiplicity of each value v in the length-(n*r) replicated array
    m_all: Dict[int, int] = {v: r * c for v, c in base_cnt.items()}
    vals = list(m_all.keys())

    out_reuse: List[int] = []
    out_dist: List[int] = []
    for yi in y:
        cr = 0
        cd = 0
        for u in vals:
            mu = m_all[u]
            v = (-yi - u) % B
            mv = m_all.get(v, 0)
            if mv:
                cr += mu * mv
                mu_a = mu - (1 if u == yi else 0)
                if mu_a > 0:
                    mv_a = mv - (1 if v == yi else 0)
                    if mv_a > 0:
                        if u == v:
                            cd += mu_a * (mu_a - 1)
                        else:
                            cd += mu_a * mv_a
        out_reuse.append(cr)
        out_dist.append(cd)
    return out_reuse, out_dist


def distinct_pattern_decomposition(x: Sequence[int], w: int, M: int, i: int) -> Tuple[int, int, int, int]:
    """Exact original-array counts (D0, D_ji, D_jk, D_iii) for x_i + x_j + x_k = w * M."""
    n = len(x)
    target = w * M
    xi = x[i]
    d0 = 0
    d_ji = 0
    d_jk = 0
    d_iii = 1 if 3 * xi == target else 0
    for j in range(n):
        if j == i:
            continue
        if 2 * xi + x[j] == target:
            d_ji += 1
        if xi + 2 * x[j] == target:
            d_jk += 1
        for k in range(n):
            if k != i and k != j and xi + x[j] + x[k] == target:
                d0 += 1
    return d0, d_ji, d_jk, d_iii


def run_compression_multiplicity(
    x: Sequence[int], r: int, M: int, B: int, shifts: Sequence[int] = (0, 1, 2)
) -> Tuple[List[int], List[int], List[bool], List[bool], List[int], List[int]]:
    """Run all shifts w in shifts via multiplicity solver on replicated length T=n*r, mod B.

    Returns (rec_reuse, rec_dist, bool_reuse_or, bool_dist_or, sum_reuse_raw, sum_dist_raw).
    """
    n = len(x)
    sum_r = [0] * n
    sum_d = [0] * n
    or_r = [False] * n
    or_d = [False] * n
    for w in shifts:
        yw = transform_symbols(x, w, M, B)
        rr, rd = replicated_counts_multiplicity(yw, r, B)
        for i in range(n):
            sum_r[i] += rr[i]
            sum_d[i] += rd[i]
            if rr[i] > 0:
                or_r[i] = True
            if rd[i] > 0:
                or_d[i] = True
    mod = r - 1
    rec_r = [s % mod for s in sum_r]
    rec_d = [s % mod for s in sum_d]
    return rec_r, rec_d, or_r, or_d, sum_r, sum_d


def make_structured_instance(rng: random.Random, n: int, M: int, kind: str) -> List[int]:
    """Generate diverse deterministic test instances x in [0, M-1]^n."""
    if kind == "all_zero":
        return [0] * n
    if kind == "boundary_mix":
        base = [0, 1, M - 1, M - 2, M // 3, (2 * M) // 3, M // 2, (M + 1) // 2]
        return [base[i % len(base)] % M for i in range(n)]
    if kind == "heavy_repeats":
        pool = [0, 1, M // 3, (2 * M) // 3, M - 1]
        if M >= 5:
            pool.extend([M // 5, (2 * M) // 5, (3 * M) // 5])
        return [pool[rng.randrange(len(pool))] % M for _ in range(n)]
    if kind == "planted_all_wraps":
        x = [rng.randrange(M) for _ in range(n)]
        if n >= 4:
            # Plant w=0 (0+0+0) and w=1 distinct triple
            x[0] = 0
            a = max(1, M // 5)
            b = max(1, M // 3)
            c = (M - a - b) % M
            if a + b + c == M:
                x[1], x[2], x[3] = a, b, c
        if n >= 7:
            # Also plant w=2 distinct triple
            d = M - 1
            e = M - 2
            f = 2 * M - d - e
            if 0 <= f < M:
                x[4], x[5], x[6] = d, e, f
        return x
    if kind == "no_witness_sparse":
        # Pick values close to M//4 with small odd offsets so sums stay far from 0, M, 2M
        if M >= 16:
            lo = max(1, M // 4)
            span = max(1, M // 20)
            return [(lo + (i % span)) % M for i in range(n)]
        return [1 % M] * n
    return [rng.randrange(M) for _ in range(n)]


def run_part2_suite() -> Tuple[List[str], Dict[str, int]]:
    lines: List[str] = []
    stats = {
        "brute_cases": 0,
        "brute_replica_checks": 0,
        "big_cases": 0,
        "total_targets_verified": 0,
        "naive_bool_fp_cases": 0,
        "adverse_controls_passed": 0,
    }

    # --- 2A. Independent genuine brute enumeration on genuinely replicated arrays ---
    lines.append("2A. Independent genuine brute enumeration on genuinely replicated arrays (small cases)")

    # Small cases with exact r = 9*n^3 (n = 1, 2, 3) plus multi-distinct-triple small cases (n = 4, 5, 6)
    small_cases: List[Tuple[str, int, int, int, List[int]]] = [
        # (name, n, r, M, x)
        ("exact_r9n3_n1_M1", 1, 9, 1, [0]),
        ("exact_r9n3_n2_M8_zero", 2, 72, 8, [0, 0]),
        ("exact_r9n3_n2_M8_wraps", 2, 72, 8, [0, 4]),
        ("exact_r9n3_n2_M16_mix", 2, 72, 16, [5, 6]),
        ("exact_r9n3_n2_M16_w2", 2, 72, 16, [11, 10]),
        ("exact_r9n3_n3_M27_n3", 3, 243, 27, [9, 10, 8]),
        ("exact_r9n3_n3_M81_n4", 3, 243, 81, [0, 54, 27]),
        # Richer distinct-triple small cases (r-1 > n^2 and B = n*r + 1 >= 9*M, genuine O(T^2) brute)
        ("small_brute_n4_r30_M13", 4, 30, 13, [0, 4, 9, 12]),
        ("small_brute_n5_r36_M20", 5, 36, 20, [0, 7, 13, 19, 14]),
        ("small_brute_n6_r40_M26", 6, 40, 26, [0, 13, 13, 9, 17, 25]),
    ]

    rng_brute = random.Random(2026)
    for name, n, r, M, x in small_cases:
        T = n * r
        B = T + 1
        assert len(x) == n and all(0 <= v < M for v in x)
        assert B >= 9 * M and (r - 1) > n * n

        # Ground truth by O(n^3) brute AND O(n^2) hist (cross-check both)
        gt_r, gt_d = original_counts_brute_triple(x, M)
        gt_r_h, gt_d_h = original_counts_hist(x, M)
        assert gt_r == gt_r_h and gt_d == gt_d_h

        # Materialize genuinely replicated index map pi (shuffled!)
        pi = [i for i in range(n) for _ in range(r)]
        rng_brute.shuffle(pi)
        fibers: List[List[int]] = [[] for _ in range(n)]
        for pos, orig_i in enumerate(pi):
            fibers[orig_i].append(pos)
        assert all(len(fibers[i]) == r for i in range(n))

        # Pick one fixed replica per target i (non-trivial index inside shuffled array)
        fixed_rep = [fibers[i][rng_brute.randrange(r)] for i in range(n)]

        sum_r_brute = [0] * n
        sum_d_brute = [0] * n
        or_r_brute = [False] * n
        or_d_brute = [False] * n

        for w in (0, 1, 2):
            yw = transform_symbols(x, w, M, B)
            Yw = [yw[orig_i] for orig_i in pi]  # genuinely replicated length-T array!
            assert len(Yw) == T

            # Multiplicity solver counts for cross-check
            mult_r, mult_d = replicated_counts_multiplicity(yw, r, B)

            for i in range(n):
                br, bd = replicated_counts_brute_genuine(Yw, B, fixed_rep[i])
                assert br == mult_r[i], f"{name} w={w} i={i}: brute reuse {br} != mult {mult_r[i]}"
                assert bd == mult_d[i], f"{name} w={w} i={i}: brute dist {bd} != mult {mult_d[i]}"

                # Also verify exact combinatorial decomposition formula for distinct
                d0, d_ji, d_jk, d_iii = distinct_pattern_decomposition(x, w, M, i)
                expected_bd = (
                    r * r * d0
                    + r * (r - 1) * (2 * d_ji + d_jk)
                    + (r - 1) * (r - 2) * d_iii
                )
                assert bd == expected_bd, f"{name} w={w} i={i}: decomp {expected_bd} != {bd}"

                sum_r_brute[i] += br
                sum_d_brute[i] += bd
                if br > 0:
                    or_r_brute[i] = True
                if bd > 0:
                    or_d_brute[i] = True
                stats["brute_replica_checks"] += 1

            # Replica-choice invariance spot check on shuffled array (second distinct replica)
            if r >= 2:
                alt_a = fibers[0][0] if fibers[0][0] != fixed_rep[0] else fibers[0][1]
                br_alt, bd_alt = replicated_counts_brute_genuine(Yw, B, alt_a)
                assert br_alt == mult_r[0] and bd_alt == mult_d[0]

        rec_r = [s % (r - 1) for s in sum_r_brute]
        rec_d = [s % (r - 1) for s in sum_d_brute]
        assert rec_r == gt_r, f"{name}: reuse recovery {rec_r} != {gt_r}"
        assert rec_d == gt_d, f"{name}: distinct recovery {rec_d} != {gt_d}"
        assert or_r_brute == [c > 0 for c in gt_r]
        naive_fp = sum(1 for i in range(n) if or_d_brute[i] and gt_d[i] == 0)

        stats["brute_cases"] += 1
        stats["total_targets_verified"] += n
        lines.append(
            f"  - {name} (n={n}, r={r}, T={T}, B={B}, M={M}, x={x}): "
            f"brute==mult=PASS, reuse_mod(r-1)={rec_r}==gt, dist_mod(r-1)={rec_d}==gt, "
            f"reuse_OR=EXACT, naive_dist_OR_FP={naive_fp}/{n}."
        )

    # --- 2B. Big-size multiplicity suite (r = 9*n^3, T = 9*n^4, B = T+1, M in {n^3, n^4}) ---
    lines.append("")
    lines.append("2B. Large-scale multiplicity suite (r=9*n^3, T=n*r=9*n^4, B=T+1, M in {n^3, n^4})")

    rng_big = random.Random(4242)
    big_specs = [
        (4, ["planted_all_wraps", "all_zero", "boundary_mix"]),
        (6, ["planted_all_wraps", "heavy_repeats", "boundary_mix"]),
        (8, ["planted_all_wraps", "random", "no_witness_sparse"]),
        (10, ["planted_all_wraps", "heavy_repeats", "all_zero"]),
        (16, ["planted_all_wraps", "boundary_mix", "random"]),
        (25, ["planted_all_wraps", "heavy_repeats"]),
        (40, ["planted_all_wraps", "boundary_mix"]),
        (60, ["planted_all_wraps", "heavy_repeats"]),
        (100, ["planted_all_wraps", "all_zero"]),
        (150, ["planted_all_wraps", "heavy_repeats"]),
    ]

    for n, kinds in big_specs:
        r = 9 * (n ** 3)
        T = n * r
        B = T + 1
        for m_exp in (3, 4):
            M = n ** m_exp
            assert B > 9 * M and (r - 1) > n * n
            for kind in kinds:
                x = make_structured_instance(rng_big, n, M, kind)
                gt_r, gt_d = original_counts_hist(x, M)
                if n <= 16:
                    # Cross-check O(n^2) histogram ground truth against O(n^3) brute
                    gt_r_b, gt_d_b = original_counts_brute_triple(x, M)
                    assert gt_r == gt_r_b and gt_d == gt_d_b

                rec_r, rec_d, or_r, or_d, sum_r_raw, sum_d_raw = run_compression_multiplicity(x, r, M, B)
                assert rec_r == gt_r, f"n={n} M=n^{m_exp} {kind}: reuse mismatch"
                assert rec_d == gt_d, f"n={n} M=n^{m_exp} {kind}: distinct mismatch"
                # Also verify reuse exact scaling sum_r_raw[i] == r^2 * gt_r[i]
                r2 = r * r
                for i in range(n):
                    assert sum_r_raw[i] == r2 * gt_r[i]
                assert or_r == [c > 0 for c in gt_r]
                naive_fp = sum(1 for i in range(n) if or_d[i] and gt_d[i] == 0)

                stats["big_cases"] += 1
                stats["total_targets_verified"] += n
                if kind == kinds[0] or n in (4, 10, 100, 150):
                    lines.append(
                        f"  - n={n:3d} M=n^{m_exp:<1d}({M:<10d}) r={r:<9d} T={T:<11d} B={B:<11d} "
                        f"[{kind:<17s}]: reuse_sum={sum(gt_r):<7d} dist_sum={sum(gt_d):<7d} "
                        f"exact=PASS reuse_OR=EXACT naive_dist_OR_FP={naive_fp}"
                    )

    lines.append(
        f"  - Total large-scale runs verified: {stats['big_cases']} instances "
        f"(all n in [4..150], M in {{n^3, n^4}}, 0 count mismatches, 0 reuse-OR mismatches)."
    )

    # --- 2C. Reuse Boolean OR & explicit failures of naive distinct Boolean OR ---
    lines.append("")
    lines.append("2C. Reuse Boolean OR exactness & naive distinct Boolean OR failure modes (self & partial-reuse triples)")

    # 1. Pure self-triple w=0 (x_0 = 0), w=1 (x_0 = M/3), w=2 (x_0 = 2*M/3) with 0 distinct triples
    r_b = 9 * (6 ** 3)
    bool_failure_cases = [
        # (label, n, r, M, x, focus_idx, expected_w, cause)
        (
            "self_triple_w0_brute",
            3, 243, 27, [0, 1, 5], 0, 0,
            "3*x_0=0 => (r-1)(r-2) distinct replica triples",
        ),
        (
            "self_triple_w1_brute",
            3, 243, 27, [9, 1, 5], 0, 1,
            "3*x_0=M => (r-1)(r-2) distinct replica triples",
        ),
        (
            "self_triple_w2_brute",
            3, 243, 27, [18, 1, 5], 0, 2,
            "3*x_0=2M => (r-1)(r-2) distinct replica triples",
        ),
        (
            "self_triple_w1_n6_M_n4",
            6, r_b, 6 ** 4, [432, 1, 5, 19, 61, 137], 0, 1,
            "3*x_0=M (M=n^4=1296) => (r-1)(r-2) distinct replica triples",
        ),
        (
            "self_triple_w2_n6_M_n4",
            6, r_b, 6 ** 4, [864, 1, 5, 19, 61, 137], 0, 2,
            "3*x_0=2M (M=n^4=1296) => (r-1)(r-2) distinct replica triples",
        ),
        (
            "target_repeat_2xi_xk",
            5, 9 * (5 ** 3), 5 ** 3, [10, 105, 1, 4, 17], 0, 1,
            "2*x_0+x_1=M (k!=i) => 2*r*(r-1) distinct replica triples",
        ),
        (
            "witness_repeat_xi_2xj",
            5, 9 * (5 ** 3), 5 ** 3, [25, 50, 1, 4, 17], 0, 1,
            "x_0+2*x_1=M (j!=i) => r*(r-1) distinct replica triples",
        ),
    ]

    for label, nc, rc, Mc, xc, fi, exp_w, cause in bool_failure_cases:
        Tc = nc * rc
        Bc = Tc + 1
        gt_r, gt_d = original_counts_brute_triple(xc, Mc)
        assert gt_d[fi] == 0, f"{label}: expected 0 true distinct triples at focus i={fi}, got {gt_d[fi]}"
        assert gt_r[fi] > 0, f"{label}: expected >=1 true reuse triple at focus i={fi}"

        rec_r, rec_d, or_r, or_d, sum_r_raw, sum_d_raw = run_compression_multiplicity(xc, rc, Mc, Bc)
        assert rec_r == gt_r and rec_d == gt_d
        assert or_r == [c > 0 for c in gt_r]
        # Naive distinct Boolean MUST give FALSE POSITIVE on focus_idx
        assert or_d[fi] is True and (gt_d[fi] > 0) is False
        assert sum_d_raw[fi] > 0 and sum_d_raw[fi] % (rc - 1) == 0

        # For n=3 cases, ALSO verify via genuine brute enumeration on replicated length-729 array
        brute_tag = ""
        if nc == 3:
            yw = transform_symbols(xc, exp_w, Mc, Bc)
            Yw = [yw[j] for j in range(nc) for _ in range(rc)]
            br, bd = replicated_counts_brute_genuine(Yw, Bc, fi * rc)
            assert bd == sum_d_raw[fi] and bd == (rc - 1) * (rc - 2)
            assert br == sum_r_raw[fi]
            brute_tag = " [genuine_brute_verified]"

        stats["naive_bool_fp_cases"] += 1
        lines.append(
            f"  - {label} (n={nc}, r={rc}, M={Mc}, B={Bc}, focus i={fi}){brute_tag}: "
            f"true_dist={gt_d[fi]}, raw_rep_dist={sum_d_raw[fi]}, "
            f"naive_dist_OR=True (FALSE POSITIVE: {cause}), "
            f"count_mod(r-1)={rec_d[fi]} (EXACT), reuse_OR={or_r[fi]} (EXACT)."
        )

    # --- 2D. Adverse controls for Part (ii) ---
    lines.append("")
    lines.append("2D. Adverse controls for Part (ii)")

    # Control 1: B < 9*M (r too small for M = n^4)
    n_c1, M_c1 = 4, 4 ** 4  # M=256, 9*M=2304
    r_bad1 = 5 * (n_c1 ** 3)  # 320 -> T=1280, B=1281 < 2304
    B_bad1 = n_c1 * r_bad1 + 1  # 1281 = 3 * 427
    x_c1 = [142, 142, 143, 1]  # 142+142+143 = 427 != 0 (mod 256), but 3*427 = 1281 == B_bad1!
    gt_r1, gt_d1 = original_counts_brute_triple(x_c1, M_c1)
    assert gt_r1 == [0, 0, 0, 0] and gt_d1 == [0, 0, 0, 0]
    rec_r1_bad, rec_d1_bad, or_r1_bad, _, _, _ = run_compression_multiplicity(x_c1, r_bad1, M_c1, B_bad1)
    assert rec_r1_bad != gt_r1 and rec_d1_bad != gt_d1 and or_r1_bad[0] is True
    # Recovery at r = 9*n^3 = 576 -> B = 2305 > 9*M
    r_ok1 = 9 * (n_c1 ** 3)
    B_ok1 = n_c1 * r_ok1 + 1
    rec_r1_ok, rec_d1_ok, or_r1_ok, _, _, _ = run_compression_multiplicity(x_c1, r_ok1, M_c1, B_ok1)
    assert rec_r1_ok == gt_r1 and rec_d1_ok == gt_d1 and or_r1_ok == [False] * 4
    stats["adverse_controls_passed"] += 1
    lines.append(
        f"  - neg1_B_lt_9M (n={n_c1}, M={M_c1}, 9M={9*M_c1}, x={x_c1}): "
        f"r={r_bad1} -> B={B_bad1}<9M causes spurious wrap 3*427=B => "
        f"reuse={rec_r1_bad} vs gt={gt_r1}, dist={rec_d1_bad} vs gt={gt_d1}, reuse_OR[0]={or_r1_bad[0]}; "
        f"recovery at r={r_ok1} (B={B_ok1}>9M) -> exact=PASS."
    )

    # Control 2: Tight boundary B = 9*M - 9 vs B = 9*M
    M_c2 = 256
    r_c2 = 9 * (4 ** 3)
    x_c2 = [M_c2 - 1, M_c2 - 1, M_c2 - 1, 1]  # 3*(M-1) = 765 != 0 (mod 256), 3*765 = 9M-9
    gt_r2, gt_d2 = original_counts_brute_triple(x_c2, M_c2)
    B_bdy_bad = 9 * M_c2 - 9
    B_bdy_ok = 9 * M_c2
    rec_r2_bad, rec_d2_bad, _, _, _, _ = run_compression_multiplicity(x_c2, r_c2, M_c2, B_bdy_bad)
    rec_r2_ok, rec_d2_ok, _, _, _, _ = run_compression_multiplicity(x_c2, r_c2, M_c2, B_bdy_ok)
    assert rec_r2_bad != gt_r2 and rec_d2_bad != gt_d2
    assert rec_r2_ok == gt_r2 and rec_d2_ok == gt_d2
    stats["adverse_controls_passed"] += 1
    lines.append(
        f"  - neg2_boundary_9M_minus_9 (n=4, M={M_c2}, x={x_c2}): "
        f"B=9M-9={B_bdy_bad} triggers spurious wrap at w=0 => reuse={rec_r2_bad} vs gt={gt_r2}, "
        f"dist={rec_d2_bad} vs gt={gt_d2}; B=9M={B_bdy_ok} -> exact=PASS."
    )

    # Control 3: r - 1 <= C_orig (wrap modulo r-1 even though B >= 9*M), verified by genuine brute
    n_c3, M_c3, r_bad3 = 6, 3, 10  # T=60, B=61 >= 27=9M, but r-1=9 <= 20 < 36
    B_bad3 = n_c3 * r_bad3 + 1
    x_c3 = [0] * n_c3
    gt_r3, gt_d3 = original_counts_brute_triple(x_c3, M_c3)  # [36..], [20..]
    # Genuine brute check on T=60
    yw0 = transform_symbols(x_c3, 0, M_c3, B_bad3)
    Yw0 = [yw0[j] for j in range(n_c3) for _ in range(r_bad3)]
    br3, bd3 = replicated_counts_brute_genuine(Yw0, B_bad3, 0)
    rec_r3_bad, rec_d3_bad, _, _, _, _ = run_compression_multiplicity(x_c3, r_bad3, M_c3, B_bad3)
    assert br3 % (r_bad3 - 1) == rec_r3_bad[0] and bd3 % (r_bad3 - 1) == rec_d3_bad[0]
    assert rec_r3_bad[0] == 36 % 9 == 0 != gt_r3[0]
    assert rec_d3_bad[0] == 20 % 9 == 2 != gt_d3[0]
    r_ok3 = 40  # r-1 = 39 > 36
    rec_r3_ok, rec_d3_ok, _, _, _, _ = run_compression_multiplicity(x_c3, r_ok3, M_c3, n_c3 * r_ok3 + 1)
    assert rec_r3_ok == gt_r3 and rec_d3_ok == gt_d3
    stats["adverse_controls_passed"] += 1
    lines.append(
        f"  - neg3_r_minus_1_too_small (n={n_c3}, M={M_c3}, x=all_0, genuine_brute T=60): "
        f"r={r_bad3} (B={B_bad3}>=9M but r-1=9<=gt) wraps reuse 36->{rec_r3_bad[0]}, dist 20->{rec_d3_bad[0]}; "
        f"recovery at r={r_ok3} (r-1=39>36) -> exact=PASS."
    )

    # Control 4: Missing wrap w=2 (summing only w in {0, 1})
    n_c4, r_c4, M_c4 = 4, 9 * (4 ** 3), 4 ** 3
    B_c4 = n_c4 * r_c4 + 1
    x_c4 = [40, 44, 44, 1]  # 40+44+44 = 128 = 2*M (wrap w=2!)
    gt_r4, gt_d4 = original_counts_brute_triple(x_c4, M_c4)
    rec_r4_drop, rec_d4_drop, _, _, _, _ = run_compression_multiplicity(x_c4, r_c4, M_c4, B_c4, shifts=(0, 1))
    rec_r4_full, rec_d4_full, _, _, _, _ = run_compression_multiplicity(x_c4, r_c4, M_c4, B_c4, shifts=(0, 1, 2))
    assert rec_r4_drop != gt_r4 and rec_d4_drop != gt_d4
    assert rec_r4_full == gt_r4 and rec_d4_full == gt_d4
    stats["adverse_controls_passed"] += 1
    lines.append(
        f"  - neg4_drop_wrap_w2 (n={n_c4}, r={r_c4}, M={M_c4}, x={x_c4}): "
        f"w in (0,1) undercounts reuse={rec_r4_drop} vs gt={gt_r4}, dist={rec_d4_drop} vs gt={gt_d4}; "
        f"w in (0,1,2) -> exact=PASS."
    )

    # Control 5: Wrong extraction (// r^2 on distinct, and % r on both)
    n_c5, r_c5, M_c5 = 4, 9 * (4 ** 3), 4 ** 3  # r=576
    B_c5 = n_c5 * r_c5 + 1
    x_c5 = [0, 0, 0, 0]  # i=0 has D_0=6, D_ji=3, D_jk=3, D_iii=1 => raw_d = 6*r^2 + 9*r*(r-1) + (r-1)*(r-2) = 16*r^2 - 12*r + 2
    gt_r5, gt_d5 = original_counts_brute_triple(x_c5, M_c5)
    rec_r5, rec_d5, _, _, sum_r5, sum_d5 = run_compression_multiplicity(x_c5, r_c5, M_c5, B_c5)
    div_r2_d = [s // (r_c5 * r_c5) for s in sum_d5]
    mod_r_r = [s % r_c5 for s in sum_r5]
    mod_r_d = [s % r_c5 for s in sum_d5]
    assert rec_r5 == gt_r5 and rec_d5 == gt_d5
    assert div_r2_d[0] != gt_d5[0]  # 15 != 6 (overcounts from 9*r*(r-1) + (r-1)*(r-2))
    assert mod_r_r[0] == 0 != gt_r5[0]
    assert mod_r_d[0] == 2 != gt_d5[0]
    stats["adverse_controls_passed"] += 1
    lines.append(
        f"  - neg5_wrong_extraction (n={n_c5}, r={r_c5}, M={M_c5}, x={x_c5}): "
        f"true=(reuse={gt_r5[0]}, dist={gt_d5[0]}), "
        f"floor(sum_dist/r^2)={div_r2_d[0]} (OVERCOUNTS), "
        f"sum%r=(reuse={mod_r_r[0]}, dist={mod_r_d[0]}) (FAILS), "
        f"sum%(r-1)=(reuse={rec_r5[0]}, dist={rec_d5[0]}) (EXACT)."
    )

    # Control 6: Non-uniform replication (one row copied r+1 times) via genuine brute
    n_c6, r_c6, M_c6 = 4, 25, 10
    x_c6 = [0, 3, 7, 5]
    gt_r6, gt_d6 = original_counts_brute_triple(x_c6, M_c6)
    pi_nu6 = [0] * (r_c6 + 1) + [1] * r_c6 + [2] * r_c6 + [3] * r_c6
    T_nu6 = len(pi_nu6)
    B_nu6 = T_nu6 + 1  # 102 >= 90 = 9*M
    sr6 = [0] * n_c6
    sd6 = [0] * n_c6
    rep_pos6 = [0, r_c6 + 1, 2 * r_c6 + 1, 3 * r_c6 + 1]
    for w in (0, 1, 2):
        yw = transform_symbols(x_c6, w, M_c6, B_nu6)
        Yw = [yw[j] for j in pi_nu6]
        for i in range(n_c6):
            br, bd = replicated_counts_brute_genuine(Yw, B_nu6, rep_pos6[i])
            sr6[i] += br
            sd6[i] += bd
    rec_r6_nu = [s % (r_c6 - 1) for s in sr6]
    rec_d6_nu = [s % (r_c6 - 1) for s in sd6]
    assert rec_r6_nu != gt_r6 and rec_d6_nu != gt_d6
    stats["adverse_controls_passed"] += 1
    lines.append(
        f"  - neg6_nonuniform_replication (n={n_c6}, row0={r_c6+1}x vs others={r_c6}x, M={M_c6}, B={B_nu6}, genuine_brute): "
        f"corrupts mod(r-1) recovery -> reuse={rec_r6_nu} vs gt={gt_r6}, dist={rec_d6_nu} vs gt={gt_d6}."
    )

    return lines, stats


# ===========================================================================
# Main
# ===========================================================================

def main() -> None:
    sec1, s1 = run_part1_suite()
    sec2, s2 = run_part2_suite()

    header = [
        "Deterministic Row-Replication & Same-Length Compression Test Report (check_replication.py)",
        "==========================================================================================",
        "Status: PASS (all assertions passed, 0 unexpected mismatches, all adverse controls triggered as expected)",
        (
            f"Summary Part (i): scale_checks={s1['scale_checks']}, single_head_checks={s1['single_head_checks']}, "
            f"multi_layer_networks={s1['exact_net_runs']} (outputGrid_perm_checks={s1['exact_net_perm_checks']}, "
            f"fixed_vs_compact_perm_checks={s1['fixed_net_perm_checks']}), "
            f"uncorrected_1/S_failures_confirmed={s1['uncorrected_failures']}."
        ),
        (
            f"Summary Part (ii): genuine_brute_cases={s2['brute_cases']} "
            f"(replica_shift_checks={s2['brute_replica_checks']}), "
            f"large_multiplicity_cases={s2['big_cases']} (n up to 150, T up to {9 * (150 ** 4)}), "
            f"total_targets_verified={s2['total_targets_verified']}, "
            f"naive_dist_bool_FP_cases={s2['naive_bool_fp_cases']}, "
            f"adverse_controls_passed={s2['adverse_controls_passed']}."
        ),
        (
            "Notes: Pure Python standard library with exact Fraction/integer arithmetic (zero floating point). "
            "Part (i) verifies PosFree.outputGrid replication invariance and GridReplication.lean compact grid r/S "
            "equivalence (showing uncorrected 1/S failures). Part (ii) verifies same-length compression at T=n*r, "
            "B=T+1, r=9*n^3, M in {n^3, n^4} for reuse & pairwise-distinct ordered counts mod (r-1), reuse Boolean OR, "
            "naive distinct Boolean false positives, and adverse controls."
        ),
        "",
    ]

    report = "\n".join(header + sec1 + [""] + sec2) + "\n"

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "replication_results.txt")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(report)

    sys.stdout.write(report)


if __name__ == "__main__":
    main()
