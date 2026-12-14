#!/usr/bin/env python3
"""Two-pass position-free randomized Boolean Match3 with zero false commit.

Usage: python3 -B sprint/two_pass.py
Deterministic stdlib-only proof-check simulator and adversarial validation suite.
Writes the deterministic transcript to two_pass.txt next to the script and prints it.

===============================================================================
1. MODEL AND PROBLEM STATEMENT
===============================================================================
Input: a multiset sequence x = (x_0, ..., x_{N-1}) in {0, ..., M-1}^N with
quartic default M = N^4 (the construction holds for any M >= 1), presented on
EXACTLY N position-free rows (no positional encodings, no extra rows, no
masking oracle, no external memory; identical values carry identical states).
Let U = {x_0, ..., x_{N-1}} be the set of distinct input values, with diversity
d = |U| in {1, ..., N} and global multiplicities n_v = |{i : x_i = v}| >= 1.

Goal (Boolean Match3 at every row i in [N]):
  - Reuse (arbitrary) policy: does there exist (j, k) in [N]^2 with
      (x_i + x_j + x_k) == 0 (mod M)?
  - Strict (distinct-index) policy: does there exist pairwise distinct i, j, k
    with (x_i + x_j + x_k) == 0 (mod M)?
    Equivalently, does there exist (y, z) in U^2 with (x_i + y + z) == 0 (mod M)
    and (n_y - 1[y = x_i])_+ * (n_z - 1[z = x_i] - 1[z = y])_+ > 0?

Zero-false-commit guarantee:
  Every row outputs either (COMMIT, ans_i) or ABSTAIN. Whenever a row commits,
  ans_i equals the exact Boolean Match3 truth value DETERMINISTICALLY (zero
  false positives AND zero false negatives for ALL inputs and ALL coin flips).
  Under independent random public coins, all rows commit with probability
  >= 1 - 2^{-R_h} - N * (8/15)^{R_g} = 1 - N^{-Omega(1)}.

===============================================================================
2. EXPLICIT MATHEMATICAL PROOF
===============================================================================
(2.1) Dyadic scales.
  Run in parallel over all dyadic scales q in {2^k : 1 <= 2^k <= floor(sqrt(N))}.
  Let S_scales = 1 + floor(log_2(floor(sqrt(N)))) <= 1 + floor(0.5 * log_2 N).
  For every diversity d in {1, ..., N}, there is a UNIQUE good dyadic scale q*
  satisfying q*^2 <= d < 4 * q*^2 (since q_max = 2^K <= sqrt(N) < 2*q_max gives
  q_max^2 <= N < 4*q_max^2).

(2.2) Public prime and affine bucket hash with exact carry congruence.
  Fix a public prime P > max(2*M, 8*N^2). For any (a, b) in F_P* x F_P and
  scale q, define
      r(x) = (a*x + b) mod P in {0, ..., P-1},
      h(x) = floor(q * r(x) / P) in {0, ..., q-1}.
  Write q * r(z) = P * h(z) + eps(z) with 0 <= eps(z) <= P - 1.
  Suppose (x, y, z) in [0, M-1]^3 satisfies x + y + z == 0 (mod M). Since
  0 <= x + y + z <= 3*(M - 1) < 3*M, there is a unique w in {0, 1, 2} with
  x + y + z = w * M. Let r_w = (a * w * M + 3*b) mod P and
  t_w = floor(q * r_w / P), so q * r_w = P * t_w + eps_w with 0 <= eps_w < P.
  Then r(x) + r(y) + r(z) = r_w + k * P for some wrap integer k in {0, 1, 2}.
  Multiplying by q gives
      P * (h(x) + h(y) + h(z) - t_w - k*q) = eps_w - (eps(x) + eps(y) + eps(z)).
  The right-hand side lies in [-(3*P - 3), P - 1], which is strictly inside
  (-3*P, P). Being a multiple of P, the left-hand side equals -c * P for some
  carry c in {0, 1, 2}. Hence
      h(x) + h(y) + h(z) == t_w - c (mod q),   w, c in {0, 1, 2}.
  Conversely, for fixed (w, c) and partner bins (u, v) in [q]^2, the target
  hash bin is uniquely determined as a = (t_w - c - u - v) mod q; and for fixed
  (a, w, c, u), the second partner bin is uniquely v = (t_w - c - a - u) mod q.

(2.3) Pairwise-independent bin capacity bound (sum of squared deviations).
  Fix the good scale q* with q*^2 <= d < 4*q*^2 and B = 6 * ceil(sqrt(N)).
  Draw (a, b) uniformly from F_P* x F_P (or F_P^2). For any two distinct values
  x != y in U (distinct mod P since P > M), (r(x), r(y)) is uniform on distinct
  pairs in F_P^2 (or all pairs for a in F_P). Let c_r = |{z in [P] : floor(q*z/P)=r}|
  and p_r = c_r / P in [1/q* - 1/P, 1/q* + 1/P].
  For D_r = |{v in U : h(v) = r}| and mu_r = E[D_r] = d * p_r:
    - P[h(x)=r and h(y)=r] = c_r*(c_r - 1)/(P*(P - 1)) <= (c_r / P)^2 = p_r^2
      (nonpositive covariance for a in F_P*, zero covariance for a in F_P).
    - Thus Var(D_r) <= d * p_r * (1 - p_r) <= d * p_r.
    - Summing over r in [q*]:
        E[sum_{r=0}^{q*-1} (D_r - mu_r)^2] = sum_r Var(D_r) <= d <= N.
    - By Markov's inequality:
        Pr[sum_r (D_r - mu_r)^2 >= 2*N] <= d / (2*N) <= 1/2.
    - Whenever sum_r (D_r - mu_r)^2 < 2*N, EVERY bin r satisfies
        D_r < mu_r + sqrt(2*N) <= d*(1/q* + 1/P) + sqrt(2*N)
            < 4*q* + N/(8*N^2) + sqrt(2*N)
            <= (4 + sqrt(2) + 1/8) * ceil(sqrt(N)) < 6 * ceil(sqrt(N)) = B.
  Therefore each independent draw of (a, b) achieves max_r D_r <= B with
  probability >= 1/2. Across R_h independent draws, failure probability is
  <= 2^{-R_h}. Sharing the same (a_s, b_s) across all dyadic scales q costs no
  union bound because correctness only needs the single good scale q*.

(2.4) Pairwise-independent job-ownership coverage bound.
  Independently draw R_g pairs (a'_t, b'_t) in F_P* x F_P (shared across scales
  q and across h-trials s). For each scale q, value x owns job (u, v) in [q]^2:
      g_q(x) = floor(q^2 * ((a'_t * x + b'_t) mod P) / P),
      u = g_q(x) // q,   v = g_q(x) mod q.
  At the good scale q* (d >= q*^2, P > 8*N^2 >= 8*N*q*^2), fix any job z in [q*^2]
  and let X_z = sum_{x in U} 1[g_{q*}(x) = z] in a single draw. Then
      p_z >= 1/q*^2 - 1/P > (1 - 1/(8*N)) / q*^2 >= 7 / (8 * q*^2),
      mu_z = E[X_z] = d * p_z >= 7/8,   Var(X_z) <= d * p_z * (1 - p_z) < mu_z.
  By Paley-Zygmund (Cauchy-Schwarz on nonnegative X_z):
      Pr[X_z >= 1] >= mu_z^2 / (mu_z^2 + Var(X_z)) > mu_z / (mu_z + 1) >= 7/15.
  Across R_g independent draws and a union bound over all q*^2 <= N jobs:
      Pr[some z in [q*^2] uncovered] < q*^2 * (8/15)^{R_g} <= N * (8/15)^{R_g}.
  With R_h = O(log N) and R_g = O(log N), total failure probability at q* is
  <= 2^{-R_h} + N * (8/15)^{R_g} = N^{-Omega(1)}.

(2.5) Two-pass attention architecture and empty-safe requested+own heads.
  For any key assignment k_j in [q], query row i with requested bin req_i and
  own bin own_i = k_i uses three heads:
    (a) Uniform count head (score 0, payload e_{k_j} in {0,1}^q): recovers exact
        counts c_r = |{j : k_j = r}| for all r in [q].
    (b) Own head: score -C * (own_i - k_j)^2 (3-dim Q, K). Selected set E_{own_i}
        contains i, so c_{own_i} >= 1. Recovers exact sum T_{own} = sum_{E_{own_i}} v_j.
    (c) Requested+own head: score -C * (req_i - k_j)^2 * (own_i - k_j)^2.
        Expanding in k_j yields a degree-4 polynomial, realized as a 5-dim inner
        product Q(req_i, own_i) . K(k_j) with
          K(k) = (k^4, k^3, k^2, k, 1),
          Q(r, o) = -C * (1, -2(r+o), r^2+4ro+o^2, -2ro(r+o), r^2 o^2).
        Selected set is E_{req_i} union E_{own_i}, which ALWAYS contains i (so
        denominator c_union >= 1 even when E_{req_i} is empty!). Setting
        c_union = c_{own_i} if req_i == own_i else c_{req_i} + c_{own_i},
        the exact requested sum is:
          T(req_i) = T_{own} if req_i == own_i else T_{union} - T_{own}.

  Layer 1 (L1): For each (q, s): uniform bin counts; own-bin fetch of 2B modular
  power sums (x_j^0, ..., x_j^{2B-1} mod P); and for each assignment draw t,
  empty-safe requested+own fetch of bins u, v, and the 9 candidate target bins
  a_{w,c} = (t_{q,s,w} - c - u - v) mod q (11 requested bins per (q, s, t)).
  Local work after L1:
    - Decode own bin from its 2B moments + count via genuine finite-field moment
      decoder (Berlekamp-Massey + Cantor-Zassenhaus + rational residue + full
      2B-moment verification). Set veto_{q,s}(i) = 1 iff decode fails OR
      x_i is omitted from the decoded support; otherwise record sorted index pos_i.
    - For each (t, w, c), decode bins u, v, a_{w,c} from their 2B moments, sort
      the <= B values of bin a_{w,c}, and form a (B + q)-bit payload: B match
      bits indexed by sorted position (for reuse or strict multiplicities) and
      q coverage bits with bit u set.

  Layer 2 (L2): For each (q, s):
    - Uniform OR over veto_{q,s}(j) gives any_veto[q, s].
    - For each (t, w, c), worker j advertises route label key_j = a_{w,c}(j)
      and its (B + q)-bit payload. Target row i requests req_i = h_{q,s}(x_i)
      over workers' route labels using the analogous empty-safe requested+own
      fetch (with own_i = a_{w,c}(i), row i's own worker route) plus uniform
      route counts.
  Local commit after L2:
    Row i aggregates across t in [R_g] for each (q, s). Trial (q, s) commits at
    row i iff (not any_veto[q, s]) AND for every w, c in {0,1,2} and every
    u in [q], coverage bit u was observed in at least one draw t.

(2.6) Deterministic Zero-Alias Veto and Zero-False-Commit Theorem.
  Theorem: Whenever trial (q, s) commits at row i, its Boolean answer ans_i(q, s)
  equals the EXACT Match3 truth value for row i (both reuse and strict).
  Proof:
    1. Zero-alias veto: Fix any bin r in [q] with true distinct support S_r.
       Every row in bin r sees the same 2B moments and decodes the same <= B-sparse
       histogram hat_S_r (|hat_S_r| <= B). If |S_r| > B, then by pigeonhole at
       least one value v* in S_r is omitted from hat_S_r; the physical row j with
       x_j = v* sets veto_{q,s}(j) = 1, so any_veto[q, s] = 1. Contrapositively,
       not any_veto[q, s] implies |S_r| <= B for EVERY bin r in [q].
    2. Exact recovery: When |S_r| <= B, any two <= B-sparse histograms over F_P
       sharing moments m_0, ..., m_{2B-1} have union size <= 2B, so Vandermonde
       nonsingularity over F_P forces identical support and weights mod P. Since
       P > max(M, N), every bin r (empty or nonempty) decodes to its EXACT true
       multiset (S_r, n|_{S_r}) with exact global multiplicities (identical values
       always share a bin).
    3. Soundness (no false positive): Any match bit set at pos_i came from a
       witness (x_i, y, z) in S_a x S_u x S_v with x_i + y + z = w*M and exact
       multiplicities satisfying the policy.
    4. Completeness (no false negative): If x_i has a valid Match3 triple
       (x_i, y, z), then x_i + y + z = w*M for some w in {0,1,2}, and by (2.2)
       h(x_i) + h(y) + h(z) == t_w - c (mod q) for some c in {0,1,2}. Full
       coverage for (w, c, u = h(y)) guarantees some draw t and worker j with
       route a = h(x_i) and first job coordinate u' = u; solving
       (t_w - c - u - v') == a (mod q) uniquely forces v' = h(z). Thus worker j
       owned exact job (h(y), h(z)), decoded exact S_a, S_{h(y)}, S_{h(z)}, and
       set match bit pos_i = 1. QED.

(2.7) Exact numerical guarantee under BOTH softmax semantics.
  Let V_max = P - 1, L = bit_length(4 * N^2 * P + 1), R = 2^L > 4 * N^2 * P,
  C = 4*L (compact) or 192*L (wide Diversity-Scaling convention S = R^{192}),
  and S = 2^C. For any head with selected set E of size c >= 1 and sum T <= c*V_max:
    - Fixed-grid softmax (PosFree.fixed / FullHead.head): e_j = floor(S*exp(s_j))/S.
      Since s_j <= -C on j notin E and 200^C < 271^C (e > 2.71), S*exp(s_j) <
      (200/271)^C < 1, so e_j = 0 identically on unselected rows and e_j = 1 on
      selected rows; Z = c. Thus fix_ticks = (S // c) * T and
      0 <= T - c*fix_ticks/S < N^2*V_max/S < 1/4.
    - Output-rounded real softmax (PosFree.outputGrid / RealHead.head):
      q((sum exp(s_j) v_j)/(sum exp(s_j))). Using 0 < exp(s_j) <= 2^{s_j} <= 1/S
      on j notin E (since e > 2), exact outward tick bounds
      lo_ticks = floor(T*S^2 / (c*S + N - c)) and hi_ticks = floor((T*S + T_out) / c)
      satisfy |c*ticks/S - T| < 1/4.
  Hence nearest(c * ticks, S) == T identically under BOTH semantics!
  For an equality-copy head with constant integer payload v in [0, V_max] on
  selected set E of UNKNOWN multiplicity c in [1, N] (T = c * v):
    - Fixed-grid gives fix_ticks = c * (S // c) * v = S*v - (S mod c)*v,
      with 0 <= S*v - fix_ticks < N*V_max < S/4.
    - Output-rounded real softmax satisfies S*v - lo_ticks <= N*V_max + 1 < S/4
      and hi_ticks - S*v <= N*V_max < S/4.
  Hence nearest(ticks, S) == v recovers v identically under BOTH semantics
  WITHOUT knowing c. Note that bare floor fails under RealHead whenever any
  unselected row has value < v (even for c = 1), and fails under FullHead
  whenever c does not divide S = 2^C and v >= 1 (e.g., repeated maximal labels).

===============================================================================
3. COMPLETE (m, p, H, D) PARAMETER ACCOUNTING
===============================================================================
Notation (distinguishing prime P from scalar precision bit-budget p):
  - N        : exact number of position-free physical rows
  - M        : modulus (quartic default M = N^4)
  - P        : public prime > max(2*M, 8*N^2)   [Theta(N^4) for quartic M]
  - B        : 6 * ceil(sqrt(N))                [bin distinct-value cap]
  - S_scales : 1 + floor(log_2(isqrt(N)))       [O(log N) dyadic scales]
  - R_h      : bit_length(N + 1) + 3           [O(log N) hash draws]
  - R_g      : 3 * bit_length(N + 1) + 2       [O(log N) assignment draws]

Architecture budget (respecting work/PosFree.lean: no residual connections;
step P A X i = A.act (raw P A X i) with disjoint head output columns via
SparseLayer.route, so H_eff = 1 on every output coordinate):
  - D (depth, attention layers) : D = 2  (L1 and L2).
  - Each ordinary head needs at most 2B payload columns.
      * L1 heads: 1 equality-copy head (Q/K dim 3, V dim 1 carrying x), plus
        per (q,s): uniform counts (width q <= sqrt(N)), own moments (width 2B),
        11 requested+own moments per (q,s,t) (Q/K dim 5, V dim 2B).
      * L2 heads: 1 equality-copy head (Q/K dim 3, V dim 1 + S_scales * R_h
        carrying x plus one own slot per (q,s)), plus per (q,s): veto OR
        (width 1), and per (q,s,t,w,c): uniform route counts (width q),
        own-route payload (width B+q), req+own payload (width B+q).
  - H (heads per layer):
      * H_1 = 1 + S_scales * R_h * (2 + 11 * R_g) = O(log^3 N)
      * H_2 = 1 + S_scales * R_h * (1 + 27 * R_g) = O(log^3 N)
      * H   = max(H_1, H_2) = 1 + S_scales * R_h * (1 + 27 * R_g) = O(log^3 N).
      Both equality-copy heads use score -C*(x_i - x_j)^2 with 3-dim Q(x) =
      (-C, 2*C*x, -C*x^2) and K(x) = (x^2, x, 1). Identical x have identical
      carried values. Post-layer act decodes each carried integer via
      nearest(ticks, S) without knowing multiplicity c (using slot 0 as a
      harmless default on locally vetoed trials, which are globally blocked by
      any_veto). Both copy heads are explicitly executed in simulation with
      zero hidden local retention: act_1 and act_2 receive only head outputs
      and permitted external constants (N, M, P, B, scales, coins, S, policy).
  - Total width. In PosFree reserve disjoint payload columns per head, plus
    five Q and five K components. The conservative padding
    m = H*(2*B+10)+1+S_scales*R_h suffices for inputs and outputs at both
    layers. Thus m = O(sqrt(N) * log^3 N). The local maps include exact
    sparse inversion, implementable by finite search. The simulator uses a
    faster decoder. No small feedforward circuit or time bound is assumed.
  - p (scalar word bit budget):
      * L = bit_length(4 * N^2 * P + 1) = O(log(N * M))  [= 6*log_2 N + O(1)]
      * C = 4*L (compact) or 192*L (wide Diversity-Scaling grid S = R^{192})
      * Copy-head Q/K coordinate bound: max(C, 2*C*(M-1), C*(M-1)^2)
      * HeadSpec.coord_bound = max(P-1, 6*C*q_max^4 + C, C*(M-1)^2, 2*C*(M-1))
      * Magnitude bound U = 16 * C * max(P, B+1, M^2, q_max^4) > coord_bound
      * p = 1 (sign) + bit_length(U) + C (grid bits)
          = O(log(N * M)) = O(log N) for quartic M = N^4.
      * Internal ticks satisfy |mass| <= S < 2^{p-1} and |term| <= (P-1)*S < 2^{p-1},
        satisfying both TraceWords.Fits and OneLayer/GridMatrix.safe tick bounds.
  - Total capacity product:
      W = m * p * H * D = O(sqrt(N) * log^7 N) for quartic M = N^4.

===============================================================================
4. VERIFICATION SCOPE & ANALYTICAL SIMULATION SCOPE NOTE
===============================================================================
  - Direct N x N mode (direct=True; Suite 1 micro N=3..8, Suite 2 B=2 alias &
    partial overlap, Suite 3 coverage, Suite 5 direct gap, Suite 9 repeated
    maximal labels & coord underallocation): explicitly constructs the literal
    N x N score matrix s_{i,j} = Q_i . K_j for EVERY L1 and L2 head (including
    both equality-copy heads copy_1 and copy_2), enforces HeadSpec.coord_bound
    on every Q, K, and score entry, returns only raw head ticks (fix_ticks,
    lo_ticks, hi_ticks) with no side-channel counts, and executes lexically
    isolated act_1 / act_2 decoders. Both compact (C=4L) and wide (C=192L,
    matching work/Grid.lean S = R^{192}) grids are verified, plus literal
    220-digit Decimal.exp() spot-checks on both req+own and repeated-maximal-
    label copy heads.
  - Compressed exact head mode (direct=False, check_heads=True; Suites 4..6,
    Suite 7 N=16..64, Suite 9): analytical position-free group-sum simulation
    that exploits key equivalence to avoid redundant N x N dot products while
    STILL checking Q/K coordinates against HeadSpec.coord_bound on every active
    key and (req, own) pair, certifying exact FullHead ticks and outward
    RealHead tick bounds on every distinct query/channel, executing both copy
    heads (copy_1, copy_2), and routing all post-layer state exclusively
    through lexically isolated act_1 / act_2 with zero hidden local retention.
    Cross-checked bit-for-bit against direct=True on all micro and Suite 9 cases.
  - Analytical logical stress mode (direct=False, check_heads=False; Suite 7
    N in {81, 100, 144} and 100 low-draw abstention trials, plus N=256 binomial/
    coverage statistics): skips per-channel big-integer tick arithmetic on
    ordinary moment/route heads for runtime, treating their group sums
    analytically, while STILL executing genuine finite-field moment decoding,
    Q/K coordinate bound checks, and exact copy-head tick certification
    (copy_1, copy_2) with zero hidden local retention in act_1 / act_2.
  - Adversarial controls: silent binomial-difference overfull aliases (B=2,3),
    bad-hash / small-scale overflows (d > B), missing coverage, all 9 (w,c)
    carries with individual ablations, empty bin/route gaps, strict vs reuse
    boundary policies, heavy duplicates, repeated maximal labels (c = 3, 5 on
    x = M - 1 where bare floor fails under both FullHead and RealHead),
    coordinate-underallocation negative controls, anti-bypass copy-head
    perturbation controls, and insufficient-draw abstentions.
  - Caveats / not claimed: fast 3SUM runtime, neural training, or a formal
    machine-checked Lean end-to-end PosFree.Model proof inside this Python file
    (this is an executable finite proof-check; wide C=192L matches work/Grid.lean
    directly on tested small cases while larger runs use the strictly tighter
    compact C=4L grid).
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from decimal import Decimal, localcontext
import math
from pathlib import Path
from random import Random

SEED = 20261213
OUT_PATH = Path(__file__).resolve().with_name("two_pass.txt")


# ---------------------------------------------------------------------------
# 1. Exact integer helpers & number theory
# ---------------------------------------------------------------------------

def isqrt_ceil(n: int) -> int:
    assert n >= 1
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime_gt(bound: int) -> int:
    cand = max(2, bound + 1)
    if cand > 2 and (cand & 1) == 0:
        cand += 1
    while not is_prime(cand):
        cand += 2 if cand > 2 else 1
    return cand


def public_prime(n: int, m: int) -> int:
    return next_prime_gt(max(2 * m, 8 * n * n))


def dyadic_scales(n: int) -> list[int]:
    lim = math.isqrt(n)
    out = []
    q = 1
    while q <= lim:
        out.append(q)
        q <<= 1
    return out


def bin_cap_B(n: int) -> int:
    return 6 * isqrt_ceil(n)


def default_draws(n: int) -> tuple[int, int]:
    lg = (n + 1).bit_length()
    return lg + 3, 3 * lg + 2


def hash_bin(x: int, q: int, a: int, b: int, p: int) -> int:
    return (q * ((a * x + b) % p)) // p


def target_hash_offset(w: int, m: int, q: int, a: int, b: int, p: int) -> int:
    return (q * ((a * w * m + 3 * b) % p)) // p


def assign_job(x: int, q: int, a: int, b: int, p: int) -> tuple[int, int]:
    g = (q * q * ((a * x + b) % p)) // p
    return g // q, g % q


def nearest(a: int, b: int) -> int:
    """Exact nearest-integer rounding of nonnegative rational a / b."""
    assert a >= 0 and b > 0
    return (2 * a + b) // (2 * b)


def accounting(n: int, m_mod: int, r_h: int | None = None, r_g: int | None = None, wide: bool = False) -> dict[str, int]:
    """Exact (m, p, H, D) architecture accounting for N rows, modulus M."""
    scales = dyadic_scales(n)
    q_max = scales[-1]
    assert q_max * q_max <= n < 4 * q_max * q_max
    P = public_prime(n, m_mod)
    B = bin_cap_B(n)
    if r_h is None or r_g is None:
        dh, dg = default_draws(n)
        r_h = dh if r_h is None else r_h
        r_g = dg if r_g is None else r_g
    s_scales = len(scales)
    D = 2
    m_width = max(5, 2 * B, B + q_max)
    assert m_width == 2 * B
    H1 = 1 + s_scales * r_h * (2 + 11 * r_g)
    H2 = 1 + s_scales * r_h * (1 + 27 * r_g)
    H = max(H1, H2)
    m_width = H*(m_width+10)+1+s_scales*r_h
    L = (4 * n * n * P + 1).bit_length()
    C = (192 if wide else 4) * L
    max_int_coord = 16 * C * max(P, B+1, m_mod**2, q_max**4)
    p_bits = 1 + max_int_coord.bit_length() + C
    W = m_width * p_bits * H * D
    return {
        "N": n, "M": m_mod, "P": P, "B": B, "q_max": q_max,
        "S_scales": s_scales, "R_h": r_h, "R_g": r_g,
        "D": D, "m": m_width, "H1": H1, "H2": H2, "H": H,
        "L": L, "C": C, "p_bits": p_bits, "W": W,
    }


# ---------------------------------------------------------------------------
# 2. Independent ground-truth Boolean Match3 oracles
# ---------------------------------------------------------------------------

def oracle_n3(xs: list[int], modulus: int, strict: bool) -> list[bool]:
    """Literal O(N^3) triple-enumeration oracle (tiny cases & self-check)."""
    n = len(xs)
    out = [False] * n
    for i in range(n):
        xi = xs[i]
        found = False
        for j in range(n):
            if strict and j == i:
                continue
            xij = xi + xs[j]
            for k in range(n):
                if strict and (k == i or k == j):
                    continue
                if (xij + xs[k]) % modulus == 0:
                    found = True
                    break
            if found:
                break
        out[i] = found
    return out


def oracle_n2(xs: list[int], modulus: int, strict: bool) -> list[bool]:
    """Independent O(N^2) frequency oracle for reuse and strict Match3."""
    freq = Counter(xs)
    uniq = list(freq.keys())
    if not strict:
        pair_sums = {(y + z) % modulus for y in uniq for z in uniq}
        return [((-x) % modulus) in pair_sums for x in xs]
    ans_by_val: dict[int, bool] = {}
    for x in uniq:
        found = False
        for y in uniq:
            ny = freq[y] - (1 if y == x else 0)
            if ny <= 0:
                continue
            z = (-x - y) % modulus
            nz = freq.get(z, 0)
            if nz:
                if z == x:
                    nz -= 1
                if z == y:
                    nz -= 1
                if nz > 0:
                    found = True
                    break
        ans_by_val[x] = found
    return [ans_by_val[x] for x in xs]


# ---------------------------------------------------------------------------
# 3. Genuine finite-field moment decoder (ZERO input / histogram leakage)
# ---------------------------------------------------------------------------

def poly_trim(a: list[int], p: int) -> list[int]:
    out = [x % p for x in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_monic(a: list[int], p: int) -> list[int]:
    a = poly_trim(a, p)
    if not a:
        return []
    inv = pow(a[-1], p - 2, p)
    return [(x * inv) % p for x in a]


def poly_eval_mod(coeffs: list[int], z: int, p: int) -> int:
    acc = 0
    z %= p
    for c in reversed(coeffs):
        acc = (acc * z + c) % p
    return acc


def poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if not ai:
            continue
        for j, bj in enumerate(b):
            if bj:
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_divmod(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int]]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    assert b
    db = len(b) - 1
    if len(a) - 1 < db:
        return [], a
    rem = a[:]
    inv_lb = pow(b[-1], p - 2, p)
    q = [0] * (len(a) - db)
    for shift in range(len(a) - 1 - db, -1, -1):
        coef = (rem[shift + db] * inv_lb) % p
        q[shift] = coef
        if coef:
            for j in range(db + 1):
                rem[shift + j] = (rem[shift + j] - coef * b[j]) % p
    return poly_trim(q, p), poly_trim(rem, p)


def poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    return poly_monic(a, p)


def poly_pow_mod(base: list[int], exp: int, mod_poly: list[int], p: int) -> list[int]:
    res = [1]
    cur = poly_divmod(base, mod_poly, p)[1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_divmod(poly_mul(res, cur, p), mod_poly, p)[1]
        cur = poly_divmod(poly_mul(cur, cur, p), mod_poly, p)[1]
        e >>= 1
    return res


def berlekamp_massey_mod(seq: list[int], p: int) -> tuple[int, list[int]]:
    """Minimal LFSR (L, C) over GF(p) for seq[0..2B-1]. Handles root 0 cleanly."""
    C = [1]
    B = [1]
    L = 0
    m_shift = 1
    b = 1
    for n, sn in enumerate(seq):
        d = sn % p
        limit = min(L, len(C) - 1)
        for j in range(1, limit + 1):
            d = (d + C[j] * seq[n - j]) % p
        if d == 0:
            m_shift += 1
        else:
            T = C[:]
            coef = (d * pow(b, p - 2, p)) % p
            needed = len(B) + m_shift
            if len(C) < needed:
                C.extend([0] * (needed - len(C)))
            for j, bj in enumerate(B):
                C[j + m_shift] = (C[j + m_shift] - coef * bj) % p
            if 2 * L <= n:
                L = n + 1 - L
                B = T
                b = d
                m_shift = 1
            else:
                m_shift += 1
    if len(C) < L + 1:
        C.extend([0] * (L + 1 - len(C)))
    else:
        assert all(v == 0 for v in C[L + 1:])
        C = C[: L + 1]
    return L, C


def factor_distinct_linear_roots(poly: list[int], p: int) -> tuple[bool, list[int]]:
    """Deterministic Cantor-Zassenhaus root finder over GF(p) for distinct linear roots."""
    f = poly_monic(poly, p)
    deg = len(f) - 1
    if deg <= 0:
        return True, []
    if p == 2:
        roots = [r for r in (0, 1) if poly_eval_mod(f, r, 2) == 0]
        return len(roots) == deg, roots

    # Strip root 0 early if present
    roots: list[int] = []
    if f[0] == 0:
        roots.append(0)
        f = f[1:]
        deg -= 1
        if deg == 0:
            return True, roots
        if f[0] == 0:
            return False, []  # repeated root at 0

    zp = poly_pow_mod([0, 1], p, f, p)
    g = poly_gcd(f, poly_sub(zp, [0, 1], p), p)
    if len(g) - 1 != deg:
        return False, []

    # Deterministic seed derived strictly from (p, f) so every row gets identical trace
    seed_acc = p
    for c in g:
        seed_acc = (seed_acc * 1315423911 + c + 1) & ((1 << 64) - 1)
    rng = Random(seed_acc)

    stack = [g]
    half = (p - 1) // 2
    while stack:
        cur = poly_monic(stack.pop(), p)
        d = len(cur) - 1
        if d == 0:
            continue
        if d == 1:
            roots.append((-cur[0]) % p)
            continue
        for _ in range(96):
            a = rng.randrange(p)
            h = poly_sub(poly_pow_mod([a, 1], half, cur, p), [1], p)
            fac = poly_gcd(cur, h, p)
            df = len(fac) - 1
            if 0 < df < d:
                q_poly, _ = poly_divmod(cur, fac, p)
                stack.append(fac)
                stack.append(q_poly)
                break
        else:
            return False, []

    roots.sort()
    ok = (len(roots) == len(poly_trim(poly, p)) - 1) and (len(set(roots)) == len(roots))
    return ok, roots


def decode_histogram_from_moments(
    moments: list[int] | tuple[int, ...],
    bin_count: int,
    B: int,
    p: int,
    m_mod: int,
    n_rows: int,
    cache: dict | None = None,
    stats: Counter | None = None,
) -> tuple[bool, dict[int, int]]:
    """Genuine sparse histogram decoder using ONLY moments[0..2B-1] and bin_count.

    Returns (ok, hist) where hist maps value -> multiplicity, with len(hist) <= B.
    Zero access to xs or bin labels; optional cache is keyed strictly by arguments.
    """
    assert len(moments) == 2 * B
    key = (tuple(m % p for m in moments), bin_count, B, p, m_mod, n_rows)
    if cache is not None and key in cache:
        if stats is not None:
            stats["decoder_cache_hits"] += 1
        return cache[key]

    if stats is not None:
        stats["decoder_calls"] += 1

    seq = list(key[0])
    if bin_count < 0 or bin_count > n_rows or seq[0] != bin_count % p:
        res = (False, {})
        if cache is not None:
            cache[key] = res
        return res

    if bin_count == 0:
        ok = all(v == 0 for v in seq)
        res = (ok, {})
        if cache is not None:
            cache[key] = res
        return res

    L, C = berlekamp_massey_mod(seq, p)
    if L == 0 or L > B:
        res = (False, {})
        if cache is not None:
            cache[key] = res
        return res

    # Monic characteristic polynomial P(z) = z^L * C(1/z)
    P_coeffs = [C[L - j] % p for j in range(L + 1)]
    for idx in range(L, 2 * B):
        acc = 0
        for j in range(L + 1):
            acc = (acc + P_coeffs[j] * seq[idx - L + j]) % p
        if acc != 0:
            res = (False, {})
            if cache is not None:
                cache[key] = res
            return res

    splits, roots = factor_distinct_linear_roots(P_coeffs, p)
    if not splits or len(roots) != L:
        res = (False, {})
        if cache is not None:
            cache[key] = res
        return res

    # Numerator Q(z) and derivative P'(z) for O(L^2) rational residue weights
    Q_coeffs = [0] * L
    for d in range(L):
        acc = 0
        for j in range(d + 1, L + 1):
            acc = (acc + P_coeffs[j] * seq[j - d - 1]) % p
        Q_coeffs[d] = acc
    dP_coeffs = [(j * P_coeffs[j]) % p for j in range(1, L + 1)]

    hist: dict[int, int] = {}
    weight_sum = 0
    for r in roots:
        if not (0 <= r < m_mod):
            res = (False, {})
            if cache is not None:
                cache[key] = res
            return res
        dp_val = poly_eval_mod(dP_coeffs, r, p)
        if dp_val == 0:
            res = (False, {})
            if cache is not None:
                cache[key] = res
            return res
        w = (poly_eval_mod(Q_coeffs, r, p) * pow(dp_val, p - 2, p)) % p
        if not (1 <= w <= n_rows):
            res = (False, {})
            if cache is not None:
                cache[key] = res
            return res
        hist[r] = w
        weight_sum += w

    if weight_sum != bin_count or len(hist) > B:
        res = (False, {})
        if cache is not None:
            cache[key] = res
        return res

    # Full verification against ALL 2B moments
    pw = [1 % p] * L
    weights = [hist[r] for r in roots]
    for t in range(2 * B):
        acc = 0
        for idx in range(L):
            acc = (acc + weights[idx] * pw[idx]) % p
            pw[idx] = (pw[idx] * roots[idx]) % p
        if acc != seq[t]:
            res = (False, {})
            if cache is not None:
                cache[key] = res
            return res

    res = (True, hist)
    if cache is not None:
        cache[key] = res
    return res


# ---------------------------------------------------------------------------
# 4. Exact Head Arithmetic (BOTH Softmax Semantics, Zero Floats)
# ---------------------------------------------------------------------------

class HeadSpec:
    """Grid and score parameters certifying BOTH fixed-grid and real-softmax heads."""

    def __init__(
        self,
        n: int,
        p_mod: int,
        q_max: int,
        m_mod: int,
        wide: bool = False,
        coord_bound_override: int | None = None,
    ):
        assert n >= 1 and p_mod >= 2 and q_max >= 1 and m_mod >= 1
        self.n = n
        self.p_mod = p_mod
        self.q_max = q_max
        self.m_mod = m_mod
        self.v_max = p_mod - 1
        self.L = (4 * n * n * p_mod + 1).bit_length()
        self.R = 1 << self.L
        self.C = (192 if wide else 4) * self.L
        self.S = 1 << self.C
        self.wide = wide
        # Exact worst-case integer coordinate across all Q, K, V projections:
        #   - Payloads V: [0, P-1]
        #   - 5-dim req+own Q/K on keys in [0, q_max-1]: <= 6*C*q_max^4 + C
        #   - 3-dim equality-copy Q/K on labels x in [0, M-1]:
        #       Q(x) = (-C, 2*C*x, -C*x^2), K(x) = (x^2, x, 1)
        #       max abs = max(C, 2*C*(M-1), C*(M-1)^2)
        self.copy_coord_bound = max(
            self.C,
            2 * self.C * (m_mod - 1),
            self.C * ((m_mod - 1) ** 2),
        )
        default_bound = max(
            p_mod - 1,
            6 * self.C * (q_max ** 4) + self.C,
            self.copy_coord_bound,
        )
        self.coord_bound = default_bound if coord_bound_override is None else coord_bound_override
        # Exact integer certification of rounding margin and unselected annihilation:
        assert 4 * n * n * p_mod < self.S
        # e > 271/100 => (2/e)^C < (200/271)^C < 1, checked directly via ints for compact
        # (and trivially monotone for all C >= 1 since 200 < 271).
        assert 200 < 271 and self.C >= 1

    def check_qk_bound(self, qv: tuple[int, ...], kv: tuple[int, ...]) -> None:
        """Enforce self.coord_bound on every Q and K coordinate."""
        bound = self.coord_bound
        for val in qv:
            assert abs(val) <= bound, f"Q coordinate {val} exceeds coord_bound {bound}"
        for val in kv:
            assert abs(val) <= bound, f"K coordinate {val} exceeds coord_bound {bound}"

    def channel_ticks(self, c: int, total: int, total_out: int) -> tuple[int, int, int]:
        """Compute raw head output ticks (fix_ticks, lo_ticks, hi_ticks) under BOTH semantics."""
        assert 1 <= c <= self.n
        assert 0 <= total <= c * self.v_max
        m_out = self.n - c
        assert 0 <= total_out <= m_out * self.v_max
        S = self.S
        # 1. Fixed-grid softmax (PosFree.fixed): e_j = 1 on selected, 0 on unselected
        fix_ticks = (S // c) * total
        # 2. Output-rounded real softmax (PosFree.outputGrid) outward bounds using 0 < exp(s_j) <= 1/S
        lo_ticks = (total * S * S) // (c * S + m_out)
        hi_ticks = (total * S + total_out) // c
        assert lo_ticks <= hi_ticks
        return fix_ticks, lo_ticks, hi_ticks

    def decode_sum(self, ticks: tuple[int, int, int], c: int) -> int:
        """Pure post-layer act decoder: recover selected sum from raw ticks and act-known count c."""
        assert 1 <= c <= self.n
        fix_ticks, lo_ticks, hi_ticks = ticks
        assert lo_ticks <= hi_ticks
        S = self.S
        z_fix = nearest(c * fix_ticks, S)
        z_lo = nearest(c * lo_ticks, S)
        z_hi = nearest(c * hi_ticks, S)
        assert z_fix == z_lo == z_hi
        return z_fix

    def decode_constant(self, ticks: tuple[int, int, int]) -> int:
        """Pure post-layer act decoder for equality-copy heads: recover constant integer
        on selected set via nearest(ticks, S) WITHOUT knowing selected multiplicity c."""
        fix_ticks, lo_ticks, hi_ticks = ticks
        assert lo_ticks <= hi_ticks
        S = self.S
        z_fix = nearest(fix_ticks, S)
        z_lo = nearest(lo_ticks, S)
        z_hi = nearest(hi_ticks, S)
        assert z_fix == z_lo == z_hi
        return z_fix

    def uniform_or_ticks(self, total: int) -> tuple[int, int, int]:
        """Compute raw head ticks for uniform OR (c = N, binary payload)."""
        assert 0 <= total <= self.n
        S = self.S
        c = self.n
        fix_ticks = (S // c) * total
        real_ticks = (total * S) // c
        return fix_ticks, real_ticks, real_ticks

    def decode_uniform_or(self, ticks: tuple[int, int, int]) -> bool:
        """Pure post-layer act decoder for uniform OR using ONLY permitted external constant N."""
        fix_ticks, lo_ticks, hi_ticks = ticks
        assert lo_ticks <= hi_ticks
        S = self.S
        c = self.n
        ok_fix = (2 * c * fix_ticks) > S
        ok_lo = (2 * c * lo_ticks) > S
        ok_hi = (2 * c * hi_ticks) > S
        assert ok_fix == ok_lo == ok_hi
        return ok_fix

    def check_channel(self, c: int, total: int, total_out: int) -> tuple[int, int, int]:
        """Verify BOTH fixed-grid and output-rounded real softmax recover exact total."""
        ticks = self.channel_ticks(c, total, total_out)
        assert self.decode_sum(ticks, c) == total
        return ticks

    def check_constant_channel(self, c: int, val: int, total_out: int) -> tuple[int, int, int]:
        """Verify BOTH softmax semantics recover constant selected integer `val` without knowing c."""
        assert 0 <= val <= self.v_max
        ticks = self.channel_ticks(c, c * val, total_out)
        assert self.decode_constant(ticks) == val
        return ticks

    def check_uniform_or(self, total: int) -> bool:
        """Verify uniform OR (c = N, binary payload) under BOTH softmax semantics."""
        ticks = self.uniform_or_ticks(total)
        res = self.decode_uniform_or(ticks)
        assert res == (total > 0)
        return res


def qk_own(own: int, key: int, C: int) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
    """3-dim Q(own) and K(key) with Q . K = -C * (own - key)^2."""
    Q = (-C, 2 * C * own, -C * own * own)
    K = (key * key, key, 1)
    return Q, K


def qk_req_own(req: int, own: int, key: int, C: int) -> tuple[tuple[int, int, int, int, int], tuple[int, int, int, int, int]]:
    """5-dim Q(req, own) and K(key) with Q . K = -C * (req - key)^2 * (own - key)^2."""
    Q = (
        -C,
        2 * C * (req + own),
        -C * (req * req + 4 * req * own + own * own),
        2 * C * req * own * (req + own),
        -C * req * req * own * own,
    )
    k2 = key * key
    K = (k2 * k2, k2 * key, k2, key, 1)
    return Q, K


def direct_head_ticks(
    spec: HeadSpec,
    Q_rows: list[tuple[int, ...]],
    K_rows: list[tuple[int, ...]],
    payloads: list[list[int]],
    width: int,
    stats: Counter,
) -> list[list[tuple[int, int, int]]]:
    """Literal N x N quadratic score matrix evaluation under BOTH softmax semantics.

    Returns ONLY raw per-row head output ticks (fix_ticks, lo_ticks, hi_ticks)
    across all N query rows and `width` columns — zero side-channel counts or
    pre-decoded sums are returned to post-layer `act`.
    """
    n = spec.n
    assert len(Q_rows) == n and len(K_rows) == n and len(payloads) == n
    C = spec.C
    S = spec.S
    bound = spec.coord_bound
    for qv in Q_rows:
        assert all(abs(x) <= bound for x in qv), f"Q exceeds coord_bound {bound}: {qv}"
    for kv in K_rows:
        assert all(abs(x) <= bound for x in kv), f"K exceeds coord_bound {bound}: {kv}"

    ticks_out: list[list[tuple[int, int, int]]] = []

    for i in range(n):
        qi = Q_rows[i]
        sel_rows: list[int] = []
        unsel_rows: list[tuple[int, int]] = []
        # Literal O(N) dot products for row i (O(N^2) across all i)
        for j in range(n):
            kj = K_rows[j]
            score = sum(a * b for a, b in zip(qi, kj))
            assert abs(score) <= bound, f"Score {score} exceeds coord_bound {bound}"
            stats["direct_score_entries"] += 1
            if score == 0:
                sel_rows.append(j)
            else:
                assert score <= -C, f"invalid nonzero score {score} > -{C}"
                unsel_rows.append((j, score))

        c = len(sel_rows)
        assert c >= 1, "Empty selected set in head!"

        # 1. Fixed-grid softmax (PosFree.fixed): e_j = floor(S * exp(s_j)) / S.
        #    s_j == 0 => E_j = S; s_j <= -C => S * exp(s_j) < (200/271)^C < 1 => E_j = 0.
        Z = c * S
        w_sel = (S * S) // Z  # = S // c
        assert w_sel == S // c

        # 2. Output-rounded real softmax (PosFree.outputGrid) outward integer bounds
        #    using 0 < S * exp(s_j) <= 2^{C + s_j} <= 1 on every unselected row.
        m_out = len(unsel_rows)
        row_ticks: list[tuple[int, int, int]] = []
        for d in range(width):
            tot_sel = 0
            fix_ticks = 0
            for j in sel_rows:
                vj = payloads[j][d]
                assert 0 <= vj <= spec.v_max
                tot_sel += vj
                fix_ticks += w_sel * vj
            tot_out = 0
            for j, _sc in unsel_rows:
                vj = payloads[j][d]
                assert 0 <= vj <= spec.v_max
                tot_out += vj
            lo_ticks = (tot_sel * S * S) // (c * S + m_out)
            hi_ticks = (tot_sel * S + tot_out) // c
            assert lo_ticks <= hi_ticks
            row_ticks.append((fix_ticks, lo_ticks, hi_ticks))
            stats["direct_channels"] += 1

        ticks_out.append(row_ticks)

    return ticks_out


class CompressedHeadLayer:
    """Exact integer head simulator (compressed equalities + optional direct N x N).

    Every method returns ONLY raw head output ticks (fix_ticks, lo_ticks, hi_ticks)
    so post-layer `act` performs all decoding from explicit head outputs and
    permitted external constants without hidden local retention.
    """

    def __init__(self, spec: HeadSpec, direct: bool = False, stats: Counter | None = None):
        self.spec = spec
        self.direct = direct
        self.stats = stats if stats is not None else Counter()

    def uniform_counts_ticks(self, keys: list[int], q: int) -> list[list[tuple[int, int, int]]] | list[tuple[int, int, int]]:
        """Uniform count head: returns N x q ticks (direct) or shared q ticks (compressed)."""
        n = self.spec.n
        assert len(keys) == n
        counts = [0] * q
        for k in keys:
            assert 0 <= k < q
            counts[k] += 1
        if self.direct:
            Q = [(0,)] * n
            K = [(0,)] * n
            payloads = [[1 if keys[j] == r else 0 for r in range(q)] for j in range(n)]
            return direct_head_ticks(self.spec, Q, K, payloads, q, self.stats)
        out = [self.spec.channel_ticks(n, counts[r], 0) for r in range(q)]
        self.stats["compressed_channels"] += q
        self.stats["compressed_queries"] += 1
        return out

    def uniform_or_ticks(self, bits: list[int]) -> list[list[tuple[int, int, int]]] | tuple[int, int, int]:
        """Uniform OR head: returns N x 1 ticks (direct) or shared tick triple (compressed)."""
        n = self.spec.n
        assert len(bits) == n
        tot = sum(bits)
        if self.direct:
            Q = [(0,)] * n
            K = [(0,)] * n
            payloads = [[b] for b in bits]
            return direct_head_ticks(self.spec, Q, K, payloads, 1, self.stats)
        self.stats["compressed_channels"] += 1
        self.stats["compressed_queries"] += 1
        return self.spec.uniform_or_ticks(tot)

    def own_head_ticks(
        self,
        keys: list[int],
        payloads: list[list[int]],
        width: int,
    ) -> list[list[tuple[int, int, int]]]:
        """Direct N x N 3-dim own-key equality head (-C*(key_i - key_j)^2)."""
        assert self.direct
        n = self.spec.n
        C = self.spec.C
        Q_own = [qk_own(keys[i], 0, C)[0] for i in range(n)]
        K_own = [qk_own(0, keys[j], C)[1] for j in range(n)]
        return direct_head_ticks(self.spec, Q_own, K_own, payloads, width, self.stats)

    def req_own_head_ticks(
        self,
        keys: list[int],
        payloads: list[list[int]],
        reqs: list[int],
        owns: list[int],
        width: int,
    ) -> list[list[tuple[int, int, int]]]:
        """Direct N x N 5-dim requested+own head (-C*(req_i - key_j)^2*(own_i - key_j)^2)."""
        assert self.direct
        n = self.spec.n
        C = self.spec.C
        for i in range(n):
            assert owns[i] == keys[i], "own must equal row's own key"
        Q_uni = [qk_req_own(reqs[i], owns[i], 0, C)[0] for i in range(n)]
        K_uni = [qk_req_own(0, 0, keys[j], C)[1] for j in range(n)]
        return direct_head_ticks(self.spec, Q_uni, K_uni, payloads, width, self.stats)

    def copy_head_ticks(
        self,
        labels: list[int],
        payloads: list[list[int]],
        width: int,
    ) -> list[list[tuple[int, int, int]]]:
        """Equality-copy head (-C*(label_i - label_j)^2) carrying per-row integer state.

        Position-free invariant: identical labels must carry identical payloads.
        Enforces HeadSpec.coord_bound on Q(label), K(label) in BOTH direct and compressed
        modes, and returns ONLY raw head output ticks (decoded via nearest(ticks, S) in act).
        """
        n = self.spec.n
        C = self.spec.C
        assert len(labels) == len(payloads) == n
        by_label: dict[int, list[int]] = {}
        counts_by_label: Counter[int] = Counter()
        for j in range(n):
            lbl = labels[j]
            pj = payloads[j]
            assert 0 <= lbl < self.spec.m_mod
            assert len(pj) == width
            for v in pj:
                assert 0 <= v <= self.spec.v_max
            if lbl in by_label:
                assert by_label[lbl] == pj, f"Position-free violation in copy head on label {lbl}"
            else:
                by_label[lbl] = pj
            counts_by_label[lbl] += 1

        if self.direct:
            Q_cp = [qk_own(labels[i], 0, C)[0] for i in range(n)]
            K_cp = [qk_own(0, labels[j], C)[1] for j in range(n)]
            self.stats["copy_heads_direct"] += 1
            return direct_head_ticks(self.spec, Q_cp, K_cp, payloads, width, self.stats)

        total_all = [0] * width
        for lbl, mult in counts_by_label.items():
            qv, kv = qk_own(lbl, lbl, C)
            self.spec.check_qk_bound(qv, kv)
            pl = by_label[lbl]
            for d in range(width):
                total_all[d] += mult * pl[d]

        ticks_by_label: dict[int, list[tuple[int, int, int]]] = {}
        for lbl in sorted(counts_by_label):
            c_lbl = counts_by_label[lbl]
            pl = by_label[lbl]
            ticks_by_label[lbl] = [
                self.spec.channel_ticks(c_lbl, c_lbl * pl[d], total_all[d] - c_lbl * pl[d])
                for d in range(width)
            ]
            self.stats["compressed_queries"] += 1
            self.stats["compressed_channels"] += width
        self.stats["copy_heads_compressed"] += 1
        return [ticks_by_label[labels[i]] for i in range(n)]


# ---------------------------------------------------------------------------
# 5. Full Two-Pass Position-Free Protocol (Zero Hidden Local Retention)
# ---------------------------------------------------------------------------

def local_match_bits(
    hist_a: dict[int, int],
    hist_u: dict[int, int],
    hist_v: dict[int, int],
    w: int,
    m_mod: int,
    B: int,
    strict: bool,
) -> list[int]:
    """Compute B match bits indexed by sorted position in hist_a for target sum w*M."""
    bits = [0] * B
    if not hist_a or not hist_u or not hist_v:
        return bits
    target_sum = w * m_mod
    xs_a = sorted(hist_a.keys())
    assert len(xs_a) <= B
    for pos, x in enumerate(xs_a):
        found = False
        for y, ny in hist_u.items():
            z = target_sum - x - y
            nz = hist_v.get(z)
            if nz is None:
                continue
            if not strict:
                found = True
                break
            avail_y = ny - (1 if y == x else 0)
            avail_z = nz - (1 if z == x else 0) - (1 if z == y else 0)
            if avail_y > 0 and avail_z > 0:
                found = True
                break
        if found:
            bits[pos] = 1
    return bits


@dataclass
class TrialDiag:
    q: int
    s: int
    max_bin_distinct: int
    any_veto: bool
    committed_rows: int
    fully_covered_rows: int


@dataclass
class ProtocolResult:
    committed: list[bool]
    answers: list[bool | None]
    trials: list[TrialDiag]
    stats: Counter = field(default_factory=Counter)


def _act1_trial(
    x_l1: list[int],
    l1_head_out: dict,
    *,
    n: int,
    m_mod: int,
    P_use: int,
    B_use: int,
    q: int,
    ah: int,
    bh: int,
    g_draws: list[tuple[int, int]],
    wc_pairs: list[tuple[int, int]],
    strict: bool,
    spec: HeadSpec,
    direct: bool,
    check_heads: bool,
    mcache: dict,
    stats: Counter,
) -> dict:
    """Lexically isolated Layer-1 post-attention local map `act_1` for one (q, s) trial.

    Receives ONLY `x_l1` (decoded from L1 copy head via nearest(ticks, S)), raw L1
    head outputs for (q, s), and permitted external constants (N, M, P, B, q, coins,
    policy, spec). Zero access to pre-L1 `xs`, `h_keys`, or `jobs_by_t`.
    """
    tw = {w: target_hash_offset(w, m_mod, q, ah, bh, P_use) for (w, _c) in wc_pairs}
    h_l1 = [hash_bin(xi, q, ah, bh, P_use) for xi in x_l1]
    jobs_l1 = [[assign_job(xi, q, ap, bp, P_use) for xi in x_l1] for (ap, bp) in g_draws]

    def decode_moments_vec(raw_vec: list[int], cnt: int) -> tuple[bool, dict[int, int]]:
        mom_mod = [v % P_use for v in raw_vec]
        return decode_histogram_from_moments(
            mom_mod, cnt, B_use, P_use, m_mod, n, cache=mcache, stats=stats
        )

    payload_width = B_use + q
    if direct:
        bc_ticks = l1_head_out["bin_count_ticks"]
        own_ticks = l1_head_out["own_ticks"]
        req_ticks_by_t = l1_head_out["req_ticks_by_t"]

        # Each row decodes bin_counts using ONLY permitted external constant N
        bin_counts_rows = [
            [spec.decode_sum(bc_ticks[i][r], n) for r in range(q)]
            for i in range(n)
        ]
        # Decode own-bin moments using bin_counts_rows[i][h_l1[i]]
        own_sums = [
            [spec.decode_sum(own_ticks[i][col], bin_counts_rows[i][h_l1[i]]) for col in range(2 * B_use)]
            for i in range(n)
        ]

        veto_bits = [0] * n
        slot_l1 = [0] * n  # harmless default 0 on locally vetoed rows
        for i in range(n):
            r = h_l1[i]
            ok, hist = decode_moments_vec(own_sums[i], bin_counts_rows[i][r])
            if (not ok) or (x_l1[i] not in hist):
                veto_bits[i] = 1
                slot_l1[i] = 0
            else:
                slot_l1[i] = sorted(hist.keys()).index(x_l1[i])

        # Decode every requested+own L1 head and build literal per-row L2 payloads & routes
        worker_payloads_by_t_wc: list[dict[tuple[int, int], list[list[int]]]] = []
        routes_by_t_wc: list[dict[tuple[int, int], list[int]]] = []
        for t, jobs_t in enumerate(jobs_l1):
            req_t = req_ticks_by_t[t]

            def decode_req_head(name: str, reqs: list[int]) -> list[list[int]]:
                uni_ticks = req_t[name]
                out_vecs: list[list[int]] = []
                for i in range(n):
                    r_req = reqs[i]
                    o_own = h_l1[i]
                    bc_i = bin_counts_rows[i]
                    if r_req == o_own:
                        stats["req_eq_own_queries"] += 1
                        # Verify union ticks also decode cleanly to own sum
                        u_sum = [spec.decode_sum(uni_ticks[i][col], bc_i[o_own]) for col in range(2 * B_use)]
                        assert u_sum == own_sums[i]
                        out_vecs.append(own_sums[i])
                    else:
                        if bc_i[r_req] == 0:
                            stats["empty_req_queries"] += 1
                        cu = bc_i[r_req] + bc_i[o_own]
                        u_sum = [spec.decode_sum(uni_ticks[i][col], cu) for col in range(2 * B_use)]
                        out_vecs.append([u - w_val for u, w_val in zip(u_sum, own_sums[i])])
                return out_vecs

            reqs_u = [u for (u, _v) in jobs_t]
            reqs_v = [v for (_u, v) in jobs_t]
            u_vecs = decode_req_head("u", reqs_u)
            v_vecs = decode_req_head("v", reqs_v)

            pay_map: dict[tuple[int, int], list[list[int]]] = {}
            rt_map: dict[tuple[int, int], list[int]] = {}
            for (w, c) in wc_pairs:
                routes = [(tw[w] - c - u - v) % q for (u, v) in jobs_t]
                a_vecs = decode_req_head(f"a_{w}_{c}", routes)
                w_pays: list[list[int]] = []
                for j in range(n):
                    u, v = jobs_t[j]
                    a_bin = routes[j]
                    bc_j = bin_counts_rows[j]
                    ok_u, hu = decode_moments_vec(u_vecs[j], bc_j[u])
                    ok_v, hv = decode_moments_vec(v_vecs[j], bc_j[v])
                    ok_a, ha = decode_moments_vec(a_vecs[j], bc_j[a_bin])
                    if ok_u and ok_v and ok_a:
                        mb = local_match_bits(ha, hu, hv, w, m_mod, B_use, strict)
                        cb = [1 if u_idx == u else 0 for u_idx in range(q)]
                        w_pays.append(mb + cb)
                    else:
                        w_pays.append([0] * payload_width)
                pay_map[(w, c)] = w_pays
                rt_map[(w, c)] = routes
            worker_payloads_by_t_wc.append(pay_map)
            routes_by_t_wc.append(rt_map)

        return {
            "veto_bits": veto_bits,
            "slot_l1": slot_l1,
            "h_l1": h_l1,
            "jobs_l1": jobs_l1,
            "worker_payloads_by_t_wc": worker_payloads_by_t_wc,
            "routes_by_t_wc": routes_by_t_wc,
        }

    # Compressed exact head mode (check_heads=True) or analytical logical stress mode (check_heads=False)
    if check_heads:
        bin_counts = [spec.decode_sum(t_r, n) for t_r in l1_head_out["bin_count_ticks"]]
        own_ticks_by_bin = l1_head_out["own_ticks_by_bin"]
        uni_ticks_by_pair = l1_head_out["uni_ticks_by_pair"]

        own_sums_by_bin: dict[int, list[int]] = {}
        for o in sorted(set(h_l1)):
            co = bin_counts[o]
            own_sums_by_bin[o] = [spec.decode_sum(own_ticks_by_bin[o][col], co) for col in range(2 * B_use)]

        decoded_bin_by_r: dict[int, tuple[bool, dict[int, int]]] = {}
        for o, vec in own_sums_by_bin.items():
            decoded_bin_by_r[o] = decode_moments_vec(vec, bin_counts[o])

        # Decode every active (req, own) pair strictly from head ticks + bin_counts
        req_own_pairs: set[tuple[int, int]] = set()
        for jobs_t in jobs_l1:
            for i, (u, v) in enumerate(jobs_t):
                o = h_l1[i]
                req_own_pairs.add((u, o))
                req_own_pairs.add((v, o))
                for (w, c) in wc_pairs:
                    req_own_pairs.add(((tw[w] - c - u - v) % q, o))
        req_vecs_by_r: dict[int, list[int]] = dict(own_sums_by_bin)
        for r_req, o_own in sorted(req_own_pairs):
            if r_req == o_own:
                stats["req_eq_own_queries"] += 1
                vec_r = own_sums_by_bin[o_own]
            else:
                if bin_counts[r_req] == 0:
                    stats["empty_req_queries"] += 1
                cu = bin_counts[r_req] + bin_counts[o_own]
                u_ticks = uni_ticks_by_pair[(r_req, o_own)]
                go = own_sums_by_bin[o_own]
                vec_r = [spec.decode_sum(u_ticks[col], cu) - go[col] for col in range(2 * B_use)]
            if r_req in req_vecs_by_r:
                assert req_vecs_by_r[r_req] == vec_r
            else:
                req_vecs_by_r[r_req] = vec_r
                decoded_bin_by_r[r_req] = decode_moments_vec(vec_r, bin_counts[r_req])
    else:
        # Analytical logical stress path (ordinary head ticks skipped; decoder & copy heads still exact)
        bin_counts = l1_head_out["bin_counts"]
        raw_bin_sums = l1_head_out["raw_bin_sums"]
        decoded_bin_by_r = {r: decode_moments_vec(raw_bin_sums[r], bin_counts[r]) for r in range(q)}

    veto_bits = [0] * n
    slot_l1 = [0] * n
    for i in range(n):
        ok, hist = decoded_bin_by_r[h_l1[i]]
        if (not ok) or (x_l1[i] not in hist):
            veto_bits[i] = 1
            slot_l1[i] = 0
        else:
            slot_l1[i] = sorted(hist.keys()).index(x_l1[i])

    # Pure local worker matching cache strictly from decoded L1 bin histograms
    worker_msg_cache: dict[tuple[int, int, int, int], list[int]] = {}
    for jobs_t in jobs_l1:
        for (u, v) in set(jobs_t):
            for (w, c) in wc_pairs:
                cache_k = (u, v, w, c)
                if cache_k in worker_msg_cache:
                    continue
                a_bin = (tw[w] - c - u - v) % q
                ok_u, hu = decoded_bin_by_r[u]
                ok_v, hv = decoded_bin_by_r[v]
                ok_a, ha = decoded_bin_by_r[a_bin]
                if ok_u and ok_v and ok_a:
                    mb = local_match_bits(ha, hu, hv, w, m_mod, B_use, strict)
                    cb = [1 if u_idx == u else 0 for u_idx in range(q)]
                    worker_msg_cache[cache_k] = mb + cb
                else:
                    worker_msg_cache[cache_k] = [0] * payload_width

    return {
        "veto_bits": veto_bits,
        "slot_l1": slot_l1,
        "h_l1": h_l1,
        "jobs_l1": jobs_l1,
        "worker_msg_cache": worker_msg_cache,
    }


def _act2_trial(
    x_l2: list[int],
    slot_l2: list[int],
    l2_head_out: dict,
    *,
    n: int,
    m_mod: int,
    P_use: int,
    B_use: int,
    q: int,
    ah: int,
    bh: int,
    g_draws: list[tuple[int, int]],
    wc_pairs: list[tuple[int, int]],
    disable_veto: bool,
    disable_coverage: bool,
    spec: HeadSpec,
    direct: bool,
    check_heads: bool,
    stats: Counter,
) -> tuple[bool, int, int, list[bool | None]]:
    """Lexically isolated Layer-2 post-attention map `act_2` / `read` for one (q, s) trial.

    Receives ONLY `x_l2` and `slot_l2` (decoded from L2 copy head via nearest(ticks, S)),
    raw L2 head outputs for (q, s), and permitted external constants. Zero access to
    pre-L1 `xs` or pre-L2 `x_l1`, `slot_l1`, `h_l1`, `jobs_l1`, `routes`.
    """
    tw = {w: target_hash_offset(w, m_mod, q, ah, bh, P_use) for (w, _c) in wc_pairs}
    h_l2 = [hash_bin(xi, q, ah, bh, P_use) for xi in x_l2]
    jobs_l2 = [[assign_job(xi, q, ap, bp, P_use) for xi in x_l2] for (ap, bp) in g_draws]

    payload_width = B_use + q
    row_hit = [False] * n
    row_cov_mask = [{wc: 0 for wc in wc_pairs} for _ in range(n)]
    full_u_mask = (1 << q) - 1

    if direct:
        veto_ticks = l2_head_out["veto_ticks"]
        any_veto_rows = [spec.decode_uniform_or(veto_ticks[i][0]) for i in range(n)]
        assert all(v == any_veto_rows[0] for v in any_veto_rows)
        any_veto = any_veto_rows[0]

        for t, jobs_t in enumerate(jobs_l2):
            for (w, c) in wc_pairs:
                wc = (w, c)
                entry = l2_head_out["route_heads"][(t, w, c)]
                rc_ticks = entry["route_count_ticks"]
                own_ticks = entry["own_ticks"]
                uni_ticks = entry["uni_ticks"]

                for i in range(n):
                    u_i, v_i = jobs_t[i]
                    own_r = (tw[w] - c - u_i - v_i) % q
                    req_r = h_l2[i]
                    rc_i = [spec.decode_sum(rc_ticks[i][r], n) for r in range(q)]
                    own_sum = [spec.decode_sum(own_ticks[i][col], rc_i[own_r]) for col in range(payload_width)]
                    if req_r == own_r:
                        stats["req_eq_own_queries"] += 1
                        uni_sum = [spec.decode_sum(uni_ticks[i][col], rc_i[own_r]) for col in range(payload_width)]
                        assert uni_sum == own_sum
                        recv_i = own_sum
                    else:
                        if rc_i[req_r] == 0:
                            stats["empty_req_queries"] += 1
                        cu = rc_i[req_r] + rc_i[own_r]
                        uni_sum = [spec.decode_sum(uni_ticks[i][col], cu) for col in range(payload_width)]
                        recv_i = [u_val - o_val for u_val, o_val in zip(uni_sum, own_sum)]

                    if recv_i[slot_l2[i]] > 0:
                        row_hit[i] = True
                    mask = 0
                    for u_idx in range(q):
                        if recv_i[B_use + u_idx] > 0:
                            mask |= 1 << u_idx
                    row_cov_mask[i][wc] |= mask
    elif check_heads:
        decode_sum = spec.decode_sum
        any_veto = spec.decode_uniform_or(l2_head_out["veto_ticks"])
        for t, jobs_t in enumerate(jobs_l2):
            for (w, c) in wc_pairs:
                wc = (w, c)
                entry = l2_head_out["route_heads"][(t, w, c)]
                route_counts = [decode_sum(t_r, n) for t_r in entry["route_count_ticks"]]
                tw_c = tw[w] - c
                own_r_vec = [(tw_c - u - v) % q for (u, v) in jobs_t]

                own_decoded: dict[int, list[int]] = {}
                for o in sorted(set(own_r_vec)):
                    co = route_counts[o]
                    z_tick, nz_ticks = entry["own_ticks_by_o"][o]
                    if z_tick is not None:
                        assert decode_sum(z_tick, co) == 0
                    vec = [0] * payload_width
                    for col, tk in nz_ticks:
                        vec[col] = decode_sum(tk, co)
                    own_decoded[o] = vec

                pair_decoded: dict[tuple[int, int], list[int]] = {}
                for r_req, o_own in sorted(set(zip(h_l2, own_r_vec))):
                    if r_req == o_own:
                        stats["req_eq_own_queries"] += 1
                        pair_decoded[(r_req, o_own)] = own_decoded[o_own]
                    else:
                        if route_counts[r_req] == 0:
                            stats["empty_req_queries"] += 1
                        cu = route_counts[r_req] + route_counts[o_own]
                        z_tick, nz_ticks = entry["uni_ticks_by_pair"][(r_req, o_own)]
                        if z_tick is not None:
                            assert decode_sum(z_tick, cu) == 0
                        go = own_decoded[o_own]
                        vec = [0] * payload_width
                        for col, tk in nz_ticks:
                            vec[col] = decode_sum(tk, cu) - go[col]
                        pair_decoded[(r_req, o_own)] = vec

                pair_cov_mask: dict[tuple[int, int], int] = {}
                for ro, vec in pair_decoded.items():
                    m_bits = 0
                    for u_idx in range(q):
                        if vec[B_use + u_idx] > 0:
                            m_bits |= 1 << u_idx
                    pair_cov_mask[ro] = m_bits

                for i in range(n):
                    ro = (h_l2[i], own_r_vec[i])
                    if pair_decoded[ro][slot_l2[i]] > 0:
                        row_hit[i] = True
                    row_cov_mask[i][wc] |= pair_cov_mask[ro]
    else:
        # Analytical logical stress path (ordinary head ticks skipped; x_l2 & slot_l2 still from copy_2)
        any_veto = l2_head_out["any_veto"]
        for t in range(len(jobs_l2)):
            for (w, c) in wc_pairs:
                wc = (w, c)
                route_sums = l2_head_out["route_sums"][(t, w, c)]
                bin_cov_mask = [0] * q
                for r_req in range(q):
                    rs = route_sums[r_req]
                    m_bits = 0
                    for u_idx in range(q):
                        if rs[B_use + u_idx] > 0:
                            m_bits |= 1 << u_idx
                    bin_cov_mask[r_req] = m_bits
                for i in range(n):
                    r_req = h_l2[i]
                    if route_sums[r_req][slot_l2[i]] > 0:
                        row_hit[i] = True
                    row_cov_mask[i][wc] |= bin_cov_mask[r_req]

    full_cov_rows = 0
    comm_rows = 0
    row_commits: list[bool | None] = [None] * n
    for i in range(n):
        full_cov = all(row_cov_mask[i][wc] == full_u_mask for wc in wc_pairs)
        if full_cov:
            full_cov_rows += 1
        veto_ok = disable_veto or (not any_veto)
        cov_ok = disable_coverage or full_cov
        if veto_ok and cov_ok:
            comm_rows += 1
            row_commits[i] = row_hit[i]

    return any_veto, comm_rows, full_cov_rows, row_commits


def run_two_pass(
    xs: list[int],
    m_mod: int,
    policy: str,
    scales: list[int],
    h_draws: list[tuple[int, int]],
    g_draws: list[tuple[int, int]],
    *,
    B: int | None = None,
    P: int | None = None,
    direct: bool = False,
    wide: bool = False,
    disable_veto: bool = False,
    disable_coverage: bool = False,
    allowed_w: tuple[int, ...] = (0, 1, 2),
    allowed_c: tuple[int, ...] = (0, 1, 2),
    check_heads: bool = True,
    moment_cache: dict | None = None,
    coord_bound_override: int | None = None,
) -> ProtocolResult:
    """Execute the full two-pass position-free Boolean Match3 protocol.

    Strictly respects work/PosFree.lean (no residual connections):
    L1: copy_1 (-C*(x_i-x_j)^2 carrying x) + per-(q,s) uniform bin counts +
        own-bin moments + empty-safe requested+own moments for u, v, and a_{w,c}.
    act_1: lexically isolated from pre-L1 state; recovers x_l1 via nearest(ticks, S),
        decodes L1 heads using only L1 head outputs and permitted constants,
        runs genuine moment decoder, computes veto bits, carried slots (0 on vetoed
        rows), and L2 worker payloads/routes.
    L2: copy_2 (-C*(x_i-x_j)^2 carrying x plus one slot per (q,s)) + per-(q,s)
        uniform OR veto + per-(q,s,t,w,c) uniform route counts, own-route payload,
        and requested+own route payload.
    act_2 / read: lexically isolated from pre-L2 state; recovers x_l2 and slot_l2
        via nearest(ticks, S), decodes L2 heads using only L2 head outputs and
        permitted constants, and commits iff (not any_veto) and full coverage.
    """
    assert policy in ("reuse", "strict")
    strict = (policy == "strict")
    n = len(xs)
    assert n >= 1 and all(0 <= x < m_mod for x in xs)
    P_use = public_prime(n, m_mod) if P is None else P
    B_use = bin_cap_B(n) if B is None else B
    q_max = max(scales)
    stats = Counter()
    mcache = {} if moment_cache is None else moment_cache

    spec = HeadSpec(
        n, P_use, q_max, m_mod, wide=wide, coord_bound_override=coord_bound_override
    )
    l1_layer = CompressedHeadLayer(spec, direct=direct, stats=stats)
    l2_layer = CompressedHeadLayer(spec, direct=direct, stats=stats)

    # ---- PRE-L1 EMBEDDING X^(0) = embed(x) ----
    l1_payloads = []
    for x in xs:
        xp = x % P_use
        row_pw = [0] * (2 * B_use)
        cur = 1 % P_use
        for t in range(2 * B_use):
            row_pw[t] = cur
            cur = (cur * xp) % P_use
        l1_payloads.append(row_pw)

    wc_pairs = [(w, c) for w in allowed_w for c in allowed_c]
    trial_order = [(q, s) for q in scales for s in range(len(h_draws))]

    # ---- LAYER 1 ----
    # (1.0) Equality-copy head carrying x through L1 (1 head, width 1)
    copy1_ticks = l1_layer.copy_head_ticks(xs, [[x] for x in xs], 1)
    stats["l1_heads"] += 1
    # Pure act_1 recovery of x from L1 copy head ticks (NO c, NO xs!)
    x_l1 = [spec.decode_constant(copy1_ticks[i][0]) for i in range(n)]

    # (1.1) Per-(q, s) L1 heads + lexically isolated act_1 slices
    l1_to_l2_by_qs: dict[tuple[int, int], dict] = {}
    max_bin_distinct_by_qs: dict[tuple[int, int], int] = {}

    for q in scales:
        # Enforce Q/K coordinate bounds across all possible [q]^2 own & req+own keys for this scale
        if not direct:
            for r1 in range(q):
                spec.check_qk_bound(*qk_own(r1, r1, spec.C))
                for r2 in range(q):
                    spec.check_qk_bound(*qk_req_own(r1, r2, r2, spec.C))
        jobs_pre_by_t = [
            [assign_job(x, q, ap, bp, P_use) for x in xs]
            for (ap, bp) in g_draws
        ]
        for s, (ah, bh) in enumerate(h_draws):
            h_keys_pre = [hash_bin(x, q, ah, bh, P_use) for x in xs]
            tw = {w: target_hash_offset(w, m_mod, q, ah, bh, P_use) for w in allowed_w}

            # Diagnostics: true max distinct per bin (audit only, never passed to act_1/act_2!)
            true_bins: list[set[int]] = [set() for _ in range(q)]
            for x, r in zip(xs, h_keys_pre):
                true_bins[r].add(x)
            max_bin_distinct_by_qs[(q, s)] = max(len(tb) for tb in true_bins)

            stats["l1_heads"] += 2 + (2 + len(wc_pairs)) * len(g_draws)

            if direct:
                bc_ticks = l1_layer.uniform_counts_ticks(h_keys_pre, q)
                own_ticks = l1_layer.own_head_ticks(h_keys_pre, l1_payloads, 2 * B_use)
                req_ticks_by_t: list[dict[str, list[list[tuple[int, int, int]]]]] = []
                for jobs_t in jobs_pre_by_t:
                    req_map: dict[str, list[list[tuple[int, int, int]]]] = {}
                    reqs_u = [u for (u, _v) in jobs_t]
                    reqs_v = [v for (_u, v) in jobs_t]
                    req_map["u"] = l1_layer.req_own_head_ticks(
                        h_keys_pre, l1_payloads, reqs_u, h_keys_pre, 2 * B_use
                    )
                    req_map["v"] = l1_layer.req_own_head_ticks(
                        h_keys_pre, l1_payloads, reqs_v, h_keys_pre, 2 * B_use
                    )
                    for (w, c) in wc_pairs:
                        reqs_a = [(tw[w] - c - u - v) % q for (u, v) in jobs_t]
                        req_map[f"a_{w}_{c}"] = l1_layer.req_own_head_ticks(
                            h_keys_pre, l1_payloads, reqs_a, h_keys_pre, 2 * B_use
                        )
                    req_ticks_by_t.append(req_map)
                l1_head_out = {
                    "bin_count_ticks": bc_ticks,
                    "own_ticks": own_ticks,
                    "req_ticks_by_t": req_ticks_by_t,
                }
            else:
                bin_counts_pre = [0] * q
                raw_bin_sums = [[0] * (2 * B_use) for _ in range(q)]
                total_all = [0] * (2 * B_use)
                for j, r in enumerate(h_keys_pre):
                    bin_counts_pre[r] += 1
                    rs = raw_bin_sums[r]
                    pj = l1_payloads[j]
                    for col in range(2 * B_use):
                        v = pj[col]
                        rs[col] += v
                        total_all[col] += v

                if check_heads:
                    occ_owns = sorted(set(h_keys_pre))
                    req_own_pairs: set[tuple[int, int]] = set()
                    for jobs_t in jobs_pre_by_t:
                        for i, (u, v) in enumerate(jobs_t):
                            o = h_keys_pre[i]
                            req_own_pairs.add((u, o))
                            req_own_pairs.add((v, o))
                            for (w, c) in wc_pairs:
                                req_own_pairs.add(((tw[w] - c - u - v) % q, o))

                    bc_ticks_cmp = l1_layer.uniform_counts_ticks(h_keys_pre, q)
                    own_ticks_by_bin: dict[int, list[tuple[int, int, int]]] = {}
                    for o in occ_owns:
                        co = bin_counts_pre[o]
                        go = raw_bin_sums[o]
                        own_ticks_by_bin[o] = [
                            spec.channel_ticks(co, go[col], total_all[col] - go[col])
                            for col in range(2 * B_use)
                        ]
                        stats["compressed_queries"] += 1
                        stats["compressed_channels"] += 2 * B_use

                    uni_ticks_by_pair: dict[tuple[int, int], list[tuple[int, int, int]]] = {}
                    for r_req, o_own in sorted(req_own_pairs):
                        if r_req == o_own:
                            continue
                        cu = bin_counts_pre[r_req] + bin_counts_pre[o_own]
                        gr = raw_bin_sums[r_req]
                        go = raw_bin_sums[o_own]
                        uni_ticks_by_pair[(r_req, o_own)] = [
                            spec.channel_ticks(cu, gr[col] + go[col], total_all[col] - (gr[col] + go[col]))
                            for col in range(2 * B_use)
                        ]
                        stats["compressed_queries"] += 1
                        stats["compressed_channels"] += 2 * B_use

                    l1_head_out = {
                        "bin_count_ticks": bc_ticks_cmp,
                        "own_ticks_by_bin": own_ticks_by_bin,
                        "uni_ticks_by_pair": uni_ticks_by_pair,
                    }
                else:
                    l1_head_out = {
                        "bin_counts": bin_counts_pre,
                        "raw_bin_sums": raw_bin_sums,
                    }

            l1_to_l2_by_qs[(q, s)] = _act1_trial(
                x_l1,
                l1_head_out,
                n=n,
                m_mod=m_mod,
                P_use=P_use,
                B_use=B_use,
                q=q,
                ah=ah,
                bh=bh,
                g_draws=g_draws,
                wc_pairs=wc_pairs,
                strict=strict,
                spec=spec,
                direct=direct,
                check_heads=check_heads,
                mcache=mcache,
                stats=stats,
            )

    expected_l1_heads = 1 + len(scales) * len(h_draws) * (2 + (2 + len(wc_pairs)) * len(g_draws))
    assert stats["l1_heads"] == expected_l1_heads

    # ---- LAYER 2 (reads ONLY X^(1) produced by act_1; xs is never used below!) ----
    # (2.0) Equality-copy head carrying x plus one slot per (q, s) through L2
    copy2_width = 1 + len(trial_order)
    copy2_payloads = [
        [x_l1[j]] + [l1_to_l2_by_qs[qs]["slot_l1"][j] for qs in trial_order]
        for j in range(n)
    ]
    copy2_ticks = l2_layer.copy_head_ticks(x_l1, copy2_payloads, copy2_width)
    stats["l2_heads"] += 1

    # Pure act_2 recovery of x and all carried slots from L2 copy head ticks (NO c, NO x_l1, NO slot_l1!)
    x_l2 = [spec.decode_constant(copy2_ticks[i][0]) for i in range(n)]
    slot_l2_by_qs = {
        qs: [spec.decode_constant(copy2_ticks[i][1 + idx]) for i in range(n)]
        for idx, qs in enumerate(trial_order)
    }

    # (2.1) Per-(q, s) L2 heads + lexically isolated act_2 slices
    per_row_commits: list[list[tuple[tuple[int, int], bool]]] = [[] for _ in range(n)]
    trial_diags: list[TrialDiag] = []

    for q, s in trial_order:
        ah, bh = h_draws[s]
        tw = {w: target_hash_offset(w, m_mod, q, ah, bh, P_use) for w in allowed_w}
        x1_qs = l1_to_l2_by_qs[(q, s)]
        veto_bits = x1_qs["veto_bits"]
        h_l1 = x1_qs["h_l1"]
        jobs_l1 = x1_qs["jobs_l1"]
        payload_width = B_use + q

        stats["l2_heads"] += 1 + 3 * len(wc_pairs) * len(g_draws)

        if direct:
            veto_ticks = l2_layer.uniform_or_ticks(veto_bits)
            route_heads: dict[tuple[int, int, int], dict] = {}
            for t in range(len(g_draws)):
                for (w, c) in wc_pairs:
                    routes = x1_qs["routes_by_t_wc"][t][(w, c)]
                    w_pays = x1_qs["worker_payloads_by_t_wc"][t][(w, c)]
                    rc_ticks = l2_layer.uniform_counts_ticks(routes, q)
                    own_ticks = l2_layer.own_head_ticks(routes, w_pays, payload_width)
                    uni_ticks = l2_layer.req_own_head_ticks(
                        routes, w_pays, h_l1, routes, payload_width
                    )
                    route_heads[(t, w, c)] = {
                        "route_count_ticks": rc_ticks,
                        "own_ticks": own_ticks,
                        "uni_ticks": uni_ticks,
                    }
            l2_head_out: dict = {
                "veto_ticks": veto_ticks,
                "route_heads": route_heads,
            }
        else:
            worker_msg_cache = x1_qs["worker_msg_cache"]
            if check_heads:
                channel_ticks = spec.channel_ticks
                veto_ticks_cmp = l2_layer.uniform_or_ticks(veto_bits)
                route_heads_cmp: dict[tuple[int, int, int], dict] = {}
                for t, jobs_t in enumerate(jobs_l1):
                    job_mults: Counter[tuple[int, int]] = Counter(jobs_t)
                    for (w, c) in wc_pairs:
                        tw_c = tw[w] - c
                        routes = [(tw_c - u - v) % q for (u, v) in jobs_t]
                        route_counts_pre = [0] * q
                        route_sums = [[0] * payload_width for _ in range(q)]
                        total_l2 = [0] * payload_width
                        for (u, v), mult in job_mults.items():
                            a_bin = (tw_c - u - v) % q
                            route_counts_pre[a_bin] += mult
                            msg = worker_msg_cache[(u, v, w, c)]
                            rs = route_sums[a_bin]
                            for col, bit in enumerate(msg):
                                if bit:
                                    rs[col] += mult
                                    total_l2[col] += mult

                        rc_ticks_cmp = [channel_ticks(n, route_counts_pre[r_lbl], 0) for r_lbl in range(q)]
                        stats["compressed_channels"] += q
                        stats["compressed_queries"] += 1

                        occ_r = sorted(set(routes))
                        own_ticks_by_o: dict[int, tuple[tuple[int, int, int] | None, list[tuple[int, tuple[int, int, int]]]]] = {}
                        for o in occ_r:
                            co = route_counts_pre[o]
                            go = route_sums[o]
                            z_tick = None
                            nz_ticks: list[tuple[int, tuple[int, int, int]]] = []
                            for col in range(payload_width):
                                if go[col] or total_l2[col]:
                                    nz_ticks.append((col, channel_ticks(co, go[col], total_l2[col] - go[col])))
                                elif z_tick is None:
                                    z_tick = channel_ticks(co, 0, 0)
                            own_ticks_by_o[o] = (z_tick, nz_ticks)
                            stats["compressed_queries"] += 1
                            stats["compressed_channels"] += payload_width

                        uni_ticks_by_pair: dict[tuple[int, int], tuple[tuple[int, int, int] | None, list[tuple[int, tuple[int, int, int]]]]] = {}
                        for r_req, o_own in sorted(set(zip(h_l1, routes))):
                            if r_req == o_own:
                                continue
                            cu = route_counts_pre[r_req] + route_counts_pre[o_own]
                            gr = route_sums[r_req]
                            go = route_sums[o_own]
                            z_tick = None
                            nz_ticks = []
                            for col in range(payload_width):
                                tot_u = gr[col] + go[col]
                                if tot_u or total_l2[col]:
                                    nz_ticks.append((col, channel_ticks(cu, tot_u, total_l2[col] - tot_u)))
                                elif z_tick is None:
                                    z_tick = channel_ticks(cu, 0, 0)
                            uni_ticks_by_pair[(r_req, o_own)] = (z_tick, nz_ticks)
                            stats["compressed_queries"] += 1
                            stats["compressed_channels"] += payload_width

                        route_heads_cmp[(t, w, c)] = {
                            "route_count_ticks": rc_ticks_cmp,
                            "own_ticks_by_o": own_ticks_by_o,
                            "uni_ticks_by_pair": uni_ticks_by_pair,
                        }
                l2_head_out = {
                    "veto_ticks": veto_ticks_cmp,
                    "route_heads": route_heads_cmp,
                }
            else:
                route_sums_map: dict[tuple[int, int, int], list[list[int]]] = {}
                for t, jobs_t in enumerate(jobs_l1):
                    job_mults = Counter(jobs_t)
                    for (w, c) in wc_pairs:
                        tw_c = tw[w] - c
                        route_sums = [[0] * payload_width for _ in range(q)]
                        for (u, v), mult in job_mults.items():
                            a_bin = (tw_c - u - v) % q
                            msg = worker_msg_cache[(u, v, w, c)]
                            rs = route_sums[a_bin]
                            for col, bit in enumerate(msg):
                                if bit:
                                    rs[col] += mult
                        route_sums_map[(t, w, c)] = route_sums
                l2_head_out = {
                    "any_veto": any(veto_bits),
                    "route_sums": route_sums_map,
                }

        any_veto, comm_rows, full_cov_rows, row_commits_qs = _act2_trial(
            x_l2,
            slot_l2_by_qs[(q, s)],
            l2_head_out,
            n=n,
            m_mod=m_mod,
            P_use=P_use,
            B_use=B_use,
            q=q,
            ah=ah,
            bh=bh,
            g_draws=g_draws,
            wc_pairs=wc_pairs,
            disable_veto=disable_veto,
            disable_coverage=disable_coverage,
            spec=spec,
            direct=direct,
            check_heads=check_heads,
            stats=stats,
        )
        for i in range(n):
            if row_commits_qs[i] is not None:
                per_row_commits[i].append(((q, s), row_commits_qs[i]))

        trial_diags.append(
            TrialDiag(
                q=q, s=s, max_bin_distinct=max_bin_distinct_by_qs[(q, s)],
                any_veto=any_veto, committed_rows=comm_rows,
                fully_covered_rows=full_cov_rows,
            )
        )

    expected_l2_heads = 1 + len(scales) * len(h_draws) * (1 + 3 * len(wc_pairs) * len(g_draws))
    assert stats["l2_heads"] == expected_l2_heads

    committed: list[bool] = [False] * n
    answers: list[bool | None] = [None] * n
    strict_zero_false = (not disable_veto) and (not disable_coverage) and (allowed_w == (0, 1, 2)) and (allowed_c == (0, 1, 2))
    for i in range(n):
        if per_row_commits[i]:
            committed[i] = True
            vals = {ans for (_qs, ans) in per_row_commits[i]}
            if strict_zero_false:
                assert len(vals) == 1, f"Disagreeing commits at row {i}: {per_row_commits[i]}"
            answers[i] = per_row_commits[i][0][1]

    return ProtocolResult(committed=committed, answers=answers, trials=trial_diags, stats=stats)


# ---------------------------------------------------------------------------
# 6. Deterministic Validation & Adversarial Control Suite
# ---------------------------------------------------------------------------

def draw_coins(rng: Random, p: int, r_h: int, r_g: int) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    h_draws = [(rng.randrange(1, p), rng.randrange(p)) for _ in range(r_h)]
    g_draws = [(rng.randrange(1, p), rng.randrange(p)) for _ in range(r_g)]
    return h_draws, g_draws


def assert_zero_false_commit(res: ProtocolResult, gt: list[bool], xs: list[int], require_all: bool = False) -> None:
    """Assert zero false commit and position-free invariance across equal values."""
    n = len(xs)
    by_val: dict[int, tuple[bool, bool | None]] = {}
    for i in range(n):
        st = (res.committed[i], res.answers[i])
        if xs[i] in by_val:
            assert by_val[xs[i]] == st, f"Position-free violation on value {xs[i]}"
        else:
            by_val[xs[i]] = st
        if res.committed[i]:
            assert res.answers[i] == gt[i], f"FALSE COMMIT at row {i}: got {res.answers[i]}, true {gt[i]}"
        elif require_all:
            raise AssertionError(f"Expected commit at row {i}, got ABSTAIN")


def suite_1_micro_direct(rng: Random, lines: list[str], totals: Counter) -> None:
    """Suite 1: Tiny direct N x N score matrix verification for BOTH softmax semantics."""
    micro_cases = [
        ("N=3 quartic reuse!=strict", [0, 1, 80], 81),
        ("N=4 quartic w=0,1,2+dup", [0, 0, 100, 156], 256),
        ("N=4 div3 all-equal M/3", [9, 9, 9, 9], 27),
        ("N=5 quartic mixed", [0, 10, 20, 595, 605], 625),
        ("N=6 quartic strict-sep", [0, 0, 400, 400, 496, 896], 1296),
        ("N=8 quartic multi-scale", [0, 50, 50, 3996, 2000, 2096, 1234, 2862], 4096),
    ]
    direct_entries = 0
    direct_channels = 0
    wide_checks = 0

    for label, xs, M in micro_cases:
        n = len(xs)
        P = public_prime(n, M)
        scales = dyadic_scales(n)
        # Compact draws for full quadratic N x N check (sufficient for q <= 2)
        h_draws, g_draws = draw_coins(rng, P, r_h=2, r_g=6)
        for policy in ("reuse", "strict"):
            strict = (policy == "strict")
            gt3 = oracle_n3(xs, M, strict)
            gt2 = oracle_n2(xs, M, strict)
            assert gt3 == gt2

            # Direct N x N score matrix (compact C = 4L)
            res_dir = run_two_pass(
                xs, M, policy, scales, h_draws, g_draws, P=P, direct=True, wide=False
            )
            # Compressed exact head simulator (must match direct bit-for-bit)
            res_cmp = run_two_pass(
                xs, M, policy, scales, h_draws, g_draws, P=P, direct=False, wide=False
            )
            assert res_dir.committed == res_cmp.committed
            assert res_dir.answers == res_cmp.answers
            assert_zero_false_commit(res_dir, gt3, xs, require_all=True)
            direct_entries += res_dir.stats["direct_score_entries"]
            direct_channels += res_dir.stats["direct_channels"]
            totals["micro_direct_runs"] += 1

        # Also verify wide Diversity-Scaling convention (C = 192*L, S = R^192) on N <= 5
        if n <= 5:
            h1, g1 = h_draws[:1], g_draws[:4]
            res_wide = run_two_pass(
                xs, M, "strict", scales, h1, g1, P=P, direct=True, wide=True
            )
            gt_s = oracle_n3(xs, M, True)
            assert_zero_false_commit(res_wide, gt_s, xs, require_all=True)
            direct_entries += res_wide.stats["direct_score_entries"]
            direct_channels += res_wide.stats["direct_channels"]
            wide_checks += 1

    # Literal 200-digit Decimal.exp() verification of BOTH softmax semantics on a
    # concrete N=4, M=256 empty-safe L1 head (including empty requested bin & nonzero tails).
    xs_dec = [0, 0, 100, 156]
    M_dec = 256
    P_dec = public_prime(4, M_dec)
    spec_dec = HeadSpec(4, P_dec, 2, M_dec, wide=False)
    keys_dec = [hash_bin(x, 2, 2, 0, P_dec) for x in xs_dec]  # [0, 0, 0, 1]
    assert keys_dec == [0, 0, 0, 1]
    payloads_dec = [[1, x % P_dec, (x * x) % P_dec] for x in xs_dec]
    reqs_dec = [1, 0, 1, 0]
    owns_dec = keys_dec[:]
    C_dec, S_dec = spec_dec.C, spec_dec.S
    dec_checks = 0
    with localcontext() as ctx:
        ctx.prec = 220
        S_d = Decimal(S_dec)
        for i in range(4):
            qi, _ = qk_req_own(reqs_dec[i], owns_dec[i], 0, C_dec)
            scores = [sum(a * b for a, b in zip(qi, qk_req_own(0, 0, keys_dec[j], C_dec)[1])) for j in range(4)]
            exps = [Decimal(sc).exp() for sc in scores]
            c_sel = sum(1 for sc in scores if sc == 0)
            # Fixed-grid: e_j = floor(S * exp(s_j)) / S
            e_grid = [int((S_d * ex).to_integral_value(rounding="ROUND_FLOOR")) for ex in exps]
            assert e_grid == [S_dec if sc == 0 else 0 for sc in scores]
            Z_grid = sum(e_grid)
            w_grid = [(S_dec * ej) // Z_grid for ej in e_grid]
            denom_real = sum(exps)
            for col in range(3):
                exact_t = sum(payloads_dec[j][col] for j in range(4) if scores[j] == 0)
                fix_t = sum(w_grid[j] * payloads_dec[j][col] for j in range(4))
                real_mean = sum(exps[j] * Decimal(payloads_dec[j][col]) for j in range(4)) / denom_real
                real_t = int((S_d * real_mean).to_integral_value(rounding="ROUND_FLOOR"))
                lo_t, hi_t = (
                    (exact_t * S_dec * S_dec) // (c_sel * S_dec + (4 - c_sel)),
                    (exact_t * S_dec + sum(payloads_dec[j][col] for j in range(4) if scores[j] != 0)) // c_sel,
                )
                assert lo_t <= real_t <= hi_t
                assert nearest(c_sel * fix_t, S_dec) == exact_t == nearest(c_sel * real_t, S_dec)
                dec_checks += 1

    lines.append(
        f"[1] Micro direct N x N (both softmax semantics, compact 4L, wide 192L & 220-digit Decimal.exp): "
        f"PASS runs={totals['micro_direct_runs']} wide={wide_checks} dec_exp_channels={dec_checks} "
        f"direct_scores={direct_entries} direct_channels={direct_channels}"
    )


def suite_2_alias_controls(rng: Random, lines: list[str], totals: Counter) -> None:
    """Suite 2: Adversarial overfull-alias controls (exact binomial-difference & bad hash)."""
    # Control 2A: Exact binomial-difference silent alias for B = 2 and B = 3!
    # For B = 2: true bin = {0:1, 2:6, 4:1} (3 distinct > B=2) has IDENTICAL 2B=4 moments
    # to fake bin = {1:4, 3:4} (2 distinct <= B=2) over Z and GF(P)!
    # For B = 3: true bin = {0:1, 2:15, 4:15, 6:1} (4 distinct > B=3) has IDENTICAL 2B=6
    # moments to fake bin = {1:6, 3:20, 5:6} (3 distinct <= B=3)!
    alias_summary = []
    for B_alias in (2, 3):
        even_hist = {2 * j: math.comb(2 * B_alias, 2 * j) for j in range(B_alias + 1)}
        odd_hist = {2 * j + 1: math.comb(2 * B_alias, 2 * j + 1) for j in range(B_alias)}
        bin0_vals = [v for v, mult in even_hist.items() for _ in range(mult)]
        # Plant u = 10 and target_val = M - 11 in bin 1 (with odd prime M = 1009):
        # Every REAL value in {0, 2, 4, ..., 2*B, 10, 998} is EVEN, so no sum equals
        # odd M = 1009, and 998+998+10 = 2006 < 2*M = 2018 (3*998 = 2994 != 2018).
        # Hence target_val has ZERO real matches, while fake odd value 1 gives
        # 998 + 10 + 1 == M (both reuse and strict false positive if veto disabled!).
        M = 1009
        u_val = 10
        target_val = M - 11
        xs = bin0_vals + [u_val, target_val]
        n = len(xs)
        P = public_prime(n, M)
        # Verify genuine decoder silently decodes bin0_vals as fake odd_hist!
        moms = [sum(pow(x, t, P) for x in bin0_vals) % P for t in range(2 * B_alias)]
        ok_dec, dec_hist = decode_histogram_from_moments(moms, len(bin0_vals), B_alias, P, M, n)
        assert ok_dec and dec_hist == odd_hist, f"Expected exact silent alias {odd_hist}, got {dec_hist}"

        # Find (a, b) with q = 2 putting all even_hist values in bin 0 and {u_val, target_val} in bin 1
        found_h = None
        for a_try in range(1, 2000):
            for b_try in (0, 1, P // 4, P // 2):
                if (all(hash_bin(v, 2, a_try, b_try, P) == 0 for v in even_hist)
                        and hash_bin(u_val, 2, a_try, b_try, P) == 1
                        and hash_bin(target_val, 2, a_try, b_try, P) == 1):
                    found_h = (a_try, b_try)
                    break
            if found_h is not None:
                break
        assert found_h is not None
        # Ensure full coverage of [2]^2 jobs with g_draws
        g_draws = [(rng.randrange(1, P), rng.randrange(P)) for _ in range(14)]

        for policy in ("reuse", "strict"):
            strict = (policy == "strict")
            gt = oracle_n2(xs, M, strict)
            assert gt[-1] is False, f"Planted target {target_val} must have NO real match!"

            # Negative control: disabling veto MUST cause target_val to commit a FALSE POSITIVE!
            res_noveto = run_two_pass(
                xs, M, policy, [2], [found_h], g_draws,
                B=B_alias, P=P, direct=(B_alias == 2), disable_veto=True
            )
            assert res_noveto.committed[-1] is True and res_noveto.answers[-1] is True, (
                "Without veto, silent alias should have produced a false positive commit!"
            )

            # Real protocol with veto enabled: MUST veto deterministically and block commit!
            res_veto = run_two_pass(
                xs, M, policy, [2], [found_h], g_draws,
                B=B_alias, P=P, direct=(B_alias == 2), disable_veto=False
            )
            assert res_veto.trials[0].any_veto is True
            assert not any(res_veto.committed), "Veto must block ALL commits on aliased trial!"
            totals["alias_controls"] += 1
        alias_summary.append(f"B={B_alias}(N={n},silent_fake={odd_hist})")

    # Control 2B: Partial-overlap silent alias (B=2): true bin0 = {0:1, 1:1, 2:6, 4:1}
    # (4 distinct > B=2) silently decodes to {1:5, 3:4}. Row x=1 sees ITSELF inside
    # the fake decoded support (so row x=1 does NOT veto locally!), proving the L2
    # global uniform OR across all rows is essential to catch omitted rows {0, 2, 4}.
    M_po = 1009
    bin0_po = [0, 1, 2, 2, 2, 2, 2, 2, 4]
    xs_po = bin0_po + [10, M_po - 11]
    P_po = public_prime(len(xs_po), M_po)
    moms_po = [sum(pow(x, t, P_po) for x in bin0_po) % P_po for t in range(4)]
    ok_po, dec_po = decode_histogram_from_moments(moms_po, len(bin0_po), 2, P_po, M_po, len(xs_po))
    assert ok_po and dec_po == {1: 5, 3: 4} and (1 in dec_po) and (0 not in dec_po)
    found_h_po = None
    for a_try in range(1, 2000):
        for b_try in (0, 1, P_po // 4, P_po // 2):
            if (all(hash_bin(v, 2, a_try, b_try, P_po) == 0 for v in (0, 1, 2, 4))
                    and hash_bin(10, 2, a_try, b_try, P_po) == 1
                    and hash_bin(M_po - 11, 2, a_try, b_try, P_po) == 1):
                found_h_po = (a_try, b_try)
                break
        if found_h_po is not None:
            break
    assert found_h_po is not None
    g_po = [(rng.randrange(1, P_po), rng.randrange(P_po)) for _ in range(14)]
    res_po_veto = run_two_pass(xs_po, M_po, "strict", [2], [found_h_po], g_po, B=2, P=P_po, direct=True)
    assert res_po_veto.trials[0].any_veto is True and not any(res_po_veto.committed)
    totals["alias_controls"] += 1

    # Control 2C: Full-scale d > B overflow (N=64, d=64 > B=48) with degenerate hash a=0 and q=1
    n_ov = 64
    M_ov = n_ov ** 4
    P_ov = public_prime(n_ov, M_ov)
    xs_ov = [1000 * i + 7 for i in range(n_ov)]
    # Bad hash a = 0 jams all 64 distinct values into 1 bin even at q = 8!
    bad_h = [(0, 12345)]
    g_ov = [(rng.randrange(1, P_ov), rng.randrange(P_ov)) for _ in range(4)]
    res_bad = run_two_pass(xs_ov, M_ov, "strict", [1, 8], bad_h, g_ov, P=P_ov)
    assert all(tr.any_veto and tr.committed_rows == 0 for tr in res_bad.trials)
    assert not any(res_bad.committed)
    totals["alias_controls"] += 1

    lines.append(
        f"[2] Adversarial overfull-alias controls (binomial silent + partial-overlap + a=0 overflow): "
        f"PASS checks={totals['alias_controls']} cases={'; '.join(alias_summary)}; partial(1in{{1:5,3:4}}); N=64(d=64>B=48)"
    )


def suite_3_missing_coverage_control(rng: Random, lines: list[str], totals: Counter) -> None:
    """Suite 3: Missing coverage blocks false negative commit; restoring 1 job commits True."""
    # N = 8, M = 8^4 = 4096, q = 2, single planted match (10, 20, 4066)
    M = 4096
    xs = [10, 20, 4066, 101, 213, 337, 509, 773]
    n = len(xs)
    P = public_prime(n, M)
    gt_r = oracle_n3(xs, M, False)
    gt_s = oracle_n3(xs, M, True)
    assert gt_r == gt_s == [True, True, True, False, False, False, False, False]

    # Pick an h_draw at q=2 where 10->bin0, 20->bin0, 4066->bin1 (so 4066 needs partner job (0, 0))
    found_h = None
    for a_try in range(1, 500):
        b_try = 17
        if (hash_bin(10, 2, a_try, b_try, P) == 0
                and hash_bin(20, 2, a_try, b_try, P) == 0
                and hash_bin(4066, 2, a_try, b_try, P) == 1):
            found_h = (a_try, b_try)
            break
    assert found_h is not None

    # Construct g_draws that cover (0,1), (1,0), (1,1) but NEVER assign any x to job (0, 0)!
    # Easy: with a'=0, b' picks a single constant job for all x!
    q = 2
    job_draws: dict[tuple[int, int], tuple[int, int]] = {}
    for u in range(q):
        for v in range(q):
            z = u * q + v
            b_const = (z * P) // (q * q) + 1
            assert assign_job(xs[0], q, 0, b_const, P) == (u, v)
            job_draws[(u, v)] = (0, b_const)

    incomplete_g = [job_draws[(0, 1)], job_draws[(1, 0)], job_draws[(1, 1)]]
    complete_g = incomplete_g + [job_draws[(0, 0)]]

    for policy in ("reuse", "strict"):
        # Negative control: disabling coverage commits FALSE NEGATIVE on row 2 (x=4066)!
        res_nocov = run_two_pass(
            xs, M, policy, [2], [found_h], incomplete_g, P=P, direct=True, disable_coverage=True
        )
        assert res_nocov.committed[2] is True and res_nocov.answers[2] is False, (
            "Without coverage check, missing (0,0) must produce a false negative on x=4066!"
        )

        # Real protocol: detects missing coverage and ABSTAINS (zero false commit)!
        res_safe = run_two_pass(
            xs, M, policy, [2], [found_h], incomplete_g, P=P, direct=True, disable_coverage=False
        )
        assert res_safe.trials[0].any_veto is False
        assert res_safe.committed[2] is False and res_safe.answers[2] is None
        assert_zero_false_commit(res_safe, gt_s, xs, require_all=False)

        # Adding the single missing job (0, 0) restores full coverage and exact True commit!
        res_full = run_two_pass(
            xs, M, policy, [2], [found_h], complete_g, P=P, direct=True, disable_coverage=False
        )
        assert_zero_false_commit(res_full, gt_s, xs, require_all=True)
        assert res_full.answers[2] is True
        totals["coverage_controls"] += 1

    lines.append(
        f"[3] Adversarial missing-coverage control (direct N x N): "
        f"PASS checks={totals['coverage_controls']} "
        f"(nocov=FALSE_NEG, safe=ABSTAIN, +1draw=EXACT_COMMIT)"
    )


def suite_4_carries_control(rng: Random, lines: list[str], totals: Counter) -> None:
    """Suite 4: All 9 carry classes (w, c) in {0,1,2}^2 exercised + ablation failure checks."""
    M = 16 ** 4  # 65536
    # Plant triples for w=0 (0+0+0=0), w=1 (100+200+65236=M), w=2 (40000+50000+41072=2M)
    triples = [
        (0, (0, 0, 0)),
        (1, (100, 200, M - 300)),
        (2, (40000, 50000, 2 * M - 90000)),
    ]
    xs = [0, 0, 0, 100, 200, M - 300, 40000, 50000, 2 * M - 90000,
          11, 29, 73, 151, 313, 619, 1237]
    n = len(xs)
    assert n == 16
    P = public_prime(n, M)
    q = 4
    gt_s = oracle_n2(xs, M, True)
    gt_r = oracle_n2(xs, M, False)
    assert gt_s == gt_r

    # Find concrete hash draws witnessing EVERY (w, c) in {0, 1, 2}^2!
    witness_draw: dict[tuple[int, int], tuple[int, int]] = {}
    for _ in range(5000):
        a = rng.randrange(1, P)
        b = rng.randrange(P)
        for w, (x, y, z) in triples:
            tw = target_hash_offset(w, M, q, a, b, P)
            hx = hash_bin(x, q, a, b, P)
            hy = hash_bin(y, q, a, b, P)
            hz = hash_bin(z, q, a, b, P)
            # Verify carry identity: (tw - (hx + hy + hz)) mod q in {0, 1, 2}
            c_val = (tw - hx - hy - hz) % q
            assert c_val in (0, 1, 2), f"Carry out of range: {c_val}"
            if (w, c_val) not in witness_draw:
                witness_draw[(w, c_val)] = (a, b)
        if len(witness_draw) == 9:
            break
    assert len(witness_draw) == 9, f"Missed some (w,c) pairs: {sorted(witness_draw)}"

    # Full job coverage draws for q = 4 (exact constant jobs covering all 16 pairs)
    all_jobs_g = []
    for u in range(q):
        for v in range(q):
            z = u * q + v
            b_const = (z * P) // (q * q) + 1
            assert assign_job(xs[0], q, 0, b_const, P) == (u, v)
            all_jobs_g.append((0, b_const))

    # Ablation: for EACH (w, c), dropping c (or w) misses that planted triple; keeping all recovers it!
    row_of_w = {0: 0, 1: 3, 2: 6}
    for (w, c), h_draw in sorted(witness_draw.items()):
        idx = row_of_w[w]
        # Full allowed_w, allowed_c -> commits exact True
        res_ok = run_two_pass(xs, M, "strict", [q], [h_draw], all_jobs_g, P=P)
        assert_zero_false_commit(res_ok, gt_s, xs, require_all=True)
        assert res_ok.answers[idx] is True

        # Drop this specific c -> misses the triple at idx (unless another triple matches idx)
        drop_c = tuple(cc for cc in (0, 1, 2) if cc != c)
        res_drop_c = run_two_pass(
            xs, M, "strict", [q], [h_draw], all_jobs_g, P=P, allowed_c=drop_c
        )
        assert res_drop_c.committed[idx] is True and res_drop_c.answers[idx] is False, (
            f"Dropping c={c} for w={w} should miss planted triple!"
        )

        # Drop this specific w -> misses the triple at idx
        drop_w = tuple(ww for ww in (0, 1, 2) if ww != w)
        res_drop_w = run_two_pass(
            xs, M, "strict", [q], [h_draw], all_jobs_g, P=P, allowed_w=drop_w
        )
        assert res_drop_w.committed[idx] is True and res_drop_w.answers[idx] is False, (
            f"Dropping w={w} for c={c} should miss planted triple!"
        )
        totals["carry_ablations"] += 1

    lines.append(
        f"[4] Adversarial carry controls (all 9 (w,c) in {{0,1,2}}^2 witnessed & ablated): "
        f"PASS pairs={totals['carry_ablations']}/9"
    )


def suite_5_gaps_control(rng: Random, lines: list[str], totals: Counter) -> None:
    """Suite 5: Empty L1 hash bins and empty L2 route bins (gaps), req==own & req!=own."""
    # Clustered small-diversity input at q = 4 (many empty L1 bins and empty L2 routes)
    M = 16 ** 4
    xs = [10, 10, 10, 10, 20, 20, 20, 20, M - 30, M - 30, M - 30, M - 30, 777, 777, 777, 777]
    n = len(xs)
    P = public_prime(n, M)
    h_draws, g_draws = draw_coins(rng, P, r_h=4, r_g=16)

    empty_q = 0
    eq_own_q = 0
    for policy in ("reuse", "strict"):
        gt = oracle_n2(xs, M, policy == "strict")
        res = run_two_pass(xs, M, policy, dyadic_scales(n), h_draws, g_draws, P=P)
        assert_zero_false_commit(res, gt, xs, require_all=True)
        empty_q += res.stats["empty_req_queries"]
        eq_own_q += res.stats["req_eq_own_queries"]
        totals["gap_runs"] += 1

    # Direct N x N gap case: N=4, q=2, all 4 rows hash into bin 0 (bin 1 empty!),
    # and all workers route to bin 1 (target's own bin 0 receives 0 workers!).
    xs_g = [5, 5, 11, 11]
    M_g = 256
    P_g = public_prime(4, M_g)
    h_gap = [(0, 1)]  # all rows hash to bin 0; bin 1 is completely empty
    g_gap = [(0, 1), (0, P_g // 4 + 1), (0, P_g // 2 + 1), (0, (3 * P_g) // 4 + 1)]
    for policy in ("reuse", "strict"):
        gt_g = oracle_n3(xs_g, M_g, policy == "strict")
        res_g = run_two_pass(xs_g, M_g, policy, [1, 2], h_gap, g_gap, P=P_g, direct=True)
        assert_zero_false_commit(res_g, gt_g, xs_g, require_all=True)
        assert res_g.stats["empty_req_queries"] > 0 and res_g.stats["req_eq_own_queries"] > 0
        empty_q += res_g.stats["empty_req_queries"]
        eq_own_q += res_g.stats["req_eq_own_queries"]
        totals["gap_runs"] += 1

    lines.append(
        f"[5] Adversarial empty-bin & route-gap controls: "
        f"PASS runs={totals['gap_runs']} empty_req_queries={empty_q} req_eq_own_queries={eq_own_q}"
    )


def suite_6_policies_and_duplicates(rng: Random, lines: list[str], totals: Counter) -> None:
    """Suite 6: Strict vs reuse policy boundaries, near-misses, and heavy duplicates."""
    cases = [
        # (name, xs, M)
        ("zero_mult_1", [0, 5, 11, 29, 71, 113, 211, 307], 4096),
        ("zero_mult_2", [0, 0, 5, 11, 29, 71, 113, 211], 4096),
        ("zero_mult_3", [0, 0, 0, 5, 11, 29, 71, 113], 4096),
        ("pair_aa_m2a_mult1", [50, 3996, 7, 13, 19, 31, 43, 61], 4096),
        ("pair_aa_m2a_mult2", [50, 50, 3996, 7, 13, 19, 31, 43], 4096),
        ("div3_mult1_2_no_strict", [9, 18, 18, 1, 1, 1, 1, 1, 1], 27),
        ("div3_mult3_strict", [9, 9, 9, 18, 18, 18, 1, 1, 1], 27),
        ("nearmiss_pm1", [100, 200, 3795, 3797, 2500, 2600, 3091, 3093], 4096),
        ("all_equal_0_N16", [0] * 16, 16 ** 4),
        ("all_equal_1_N16", [1] * 16, 16 ** 4),
        ("low_div_d2_N32", [1000] * 20 + [32 ** 4 - 2000] * 12, 32 ** 4),
        ("low_div_d3_N64", [0] * 2 + [12345] * 31 + [64 ** 4 - 24690] * 31, 64 ** 4),
    ]
    sep_count = 0
    for name, xs, M in cases:
        n = len(xs)
        P = public_prime(n, M)
        scales = dyadic_scales(n)
        r_h, r_g = default_draws(n)
        h_draws, g_draws = draw_coins(rng, P, r_h, r_g)
        gt_r = oracle_n2(xs, M, False)
        gt_s = oracle_n2(xs, M, True)
        if n <= 16:
            assert gt_r == oracle_n3(xs, M, False) and gt_s == oracle_n3(xs, M, True)
        if gt_r != gt_s:
            sep_count += 1
        for policy, gt in (("reuse", gt_r), ("strict", gt_s)):
            res = run_two_pass(xs, M, policy, scales, h_draws, g_draws, P=P)
            assert_zero_false_commit(res, gt, xs, require_all=True)
            totals["policy_dup_runs"] += 1

    assert sep_count >= 5, f"Expected >= 5 reuse/strict separations, got {sep_count}"
    lines.append(
        f"[6] Both policies (reuse vs strict) & heavy duplicates: "
        f"PASS runs={totals['policy_dup_runs']} reuse!=strict_cases={sep_count}"
    )


def make_quartic_instance(n: int, d: int, rng: Random, planted: bool = True) -> tuple[list[int], int]:
    """Build quartic M = N^4 instance with exact diversity d in [1..N]."""
    M = n ** 4
    vals: set[int] = set()
    if planted and d >= 3:
        a = rng.randrange(1, M // 4)
        b = rng.randrange(1, M // 4)
        c = M - a - b
        vals.update((a, b, c))
    if planted and d >= 6:
        a2 = rng.randrange(M // 2 + 1, (3 * M) // 4)
        b2 = rng.randrange(M // 2 + 1, (3 * M) // 4)
        c2 = 2 * M - a2 - b2
        vals.update((a2, b2, c2))
    while len(vals) < d:
        vals.add(rng.randrange(M))
    uniq = sorted(vals)[:d]
    # Distribute N rows across the d distinct values
    xs = list(uniq)
    while len(xs) < n:
        xs.append(rng.choice(uniq))
    rng.shuffle(xs)
    assert len(set(xs)) == d and len(xs) == n
    return xs, M


def suite_7_high_diversity_and_stress(rng: Random, lines: list[str], totals: Counter) -> None:
    """Suite 7: High-diversity multi-scale quartic (d > B), abstention stress, & larger logical tests."""
    # (7a) Full compressed-head + genuine-moment-decoder across dyadic bands & d > B
    band_specs = [
        (16, 1), (16, 3), (16, 4), (16, 15), (16, 16),
        (25, 25), (36, 36),
        (49, 49),   # d=49 > B=42 -> q=1 overflows and vetoes!
        (64, 15), (64, 64),  # d=64 > B=48
        (81, 81),   # d=81 > B=54
        (100, 100), # d=100 > B=60, M=10^8
    ]
    overflow_vetoes_seen = 0
    decoder_calls_total = 0

    for n, d in band_specs:
        xs, M = make_quartic_instance(n, d, rng, planted=True)
        P = public_prime(n, M)
        B = bin_cap_B(n)
        scales = dyadic_scales(n)
        # Use compact draws sufficient for high prob (and verify exact commit on good scale)
        r_h = max(4, (n + 1).bit_length() + 1)
        r_g = 2 * (n + 1).bit_length() + 4
        h_draws, g_draws = draw_coins(rng, P, r_h, r_g)
        mcache: dict = {}
        for policy in ("reuse", "strict"):
            gt = oracle_n2(xs, M, policy == "strict")
            res = run_two_pass(
                xs, M, policy, scales, h_draws, g_draws, P=P,
                check_heads=(n <= 64), moment_cache=mcache
            )
            assert_zero_false_commit(res, gt, xs, require_all=True)
            if d > B:
                q1_trials = [tr for tr in res.trials if tr.q == 1]
                assert q1_trials and all(tr.any_veto and tr.committed_rows == 0 for tr in q1_trials)
                overflow_vetoes_seen += len(q1_trials)
            decoder_calls_total += res.stats["decoder_calls"]
            totals["high_div_runs"] += 1

    # (7b) Insufficient-draw zero-false-commit stress: 60 full-dyadic + 40 forced-good-scale
    # low-draw runs (r_g in {1, 2, 4}) so abstentions genuinely occur, asserting 0 false commits!
    abstentions = 0
    commits = 0
    for trial_idx in range(100):
        n = rng.choice([16, 25, 36, 49, 64])
        d = n if trial_idx >= 60 else rng.choice([3, 8, n])
        xs, M = make_quartic_instance(n, d, rng, planted=(trial_idx % 2 == 0))
        P = public_prime(n, M)
        r_h = rng.choice([1, 2])
        r_g = rng.choice([1, 2, 4])
        h_draws, g_draws = draw_coins(rng, P, r_h, r_g)
        policy = "strict" if (trial_idx & 1) else "reuse"
        gt = oracle_n2(xs, M, policy == "strict")
        scales_use = [dyadic_scales(n)[-1]] if trial_idx >= 60 else dyadic_scales(n)
        res = run_two_pass(xs, M, policy, scales_use, h_draws, g_draws, P=P, check_heads=False)
        assert_zero_false_commit(res, gt, xs, require_all=False)
        commits += sum(res.committed)
        abstentions += sum(not c for c in res.committed)
        totals["low_draw_trials"] += 1
    assert commits > 0 and abstentions > 0, f"Expected both commits and abstentions, got {commits}, {abstentions}"

    # (7c) Larger logical & probabilistic validation: N=144 (d=144 > B=72) and N=256 (M=256^4=4.29e9)
    # Verify exact end-to-end two-pass on N=144 (at good scale q=8 + overflowing q=1)
    xs_144, M_144 = make_quartic_instance(144, 144, rng, planted=True)
    P_144 = public_prime(144, M_144)
    gt_144 = oracle_n2(xs_144, M_144, True)
    h_144, g_144 = draw_coins(rng, P_144, r_h=6, r_g=24)
    res_144 = run_two_pass(xs_144, M_144, "strict", [1, 8], h_144, g_144, P=P_144, check_heads=False)
    assert all(tr.any_veto for tr in res_144.trials if tr.q == 1)
    assert_zero_false_commit(res_144, gt_144, xs_144, require_all=True)
    decoder_calls_total += res_144.stats["decoder_calls"]
    totals["high_div_runs"] += 1

    # Statistical verification of bin capacity & job coverage bounds at N=256, M=256^4
    n_big = 256
    M_big = n_big ** 4
    P_big = public_prime(n_big, M_big)
    B_big = bin_cap_B(n_big)  # 96
    q_big = 16                # good scale for d=256 (16^2 = 256 < 1024)
    xs_big, _ = make_quartic_instance(n_big, n_big, rng, planted=True)
    bin_ok_draws = 0
    max_sq_dev_pass = 0
    reps_stat = 80
    for _ in range(reps_stat):
        ah, bh = rng.randrange(1, P_big), rng.randrange(P_big)
        cnts = [0] * q_big
        for x in xs_big:
            cnts[hash_bin(x, q_big, ah, bh, P_big)] += 1
        if max(cnts) <= B_big:
            bin_ok_draws += 1
        mu = n_big / q_big
        if sum((c - mu) ** 2 for c in cnts) < 2 * n_big:
            max_sq_dev_pass += 1
    assert bin_ok_draws == reps_stat and max_sq_dev_pass * 2 >= reps_stat

    # Job coverage rate at N=256, q=16 (256 jobs, d=256 values) with R_g = 24 draws
    cov_full_runs = 0
    for _ in range(30):
        seen_jobs: set[tuple[int, int]] = set()
        for _t in range(24):
            ap, bp = rng.randrange(1, P_big), rng.randrange(P_big)
            for x in xs_big:
                seen_jobs.add(assign_job(x, q_big, ap, bp, P_big))
            if len(seen_jobs) == q_big * q_big:
                break
        if len(seen_jobs) == q_big * q_big:
            cov_full_runs += 1
    assert cov_full_runs >= 28

    lines.append(
        f"[7] High-diversity quartic (N=16..144, d>B overflows) & N=256 logical stats: "
        f"PASS runs={totals['high_div_runs']} q1_overflow_vetoes={overflow_vetoes_seen} "
        f"decoder_calls={decoder_calls_total}"
    )
    lines.append(
        f"    Low-draw zero-false-commit stress: {totals['low_draw_trials']} trials, "
        f"committed_rows={commits}, abstained_rows={abstentions}, false_commits=0"
    )
    lines.append(
        f"    N=256 (M=256^4, q=16, B={B_big}): bin<=B {bin_ok_draws}/{reps_stat}, "
        f"sq_dev<2N {max_sq_dev_pass}/{reps_stat}, full_job_cov(Rg=24) {cov_full_runs}/30"
    )


def suite_8_accounting(lines: list[str]) -> None:
    """Suite 8: Print and verify exact (m, p, H, D) accounting table for quartic M = N^4."""
    lines.append("[8] Exact (m, p, H, D) accounting for quartic M = N^4:")
    for n in (16, 64, 256, 1024, 65536):
        M = n ** 4
        acc_c = accounting(n, M, wide=False)
        acc_w = accounting(n, M, wide=True)
        assert acc_c["D"] == 2 and acc_c["m"] >= acc_c["H"] * 12 * isqrt_ceil(n)
        assert acc_c["P"] > max(2 * M, 8 * n * n) and is_prime(acc_c["P"])
        lines.append(
            f"    N={n:5d} P={acc_c['P']} B={acc_c['B']:4d} scales={acc_c['S_scales']} "
            f"Rh={acc_c['R_h']:2d} Rg={acc_c['R_g']:2d} | D={acc_c['D']} m={acc_c['m']:4d} "
            f"H1={acc_c['H1']:6d} H2={acc_c['H2']:6d} p_compact={acc_c['p_bits']:4d} "
            f"p_wide={acc_w['p_bits']:5d} W_wide={acc_w['W']}"
        )


def suite_9_copy_and_coord_controls(rng: Random, lines: list[str], totals: Counter) -> None:
    """Suite 9: Explicit copy-head, repeated-maximal-label, coordinate-underallocation,
    and no-hidden-retention controls under BOTH FullHead and RealHead semantics."""
    # (9A) Repeated maximal labels x = M - 1 (non-power-of-two multiplicities c = 3, 5)
    #      and M = 2 edge case (where 2*C*(M-1) > C*(M-1)^2) in direct N x N & compressed.
    max_label_cases = [
        ("N=5 M=625 c=3 max=624", [624, 624, 624, 2, 0], 625, True),
        ("N=6 M=1296 c=5 max=1295", [1295, 1295, 1295, 1295, 1295, 2], 1296, False),
        ("N=6 M=2 c=3 max=1", [1, 1, 1, 0, 0, 0], 2, False),
        ("N=8 M=4096 c=3 max=4095+4094", [4095, 4095, 4095, 4094, 4094, 4094, 2, 3], 4096, False),
    ]
    max_label_runs = 0
    wide_max_runs = 0
    for _label, xs, M, run_wide in max_label_cases:
        n = len(xs)
        P = public_prime(n, M)
        scales = dyadic_scales(n)
        h_draws, g_draws = draw_coins(rng, P, r_h=2, r_g=6)
        acc = accounting(n, M, r_h=len(h_draws), r_g=len(g_draws), wide=False)
        for policy in ("reuse", "strict"):
            strict = (policy == "strict")
            gt3 = oracle_n3(xs, M, strict)
            gt2 = oracle_n2(xs, M, strict)
            assert gt3 == gt2
            res_dir = run_two_pass(
                xs, M, policy, scales, h_draws, g_draws, P=P, direct=True, wide=False
            )
            res_cmp = run_two_pass(
                xs, M, policy, scales, h_draws, g_draws, P=P, direct=False, wide=False
            )
            assert res_dir.committed == res_cmp.committed
            assert res_dir.answers == res_cmp.answers
            assert_zero_false_commit(res_dir, gt3, xs, require_all=True)
            assert res_dir.stats["copy_heads_direct"] == 2
            assert res_cmp.stats["copy_heads_compressed"] == 2
            assert res_dir.stats["l1_heads"] == acc["H1"]
            assert res_dir.stats["l2_heads"] == acc["H2"]
            max_label_runs += 1
        if run_wide:
            res_w = run_two_pass(
                xs, M, "strict", scales, h_draws[:1], g_draws[:4], P=P, direct=True, wide=True
            )
            assert_zero_false_commit(res_w, oracle_n3(xs, M, True), xs, require_all=True)
            assert res_w.stats["copy_heads_direct"] == 2
            wide_max_runs += 1
    totals["copy_max_label_runs"] += max_label_runs

    # (9B) Literal 220-digit Decimal.exp() verification on equality-copy head with
    #      repeated maximal label x = M - 1 = 624 (c = 3) and adjacent label M - 2 = 623
    #      (score = -C, exp(-C) ~ 10^-32, fully resolved at 220-digit precision) plus
    #      carried nonzero slot = 2 (c = 3). Proves bare floor FAILS under BOTH FullHead
    #      (since S % 3 != 0) AND RealHead, while nearest(ticks, S) recovers both values
    #      identically WITHOUT knowing c.
    xs_cp = [624, 624, 624, 623, 0]
    slots_cp = [2, 2, 2, 1, 0]  # sorted distinct values [0, 623, 624] -> slots 0, 1, 2
    M_cp = 625
    P_cp = public_prime(5, M_cp)
    spec_cp = HeadSpec(5, P_cp, 2, M_cp, wide=False)
    C_cp, S_cp = spec_cp.C, spec_cp.S
    assert S_cp % 3 == 1  # even exponent C = 4*L => 2^C == 1 (mod 3)
    cp_payloads = [[x, sl] for x, sl in zip(xs_cp, slots_cp)]
    dec_copy_channels = 0
    bare_floor_failures_both = 0
    with localcontext() as ctx:
        ctx.prec = 220
        S_d = Decimal(S_cp)
        for i in range(5):
            qi, _ = qk_own(xs_cp[i], 0, C_cp)
            spec_cp.check_qk_bound(qi, qk_own(0, xs_cp[i], C_cp)[1])
            scores = [sum(a * b for a, b in zip(qi, qk_own(0, xs_cp[j], C_cp)[1])) for j in range(5)]
            assert all(abs(sc) <= spec_cp.coord_bound for sc in scores)
            exps = [Decimal(sc).exp() for sc in scores]
            c_sel = sum(1 for sc in scores if sc == 0)
            e_grid = [int((S_d * ex).to_integral_value(rounding="ROUND_FLOOR")) for ex in exps]
            assert e_grid == [S_cp if sc == 0 else 0 for sc in scores]
            Z_grid = sum(e_grid)
            w_grid = [(S_cp * ej) // Z_grid for ej in e_grid]
            denom_real = sum(exps)
            for col in range(2):
                val = cp_payloads[i][col]
                tot_sel = sum(cp_payloads[j][col] for j in range(5) if scores[j] == 0)
                tot_out = sum(cp_payloads[j][col] for j in range(5) if scores[j] != 0)
                assert tot_sel == c_sel * val
                fix_t_dec = sum(w_grid[j] * cp_payloads[j][col] for j in range(5))
                real_mean = sum(exps[j] * Decimal(cp_payloads[j][col]) for j in range(5)) / denom_real
                real_t_dec = int((S_d * real_mean).to_integral_value(rounding="ROUND_FLOOR"))
                fix_t, lo_t, hi_t = spec_cp.channel_ticks(c_sel, tot_sel, tot_out)
                assert fix_t_dec == fix_t
                assert lo_t <= real_t_dec <= hi_t
                # Decode WITHOUT knowing c_sel:
                assert nearest(fix_t_dec, S_cp) == val == nearest(real_t_dec, S_cp)
                assert spec_cp.decode_constant((fix_t, lo_t, hi_t)) == val
                # On repeated maximal label (i in {0,1,2}, c=3, val in {624, 2}):
                # bare floor MUST fail under BOTH FullHead AND RealHead!
                if i < 3:
                    assert (fix_t_dec // S_cp) == val - 1
                    assert (real_t_dec // S_cp) == val - 1
                    bare_floor_failures_both += 1
                dec_copy_channels += 1
    assert bare_floor_failures_both == 6  # 3 rows x 2 columns (x=624 and slot=2)

    # (9C) Negative control: coordinate underallocation MUST be rejected in BOTH direct and compressed!
    #      Test (i) the historical underallocated bound max(P-1, 6*C*q_max^4 + C) omitting C*(M-1)^2,
    #      and (ii) tight off-by-one underallocation (copy_coord_bound - 1).
    underalloc_caught = 0
    for n_u, xs_u, run_dir in [
        (5, [624, 624, 624, 2, 0], True),
        (16, [16 ** 4 - 1] * 3 + [2] + [100 * k + 7 for k in range(12)], False),
    ]:
        M_u = n_u ** 4
        P_u = public_prime(n_u, M_u)
        scales_u = dyadic_scales(n_u)
        q_max_u = max(scales_u)
        spec_ok = HeadSpec(n_u, P_u, q_max_u, M_u, wide=False)
        old_buggy_bound = max(P_u - 1, 6 * spec_ok.C * (q_max_u ** 4) + spec_ok.C)
        assert old_buggy_bound < spec_ok.copy_coord_bound == spec_ok.C * ((M_u - 1) ** 2)
        h_u, g_u = draw_coins(rng, P_u, r_h=1, r_g=2)

        for bad_bound in (old_buggy_bound, spec_ok.copy_coord_bound - 1):
            for use_dir in ([True, False] if run_dir else [False]):
                caught = False
                try:
                    run_two_pass(
                        xs_u, M_u, "strict", scales_u, h_u, g_u, P=P_u,
                        direct=use_dir, coord_bound_override=bad_bound,
                    )
                except AssertionError:
                    caught = True
                assert caught, f"Coordinate underallocation bound={bad_bound} (direct={use_dir}) was NOT caught!"
                underalloc_caught += 1
    totals["coord_underalloc_caught"] += underalloc_caught

    # Verify HeadSpec.coord_bound < accounting() max_int_coord & OneLayer/GridMatrix.safe tick bounds
    for n_chk in (4, 8, 16, 64, 256, 1024, 65536):
        M_chk = n_chk ** 4
        for is_wide in (False, True):
            acc_chk = accounting(n_chk, M_chk, wide=is_wide)
            sp_chk = HeadSpec(n_chk, acc_chk["P"], acc_chk["q_max"], M_chk, wide=is_wide)
            max_int = 16 * sp_chk.C * max(acc_chk["P"], acc_chk["B"] + 1, M_chk ** 2, acc_chk["q_max"] ** 4)
            assert sp_chk.copy_coord_bound <= sp_chk.coord_bound < max_int
            # Internal FullHead / OneLayer tick bounds: |mass| <= S < 2^{p-1}, |term| <= (P-1)*S < 2^{p-1}
            assert (acc_chk["P"] - 1) * sp_chk.S < (1 << (acc_chk["p_bits"] - 1))

    # (9D) Anti-bypass / no-hidden-retention perturbation test on copy_1 -> act_1 and copy_2 -> act_2:
    #      Perturbing copy_1's recovered x_l1 triggers veto in _act1_trial; perturbing copy_2's
    #      recovered slot_l2 flips the read match bit in _act2_trial.
    xs_nb = [0, 1, 80]
    M_nb = 81
    P_nb = public_prime(3, M_nb)
    B_nb = bin_cap_B(3)
    spec_nb = HeadSpec(3, P_nb, 1, M_nb, wide=False)
    h_nb = [(1, 0)]
    g_nb = [(1, 0)]
    # Build real L1 heads for q=1, s=0
    l1_nb = CompressedHeadLayer(spec_nb, direct=True, stats=Counter())
    l1_pay_nb = [[pow(x, t, P_nb) for t in range(2 * B_nb)] for x in xs_nb]
    h_keys_nb = [0, 0, 0]
    bc_nb = l1_nb.uniform_counts_ticks(h_keys_nb, 1)
    own_nb = l1_nb.own_head_ticks(h_keys_nb, l1_pay_nb, 2 * B_nb)
    req_nb = {
        "u": l1_nb.req_own_head_ticks(h_keys_nb, l1_pay_nb, [0, 0, 0], h_keys_nb, 2 * B_nb),
        "v": l1_nb.req_own_head_ticks(h_keys_nb, l1_pay_nb, [0, 0, 0], h_keys_nb, 2 * B_nb),
    }
    wc_all = [(w, c) for w in (0, 1, 2) for c in (0, 1, 2)]
    for (w, c) in wc_all:
        req_nb[f"a_{w}_{c}"] = l1_nb.req_own_head_ticks(h_keys_nb, l1_pay_nb, [0, 0, 0], h_keys_nb, 2 * B_nb)
    l1_out_nb = {"bin_count_ticks": bc_nb, "own_ticks": own_nb, "req_ticks_by_t": [req_nb]}
    # Genuine x_l1 = [0, 1, 80] -> zero vetoes
    a1_real = _act1_trial(
        [0, 1, 80], l1_out_nb, n=3, m_mod=M_nb, P_use=P_nb, B_use=B_nb, q=1,
        ah=1, bh=0, g_draws=g_nb, wc_pairs=wc_all, strict=True, spec=spec_nb,
        direct=True, check_heads=True, mcache={}, stats=Counter(),
    )
    assert a1_real["veto_bits"] == [0, 0, 0] and a1_real["slot_l1"] == [0, 1, 2]
    # Perturbed copy_1 output x_l1[2] = 79 (not in bin) -> row 2 MUST veto!
    a1_pert = _act1_trial(
        [0, 1, 79], l1_out_nb, n=3, m_mod=M_nb, P_use=P_nb, B_use=B_nb, q=1,
        ah=1, bh=0, g_draws=g_nb, wc_pairs=wc_all, strict=True, spec=spec_nb,
        direct=True, check_heads=True, mcache={}, stats=Counter(),
    )
    assert a1_pert["veto_bits"] == [0, 0, 1] and a1_pert["slot_l1"][2] == 0
    # Perturbed copy_2 output slot_l2 -> shifting row 0's slot to empty slot 3 flips answer True -> False!
    l2_nb = CompressedHeadLayer(spec_nb, direct=True, stats=Counter())
    vt_nb = l2_nb.uniform_or_ticks(a1_real["veto_bits"])
    rh_nb = {}
    pw_nb = B_nb + 1
    for (w, c) in wc_all:
        rts = a1_real["routes_by_t_wc"][0][(w, c)]
        wps = a1_real["worker_payloads_by_t_wc"][0][(w, c)]
        rh_nb[(0, w, c)] = {
            "route_count_ticks": l2_nb.uniform_counts_ticks(rts, 1),
            "own_ticks": l2_nb.own_head_ticks(rts, wps, pw_nb),
            "uni_ticks": l2_nb.req_own_head_ticks(rts, wps, a1_real["h_l1"], rts, pw_nb),
        }
    l2_out_nb = {"veto_ticks": vt_nb, "route_heads": rh_nb}
    _, _, _, comm_real = _act2_trial(
        [0, 1, 80], [0, 1, 2], l2_out_nb, n=3, m_mod=M_nb, P_use=P_nb, B_use=B_nb, q=1,
        ah=1, bh=0, g_draws=g_nb, wc_pairs=wc_all, disable_veto=False, disable_coverage=False,
        spec=spec_nb, direct=True, check_heads=True, stats=Counter(),
    )
    _, _, _, comm_pert = _act2_trial(
        [0, 1, 80], [3, 1, 2], l2_out_nb, n=3, m_mod=M_nb, P_use=P_nb, B_use=B_nb, q=1,
        ah=1, bh=0, g_draws=g_nb, wc_pairs=wc_all, disable_veto=False, disable_coverage=False,
        spec=spec_nb, direct=True, check_heads=True, stats=Counter(),
    )
    assert comm_real == [True, True, True] and comm_pert == [False, True, True]
    totals["no_retention_controls"] += 2

    lines.append(
        f"[9] Explicit copy-head, repeated-maximal-label & coord-underallocation controls: "
        f"PASS max_label_runs={max_label_runs} wide={wide_max_runs} "
        f"dec_copy_channels={dec_copy_channels} bare_floor_fails_both={bare_floor_failures_both} "
        f"underalloc_caught={underalloc_caught} no_retention_checks=2"
    )


def main() -> None:
    rng = Random(SEED)
    lines = [
        "Two-Pass Position-Free Randomized Boolean Match3 (Zero-False-Commit) Verification",
        f"seed={SEED} (deterministic stdlib-only)",
    ]
    totals: Counter = Counter()

    suite_1_micro_direct(rng, lines, totals)
    suite_2_alias_controls(rng, lines, totals)
    suite_3_missing_coverage_control(rng, lines, totals)
    suite_4_carries_control(rng, lines, totals)
    suite_5_gaps_control(rng, lines, totals)
    suite_6_policies_and_duplicates(rng, lines, totals)
    suite_7_high_diversity_and_stress(rng, lines, totals)
    suite_8_accounting(lines)
    suite_9_copy_and_coord_controls(rng, lines, totals)

    lines.append(
        "ALL PASS: "
        + ", ".join(f"{k}={totals[k]}" for k in sorted(totals))
    )
    transcript = "\n".join(lines) + "\n"
    OUT_PATH.write_text(transcript, encoding="utf-8")
    print(transcript, end="")


if __name__ == "__main__":
    main()
