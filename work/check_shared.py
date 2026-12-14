"""Certified-floor independent check of the shared-moment two-layer distinct algorithm.

Mirrors `SharedPhase.lean`, `SharedBank.lean`, and `Blend.lean` with fixed-grid
certified floors (`q_R(t) = floor(t * S) / S`, `R = 2^L`, `S = R^192`, `K = 48*L`)
using `python-flint` and reusable primitives from `work/check_matchk.py`.
"""
from __future__ import annotations

from dataclasses import dataclass
import itertools
import math
from pathlib import Path
import sys
import time
from flint import acb, arb, ctx, fmpz

_WORK_DIR = Path(__file__).resolve().parent
if str(_WORK_DIR) not in sys.path:
    sys.path.insert(0, str(_WORK_DIR))

from check_matchk import binary_phase_sum, certified_floor, format_ratio, verify_grid

_SHARED_WEIGHT_CACHE: dict[tuple[int, int, int], tuple[list[tuple[int, int]], int]] = {}


def certify_shared_weights(
    L: int, B: int, t: int, direct: bool = False
) -> tuple[list[tuple[int, int]], int]:
    """Certified floors of `S * monomial(8*pi*i*t*B, 48*L, h)` for `h = 0..48*L`."""
    key = (L, B, t)
    if not direct and key in _SHARED_WEIGHT_CACHE:
        return _SHARED_WEIGHT_CACHE[key]
    K, S, prev = 48 * L, 1 << (192 * L), ctx.prec
    prec = (1200 if direct else 400) * L + 256
    try:
        for _ in range(6):
            ctx.prec = prec
            S_arb = arb(fmpz(S))
            assert S_arb.is_exact()
            w = acb(arb(0), arb(fmpz(8 * t * B)) * arb.pi())
            try:
                out: list[tuple[int, int]] = []
                if direct:
                    coeffs = [acb(1)]
                    for m in range(K):
                        coeffs.append(coeffs[-1] * (m + w) / (m + 1))
                    for h in range(K + 1):
                        tot = sum(
                            (arb(fmpz(math.comb(m, h))) * coeffs[m] for m in range(h, K + 1)),
                            acb(0),
                        )
                        mon = -tot if (h & 1) else tot
                        out.append(
                            (
                                certified_floor(mon.real * S_arb, "dre"),
                                certified_floor(mon.imag * S_arb, "dim"),
                            )
                        )
                else:
                    a = acb(1)
                    for j in range(1, K + 1):
                        a = a * (w + j) / j
                    for h in range(K + 1):
                        out.append(
                            (
                                certified_floor(a.real * S_arb, "wre"),
                                certified_floor(a.imag * S_arb, "wim"),
                            )
                        )
                        if h < K:
                            a = -a * (K - h) / (h + 1) * (w + h) / (w + h + 1)
                    _SHARED_WEIGHT_CACHE[key] = (out, prec)
                return out, prec
            except ValueError:
                prec *= 2
        raise AssertionError(f"L={L}, B={B}, t={t}: weight certification failed")
    finally:
        ctx.prec = prev


@dataclass(frozen=True)
class AbelianGroup:
    """Finite abelian group as a cyclic group, cyclic product, or XOR `Z_2^b`."""

    kind: str  # "cyclic" | "product" | "xor"
    factors: tuple[int, ...]

    @property
    def M(self) -> int:
        return math.prod(self.factors)

    @property
    def P(self) -> int:
        return 2 if self.kind == "xor" else self.M

    @property
    def label(self) -> str:
        if self.kind == "cyclic":
            return f"Z_{self.factors[0]}"
        if self.kind == "xor":
            return f"Z_2^{len(self.factors)}"
        return "x".join(f"Z_{m}" for m in self.factors)

    def zero(self):
        if self.kind == "product":
            return tuple(0 for _ in self.factors)
        return 0

    def norm(self, x):
        if self.kind == "cyclic":
            return x % self.M
        if self.kind == "xor":
            assert 0 <= x < self.M
            return x
        return tuple(v % m for v, m in zip(x, self.factors))

    def add(self, a, b):
        if self.kind == "cyclic":
            return (a + b) % self.M
        if self.kind == "xor":
            return a ^ b
        return tuple((u + v) % m for u, v, m in zip(a, b, self.factors))

    def elements(self) -> list:
        if self.kind == "product":
            return list(itertools.product(*(range(m) for m in self.factors)))
        return list(range(self.M))

    def feature_dot(self, B: int, a, b) -> int:
        """Non-negative feature dot product `T in 0..B*P` with `exp(2*pi*i*T/P) = chi_a(b)`."""
        if self.kind == "cyclic":
            M = self.M
            q = [(a >> bit) & 1 for bit in range(B)]
            k = [((1 << bit) * b) % M for bit in range(B)]
            T = sum(qv * kv for qv, kv in zip(q, k))
            assert T == binary_phase_sum(B, M, a, b)
            assert T % M == (a * b) % M
        elif self.kind == "product":
            M = self.M
            q, k = [], []
            for ac, bc, mc in zip(a, b, self.factors):
                nb = max(1, (mc - 1).bit_length())
                scale = M // mc
                for bit in range(nb):
                    q.append((ac >> bit) & 1)
                    k.append((((1 << bit) * bc) % mc) * scale)
            assert len(q) <= B, f"{self.label}: {len(q)} digits exceed B={B}"
            T = sum(qv * kv for qv, kv in zip(q, k))
            exact_mod = sum((M // mc) * ac * bc for ac, bc, mc in zip(a, b, self.factors)) % M
            assert T % M == exact_mod
        else:
            nb = len(self.factors)
            assert nb <= B
            q = [(a >> bit) & 1 for bit in range(nb)]
            k = [(b >> bit) & 1 for bit in range(nb)]
            T = sum(qv * kv for qv, kv in zip(q, k))
            assert T == (a & b).bit_count()
        assert 0 <= T <= B * self.P
        return T


def distinct_subset_counts(group: AbelianGroup, xs: tuple, d: int) -> list[int]:
    """Independent brute-force oracle: unordered distinct `d`-subsets excluding `i`."""
    elems = [group.norm(x) for x in xs]
    zero = group.zero()
    out: list[int] = []
    for i, xi in enumerate(elems):
        others = [elems[j] for j in range(len(elems)) if j != i]
        cnt = 0
        for comb in itertools.combinations(others, d):
            tot = xi
            for v in comb:
                tot = group.add(tot, v)
            cnt += tot == zero
        out.append(cnt)
    return out


class SharedMomentNetwork:
    """Exact fixed-grid simulator of `SharedPhase` + `SharedBank` + `Blend`."""

    def __init__(self, group: AbelianGroup, N: int, k: int) -> None:
        assert 2 <= N <= 5 and k >= 1
        self.group = group
        self.N, self.M, self.P = N, group.M, group.P
        self.k, self.d = k, k - 1
        self.C = (self.M + N - 1) // N
        self.B = max(2, (max(self.M, N + 3) - 1).bit_length())
        self.L = self.k * self.B
        self.K = 48 * self.L
        self.R = 1 << self.L
        self.S = 1 << (192 * self.L)
        self.left, self.right = tuple(range(N // 2)), tuple(range(N // 2, N))
        verify_grid(self.L)

        self.weights: dict[int, list[tuple[int, int]]] = {}
        self.weight_max_prec = 0
        for t in range(1, self.k + 1):
            wt, wprec = certify_shared_weights(self.L, self.B, t, direct=False)
            self.weights[t] = wt
            self.weight_max_prec = max(self.weight_max_prec, wprec)

        den = 4 * self.B * self.P
        self.slopes = [(-h * self.S) // den for h in range(self.K + 1)]
        self.elems = group.elements()
        self._exp_cache: dict[int, int] = {0: self.S}
        self.exp_certified_count = 0
        self.exp_max_prec = 0

    def mass_int(self, score_int: int) -> int:
        if score_int in self._exp_cache:
            return self._exp_cache[score_int]
        assert score_int < 0
        prev, prec = ctx.prec, 256 * self.L + 128
        try:
            for _ in range(6):
                ctx.prec = prec
                num_arb, S_arb = arb(fmpz(score_int)), arb(fmpz(self.S))
                assert num_arb.is_exact() and S_arb.is_exact()
                try:
                    n = certified_floor((num_arb / S_arb).exp() * S_arb, f"L={self.L} exp")
                    assert 0 <= n <= self.S
                    self._exp_cache[score_int] = n
                    self.exp_certified_count += 1
                    self.exp_max_prec = max(self.exp_max_prec, prec)
                    return n
                except ValueError:
                    prec *= 2
            raise AssertionError(f"L={self.L}: exp certification failed")
        finally:
            ctx.prec = prev

    def pair_int(
        self,
        g_idx: tuple[int, ...],
        b_card: int,
        h: int,
        T_vec: list[int],
        v_re: list[int],
        v_im: list[int],
    ) -> tuple[int, int]:
        S, slope, ec = self.S, self.slopes[h], self._exp_cache
        e_act = [
            ec[sc] if (sc := slope * T_vec[j]) in ec else self.mass_int(sc)
            for j in g_idx
        ]
        Z_int = sum(e_act) + b_card * S
        z_int = b_card * ((S * S) // Z_int)
        assert z_int > 0
        y_re = y_im = 0
        for j, e_j in zip(g_idx, e_act):
            p_j = (e_j * S) // Z_int
            y_re += (p_j * v_re[j]) // S
            y_im += (p_j * v_im[j]) // S
        return (b_card * y_re * S) // z_int, (b_card * y_im * S) // z_int

    def moment_int(
        self, h: int, T_vec: list[int], v_re: list[int], v_im: list[int]
    ) -> tuple[int, int]:
        lr_re, lr_im = self.pair_int(self.left, len(self.right), h, T_vec, v_re, v_im)
        rl_re, rl_im = self.pair_int(self.right, len(self.left), h, T_vec, v_re, v_im)
        return lr_re + rl_re, lr_im + rl_im

    def compute(self, xs: tuple) -> list[tuple[int, int]]:
        assert len(xs) == self.N
        x_norm = [self.group.norm(x) for x in xs]
        S, M, K, d = self.S, self.M, self.K, self.d
        ones, zeros = [S] * self.N, [0] * self.N

        # Layer 1: one shared moment array m1[r][h] per frequency r and head h, values = 1.
        m1_re: list[list[int]] = []
        for r_elem in self.elems:
            T_vec = [self.group.feature_dot(self.B, r_elem, xj) for xj in x_norm]
            row_m1: list[int] = []
            for h in range(K + 1):
                mr, mi = self.moment_int(h, T_vec, ones, zeros)
                assert mi == 0
                row_m1.append(mr)
            m1_re.append(row_m1)

        # Local postprocessing at each frequency r: P_t, Newton e_j, u_s, and blended V_h.
        val_shift = 324 * self.L  # S * R^132 = 2^(192*L + 132*L)
        v_bound_sq = (4 * self.R * self.R * S) ** 2
        V_re = [[0] * M for _ in range(K + 1)]
        V_im = [[0] * M for _ in range(K + 1)]
        for r_idx in range(M):
            m1_r = m1_re[r_idx]
            # Power sums P_1..P_k via one grid floor per (r, t); Newton uses P_1..P_d.
            P_r: list[tuple[int, int]] = []
            for t in range(1, self.k + 1):
                acc_re = acc_im = 0
                for m_h, (wr, wi) in zip(m1_r, self.weights[t]):
                    acc_re += wr * m_h
                    acc_im += wi * m_h
                P_r.append((acc_re // S, acc_im // S))

            # Rounded Newton recursion e_0..e_d.
            e_r: list[tuple[int, int]] = [(S, 0)]
            for j in range(1, d + 1):
                acc_re = acc_im = 0
                for s in range(j):
                    er, ei = e_r[j - 1 - s]
                    pr, pi = P_r[s]
                    prod_re = er * pr - ei * pi
                    prod_im = er * pi + ei * pr
                    if s & 1:
                        acc_re -= prod_re
                        acc_im -= prod_im
                    else:
                        acc_re += prod_re
                        acc_im += prod_im
                den = j * S
                e_r.append((acc_re // den, acc_im // den))

            # Alternating coefficients u_s = (-1)^s * e_{d-s} for s = 0..d.
            u_r = [
                (-e_r[d - s][0], -e_r[d - s][1]) if (s & 1) else e_r[d - s]
                for s in range(d + 1)
            ]

            # Blended head values V_h(r) = qc_R((sum_s wq_{s+1,h} * u_s) / R^132).
            for h in range(K + 1):
                raw_re = raw_im = 0
                for s, (ur, ui) in enumerate(u_r):
                    wr, wi = self.weights[s + 1][h]
                    raw_re += wr * ur - wi * ui
                    raw_im += wr * ui + wi * ur
                vr, vi = raw_re >> val_shift, raw_im >> val_shift
                assert vr * vr + vi * vi <= v_bound_sq, "Blend.value_bound violated"
                V_re[h][r_idx] = vr
                V_im[h][r_idx] = vi

        # Pack frequency sources into C blocks of size N; padded slots get zero value.
        b_cols = [[self.elems[(p + c * self.N) % M] for p in range(self.N)] for c in range(self.C)]
        slot_re = [
            [[V_re[h][r] if (r := p + c * self.N) < M else 0 for p in range(self.N)] for h in range(K + 1)]
            for c in range(self.C)
        ]
        slot_im = [
            [[V_im[h][r] if (r := p + c * self.N) < M else 0 for p in range(self.N)] for h in range(K + 1)]
            for c in range(self.C)
        ]

        # Layer 2: shared scores with target token and frequency source, one final qc_R floor.
        stage2: dict = {}
        scale_shift = 132 * self.L
        for a in dict.fromkeys(x_norm):
            tot_re = tot_im = 0
            for c in range(self.C):
                T_vec = [self.group.feature_dot(self.B, a, b_elem) for b_elem in b_cols[c]]
                s_re_c, s_im_c = slot_re[c], slot_im[c]
                for h in range(K + 1):
                    mr, mi = self.moment_int(h, T_vec, s_re_c[h], s_im_c[h])
                    tot_re += mr
                    tot_im += mi
            stage2[a] = ((tot_re << scale_shift) // M, (tot_im << scale_shift) // M)

        return [stage2[a] for a in x_norm]


CASES: list[tuple[str, AbelianGroup, int, int, tuple, str]] = [
    (
        "cyclic_Z5_N3_k2",
        AbelianGroup("cyclic", (5,)),
        3,
        2,
        (0, 2, 3),
        "Z_5, N=3, k=2, C=2 padded, self-reuse=0 neg + pos",
    ),
    (
        "cyclic_Z6_N4_k3_dup",
        AbelianGroup("cyclic", (6,)),
        4,
        3,
        (2, 2, 2, 1),
        "Z_6, N=4, k=3, duplicate target, pos + neg",
    ),
    (
        "prod_Z2xZ3_N4_k3_dup",
        AbelianGroup("product", (2, 3)),
        4,
        3,
        ((1, 1), (1, 1), (0, 1), (0, 2)),
        "Z_2xZ_3, N=4, k=3, duplicate target, pos + neg",
    ),
    (
        "xor_Z2_3_N5_k3_dup",
        AbelianGroup("xor", (2, 2, 2)),
        5,
        3,
        (0b001, 0b001, 0b001, 0b000, 0b100),
        "Z_2^3 XOR (P=2), N=5, k=3, mult-3 dup target, counts 0/2/3",
    ),
    (
        "cyclic_Z5_N2_k3_kgtN",
        AbelianGroup("cyclic", (5,)),
        2,
        3,
        (2, 1),
        "Z_5, N=2, k=3>N, C=3 padded, ordered-match neg",
    ),
    (
        "xor_Z2_2_N3_k4_kgtN",
        AbelianGroup("xor", (2, 2)),
        3,
        4,
        (0b01, 0b01, 0b01),
        "Z_2^2 XOR (P=2), N=3, k=4>N, nonzero dup ordered-match neg",
    ),
]


def main() -> int:
    t0 = time.perf_counter()
    xcheck_lines: list[str] = []
    for t_chk in (1, 2):
        wc, pc = certify_shared_weights(4, 2, t_chk, direct=False)
        wd, pd = certify_shared_weights(4, 2, t_chk, direct=True)
        assert wc == wd, f"Weight mismatch at L=4, B=2, t={t_chk}"
        xcheck_lines.append(
            f"- L=4, B=2, t={t_chk} (K=192): {len(wc)} weights exact match (closed {pc}b vs direct {pd}b)"
        )

    tot_entries = pos_n = neg_n = kgtN_n = 0
    g_num, g_den, g_meta = -1, 1, None
    case_lines: list[str] = []

    for name, group, N, k, xs, note in CASES:
        ts = time.perf_counter()
        net = SharedMomentNetwork(group, N, k)
        S = net.S
        exp = distinct_subset_counts(group, xs, net.d)
        raw = net.compute(xs)
        rec = [(2 * re + S) // (2 * S) for re, _ in raw]
        dec = [2 * re > S for re, _ in raw]
        assert rec == exp, f"{name}: got={rec}, exp={exp}"
        assert dec == [c > 0 for c in exp], f"{name}: dec mismatch"

        c_max = -1
        for idx, ((re_i, im_i), cnt) in enumerate(zip(raw, exp)):
            l1 = abs(re_i - cnt * S) + abs(im_i)
            assert 2 * l1 < S, f"{name} idx={idx}: L1 residual >= 1/2"
            c_max = max(c_max, l1)
            if l1 * g_den > g_num * S:
                g_num, g_den, g_meta = l1, S, (name, group.label, N, group.M, k, idx, net.L)
            tot_entries += 1
            pos_n += cnt > 0
            neg_n += cnt == 0
        kgtN_n += k > N
        dt = time.perf_counter() - ts

        case_lines.append(
            f"- {name}: {group.label}, N={N}, M={group.M}, P={group.P}, k={k} (d={net.d}), "
            f"C={net.C}, B={net.B}, L={net.L}, K={net.K}, S=2^{192*net.L} | {note}"
        )
        case_lines.append(
            f"    xs={list(xs)} -> counts={rec}, dec={dec}, "
            f"max_L1={format_ratio(c_max, S)} (bits={c_max.bit_length()}/{192*net.L}), "
            f"w_prec={net.weight_max_prec}b, exp={net.exp_certified_count} (max={net.exp_max_prec}b), {dt:.2f}s"
        )

    assert g_meta is not None
    m_name, m_grp, m_N, m_M, m_k, m_idx, m_L = g_meta
    report = "\n".join([
        "Fixed-grid shared-moment distinct two-layer check (check_shared.py)",
        "====================================================================",
        "Status: PASS",
        f"Cases: {len(CASES)} (k>N: {kgtN_n}) | Entries: {tot_entries} (pos={pos_n}, neg={neg_n})",
        "Checks: exact unordered distinct subset counts, threshold (re > 1/2 <=> count > 0), 2*(|re - c*S| + |im|) < S, Blend.value_bound",
        "",
        "Closed-form vs direct shared weight cross-check:",
        *xcheck_lines,
        "",
        "Case results:",
        *case_lines,
        "",
        f"Largest raw residual L1: {format_ratio(g_num, g_den)} "
        f"(bits={g_num.bit_length()}/{192*m_L}, L={m_L}, 2*num<S={2*g_num < g_den}, "
        f"case={m_name}, group={m_grp}, N={m_N}, M={m_M}, k={m_k}, idx={m_idx})",
        f"Elapsed: {time.perf_counter() - t0:.2f}s",
    ]) + "\n"

    (_WORK_DIR / "shared_results.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
