"""Certified-floor end-to-end check of fixed-grid MatchK.two_layers.

Mirrors `Grid.q R t = floor(t * S) / S` with `d = k - 1`, `C = ceil(M / N)`,
`L = k * max(2, ceil(log2(max(M, N + 3))))`, `K = 48*L`, `S = 2^(192*L)`,
unfilled slots zero, and exact signed `//` on each `RoundedPower.power` multiply.
"""
from __future__ import annotations

from decimal import Decimal, localcontext
import itertools
import math
import time
from flint import acb, arb, ctx, fmpz

_WEIGHT_CACHE: dict[int, tuple[list[tuple[int, int]], int]] = {}
_GRID_VERIFIED: set[int] = set()


def certified_floor(x: arb, label: str) -> int:
    assert isinstance(x, arb) and x.is_finite(), f"{label}: non-finite {x}"
    n = x.floor().unique_fmpz()
    if n is None:
        raise ValueError(f"{label}: non-unique floor for {x}")
    assert arb(n) <= x and x < arb(n + 1), f"{label}: floor check failed"
    return int(n)

def format_ratio(num: int, den: int) -> str:
    with localcontext() as dctx:
        dctx.prec = max(60, len(str(den)) + 20)
        return f"{Decimal(num) / Decimal(den):.6e}"

def binary_phase_sum(L: int, M: int, a: int, b: int) -> int:
    assert 0 <= a < (1 << L) and 0 <= b < M
    return sum(((1 << t) * b) % M for t in range(a.bit_length()) if (a >> t) & 1)

def power_int(ar: int, ai: int, d: int, S: int) -> tuple[int, int]:
    """Exact `RoundedPower.power (2^L) a d` with signed floor division `//`."""
    pr, pi = S, 0
    for _ in range(d):
        pr, pi = (pr * ar - pi * ai) // S, (pr * ai + pi * ar) // S
    return pr, pi

def dp_counts(xs: tuple[int, ...], M: int, d: int) -> list[int]:
    """Independent cyclic histogram DP oracle for `KIdentity.count x d i`."""
    hist = [0] * M
    for v in xs:
        hist[v % M] += 1
    nz = [(r, c) for r, c in enumerate(hist) if c]
    dp = [1] + [0] * (M - 1)
    for _ in range(d):
        nxt = [0] * M
        for r, ways in enumerate(dp):
            if ways:
                for v, mult in nz:
                    nxt[(r + v) % M] += ways * mult
        dp = nxt
    assert sum(dp) == len(xs) ** d
    return [dp[(-v) % M] for v in xs]

def brute_counts(xs: tuple[int, ...], M: int, d: int) -> list[int]:
    mods = [v % M for v in xs]
    out = [0] * len(mods)
    for tup in itertools.product(mods, repeat=d):
        s = sum(tup) % M
        for i, xi in enumerate(mods):
            out[i] += (xi + s) % M == 0
    return out

def verify_grid(L: int) -> None:
    if L in _GRID_VERIFIED:
        return
    S, prev = 1 << (192 * L), ctx.prec
    try:
        ctx.prec = 300 * L + 128
        S_arb = arb(fmpz(S))
        assert S_arb.is_exact()
        assert certified_floor(arb(0) * S_arb, f"L={L} q(0)") == 0
        assert certified_floor(arb(1) * S_arb, f"L={L} q(1)") == S
        assert certified_floor(arb(-192 * L).exp() * S_arb, f"L={L} keep") == 0
        _GRID_VERIFIED.add(L)
    finally:
        ctx.prec = prev


def _certify_weights(L: int, direct: bool) -> tuple[list[tuple[int, int]], int]:
    """Certified floors of `S * PhaseKernel.weight(L, h)` (closed-form or direct)."""
    if not direct and L in _WEIGHT_CACHE:
        return _WEIGHT_CACHE[L]
    K, S, prev, prec = 48 * L, 1 << (192 * L), ctx.prec, (1200 if direct else 400) * L + 256
    try:
        for _ in range(6):
            ctx.prec = prec
            S_arb = arb(fmpz(S))
            assert S_arb.is_exact()
            w = acb(arb(0), arb(fmpz(8 * L)) * arb.pi())
            try:
                out: list[tuple[int, int]] = []
                if direct:
                    coeffs = [acb(1)]
                    for m in range(K):
                        coeffs.append(coeffs[-1] * (m + w) / (m + 1))
                    for h in range(K + 1):
                        tot = sum((arb(fmpz(math.comb(m, h))) * coeffs[m] for m in range(h, K + 1)), acb(0))
                        mon = -tot if (h & 1) else tot
                        out.append((certified_floor(mon.real * S_arb, "dre"), certified_floor(mon.imag * S_arb, "dim")))
                else:
                    a = acb(1)
                    for j in range(1, K + 1):
                        a = a * (w + j) / j
                    for h in range(K + 1):
                        out.append((certified_floor(a.real * S_arb, "wre"), certified_floor(a.imag * S_arb, "wim")))
                        if h < K:
                            a = -a * (K - h) / (h + 1) * (w + h) / (w + h + 1)
                    _WEIGHT_CACHE[L] = (out, prec)
                return out, prec
            except ValueError:
                prec *= 2
        raise AssertionError(f"L={L}: weight certification failed (direct={direct})")
    finally:
        ctx.prec = prev


class MatchKFloorNetwork:
    """Exact integer-scaled simulator of fixed-grid `MatchK.two_layers`."""

    def __init__(self, N: int, M: int, k: int) -> None:
        assert N >= 2 and M >= 1 and k >= 1
        self.N, self.M, self.k, self.d = N, M, k, k - 1
        self.C = (M + N - 1) // N
        assert M <= self.C * N and self.C <= M
        self.L = k * max(2, (max(M, N + 3) - 1).bit_length())
        self.K, self.S = 48 * self.L, 1 << (192 * self.L)
        assert self.L >= 2 and max(N, M, (N + 3) ** self.d) <= (1 << self.L)
        self.left, self.right = tuple(range(N // 2)), tuple(range(N // 2, N))
        verify_grid(self.L)
        self.weights, self.weight_prec = _certify_weights(self.L, direct=False)
        den = 4 * self.L * M
        self.slopes = [(-h * self.S) // den for h in range(self.K + 1)]
        self._bps = [[binary_phase_sum(self.L, M, a, b) for b in range(M)] for a in range(M)]
        self._b_cols = [[(p + c * N) % M for p in range(N)] for c in range(self.C)]
        self._exp_cache: dict[int, int] = {0: self.S}
        self.exp_certified_count = self.exp_max_prec = 0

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

    def pair_int(self, g_idx: tuple[int, ...], b_card: int, h: int, bps_vec: list[int], v_re: list[int], v_im: list[int]) -> tuple[int, int]:
        S, slope, ec = self.S, self.slopes[h], self._exp_cache
        e_act = [ec[sc] if (sc := slope * bps_vec[j]) in ec else self.mass_int(sc) for j in g_idx]
        Z_int = sum(e_act) + b_card * S
        z_int = b_card * ((S * S) // Z_int)
        assert z_int > 0
        y_re = y_im = 0
        for j, e_j in zip(g_idx, e_act):
            p_j = (e_j * S) // Z_int
            y_re, y_im = y_re + (p_j * v_re[j]) // S, y_im + (p_j * v_im[j]) // S
        return (b_card * y_re * S) // z_int, (b_card * y_im * S) // z_int

    def bank_int(self, a: int, b_vec: list[int], v_re: list[int], v_im: list[int]) -> tuple[int, int]:
        acc_re = acc_im = 0
        nl, nr, bps_vec = len(self.left), len(self.right), [self._bps[a][b] for b in b_vec]
        for h, (wr, wi) in enumerate(self.weights):
            lr_re, lr_im = self.pair_int(self.left, nr, h, bps_vec, v_re, v_im)
            rl_re, rl_im = self.pair_int(self.right, nl, h, bps_vec, v_re, v_im)
            m_re, m_im = lr_re + rl_re, lr_im + rl_im
            acc_re, acc_im = acc_re + wr * m_re - wi * m_im, acc_im + wr * m_im + wi * m_re
        return acc_re // self.S, acc_im // self.S

    def compute(self, xs: tuple[int, ...]) -> list[tuple[int, int]]:
        assert len(xs) == self.N
        x_mod, S = [v % self.M for v in xs], self.S
        ones, zeros = [S] * self.N, [0] * self.N
        mid_re, mid_im = [], []
        for c in range(self.C):
            col = [
                power_int(*self.bank_int(r, x_mod, ones, zeros), self.d, S) if (r := p + c * self.N) < self.M else (0, 0)
                for p in range(self.N)
            ]
            mid_re.append([z[0] for z in col])
            mid_im.append([z[1] for z in col])
        stage2: dict[int, tuple[int, int]] = {}
        for a in dict.fromkeys(x_mod):
            s_re = s_im = 0
            for c in range(self.C):
                or_re, or_im = self.bank_int(a, self._b_cols[c], mid_re[c], mid_im[c])
                s_re, s_im = s_re + or_re, s_im + or_im
            stage2[a] = (s_re // self.M, s_im // self.M)
        return [stage2[a] for a in x_mod]


def main() -> int:
    t0 = time.perf_counter()
    xcheck = []
    for L_chk in (2, 3):
        wc, pc = _certify_weights(L_chk, direct=False)
        wd, pd = _certify_weights(L_chk, direct=True)
        assert wc == wd, f"Weight mismatch at L={L_chk}"
        xcheck.append(f"- L={L_chk} (K={48*L_chk}): {len(wc)} weights exact match (closed {pc}b vs direct {pd}b)")

    suites = [
        ("k1_N2_M4", 2, 4, 1, [(0, 0), (0, 3), (1, 2), (2, 2)]),
        ("k1_N3_M5_nonmult", 3, 5, 1, [(0, 2, 4), (1, 3, 4), (0, 0, 0)]),
        ("k1_N2_M7_C4", 2, 7, 1, [(0, 6), (3, 5), (-7, -1)]),
        ("k1_N4_M3_C1", 4, 3, 1, [(0, 1, 2, 0), (1, 2, 1, 2)]),
        ("k2_N2_M4_exhaustive", 2, 4, 2, list(itertools.product(range(4), repeat=2))),
        ("k2_N3_M5_nonmult", 3, 5, 2, [(1, 4, 2), (1, 1, 2), (0, 0, 3), (2, 3, 3)]),
        ("k2_N2_M7_C4", 2, 7, 2, [(3, 4), (1, 2), (0, 5), (3, 3)]),
        ("k2_N4_M3_C1", 4, 3, 2, [(1, 2, 1, 0), (1, 1, 1, 1)]),
        ("k3_N2_M4_kgtN_exh", 2, 4, 3, list(itertools.product(range(4), repeat=2))),
        ("k3_N3_M7_C3", 3, 7, 3, [(2, 2, 3), (1, 1, 4), (6, 5, 3), (0, 2, 4)]),
        ("k3_N5_M10_target", 5, 10, 3, [(2, 3, 5, 1, 9), (1, 1, 1, 1, 1)]),
        ("k4_N2_M5_C3_kgtN", 2, 5, 4, [(1, 2), (2, 2), (4, 3), (0, 1)]),
        ("k4_N3_M7_C3_kgtN", 3, 7, 4, [(1, 2, 3), (1, 1, 1), (6, 6, 4), (-1, 3, -2)]),
        ("k4_N4_M6_nonmult", 4, 6, 4, [(1, 1, 2, 3), (1, 1, 1, 1)]),
        ("k5_N2_M7_C4_kgtN", 2, 7, 5, [(0, 2), (1, 1), (1, 3), (6, 5)]),
        ("k5_N3_M8_C3_kgtN", 3, 8, 5, [(1, 3, 5), (2, 2, 4), (7, 5, 4)]),
        ("k5_N4_M9_C3_kgtN", 4, 9, 5, [(1, 2, 2, 5), (1, 1, 1, 1)]),
        ("k8_N2_M5_C3_kgtN", 2, 5, 8, [(1, 2), (1, 1), (0, 3)]),
        ("k8_N3_M7_C3_kgtN", 3, 7, 8, [(1, 2, 4), (1, 1, 1), (6, 5, 0)]),
    ]

    tot_cases = tot_entries = brute_n = pos_n = neg_n = 0
    g_num, g_den, g_meta = -1, 1, None
    cert_lines, suite_lines = [], []
    for name, N, M, k, cases in suites:
        ts = time.perf_counter()
        net = MatchKFloorNetwork(N, M, k)
        S, s_entries, s_max, samples = net.S, 0, -1, []
        for xs in cases:
            exp = dp_counts(xs, M, net.d)
            if N ** net.d <= 1024:
                assert exp == brute_counts(xs, M, net.d)
                brute_n += 1
            raw = net.compute(xs)
            rec, dec = [(2 * r + S) // (2 * S) for r, _ in raw], [2 * r > S for r, _ in raw]
            assert rec == exp and dec == [c > 0 for c in exp], f"{name} xs={xs}: got={rec}, exp={exp}"
            for idx, ((re_i, im_i), cnt) in enumerate(zip(raw, exp)):
                l1 = abs(re_i - cnt * S) + abs(im_i)
                assert 2 * l1 < S, f"{name} xs={xs} i={idx}: l1 >= S/2"
                s_max = max(s_max, l1)
                if l1 * g_den > g_num * S:
                    g_num, g_den, g_meta = l1, S, (name, xs, N, M, k, idx, net.L)
                s_entries, pos_n, neg_n = s_entries + 1, pos_n + (cnt > 0), neg_n + (cnt == 0)
            if len(cases) <= 4:
                samples.append(f"    xs={list(xs)} -> counts={rec}, dec={dec}")
        dt = time.perf_counter() - ts
        tot_cases, tot_entries = tot_cases + len(cases), tot_entries + s_entries
        cert_lines.append(f"- {name}: N={N}, M={M}, k={k} (d={net.d}), C={net.C}, L={net.L}, K={net.K}, S=2^{192*net.L}; w_prec={net.weight_prec}b; exp={net.exp_certified_count} (max={net.exp_max_prec}b)")
        suite_lines.append(f"- {name}: {len(cases)} cases, {s_entries} entries, max_L1={format_ratio(s_max, S)} (bits={s_max.bit_length()}/{192*net.L}), {dt:.2f}s")
        suite_lines.extend(samples)

    assert g_meta is not None
    m_name, m_xs, m_N, m_M, m_k, m_idx, m_L = g_meta
    print("\n".join([
        "Fixed-grid MatchK.two_layers certified-floor check (check_matchk.py)",
        "====================================================================",
        "Status: PASS",
        f"Suites: {len(suites)} | Cases: {tot_cases} | Entries: {tot_entries} (pos={pos_n}, neg={neg_n})",
        f"Oracle cross-checks (cyclic DP vs brute force): {brute_n} cases",
        "Checks: exact counts, MatchK.solves (re > 1/2 <=> count > 0), 2*(|re - c*S| + |im|) < S",
        "", "Closed-form vs direct weight cross-check:", *xcheck,
        "", "Certified network configurations:", *cert_lines,
        "", "Suite results:", *suite_lines,
        "", f"Largest raw residual L1: {format_ratio(g_num, g_den)} "
        f"(bits={g_num.bit_length()}/{192*m_L}, L={m_L}, 2*num<S={2*g_num < g_den}, "
        f"suite={m_name}, xs={list(m_xs)}, N={m_N}, M={m_M}, k={m_k}, idx={m_idx})",
        f"Elapsed: {time.perf_counter() - t0:.2f}s",
    ]))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
