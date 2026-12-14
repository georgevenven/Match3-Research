"""Certified-floor end-to-end check of fixed-grid Newton distinct k-matching.

Reuses `MatchKFloorNetwork.bank_int` (and its `L`, `C`, `K`, `S` budget) from
`work/check_matchk.py` without modifying any other files.
"""
from __future__ import annotations

import itertools
from pathlib import Path
import sys

_WORK_DIR = Path(__file__).resolve().parent
if str(_WORK_DIR) not in sys.path:
    sys.path.insert(0, str(_WORK_DIR))

from check_matchk import MatchKFloorNetwork, format_ratio


def distinct_counts(xs: tuple[int, ...], M: int, d: int) -> list[int]:
    """Independent combinations oracle for unordered distinct d-subsets excluding i."""
    mods = [v % M for v in xs]
    n = len(mods)
    out = []
    for i, xi in enumerate(mods):
        others = [mods[j] for j in range(n) if j != i]
        out.append(sum(1 for comb in itertools.combinations(others, d) if (xi + sum(comb)) % M == 0))
    return out


def distinct_grid_compute(net: MatchKFloorNetwork, xs: tuple[int, ...]) -> list[tuple[int, int]]:
    """Fixed-grid Newton distinct matching of order k = d + 1 via `net.bank_int`."""
    N, M, d, C, S = net.N, net.M, net.d, net.C, net.S
    assert len(xs) == N
    x_mod = [v % M for v in xs]
    ones, zeros = [S] * N, [0] * N

    # Stage 1: power sums P_t(r) = bank_int((t+1)*r mod M, x, 1) and Newton e_j(r).
    spec: dict[int, tuple[int, int]] = {}
    for t in range(d):
        for r in range(M):
            q = ((t + 1) * r) % M
            if q not in spec:
                spec[q] = net.bank_int(q, x_mod, ones, zeros)

    e_grid: list[list[tuple[int, int]]] = [[(S, 0)] * M]
    for j in range(1, d + 1):
        den = j * S
        row: list[tuple[int, int]] = []
        for r in range(M):
            acc_re = acc_im = 0
            for t in range(j):
                er, ei = e_grid[j - 1 - t][r]
                pr, pi = spec[((t + 1) * r) % M]
                prod_re = er * pr - ei * pi
                prod_im = er * pi + ei * pr
                if t & 1:
                    acc_re -= prod_re
                    acc_im -= prod_im
                else:
                    acc_re += prod_re
                    acc_im += prod_im
            row.append((acc_re // den, acc_im // den))
        e_grid.append(row)

    # Stage 2: for t = 0..d, combine C slots at query (t+1)*x_i mod M with one floor after / M.
    b_cols = [[(p + c * N) % M for p in range(N)] for c in range(C)]
    terms: list[dict[int, tuple[int, int]]] = []
    for t in range(d + 1):
        e_cur = e_grid[d - t]
        val_re = [[e_cur[r][0] if (r := p + c * N) < M else 0 for p in range(N)] for c in range(C)]
        val_im = [[e_cur[r][1] if (r := p + c * N) < M else 0 for p in range(N)] for c in range(C)]
        queries = dict.fromkeys(((t + 1) * xi) % M for xi in x_mod)
        t_out: dict[int, tuple[int, int]] = {}
        for q in queries:
            s_re = s_im = 0
            for c in range(C):
                or_re, or_im = net.bank_int(q, b_cols[c], val_re[c], val_im[c])
                s_re += or_re
                s_im += or_im
            t_out[q] = (s_re // M, s_im // M)
        terms.append(t_out)

    # Alternating sum over t = 0..d (exact on the 1/S grid).
    out: list[tuple[int, int]] = []
    for xi in x_mod:
        tot_re = tot_im = 0
        for t in range(d + 1):
            tr_re, tr_im = terms[t][((t + 1) * xi) % M]
            if t & 1:
                tot_re -= tr_re
                tot_im -= tr_im
            else:
                tot_re += tr_re
                tot_im += tr_im
        out.append((tot_re, tot_im))
    return out


CASES: list[tuple[str, int, int, int, tuple[int, ...], str]] = [
    ("k1_N2_M5_C3_prime", 2, 5, 1, (0, 3), "k=1, prime M, nonmult C=3, pos+neg"),
    ("k1_N3_M4_C2_comp_alleq", 3, 4, 1, (0, 0, -4), "k=1, comp M, all-equal, neg input, pos"),
    ("k2_N2_M7_C4_prime", 2, 7, 2, (3, 4), "k=2, prime M, nonmult C=4, pos"),
    ("k2_N4_M6_C2_comp_dup", 4, 6, 2, (3, 2, 4, 4), "k=2, comp M, nonmult, dup, self-reuse=0, pos+neg"),
    ("k3_N2_M5_C3_kgtN_alleq", 2, 5, 3, (0, 0), "k=3>N, prime M, nonmult C=3, all-equal, neg"),
    ("k3_N3_M6_C2_comp_alleq", 3, 6, 3, (2, 2, 2), "k=3=N, comp M, all-equal, pos"),
    ("k3_N5_M7_C2_prime_dup", 5, 7, 3, (1, 1, 2, 4, -4), "k=3, N=5, prime M, nonmult, dup, neg input, pos+neg"),
    ("k4_N3_M7_C3_prime_kgtN", 3, 7, 4, (1, 2, 4), "k=4>N, prime M, nonmult C=3, neg"),
    ("k4_N5_M6_C2_comp_dup", 5, 6, 4, (1, 1, 2, 2, 3), "k=4, N=5, comp M, nonmult, dup, pos+neg"),
    ("k5_N3_M8_C3_comp_kgtN", 3, 8, 5, (2, 2, 4), "k=5>N, comp M, nonmult C=3, dup, neg"),
    ("k5_N5_M7_C2_prime_dup", 5, 7, 5, (1, 1, 2, 2, 1), "k=5=N, prime M, nonmult, dup, pos"),
]


def main() -> int:
    tot_entries = pos_n = neg_n = kgtN_cases = 0
    g_num, g_den, g_meta = -1, 1, None
    case_lines: list[str] = []

    for name, N, M, k, xs, note in CASES:
        net = MatchKFloorNetwork(N, M, k)
        S = net.S
        exp = distinct_counts(xs, M, net.d)
        raw = distinct_grid_compute(net, xs)
        rec = [(2 * re + S) // (2 * S) for re, _ in raw]
        dec = [2 * re > S for re, _ in raw]
        assert rec == exp, f"{name}: got={rec}, exp={exp}"
        assert dec == [c > 0 for c in exp], f"{name}: dec mismatch"

        c_max = -1
        for idx, ((re_i, im_i), cnt) in enumerate(zip(raw, exp)):
            l1 = abs(re_i - cnt * S) + abs(im_i)
            assert 2 * l1 < S, f"{name} idx={idx}: l1 >= S/2"
            c_max = max(c_max, l1)
            if l1 * g_den > g_num * S:
                g_num, g_den, g_meta = l1, S, (name, xs, N, M, k, idx, net.L)
            tot_entries += 1
            pos_n += cnt > 0
            neg_n += cnt == 0
        kgtN_cases += k > N

        case_lines.append(
            f"- {name}: N={N}, M={M}, k={k} (d={net.d}), C={net.C}, L={net.L}, K={net.K}, S=2^{192*net.L} | {note}"
        )
        case_lines.append(
            f"    xs={list(xs)} -> counts={rec}, dec={dec}, "
            f"max_L1={format_ratio(c_max, S)} (bits={c_max.bit_length()}/{192*net.L}), "
            f"w_prec={net.weight_prec}b, exp={net.exp_certified_count} (max={net.exp_max_prec}b)"
        )

    assert g_meta is not None
    m_name, m_xs, m_N, m_M, m_k, m_idx, m_L = g_meta
    report = "\n".join([
        "Fixed-grid Newton distinct k-matching check (check_distinct_grid.py)",
        "====================================================================",
        "Status: PASS",
        f"Cases: {len(CASES)} (k>N: {kgtN_cases}) | Entries: {tot_entries} (pos={pos_n}, neg={neg_n})",
        "Checks: exact combinations-excluding-i counts, threshold (re > 1/2 <=> count > 0), 2*(|re - c*S| + |im|) < S",
        "",
        "Case results:",
        *case_lines,
        "",
        f"Largest raw residual L1: {format_ratio(g_num, g_den)} "
        f"(bits={g_num.bit_length()}/{192*m_L}, L={m_L}, 2*num<S={2*g_num < g_den}, "
        f"case={m_name}, xs={list(m_xs)}, N={m_N}, M={m_M}, k={m_k}, idx={m_idx})",
    ]) + "\n"

    (_WORK_DIR / "distinct_grid_results.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
