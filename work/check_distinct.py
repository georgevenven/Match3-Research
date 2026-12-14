"""Standard-library numerical test of Newton elementary symmetric e_j and target
exclusion on cyclic, XOR, and mixed product groups (d = k - 1):
  1. Newton e_j(r) vs direct sum_{|U|=j} prod_{u in U} chi_r(x_u).
  2. Global zero-sum count vs (1/|G|) sum_r e_d(r).
  3. Index-excluded count vs (1/|G|) sum_r sum_{t=0}^d (-1)^t chi_r(x_i)^(t+1) e_{d-t}(r).
"""
from __future__ import annotations

import cmath
from functools import lru_cache
import itertools
import math
from pathlib import Path
import time

TOL = 1e-10
COUNT_KEYS = ("ms", "dups", "all_eq", "newton", "glob", "excl", "k_gt_n")
ERR_KEYS = ("max_n", "max_g", "max_e")

@lru_cache(maxsize=None)
def group_data(mods: tuple[int, ...]):
    elems = list(itertools.product(*(range(m) for m in mods)))
    order, idx = len(elems), {e: i for i, e in enumerate(elems)}
    add = [[idx[tuple((a + b) % m for a, b, m in zip(u, v, mods))] for v in elems] for u in elems]
    chi = [
        [cmath.exp(2j * math.pi * sum(ra * ga / m for ra, ga, m in zip(r, g, mods))) for g in elems]
        for r in elems
    ]
    assert all(abs(sum(chi[r][g] for r in range(order)) / order - (g == 0)) <= TOL for g in range(order))
    if all(m == 2 for m in mods):
        assert all(
            abs(chi[r][g] - (-1.0 if (r & g).bit_count() & 1 else 1.0)) <= TOL
            for r in range(order) for g in range(order)
        )
    return order, add, chi

@lru_cache(maxsize=None)
def combs_by_n(n: int):
    return tuple(tuple(itertools.combinations(range(n), d)) for d in range(n + 1))

def newton_e(z: list[complex], d_max: int) -> list[complex]:
    p, zp = [0j] * (d_max + 1), [1 + 0j] * len(z)
    for m in range(1, d_max + 1):
        zp = [a * b for a, b in zip(zp, z)]
        p[m] = sum(zp)
    e = [1 + 0j] + [0j] * d_max
    for m in range(1, d_max + 1):
        e[m] = sum((-e[m - t] * p[t] if (t - 1) & 1 else e[m - t] * p[t]) for t in range(1, m + 1)) / m
    return e

def direct_e(z: list[complex], d_max: int) -> list[complex]:
    n, combs = len(z), combs_by_n(len(z))
    return [
        sum(math.prod((z[u] for u in c), start=1 + 0j) for c in combs[d]) if d <= n else 0j
        for d in range(d_max + 1)
    ]

def excl_formula(e_by_r: list[list[complex]], chi: list[list[complex]], xi: int, d: int) -> complex:
    tot = 0j
    for r, er in enumerate(e_by_r):
        zi = chi[r][xi]
        zp, acc = zi, 0j
        for t in range(d + 1):
            acc += (-zp if t & 1 else zp) * er[d - t]
            zp *= zi
        tot += acc
    return tot / len(e_by_r)

def gsum(x: tuple[int, ...], idxs: tuple[int, ...], add: list[list[int]]) -> int:
    s = 0
    for u in idxs:
        s = add[s][x[u]]
    return s

def subset_counts(x: tuple[int, ...], add: list[list[int]], d_max: int):
    n, combs = len(x), combs_by_n(len(x))
    cnt_all, cnt_excl = [0] * (d_max + 1), [[0] * (d_max + 1) for _ in range(n)]
    for d in range(min(d_max, n) + 1):
        for c in combs[d]:
            s = gsum(x, c, add)
            cnt_all[d] += s == 0
            for i in range(n):
                if i not in c and add[x[i]][s] == 0:
                    cnt_excl[i][d] += 1
    return cnt_all, cnt_excl

def check_multiset(mods: tuple[int, ...], x: tuple[int, ...], ks: tuple[int, ...], st: dict) -> None:
    order, add, chi = group_data(mods)
    n, d_max = len(x), max(ks) - 1
    cnt_all, cnt_excl = subset_counts(x, add, d_max)
    e_by_r = []
    for r in range(order):
        z = [chi[r][xi] for xi in x]
        en, ed = newton_e(z, d_max), direct_e(z, d_max)
        err_n = max(abs(a - b) for a, b in zip(en, ed))
        assert err_n <= TOL, f"Newton err {err_n} on {mods} x={x} r={r}"
        st["newton"] += d_max + 1
        st["max_n"] = max(st["max_n"], err_n)
        e_by_r.append(en)
    for k in ks:
        d = k - 1
        err_g = abs(sum(er[d] for er in e_by_r) / order - cnt_all[d])
        assert err_g <= TOL, f"Global err {err_g} on {mods} x={x} k={k}"
        st["glob"] += 1
        st["max_g"] = max(st["max_g"], err_g)
        for i, xi in enumerate(x):
            err_e = abs(excl_formula(e_by_r, chi, xi, d) - cnt_excl[i][d])
            assert err_e <= TOL, f"Excl err {err_e} on {mods} x={x} k={k} i={i}"
            st["excl"] += 1
            st["k_gt_n"] += k > n
            st["max_e"] = max(st["max_e"], err_e)
    uniq = len(set(x))
    st["ms"] += 1
    st["dups"] += uniq < n
    st["all_eq"] += uniq == 1

def value_vs_index_demo() -> list[str]:
    cases = [("Z_5 partial duplicate", (5,), (1, 1, 2, 2, 3), 3, 0), ("Z_6 all-equal", (6,), (2, 2, 2), 3, 0)]
    lines = ["Value-vs-index deletion failure examples (index deletion matches; value deletion fails):"]
    for label, mods, x, k, i in cases:
        order, add, chi = group_data(mods)
        d, xi = k - 1, x[i]
        hits = [c for c in itertools.combinations(range(len(x)), d) if add[xi][gsum(x, c, add)] == 0]
        idx_subs = [c for c in hits if i not in c]
        val_subs = [c for c in hits if all(x[u] != xi for u in c)]
        f_val = excl_formula([newton_e([chi[r][v] for v in x], d) for r in range(order)], chi, xi, d)
        err_i, err_v = abs(f_val - len(idx_subs)), abs(f_val - len(val_subs))
        assert err_i <= TOL and len(val_subs) != len(idx_subs) and err_v >= 1.0 - TOL
        lines.append(
            f"  - {label}: G={mods}, x={list(x)}, k={k} (d={d}), target i={i} (x_i={xi}): "
            f"index-del={len(idx_subs)} {idx_subs}, value-del={len(val_subs)} {val_subs}, "
            f"Fourier/Newton={f_val.real:.6f}{f_val.imag:+.1e}j (|err_idx|={err_i:.2e}, |err_val|={err_v:.2e})"
        )
    return lines

def run_suite(name: str, items):
    t0 = time.perf_counter()
    st = {**{k: 0 for k in COUNT_KEYS}, **{k: 0.0 for k in ERR_KEYS}}
    for mods, x, ks in items:
        check_multiset(mods, x, ks, st)
    total = st["newton"] + st["glob"] + st["excl"]
    return st, (
        f"  - {name}: multisets={st['ms']} (dup={st['dups']}, all_eq={st['all_eq']}), "
        f"checks={total} (newton={st['newton']}, global={st['glob']}, excl={st['excl']}, k>N_excl={st['k_gt_n']}), "
        f"max_err=(newton={st['max_n']:.2e}, global={st['max_g']:.2e}, excl={st['max_e']:.2e}), "
        f"{time.perf_counter() - t0:.2f}s"
    )

def main() -> int:
    t0, cwr = time.perf_counter(), itertools.combinations_with_replacement
    suites = [
        ("Cyclic exhaustive (N=2..5, N<M<=2N, k=1..N+1)", [
            ((M,), x, tuple(range(1, N + 2)))
            for N in range(2, 6) for M in range(N + 1, 2 * N + 1) for x in cwr(range(M), N)
        ]),
        ("XOR exhaustive (Z_2^2 N=2..3, Z_2^3 N=2..4, k=1..N+2)", [
            (mods, x, tuple(range(1, N + 3)))
            for mods, ns in [((2, 2), (2, 3)), ((2, 2, 2), (2, 3, 4))]
            for N in ns for x in cwr(range(math.prod(mods)), N)
        ]),
        ("Product exhaustive (Z_2xZ_3, Z_2xZ_4, Z_3xZ_3, Z_2xZ_2xZ_3)", [
            (mods, x, tuple(range(1, N + 2)))
            for mods, ns in [((2, 3), (2, 3, 4)), ((2, 4), (2, 3, 4)), ((3, 3), (2, 3)), ((2, 2, 3), (2, 3))]
            for N in ns for x in cwr(range(math.prod(mods)), N)
        ]),
        ("Targeted duplicates, all-equal, k>N (cyclic, Z_2^4, mixed)", [
            ((7,), (0,) * 4, tuple(range(1, 8))), ((6,), (2,) * 6, tuple(range(1, 9))),
            ((9,), (1, 1, 1, 3, 3, 6), tuple(range(1, 9))), ((2, 2, 2), (3,) * 4, tuple(range(1, 7))),
            ((2, 2, 2, 2), (5,) * 5, tuple(range(1, 8))), ((2, 2, 2, 2), (1, 1, 2, 3, 4, 7), tuple(range(1, 9))),
            ((2, 2, 3), (7,) * 6, tuple(range(1, 9))), ((2, 6), (1, 1, 5, 5, 6), tuple(range(1, 8))),
        ]),
    ]
    res = [run_suite(name, items) for name, items in suites]
    st_all, lines = [s for s, _ in res], [l for _, l in res]
    tot = {**{k: sum(s[k] for s in st_all) for k in COUNT_KEYS}, **{k: max(s[k] for s in st_all) for k in ERR_KEYS}}
    report = "\n".join([
        "Newton Elementary Symmetric & Target Exclusion Numerical Verification",
        "=====================================================================",
        f"Status: PASS (tolerance = {TOL:.1e}, IEEE-754 float64)",
        "Scope note: Finite numerical check over tested groups/multisets; not a general proof.",
        f"Totals: multisets={tot['ms']} (with_duplicates={tot['dups']}, all_equal={tot['all_eq']})",
        f"Exact check counts: total={tot['newton'] + tot['glob'] + tot['excl']} (newton_ej={tot['newton']}, "
        f"global_ed={tot['glob']}, target_excl={tot['excl']}, of_which_k_gt_N={tot['k_gt_n']})",
        f"Max residuals: newton_ej={tot['max_n']:.3e}, global_ed={tot['max_g']:.3e}, target_excl={tot['max_e']:.3e}",
        "", "Suites:", *lines, "", *value_vs_index_demo(), "",
        f"Elapsed: {time.perf_counter() - t0:.2f}s",
    ]) + "\n"
    Path(__file__).with_name("distinct_results.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
