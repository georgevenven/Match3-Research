#!/usr/bin/env python3
"""Deterministic verification of HashedCounts, DyadicTrials, RandomQuadratic,
RandomBatch, and ConstantBridge (with sparse exact p=32768 N^2 expansion)."""
from collections import Counter
from pathlib import Path
import argparse, math, random, time

P_CONST = 32768
dyad = lambda v: 1 if v <= 1 else 1 << (v - 1).bit_length()
code_tag = lambda u, v, r: 1 if r == u else (3 if r == v else 0)
target_tag = lambda u, v: 2 if u == v else 4
cubic_enc = lambda C, b, t, c, h, x, s: (3 * (x % b + 3 * b * s) + C - (t % b + c * b + 3 * b * h)) % C


def schedule(n: int, m: int):
    B, K = dyad(10 * n * n), dyad(9 * m)
    T, C, b = K * B, n * n, 2 * ((n * n) // 180) - 1
    assert n >= 19 and C >= 360 and 9 * m <= T and 3 <= B and 10 * n * n <= B <= 32 * n * n
    assert (B & (B - 1)) == 0 == (K & (K - 1)) and b > 0 and 90 * b <= C
    assert math.gcd(b, P_CONST) == 1 and 3 * B <= b * P_CONST
    return B, K, T, C, b


def brute_spec(x: list[int], mod: int, strict: bool) -> list[int]:
    n = len(x)
    return [sum(1 for j in range(n) if not (strict and j == i)
                for k in range(n) if not (strict and (k == i or k == j))
                and (x[i] + x[j] + x[k]) % mod == 0) for i in range(n)]


def oracle_mod(y: list[int], mod: int, strict: bool) -> list[int]:
    freq = Counter(y)
    return [sum(cnt - (strict and (yi == need)) - (strict and (yj == need))
                for j, yj in enumerate(y) if not (strict and j == i)
                for need in ((-yi - yj) % mod,) if (cnt := freq.get(need, 0)))
            for i, yi in enumerate(y)]


def bridge_sparse(y: list[int], C: int, B: int, b: int, p: int, strict: bool, st: Counter | None = None):
    """Exact sparse equivalent of ConstantBatch.read over p. By CubicTags.test +
    TaggedOracle.pair, tag sum matches iff {y_j%p,y_k%p}={u,v}, so non-occurring
    (u,v) return 0 on every O_C call; non-congruent rows are gated by localEntry."""
    n, res, by_r = len(y), [v % p for v in y], {}
    for i, r in enumerate(res):
        by_r.setdefault(r, []).append(i)
    uniq, cnt, boo, calls, act = sorted(by_r), [0] * n, [False] * n, 0, 0
    for w in (0, 1, 2):
        t, tp = w * B, (w * B) % p
        for idx, u in enumerate(uniq):
            for v in uniq[idx:]:
                ri = (tp - u - v) % p
                rows = by_r.get(ri)
                if not rows:
                    continue
                act += 1
                h, tags = code_tag(u, v, ri) + target_tag(u, v), [code_tag(u, v, r) for r in res]
                assert h < 10
                for c in (0, 1, 2):
                    qv = [cubic_enc(C, b, t, c, h, y[l], tags[l]) for l in range(n)]
                    assert all(0 <= q < C for q in qv)
                    ans = oracle_mod(qv, C, strict)
                    calls += 1
                    for i in rows:
                        cnt[i], boo[i] = cnt[i] + ans[i], boo[i] or (ans[i] > 0)
    if st is not None:
        st["calls"], st["active_wuv"] = st["calls"] + calls, st["active_wuv"] + act
    return cnt, boo


def bridge_full(y: list[int], C: int, B: int, b: int, p: int, strict: bool):
    """Unpruned ConstantBatch.read over all pairs(p); tiny p micro-check ONLY."""
    n, cnt, boo = len(y), [0] * len(y), [False] * len(y)
    for w in (0, 1, 2):
        t = w * B
        for u in range(p):
            for v in range(u, p):
                tags, tg = [code_tag(u, v, val % p) for val in y], target_tag(u, v)
                for h in sorted({tags[i] + tg for i in range(n) if (y[i] + u + v) % p == t % p}):
                    for c in (0, 1, 2):
                        ans = oracle_mod([cubic_enc(C, b, t, c, h, y[l], tags[l]) for l in range(n)], C, strict)
                        for i in range(n):
                            if (y[i] + u + v) % p == t % p and tags[i] + tg == h:
                                cnt[i], boo[i] = cnt[i] + ans[i], boo[i] or (ans[i] > 0)
    return cnt, boo


def run_trials(x: list[int], m: int, strict: bool, seeds: list[int], B: int, K: int, T: int,
               oracle_fn=None, ws=(0, 1, 2), cs=(0, 1, 2)):
    n, inv3 = len(x), pow(3, -1, B)
    oracle_fn = oracle_fn or (lambda y: (c := oracle_mod(y, B, strict), [v > 0 for v in c]))
    cnt, boo, sol_d = [0] * n, [False] * n, [0] * n
    for w in ws:
        lifted = [(3 * v + T - w * m) % T for v in x]
        min_w, min_d, and_w = [10**18] * n, [10**18] * n, [True] * n
        for u in seeds:
            hi = [(((2 * u + 1) * v) % T) // K for v in lifted]
            tr_c, tr_d, tr_b = [0] * n, [0] * n, [False] * n
            for c in cs:
                sh = (c * inv3) % B
                oc, ob = oracle_fn([(h + sh) % B for h in hi])
                for i in range(n):
                    tr_c[i], tr_d[i], tr_b[i] = tr_c[i] + oc[i], tr_d[i] + int(ob[i]), tr_b[i] or ob[i]
            for i in range(n):
                min_w[i], min_d[i], and_w[i] = min(min_w[i], tr_c[i]), min(min_d[i], tr_d[i]), and_w[i] and tr_b[i]
        for i in range(n):
            cnt[i], sol_d[i], boo[i] = cnt[i] + min_w[i], sol_d[i] + min_d[i], boo[i] or and_w[i]
    assert all(boo[i] == (sol_d[i] > 0) == (cnt[i] > 0) for i in range(n))
    return cnt, boo


def make_input(n: int, m: int, kind: str, rng: random.Random) -> list[int]:
    x = [rng.randrange(1, m) for _ in range(n)]
    a, b = rng.randrange(1, m // 3), rng.randrange(1, m // 3)
    c, d = rng.randrange(m // 2 + 1, m - 2), rng.randrange(m // 2 + 1, m - 2)
    if kind == "planted":
        x[0:12] = [0, 0, 0, a, b, m - a - b, c, d, 2 * m - c - d, a, (m - 2 * a) % m, (2 * m - 2 * c) % m]
    else:
        x[0:9] = [a, b, (m - a - b + 1) % m, a, b, m - a - b, c, d, (2 * m - c - d - 1) % m]
    return [v % m for v in x]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20261213)
    ap.add_argument("--out", type=Path, default=Path(__file__).resolve().with_name("dyadic_trials_results.txt"))
    args = ap.parse_args()
    t0, rng, tot = time.perf_counter(), random.Random(args.seed), Counter()

    # 0. Self-checks & exhaustive micro-checks (HashedCounts, DyadicTrials.few, ConstantBatch p=8)
    for _ in range(30):
        mod = rng.choice([17, 64, 361])
        v = [rng.randrange(mod) for _ in range(rng.choice([5, 11, 19]))]
        for st in (False, True):
            assert oracle_mod(v, mod, st) == brute_spec(v, mod, st)
            tot["self_checks"] += 1
    y_e, inv3_e, cols = [0, 37, 219], pow(3, -1, 16), [set() for _ in range(3)]
    gt_e = brute_spec(y_e, 256, False)
    for u in range(256):
        hi = [(((2 * u + 1) * v) % 256) // 16 for v in y_e]
        lbls = [[(h + c * inv3_e) % 16 for h in hi] for c in (0, 1, 2)]
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    hc = [c for c in (0, 1, 2) if (lbls[c][i] + lbls[c][j] + lbls[c][k]) % 16 == 0]
                    assert len(hc) <= 1  # HashedCounts.translate
                    if hc and (y_e[i] + y_e[j] + y_e[k]) % 256 != 0:
                        cols[i].add(u)
            tr = sum(oracle_mod(lbls[c], 16, False)[i] for c in (0, 1, 2))
            assert tr >= gt_e[i] and (u in cols[i] or tr == gt_e[i])
    max_ratio = max((len(c) * 16) / (5 * 9 * 256) for c in cols)
    assert max_ratio <= 1.0  # HashedCounts.rate
    fail_u = set()
    for w in (0, 1, 2):
        lf = [(3 * v + 2048 - 3 * w) % 2048 for v in (1, 2)]
        for i in range(2):
            bad = {u for u in range(2048) for j in range(2) for k in range(2)
                   if (lf[i] + lf[j] + lf[k]) % 2048 != 0 and any(
                       ((((2 * u + 1) * lf[i]) % 2048) // 32 + (((2 * u + 1) * lf[j]) % 2048) // 32 +
                        (((2 * u + 1) * lf[k]) % 2048) // 32 + c) % 64 == 0 for c in (0, 1, 2))}
            assert len(bad) * 2 <= 2048
            fail_u |= bad
    assert len(fail_u) * 2 <= 3 * 2 * 2048  # DyadicTrials.few (r=1)
    y_p8 = [rng.randrange(8) for _ in range(19)]
    for st in (False, True):
        gt8 = brute_spec(y_p8, 8, st)
        assert bridge_full(y_p8, 361, 8, 3, 8, st) == bridge_sparse(y_p8, 361, 8, 3, 8, st) == (gt8, [v > 0 for v in gt8])
    tot["micro_checks"] = 4

    # 1. Actual schedules for N>=19 (19 prime, 21/27/36 div by 3 nonpower, 32 dyadic)
    r_hi, sec1 = 20, []
    for n in (19, 21, 27, 32, 36):
        for m_tag, m in (("N^3", n**3), ("N^4", n**4), ("unrel", 100003)):
            B, K, T, C, b = schedule(n, m)
            assert 810 * P_CONST**2 * r_hi == 3 * r_hi * 3 * 90 * P_CONST**2
            for kind in ("planted", "nearmiss"):
                x = make_input(n, m, kind, rng)
                for st in (False, True):
                    gt, seeds = brute_spec(x, m, st), [rng.randrange(T) for _ in range(r_hi)]
                    ec, eb = run_trials(x, m, st, seeds, B, K, T)
                    assert all(ec[i] >= gt[i] for i in range(n)) and ec == gt and eb == [v > 0 for v in gt]
                    tot["schedule_runs"], tot["schedule_rows"] = tot["schedule_runs"] + 1, tot["schedule_rows"] + n
                    if kind == "planted":
                        sec1.append(f"  N={n:2d} M={m_tag:5s}({m:7d}) [{'strict' if st else 'reuse ':6s}] B={B:5d} "
                                    f"K=2^{K.bit_length()-1:2d} T=2^{T.bit_length()-1:2d} b={b:2d} r={r_hi} "
                                    f"sum_gt={sum(gt):3d} zeros={gt.count(0):2d} exact=True")

    # 2. Insufficient-trial false-positive controls on actual schedules
    sec2, fp_c1, fp_b1, draws1 = [], 0, 0, 0
    for n, m in ((19, 19**3), (21, 100003), (27, 27**4), (32, 32**3), (36, 100003)):
        B, K, T, _, _ = schedule(n, m)
        x = make_input(n, m, "nearmiss", rng)
        for st in (False, True):
            gt = brute_spec(x, m, st)
            gt_b = [v > 0 for v in gt]
            for r_cur, reps in ((1, 25), (2, 25), (4, 25), (20, 10)):
                ov = fpb = 0
                for _ in range(reps):
                    ec, eb = run_trials(x, m, st, [rng.randrange(T) for _ in range(r_cur)], B, K, T)
                    assert all(ec[i] >= gt[i] for i in range(n)) and all((not gt_b[i]) or eb[i] for i in range(n))
                    ov, fpb, tot["fp_draws"] = ov + (ec != gt), fpb + any(eb[i] and not gt_b[i] for i in range(n)), tot["fp_draws"] + 1
                if r_cur == 1:
                    fp_c1, fp_b1, draws1 = fp_c1 + ov, fp_b1 + fpb, draws1 + reps
                if r_cur in (1, 2, 20):
                    sec2.append(f"  N={n:2d} M={m:7d} [{'strict' if st else 'reuse ':6s}] r={r_cur:2d} reps={reps:2d}: "
                                f"over={ov:2d}/{reps} bool_FP={fpb:2d}/{reps} under=0 FN=0 thm={min(1.0, 3*n/2**r_cur):.5f}")
    assert fp_c1 > 0 and fp_b1 > 0

    # 3. Exact N^2 expansion on N=19 via sparse p=32768 table (ConstantBridge + RandomBatch)
    sec3, pruned_ok = [], 0
    for idx in range(3):
        y = make_input(19, 4096, "planted" if idx < 2 else "nearmiss", rng)
        p_occ = {(min(a, b), max(a, b)) for a in {v % P_CONST for v in y} for b in {v % P_CONST for v in y}}
        for st in (False, True):
            sd, gt, chk = Counter(), brute_spec(y, 4096, st), 0
            assert bridge_sparse(y, 361, 4096, 3, P_CONST, st, sd) == (gt, [v > 0 for v in gt])
            tot["bridge_standalone"], tot["sparse_O361_calls"] = tot["bridge_standalone"] + 1, tot["sparse_O361_calls"] + sd["calls"]
            for i in range(19):
                for w in (0, 1, 2):
                    for uc in (y[0] % P_CONST, (y[0] + 7777) % P_CONST):
                        u, v = sorted((uc, (w * 4096 - y[i] - uc) % P_CONST))
                        if (u, v) in p_occ or chk >= 6:
                            continue
                        tags, h = [code_tag(u, v, val % P_CONST) for val in y], code_tag(u, v, y[i] % P_CONST) + target_tag(u, v)
                        for c in (0, 1, 2):
                            assert oracle_mod([cubic_enc(361, 3, w * 4096, c, h, y[l], tags[l]) for l in range(19)], 361, st)[i] == 0
                            pruned_ok += 1
                        chk += 1
    tot["pruned_zero_checks"] = pruned_ok
    r_rb = 18
    for m_tag, m in (("N^3", 19**3), ("N^4", 19**4), ("unrel", 100003)):
        B, K, T, C, b = schedule(19, m)
        x = make_input(19, m, "planted", rng)
        for st in (False, True):
            gt, seeds, sd = brute_spec(x, m, st), [rng.randrange(T) for _ in range(r_rb)], Counter()
            ref = run_trials(x, m, st, seeds, B, K, T)
            got = run_trials(x, m, st, seeds, B, K, T, lambda y, s=st, d=sd: bridge_sparse(y, C, B, b, P_CONST, s, d))
            assert got == ref == (gt, [v > 0 for v in gt])
            tot["random_batch_runs"], tot["sparse_O361_calls"] = tot["random_batch_runs"] + 1, tot["sparse_O361_calls"] + sd["calls"]
            sec3.append(f"  N=19 M={m_tag:5s}({m:6d}) [{'strict' if st else 'reuse ':6s}] r={r_rb}: exact=True realize=True "
                        f"sparse_O361_calls={sd['calls']:4d} (active_wuv={sd['active_wuv']:3d} / nominal={810*P_CONST**2*r_rb})")

    # 4. Negative controls (broken hypotheses caught)
    B19, K19, T19, _, _ = schedule(19, 19**3)
    x_nc = make_input(19, 19**3, "planted", rng)
    gt_nc = brute_spec(x_nc, 19**3, False)
    drop_c2 = sum(any(run_trials(x_nc, 19**3, False, [rng.randrange(T19) for _ in range(8)], B19, K19, T19, cs=(0, 1))[0][i] < gt_nc[i] for i in range(19)) for _ in range(40))
    drop_w2 = sum(ec < g for ec, g in zip(run_trials(x_nc, 19**3, False, [rng.randrange(T19) for _ in range(18)], B19, K19, T19, ws=(0, 1))[0], gt_nc))
    y_cop = [4, 4, 0] + [1] * 16
    bad_cop = sum(a != b for a, b in zip(bridge_sparse(y_cop, 361, 8, 4, 8, False)[0], brute_spec(y_cop, 8, False)))
    ov_90b = int((3 * cubic_enc(441, 5, 0, 0, 0, 4, 3)) % 441 == 0)  # N=21,C=441,b=5 (90*5=450>441)
    assert drop_c2 > 0 and drop_w2 > 0 and bad_cop > 0 and ov_90b == 1
    tot["negative_controls"] = 4

    elapsed = time.perf_counter() - t0
    lines = [
        "Dyadic Trials & RandomQuadratic/ConstantBridge/RandomBatch Test Report",
        "======================================================================",
        f"Status: PASS | seed={args.seed} | elapsed={elapsed:.3f}s",
        (f"Totals: self_checks={tot['self_checks']}, micro_checks={tot['micro_checks']}, "
         f"schedule_runs={tot['schedule_runs']} (rows={tot['schedule_rows']}), fp_draws={tot['fp_draws']}, "
         f"bridge_standalone={tot['bridge_standalone']}, pruned_zero_checks={tot['pruned_zero_checks']}, "
         f"random_batch_runs={tot['random_batch_runs']}, sparse_O361_calls={tot['sparse_O361_calls']}, "
         f"negative_controls={tot['negative_controls']}."),
        "\n0. Self-checks & Exhaustive Micro-checks (HashedCounts, DyadicTrials.few, ConstantBatch p=8)",
        f"  - oracle_mod vs brute_spec: {tot['self_checks']}/{tot['self_checks']} exact (reuse & strict).",
        f"  - Exhaustive ZMod 256 (N=3,B=16,K=16): translate/dominates/clean/rate PASS (max_rate_ratio={max_ratio:.4f} <= 1.0).",
        f"  - Exhaustive ZMod 2048 (N=2,M=3,B=64,K=32,r=1): #failAt={len(fail_u)}, {len(fail_u)*2} <= {6*2048} (DyadicTrials.few PASS).",
        "  - Unpruned vs Sparse ConstantBatch (N=19,C=361,b=3,p=8,B=8): reuse & strict, count & Boolean exact PASS.",
        "\n1. Actual Schedules N>=19 (N in {19,21,27,32,36}; M in {N^3,N^4,100003}; planted+nearmiss; reuse+strict; count+Boolean)",
        f"  - All {tot['schedule_runs']}/{tot['schedule_runs']} runs (r={r_hi}): 0 undercounts, 0 FN, 100% exact Count & Boolean recovery.",
        *sec1,
        "\n2. Insufficient-Trial False-Positive Controls (actual schedules; 0 undercounts & 0 FN across all draws)",
        f"  - r=1 summary: count overcounts in {fp_c1}/{draws1} draws, Boolean FPs in {fp_b1}/{draws1} draws; 0 undercounts, 0 FN.",
        *sec2,
        "\n3. Exact N^2 Expansion on N=19 via Sparse p=32768 Table (ConstantBridge, ConstantBatch, RandomBatch)",
        "  - Pruning proof: By CubicTags.test + TaggedOracle.pair, (u,v) in pairs(p) yields tag-sum match iff {y_j%p,y_k%p}={u,v};",
        "    non-occurring (u,v) return exact 0 on every O_361 call, non-congruent rows are gated by localEntry. Full 810*32768^2*r never run.",
        "  - Standalone ConstantBridge.reduce (6 runs, reuse/strict, count/Boolean): 6/6 exact vs brute_spec(B=4096).",
        f"  - Direct pruned-job O_361 verification (congruent non-occurring pairs): {pruned_ok}/{pruned_ok} returned exact 0.",
        *sec3,
        "\n4. Negative Controls (broken hypotheses caught)",
        f"  - Drop carry c=2: {drop_c2}/40 runs had undercount; Drop shift w=2: {drop_w2}/19 rows had undercount.",
        f"  - Non-coprime b=4,p=8,B=8: {bad_cop}/19 rows corrupted; Violated 90*b<=C (N=21,C=441,b=5): wrap hit={ov_90b}.",
    ]
    args.out.write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:4]))


if __name__ == "__main__":
    main()
