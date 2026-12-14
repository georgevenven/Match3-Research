"""Line-by-line referee tests for sprint/DeepUpper/windows.md and windows.py.
Run: python3 -I sprint/AB/StrictWindow/referee_windows.py
"""
import importlib.util
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
WIN_PATH = ROOT / "sprint" / "DeepUpper" / "windows.py"
spec = importlib.util.spec_from_file_location("deepupper_windows", WIN_PATH)
win = importlib.util.module_from_spec(spec)
spec.loader.exec_module(win)


def check_l_bound_discrepancy():
    """Compare windows.md ('least L with 2^(96L) >= G^(60M)') vs windows.py."""
    mismatches = []
    for n in range(3, 33):
        G = (1 << 16) * (n ** 6)
        for m in range(2, 17):
            target = G ** (60 * m)
            l_md = ((target - 1).bit_length() + 95) // 96
            l_py = (target.bit_length() + 95) // 96
            assert (1 << (96 * l_md)) >= target
            assert (1 << (96 * (l_md - 1))) < target
            if l_md != l_py:
                assert l_py == l_md + 1
                assert target == (1 << (96 * l_md))
                mismatches.append((n, m, l_md, l_py))
    assert (4, 2, 35, 36) in mismatches
    print(f"CHECK L-bound exact-power mismatch count (N<=32, M<=16): {len(mismatches)}, first={mismatches[0]}")

    # Verify literal FullHead still passes at exact l_md = 35 for N=4, M=2.
    n, m, l_exact = 4, 2, 35
    G = (1 << 16) * (n ** 6)
    assert G ** (60 * m) == (1 << (96 * l_exact))
    head = win.Head(n, m)
    assert head.l == 36
    # Override to exact l_md = 35 from windows.md and run all marked multisets.
    head.l = l_exact
    head.bits = l_exact * 192
    head.T = 1 << (head.bits // 2)
    head.S = 1 << head.bits
    head.proj.cache_clear()
    head.exp.cache_clear()
    assert max(map(abs, head.C.values())) + 1 + 4 * n * n < head.S
    tested = 0
    for v in combinations_with_replacement(range(m), n):
        c = Counter(v)
        for t in c:
            head.run(t, c)
            tested += 1
    print(f"PASS exact windows.md L={l_exact} at N={n}, M={m} on all {tested} marked multisets")


def check_depth_separation():
    """Verify zero linear/quadratic/cubic collisions for all M in 2..60."""
    for m in range(2, 61):
        probed_lin1 = {(28 - w) * m for w in range(3)}
        probed_lin4 = {(47 - w) * m for w in range(3)}
        probed_quad = {(56 - 2 * w) * m for w in range(3)}
        probed_all = probed_lin1 | probed_lin4 | probed_quad
        assert len(probed_all) == 9

        # Exact ranges of the 4 linear depths over t, y in [0, m-1].
        r1 = range(25 * m + 3, 28 * m + 1)
        r2 = range(33 * m + 4, 37 * m + 1)
        r3 = range(36 * m + 2, 38 * m + 1)
        r4 = range(44 * m + 3, 47 * m + 1)
        assert not (set(r1) & (probed_lin4 | probed_quad))
        assert not (set(r2) & probed_all)
        assert not (set(r3) & probed_all)
        assert not (set(r4) & (probed_lin1 | probed_quad))

        # Quadratic pairs: only r1+r1 can intersect probed_all, and only in probed_quad.
        mins = [r1.start, r2.start, r3.start, r4.start]
        assert 2 * mins[0] > max(probed_lin4)
        for i in range(4):
            for j in range(i, 4):
                if (i, j) != (0, 0):
                    assert mins[i] + mins[j] > max(probed_quad)
        # Cubic minimum > max probed.
        assert 3 * mins[0] > max(probed_quad)
    print("PASS zero depth collisions (linear, quadratic, cubic) for all M=2..60")


def check_posfree_and_tracewords():
    """Explicitly construct PosFree.Block (rank-1 Q/K, 1 head, no residual) and check TraceWords bounds."""
    for n, m in ((3, 3), (4, 3), (11, 2)):
        head = win.Head(n, m)
        width = len(head.C)
        assert width == (4 if n >= 11 else 8)
        labels = list(head.C.keys())
        S = head.S
        T = head.T

        # Embedding: ([q_y]_T, [k_y]_T, [3y==0], 1, 0...)
        embed = {}
        alphabet = set()
        for y in range(m):
            q_tick, k_tick = head.proj(y)
            row = [Fraction(q_tick, T), Fraction(k_tick, T), Fraction(int(3 * y % m == 0)), Fraction(1)]
            row += [Fraction(0)] * (width - 4)
            assert len(row) == width
            for val in row:
                assert abs(val) <= 1
                assert (val * S).denominator == 1
                alphabet.add(val)
            embed[y] = row

        # Rank-1 Q and K: only coordinate 0 is active.
        Q0 = [Fraction(-1)] + [Fraction(0)] * (width - 1)
        K0 = [Fraction(0), Fraction(1)] + [Fraction(0)] * (width - 2)
        for val in Q0 + K0:
            assert abs(val) <= 1
            alphabet.add(val)

        # Value projection matrix V[o]: reads indicator (coord 2) and constant (coord 3).
        V = []
        for idx, lab in enumerate(labels):
            C = head.C[lab]
            extra = 4 * n * n if idx == 0 else 0
            v_row = [Fraction(0)] * width
            v_row[2] = Fraction(extra, S)
            v_row[3] = Fraction(C + 1, S)
            for val in v_row:
                assert abs(val) <= 1
                alphabet.add(val)
            V.append(v_row)

        # Check all scores and value projections on all symbols.
        scores = set()
        for t in range(m):
            q_proj = sum(embed[t][r] * Q0[r] for r in range(width))
            alphabet.add(q_proj)
            for y in range(m):
                k_proj = sum(embed[y][r] * K0[r] for r in range(width))
                alphabet.add(k_proj)
                sc = q_proj * k_proj
                assert -1 <= sc <= 0
                assert (sc * S).denominator == 1
                q_t, _ = head.proj(t)
                _, k_y = head.proj(y)
                assert sc == Fraction(-q_t * k_y, S)
                scores.add(sc)
                alphabet.add(sc)
        assert len(scores) <= m * m

        # Run literal FullHead.head through explicit Q/K/V and verify exact match + TraceWords outputs.
        outputs = set()
        max_eta_scaled = Fraction(0)
        for v in combinations_with_replacement(range(m), n):
            c = Counter(v)
            for t in c:
                e = {y: head.exp(t, y) for y in c}
                den = sum(c[y] * e[y] for y in c)
                a = {y: (S * e[y]) // den for y in c}
                y_ticks = {}
                for idx, lab in enumerate(labels):
                    val_proj = {y: sum(embed[y][r] * V[idx][r] for r in range(width)) for y in c}
                    for y in c:
                        assert abs(val_proj[y]) <= 1
                        alphabet.add(val_proj[y])
                        B_y = int(val_proj[y] * S)
                        assert B_y == head.C[lab] + 1 + (4 * n * n if idx == 0 else 0) * (3 * y % m == 0)
                    yt = sum(c[y] * ((a[y] * int(val_proj[y] * S)) // S) for y in c)
                    y_ticks[lab] = yt
                    out_val = Fraction(yt, S)
                    assert abs(out_val) <= 1
                    outputs.add(out_val)
                    alphabet.add(out_val)

                # Measure actual residual |eta_y| against 1/(200N) via exact tick algebra.
                b_sig = win.signature(t, c, n, m)
                for idx, lab in enumerate(labels):
                    p, s = lab
                    C = head.C[lab]
                    extra = 4 * n * n if idx == 0 else 0
                    for y in c:
                        B_y = C + 1 + extra * (3 * y % m == 0)
                        arg = Fraction(a[y] * B_y, S)
                        expected_frac = Fraction(1, n) + Fraction(s * p * b_sig[y], 64 * n * n)
                        diff = arg - expected_frac
                        eta = diff - round(diff)
                        scaled = abs(eta) * 200 * n
                        if scaled > max_eta_scaled:
                            max_eta_scaled = scaled

                ans, ng, diffs = head.decode(y_ticks)
                assert ans == win.brute(t, c, m)
        assert max_eta_scaled < 1
        print(
            f"PASS PosFree/TraceWords check N={n} M={m} width={width} "
            f"|alphabet|={len(alphabet)} |outputs|={len(outputs)} "
            f"max(|eta|*200N)={float(max_eta_scaled):.6e}"
        )


def main():
    check_l_bound_discrepancy()
    check_depth_separation()
    check_posfree_and_tracewords()
    print("ALL REFEREE CHECKS PASSED")


if __name__ == "__main__":
    main()
