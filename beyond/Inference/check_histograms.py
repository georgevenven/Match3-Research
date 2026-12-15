#!/usr/bin/env python3
"""Numerical simulations for upper.md, Sections 1 to 3, checked against integer oracles."""

import math
import random
from decimal import Decimal, getcontext

# High precision for exponentials and affine-grid floors with mesh N^{-30}
getcontext().prec = 120


def encode_base16(y: int) -> int:
    """Interpret binary digits of y in base 16."""
    res = 0
    mult = 1
    while y > 0:
        if y & 1:
            res += mult
        y >>= 1
        mult *= 16
    return res


def block_size(N: int) -> int:
    return 1 << int(math.floor(math.log2(math.log2(N))))


def ceil_log2(N: int) -> int:
    return (N - 1).bit_length() if N > 1 else 1


def dyadic_score_exact(y: int, a: int, j: int, N: int) -> Decimal:
    cl2 = Decimal(ceil_log2(N))
    diff = Decimal(encode_base16(y) - encode_base16(a))
    scale = Decimal(16) ** (2 * j)
    return Decimal(-256) * cl2 * (diff * diff) / scale


def affine_floor(val: Decimal, eps: Decimal, offset: Decimal) -> Decimal:
    """Affine-grid floor with mesh eps and fixed offset in [0, eps), reconstructed by local map."""
    k = ((val - offset) / eps).to_integral_value(rounding="ROUND_FLOOR")
    return offset + k * eps


def test_dyadic_geometry():
    print("Dyadic geometry and translation invariance")
    for N in [4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 100, 128]:
        B = block_size(N)
        max_j = int(math.log2(B))
        n_dec = Decimal(N)
        min_in_w = Decimal(1)
        max_out_w = Decimal(0)
        max_in_ratio = 0.0
        min_out_ratio = 1e9

        for j in range(max_j + 1):
            step = 1 << j
            for a in range(0, N, step):
                ea = encode_base16(a)
                for y in range(N):
                    ratio = abs(encode_base16(y) - ea) / (16 ** j)
                    s = dyadic_score_exact(y, a, j, N)
                    w = s.exp()
                    if a <= y < a + step:
                        max_in_ratio = max(max_in_ratio, ratio)
                        if w < min_in_w:
                            min_in_w = w
                        # Check translation invariance modulo B
                        r = y % B
                        ra = a % B
                        assert encode_base16(y) - ea == encode_base16(r) - encode_base16(ra)
                    else:
                        min_out_ratio = min(min_out_ratio, ratio)
                        if w > max_out_w:
                            max_out_w = w

        assert max_in_ratio < 1.0 / 15.0, f"N={N}: in ratio {max_in_ratio}"
        assert min_out_ratio > 14.0 / 15.0, f"N={N}: out ratio {min_out_ratio}"
        assert min_in_w >= n_dec ** (-3), f"N={N}: min_in_w={min_in_w} < N^-3"
        assert max_out_w <= n_dec ** (-200), f"N={N}: max_out_w={max_out_w} > N^-200"
    print("Geometry, weights (in >= N^-3, out <= N^-200), and mod-B invariance hold for all tested N >= 4.")


def test_block_and_subblock_overlap():
    print("\nBlock overlap, masses and list sizes")
    padded_exceeded_4N = False
    for N in range(4, 65):
        B = block_size(N)
        num_blocks = (N + B - 1) // B
        blocks = [list(range(k * B, min(N, (k + 1) * B))) for k in range(num_blocks)]

        for t in range(N):
            sigma = lambda y: (-t - y) % N
            opp_blocks = []
            rev_count = [0] * num_blocks
            for i, blk in enumerate(blocks):
                hit = sorted({sigma(y) // B for y in blk})
                assert len(hit) <= 3, f"N={N}, t={t}, blk={i}: hits {hit}"
                opp_blocks.append(hit)
                for k in hit:
                    rev_count[k] += 1
            assert max(rev_count) <= 3, f"N={N}, t={t}: rev_count={rev_count}"

            # Check subblock overlap for every power-of-two scale q dividing B
            q = 1
            while q <= B:
                b = B // q
                for i in range(num_blocks):
                    for s_idx in range(q):
                        start = i * B + s_idx * b
                        if start >= N:
                            continue
                        sub = list(range(start, min(N, start + b)))
                        hit_subs = sorted({sigma(y) // b for y in sub})
                        assert len(hit_subs) <= 3, f"N={N}, t={t}, q={q}, sub={start}: hits {hit_subs}"
                        # Check every hit subblock lies in one of the opposite blocks of i
                        for hs in hit_subs:
                            assert (hs * b) // B in opp_blocks[i]
                q *= 2

            # Check sum h_I <= 4N on worst-case single-symbol prompts (and check padded repetition caveat!)
            for heavy_blk in range(num_blocks):
                masses = [0] * num_blocks
                masses[heavy_blk] = N
                sum_h_distinct = sum(masses[i] + sum(masses[k] for k in opp_blocks[i]) for i in range(num_blocks))
                assert sum_h_distinct <= 4 * N
                # What if someone blindly pads 3 opposite slots by repeating opp_blocks[i][0]?
                sum_h_padded = 0
                for i in range(num_blocks):
                    slots = opp_blocks[i] + [opp_blocks[i][0]] * (3 - len(opp_blocks[i]))
                    sum_h_padded += masses[i] + sum(masses[k] for k in slots)
                if sum_h_padded > 4 * N:
                    padded_exceeded_4N = True

        # Verify list size bound binom(b+h, b) <= N^4 for all valid (h, q)
        for h in range(0, 4 * N + 1):
            req = 1.0 + math.log2(1.0 + h / B)
            q = 1
            while q < req and q < B:
                q *= 2
            if q == B:
                assert N + 1 <= N ** 4
            else:
                b = B // q
                cnt = math.comb(b + h, b)
                assert cnt <= N ** 4, f"N={N}, B={B}, h={h}, q={q}, b={b}: cnt={cnt} > N^4"

    assert padded_exceeded_4N, "Expected naive padded repetition to exceed 4N in some case"
    print("All block/subblock overlaps <= 3, sum h_I <= 4N (deduplicated), list sizes <= N^4.")
    print("Repeating a padded slot can exceed 4N. The decoder counts each opposite block once.")


def gen_histograms(b: int, max_h: int):
    """Generate all b-tuples of nonnegative integers with sum <= max_h."""
    if b == 1:
        for v in range(max_h + 1):
            yield (v,)
        return
    for v in range(max_h + 1):
        for rest in gen_histograms(b - 1, max_h - v):
            yield (v,) + rest


def build_greedy_periodic_table(N: int, Q: int, s_exp: int = 3):
    """
    Construct a periodic table f*[0..B-1] on mesh 1/Q deterministically (greedy)
    separating all canonical dyadic subblocks J0 of [0, B-1] with max valid h for each scale.
    """
    B = block_size(N)
    max_j = int(math.log2(B))
    sep = Decimal(N) ** (-s_exp) / (Decimal(3) * Decimal(Q))

    # For each scale j (b = 2^j), determine max valid h (for q = B/b < B, h <= min(2N, floor(B*(2^(q-1)-1))))
    # For b = 1 (q = B), max h is N.
    subblock_lists = []
    for j in range(max_j + 1):
        b = 1 << j
        q = B // b
        if q == B:
            max_h = N
        else:
            # q is smallest power of 2 >= 1 + log2(1 + h/B) => h <= B*(2^(q-1) - 1)
            max_h = min(2 * N, int(math.floor(B * (2 ** (q - 1) - 1))))
        for a in range(0, B, b):
            weights = [dyadic_score_exact(a + r, a, j, N).exp() for r in range(b)]
            hists = list(gen_histograms(b, max_h))
            subblock_lists.append((a, b, weights, hists))

    f_star = [Decimal(0)] * B
    for idx in range(B):
        # Gather forbidden mesh integers m in [0, Q-1] for f_star[idx] = m/Q
        forbidden = set()
        for (a, b, weights, hists) in subblock_lists:
            if not (a <= idx < a + b):
                continue
            pos = idx - a
            # Only consider pairs whose largest differing coordinate is pos
            # Group by suffix h[pos+1:]
            by_suffix = {}
            for h_vec in hists:
                suf = h_vec[pos + 1:]
                by_suffix.setdefault(suf, []).append(h_vec)
            w_pos = weights[pos]
            for group in by_suffix.values():
                # Compute prefix sums for each vector in group
                pref = [sum(Decimal(h_vec[r]) * weights[r] * f_star[a + r] for r in range(pos)) for h_vec in group]
                for i1 in range(len(group)):
                    for i2 in range(i1 + 1, len(group)):
                        da = group[i1][pos] - group[i2][pos]
                        if da == 0:
                            continue
                        c_fixed = pref[i1] - pref[i2]
                        # Bad if |c_fixed + da * w_pos * (m/Q)| < sep
                        # => m in (-Q*(c_fixed + sep)/(da*w_pos), -Q*(c_fixed - sep)/(da*w_pos))
                        center = -c_fixed * Decimal(Q) / (Decimal(da) * w_pos)
                        rad = sep * Decimal(Q) / (Decimal(abs(da)) * w_pos)
                        lo = int((center - rad).to_integral_value(rounding="ROUND_FLOOR"))
                        hi = int((center + rad).to_integral_value(rounding="ROUND_CEILING"))
                        for m in range(max(0, lo), min(Q, hi + 1)):
                            val = c_fixed + Decimal(da) * w_pos * (Decimal(m) / Decimal(Q))
                            if abs(val) < sep:
                                forbidden.add(m)
        chosen = None
        for m in range(Q):
            if m not in forbidden:
                chosen = m
                break
        assert chosen is not None, f"Greedy failed at idx={idx}, Q={Q}"
        f_star[idx] = Decimal(chosen) / Decimal(Q)

    # Verify global separation across all subblocks
    min_gap = Decimal("1e9")
    decode_tables = {}
    for (a, b, weights, hists) in subblock_lists:
        vals = []
        for h_vec in hists:
            s_val = sum(Decimal(h_vec[r]) * weights[r] * f_star[a + r] for r in range(b))
            vals.append((s_val, h_vec))
        vals.sort(key=lambda x: x[0])
        for i in range(len(vals) - 1):
            gap = vals[i + 1][0] - vals[i][0]
            if gap < min_gap:
                min_gap = gap
        decode_tables[(a, b)] = vals

    assert min_gap >= sep, f"min_gap={min_gap} < sep={sep}"
    return f_star, decode_tables, min_gap, sep


def simulate_section2(prompt, inclusive_mask=True, seed=0):
    """High-precision 1-layer causal attention simulation of Section 2 with affine-grid floors."""
    rng = random.Random(seed)
    N = len(prompt)
    B = block_size(N)
    Q = N ** 16
    f_star, decode_tables, min_gap, sep = build_greedy_periodic_table(N, Q)

    eps = Decimal(N) ** (-30)
    # Adversarial random fixed offsets in [0, eps) per head/coord
    offsets = {(h, c): Decimal(str(rng.random())) * eps for h in range(8) for c in range(2)}
    sup_score = Decimal(-250 * ceil_log2(N))

    # Build KV rows: each row is (kind, symbol) where kind in {"prompt", "anchor", "gen"}
    rows = [("prompt", y) for y in prompt]

    def run_block_mass_head(head_id, target_blk, visible_rows):
        num1 = Decimal(0)
        num2 = Decimal(0)
        den = Decimal(0)
        for kind, y in visible_rows:
            if kind == "anchor":
                sc = Decimal(0)
                v1, v2 = Decimal(1), Decimal(0)
            elif kind == "prompt":
                db = (y // B) - target_blk
                sc = sup_score * Decimal(db * db)
                v1, v2 = Decimal(0), Decimal(1)
            else:
                sc = sup_score
                v1, v2 = Decimal(0), Decimal(0)
            w = sc.exp()
            den += w
            num1 += w * v1
            num2 += w * v2
        m1 = affine_floor(num1 / den, eps, offsets[(head_id, 0)])
        m2 = affine_floor(num2 / den, eps, offsets[(head_id, 1)])
        return int((m2 / m1).to_integral_value(rounding="ROUND_HALF_EVEN"))

    def run_subblock_head(head_id, a, j, visible_rows):
        num1 = Decimal(0)
        num2 = Decimal(0)
        den = Decimal(0)
        for kind, y in visible_rows:
            if kind == "anchor":
                sc = Decimal(0)
                v1, v2 = Decimal(1), Decimal(0)
            elif kind == "prompt":
                sc = dyadic_score_exact(y, a, j, N)
                v1, v2 = Decimal(0), f_star[y % B]
            else:
                sc = sup_score
                v1, v2 = Decimal(0), Decimal(0)
            w = sc.exp()
            den += w
            num1 += w * v1
            num2 += w * v2
        m1 = affine_floor(num1 / den, eps, offsets[(head_id, 0)])
        m2 = affine_floor(num2 / den, eps, offsets[(head_id, 1)])
        est = m2 / m1
        # Decode by nearest entry in canonical table for (a % B, 2^j)
        table = decode_tables[(a % B, 1 << j)]
        best_vec = None
        best_err = Decimal("1e9")
        for s_val, h_vec in table:
            err = abs(est - s_val)
            if err < best_err:
                best_err = err
                best_vec = h_vec
        assert best_err < min_gap / Decimal(2), f"Decoding error {best_err} >= min_gap/2 {min_gap/2}"
        return best_vec

    # Position N emits anchor(t)
    t = prompt[-1]
    rows.append(("anchor", t))
    gen_tokens = 1  # anchor

    sigma = lambda y: (-t - y) % N
    num_blocks = (N + B - 1) // B

    strict_match3 = False
    count3_inc = 0
    count3_exc = 0

    for blk_idx in range(num_blocks):
        # Emit block_mass query token
        rows.append(("gen", None))
        gen_tokens += 1
        vis = rows if inclusive_mask else rows[:-1]

        blk_start = blk_idx * B
        blk_end = min(N, blk_start + B)
        opp_blks = sorted({sigma(y) // B for y in range(blk_start, blk_end)})

        m_self = run_block_mass_head(0, blk_idx, vis)
        m_opps = [run_block_mass_head(1 + idx, ob, vis) for idx, ob in enumerate(opp_blks)]
        h = m_self + sum(m_opps)

        req = 1.0 + math.log2(1.0 + h / B)
        q = 1
        while q < req and q < B:
            q *= 2
        b = B // q
        j = int(math.log2(b))

        for s_idx in range(q):
            sub_start = blk_start + s_idx * b
            if sub_start >= N:
                continue
            rows.append(("gen", None))
            gen_tokens += 1
            vis = rows if inclusive_mask else rows[:-1]

            sub_end = min(N, sub_start + b)
            opp_subs = sorted({(sigma(y) // b) * b for y in range(sub_start, sub_end)})
            assert len(opp_subs) <= 3

            h_self = run_subblock_head(4, sub_start, j, vis)
            h_opps = {os: run_subblock_head(5 + idx, os, j, vis) for idx, os in enumerate(opp_subs)}

            for y in range(sub_start, sub_end):
                cy = h_self[y - sub_start]
                sy = sigma(y)
                os = (sy // b) * b
                csy = h_opps[os][sy - os]

                cy_p = cy - (1 if y == t else 0)
                csy_p = csy - (1 if sy == t else 0)
                if cy_p > 0 and csy_p > (1 if y == sy else 0):
                    strict_match3 = True
                count3_inc = (count3_inc + cy * csy) % N
                count3_exc = (count3_exc + cy_p * csy_p) % N

    # Final answer token
    gen_tokens += 1

    # Brute-force ground truth
    gt_strict = any(
        (prompt[i] + prompt[j_] + t) % N == 0
        for i in range(N - 1) for j_ in range(i + 1, N - 1)
    )
    gt_c3_inc = sum(1 for i in range(N) for j_ in range(N) if (prompt[i] + prompt[j_] + t) % N == 0) % N
    gt_c3_exc = sum(1 for i in range(N - 1) for j_ in range(N - 1) if (prompt[i] + prompt[j_] + t) % N == 0) % N

    assert strict_match3 == gt_strict, f"Match3 mismatch: got {strict_match3}, gt {gt_strict}, prompt={prompt}"
    assert count3_inc == gt_c3_inc, f"Count3_inc mismatch: got {count3_inc}, gt {gt_c3_inc}"
    assert count3_exc == gt_c3_exc, f"Count3_exc mismatch: got {count3_exc}, gt {gt_c3_exc}"
    return gen_tokens


def test_section2_end_to_end():
    print("\nBlock histogram simulation for both causal masks")
    cases = [
        # N=8 (B=2): all equal with y = sigma(y)
        [0] * 8,
        # N=8: all equal with y != sigma(y)
        [1] * 8,
        # N=9 (B=2, partial final block of size 1): wrap-around witness across 0
        [8, 1, 2, 2, 2, 2, 2, 2, 0],
        # N=9: target occurs once and forms pair with itself only if target included
        [1, 1, 1, 1, 1, 1, 1, 1, 0],
        # N=9, excluding the final target leaves only one zero, so no strict witness.
        [0, 1, 1, 1, 1, 1, 1, 1, 0],
        # N=13 (B=2, prime): witness at fixed point (2*5 + 3 = 13 = 0)
        [5, 5, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 3],
        # N=13: fixed point with multiplicity 1 -> NO
        [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3],
        # N=16 (B=4): random
        [15, 0, 14, 2, 7, 7, 3, 11, 8, 8, 1, 1, 4, 12, 5, 9],
        # N=17 (B=4, partial block size 1): random
        [16, 1, 0, 16, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0],
    ]
    for idx, prompt in enumerate(cases):
        for inc in [True, False]:
            toks = simulate_section2(prompt, inclusive_mask=inc, seed=100 * idx + int(inc))
    print(f"All {len(cases)} adversarial prompts passed numerical 1-layer simulation under both inclusive and exclusive masks.")


def simulate_section3(prompt, M, inclusive_mask=True, seed=0):
    """High-precision 1-layer causal simulation of Section 3 (closest-symbol binary search + ID stack)."""
    rng = random.Random(seed)
    N = len(prompt)
    lam = Decimal(12 * ceil_log2(max(N, M)))
    eps = Decimal(N) ** (-6)
    offsets = {k: Decimal(str(rng.random())) * eps for k in range(10)}
    gen_sup = -lam * Decimal(M * M + 2)

    # Row: (kind, payload)
    # kind == "prompt": payload = y
    # kind == "anchor": payload = t
    # kind == "count": payload = (id, L_def, R_def, old_sp)
    # kind == "search": payload = None
    rows = [("prompt", y) for y in prompt]

    def head_closest(L, R, visible_rows):
        u = Decimal(L + R) / Decimal(2) - Decimal("0.25")
        num = Decimal(0)
        den = Decimal(0)
        max_sc = max(-lam * (Decimal(y)-u)**2 for kind, y in visible_rows if kind == "prompt")
        for kind, payload in visible_rows:
            if kind == "prompt":
                y = Decimal(payload)
                sc = -lam * (y - u) * (y - u)
                val = y
            else:
                sc = gen_sup
                val = Decimal(0)
            w = (sc-max_sc).exp()
            den += w
            num += w * val
        mu = affine_floor(num / den, eps, offsets[0])
        return int(mu.to_integral_value(rounding="ROUND_HALF_EVEN"))

    def head_count(head_id, target_y, visible_rows):
        num1 = Decimal(0)
        num2 = Decimal(0)
        den = Decimal(0)
        for kind, payload in visible_rows:
            if kind == "anchor":
                sc = Decimal(0)
                v1, v2 = Decimal(1), Decimal(0)
            elif kind == "prompt":
                dy = Decimal(payload - target_y)
                sc = -lam * dy * dy
                v1, v2 = Decimal(0), Decimal(1)
            else:
                sc = -lam
                v1, v2 = Decimal(0), Decimal(0)
            w = sc.exp()
            den += w
            num1 += w * v1
            num2 += w * v2
        m1 = affine_floor(num1 / den, eps, offsets[head_id])
        m2 = affine_floor(num2 / den, eps, offsets[head_id + 1])
        return int((m2 / m1).to_integral_value(rounding="ROUND_HALF_EVEN"))

    def head_pop(sp, visible_rows):
        nL = nR = nS = den = Decimal(0)
        for kind, payload in visible_rows:
            if kind == "count":
                rid, L_def, R_def, old_sp = payload
                d = Decimal(rid - sp)
                sc = -lam * d * d
                vL, vR, vS = Decimal(L_def), Decimal(R_def), Decimal(old_sp)
            else:
                sc = -lam
                vL = vR = vS = Decimal(0)
            w = sc.exp()
            den += w
            nL += w * vL
            nR += w * vR
            nS += w * vS
        L_out = int(affine_floor(nL / den, eps, offsets[5]).to_integral_value(rounding="ROUND_HALF_EVEN"))
        R_out = int(affine_floor(nR / den, eps, offsets[6]).to_integral_value(rounding="ROUND_HALF_EVEN"))
        S_out = int(affine_floor(nS / den, eps, offsets[7]).to_integral_value(rounding="ROUND_HALF_EVEN"))
        return L_out, R_out, S_out

    t = prompt[-1]
    sigma = lambda y: (-t - y) % M

    # Anchor token
    rows.append(("anchor", t))
    gen_tokens = 1

    # State machine
    state = ("search", 0, M - 1, 0, 1)  # (mode, L, R, sp, next_id)
    strict_match3 = False
    count3_inc = 0
    seen_symbols = []

    while True:
        mode = state[0]
        if mode == "search":
            _, L, R, sp, next_id = state
            rows.append(("search", None))
            gen_tokens += 1
            vis = rows if inclusive_mask else rows[:-1]

            # Parallel pop if sp > 0
            popped = head_pop(sp, vis) if sp > 0 else None

            found = False
            if L <= R:
                y = head_closest(L, R, vis)
                if L <= y <= R:
                    found = True
            if found:
                seen_symbols.append(y)
                state = ("count", y, L, R, sp, next_id)
            else:
                if sp == 0:
                    gen_tokens += 1  # final token
                    break
                L_def, R_def, old_sp = popped
                state = ("search", L_def, R_def, old_sp, next_id)
        else:
            _, y, L, R, old_sp, my_id = state
            rows.append(("count", (my_id, y + 1, R, old_sp)))
            gen_tokens += 1
            vis = rows if inclusive_mask else rows[:-1]

            cy = head_count(1, y, vis)
            sy = sigma(y)
            csy = head_count(3, sy, vis)

            cy_p = cy - (1 if y == t else 0)
            csy_p = csy - (1 if sy == t else 0)
            if cy_p > 0 and csy_p > (1 if y == sy else 0):
                strict_match3 = True
            count3_inc += cy * csy

            state = ("search", L, y - 1, my_id, my_id + 1)

    k = len(set(prompt))
    assert sorted(seen_symbols) == sorted(set(prompt)), f"Enumerated {seen_symbols} != {set(prompt)}"
    assert gen_tokens == 3 * k + 3, f"Expected 3k+3={3*k+3}, got {gen_tokens}"

    gt_strict = any(
        (prompt[i] + prompt[j_] + t) % M == 0
        for i in range(N - 1) for j_ in range(i + 1, N - 1)
    )
    gt_c3_inc = sum(1 for i in range(N) for j_ in range(N) if (prompt[i] + prompt[j_] + t) % M == 0)
    assert strict_match3 == gt_strict
    assert count3_inc == gt_c3_inc
    return gen_tokens, k


def test_section3_end_to_end():
    print("\nInterval enumeration with polynomial moduli")
    cases = [
        ([9999, 9998, 4, 1, 7, 1000, 5516, 239, 6, 0], 10000),
        ([0] * 10, 100),  # k=1, fixed point
        ([7] * 10, 100),  # k=1, non-fixed
        ([0, 99, 1, 98, 50, 50, 2, 3, 4, 0], 100),  # endpoints, adjacent, fixed point 50+50+0=100
        ([50, 1, 2, 3, 4, 5, 6, 7, 8, 0], 100),  # fixed point mult 1 -> NO
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 99], 100),  # k=10, 0+1+99=100 -> YES
        ([10, 20, 30, 40, 50, 60, 70, 80, 90, 5], 100),  # NO
    ]
    for idx, (prompt, M) in enumerate(cases):
        for inc in [True, False]:
            toks, k = simulate_section3(prompt, M, inclusive_mask=inc, seed=200 * idx + int(inc))
    print(f"All {len(cases)} prompts (quadratic and quartic moduli) passed numerical 1-layer simulation with exact 3k+3 tokens.")


if __name__ == "__main__":
    test_dyadic_geometry()
    test_block_and_subblock_overlap()
    test_section2_end_to_end()
    test_section3_end_to_end()
    print("\nHistogram and enumeration checks passed.")
