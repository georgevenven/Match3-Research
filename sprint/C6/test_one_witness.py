"""Tests for One-Witness Match3:
1. Certificate-model counterexample (T=1, b=O(log N)) on Reporting.lean's tag instance.
2. Exact-N-row, position-free filtering reduction: One-Witness <=_O(log^3 N) Boolean Match3,
   handling arbitrary repetitions, strict distinct-index mode, and index-reuse mode.
"""
from collections import Counter
from math import ceil, log2
from random import Random


def boolean_match3_oracle(arr, M, strict=True):
    """Exact black-box Boolean Match3 oracle on N rows mod M."""
    cnt = Counter(arr)
    vals = list(cnt.keys())
    pos = set()
    for u in vals:
        found = False
        for v in vals:
            w = (-u - v) % M
            if w not in cnt:
                continue
            if not strict:
                found = True
                break
            need_u = 1 + (v == u) + (w == u)
            need_v = (u == v) + 1 + (w == v)
            need_w = (u == w) + (v == w) + 1
            if cnt[u] >= need_u and cnt[v] >= need_v and cnt[w] >= need_w:
                found = True
                break
        if found:
            pos.add(u)
    return [x in pos for x in arr]


def degenerate_witnesses(arr, M, strict=True):
    """1-layer position-free Match2 check for witnesses with repeated values (u=v, u=w, v=w)."""
    cnt = Counter(arr)
    out = {}
    for u in cnt:
        # Case 1: u = v = w (3u = 0 mod M)
        if (3 * u) % M == 0 and (not strict or cnt[u] >= 3):
            out[u] = (u, u)
            continue
        # Case 2: u = v != w (2u + w = 0 mod M)
        w = (-2 * u) % M
        if w != u and w in cnt and (not strict or cnt[u] >= 2):
            out[u] = (u, w)
            continue
        # Case 3: v = w != u (u + 2v = 0 mod M). Since M = N^4 (or general M), solve 2v = -u mod M.
        rhs = (-u) % M
        cands = []
        if M % 2 == 1:
            cands.append((rhs * pow(2, -1, M)) % M)
        elif rhs % 2 == 0:
            cands.append(rhs // 2)
            cands.append(rhs // 2 + M // 2)
        for v in cands:
            if v != u and v in cnt and (not strict or cnt[v] >= 2):
                out[u] = (v, v)
                break
    return out


def filtering_one_witness(arr, M, strict=True, rng=None, trials_per_scale=None):
    """Position-free randomized reduction from One-Witness Match3 to black-box Boolean Match3.
    Uses only value-based hashing (so identical rows remain identical) and exact N rows.
    """
    N = len(arr)
    rng = rng or Random(42)
    L = (M - 1).bit_length()
    if trials_per_scale is None:
        trials_per_scale = max(8, int(4 * ceil(log2(N + 2))))

    cnt = Counter(arr)
    witness = degenerate_witnesses(arr, M, strict=strict)
    oracle_calls = 0

    # Scales p = 2^{-r} for r = 0..ceil(log2 N)
    max_r = ceil(log2(max(2, N)))
    for r in range(max_r + 1):
        p = 0.5 ** r
        for _ in range(trials_per_scale):
            # Shared public randomness: rainbow shift (a, b, -a-b) mod M kills non-rainbow triples
            # (per-target false collision probability <= 3/N^2 for M=N^4), plus dummy d.
            a = rng.randrange(M)
            b = rng.randrange(M)
            shifts = (a, b, (-a - b) % M)
            d = rng.randrange(M)
            # Value-only maps (position-free: equal values get identical hashes)
            color = {v: rng.randrange(3) for v in cnt}
            keep_b = {v: (rng.random() < p) for v in cnt if color[v] == 1}

            # Candidate v bits for each color-0 value
            cand_v = {v: 0 for v in cnt if color[v] == 0 and v not in witness}
            if not cand_v:
                continue

            for bit in range(L):
                filtered = []
                for x in arr:
                    c = color[x]
                    if c == 0 or c == 2:
                        filtered.append((x + shifts[c]) % M)
                    elif keep_b[x] and ((x >> bit) & 1):
                        filtered.append((x + shifts[1]) % M)
                    else:
                        filtered.append(d)
                ans = boolean_match3_oracle(filtered, M, strict=strict)
                oracle_calls += 1
                # Position-free readout: all copies of x have identical ans
                seen = {}
                for x, ok in zip(arr, ans):
                    if x in cand_v:
                        seen[x] = ok
                for x, ok in seen.items():
                    if ok:
                        cand_v[x] |= (1 << bit)

            # 1-layer membership verification (guarantees zero false positives!)
            for u, v in cand_v.items():
                w = (-u - v) % M
                if v != u and w != u and v != w and v in cnt and w in cnt:
                    witness[u] = (v, w)

    return witness, oracle_calls


def test_certificate_counterexample(N=20):
    """On Reporting.lean's tag N X instance, T=1 and b=O(log N) suffices for One-Witness."""
    n = N // 4
    M = N ** 4
    rng = Random(7)
    X = {i for i in range(n) if rng.random() < 0.5}
    arr = []
    for r in range(N):
        if r < n:
            arr.append(n + r + (0 if r in X else 16 * n))
        elif r < 2 * n:
            arr.append(5 * n + (r - n) + (0 if (r - n) in X else 16 * n))
        elif r < 4 * n:
            arr.append(M - 6 * n - (r - 2 * n))
        else:
            arr.append(10 * n + (r - 4 * n))

    # Omniscient T=1 certificate storing just 1 witness value v_i (plus 1 flag bit) per row
    cnt = Counter(arr)
    state_bits = 1 + (M - 1).bit_length()  # ~ 4 log2(N) + 1 bits
    certs = []
    for u in arr:
        w_found = None
        for v in cnt:
            w = (-u - v) % M
            if w in cnt and v != u and w != u and v != w:
                w_found = v
                break
        certs.append((1, w_found) if w_found is not None else (0, 0))
    # Every positive target is certified in T=1, b <= 4*log2(N)+2 bits
    truth = boolean_match3_oracle(arr, M, strict=True)
    for u, is_pos, (flag, v) in zip(arr, truth, certs):
        assert bool(flag) == is_pos
        if is_pos:
            w = (-u - v) % M
            assert (u + v + w) % M == 0 and v in cnt and w in cnt
    return state_bits


def main():
    bits = test_certificate_counterexample(24)
    print(f"Certificate counterexample N=24: T=1, b={bits} bits (O(log N)) PASS")

    rng = Random(2026)
    for strict in (True, False):
        # Mix of: dense tag instance, heavy repetitions, degenerate witnesses, random triples
        cases = []
        # Case A: dense tag instance (N=16, many witnesses per target)
        N = 16
        M = N ** 4
        n = N // 4
        X = {0, 1, 2, 3}
        tag = [
            (n + r if r < n else 5 * n + (r - n) if r < 2 * n else M - 6 * n - (r - 2 * n))
            for r in range(N)
        ]
        cases.append(("dense_tag", tag, M))

        # Case B: heavy repetitions + degenerate witnesses (3u=0, 2u+w=0, u+2v=0) + distinct
        N = 18
        M = N ** 4
        rep = [0, 0, 0, 5, 5, (M - 10) % M, 7, 7, (M - 14) % M, 100, 200, (M - 300) % M,
               100, 200, 11, 22, 33, 44]
        cases.append(("repetitions_and_degenerate", rep, M))

        # Case C: planted unique witnesses + distractors
        N = 20
        M = N ** 4
        planted = [10, 20, (M - 30) % M, 1000, 2000, (M - 3000) % M, 77, 88, (M - 165) % M]
        planted += [rng.randrange(M) for _ in range(N - len(planted))]
        cases.append(("planted_unique", planted, M))

        # Case D: dense non-3-partite symmetric interval [-10..9] mod M (tests rainbow shift!)
        N = 20
        M = N ** 4
        dense_ap = [(i - 10) % M for i in range(N)]
        cases.append(("dense_non3partite_ap", dense_ap, M))

        for name, arr, M in cases:
            truth = boolean_match3_oracle(arr, M, strict=strict)
            witness, calls = filtering_one_witness(arr, M, strict=strict, rng=rng, trials_per_scale=120)
            cnt = Counter(arr)
            for u, is_pos in zip(arr, truth):
                if is_pos:
                    assert u in witness, f"Missed witness for {u} in {name} (strict={strict})"
                    v, w = witness[u]
                    assert (u + v + w) % M == 0
                    if strict:
                        need = Counter([u, v, w])
                        for val, c in need.items():
                            assert cnt[val] >= c
                    else:
                        assert v in cnt and w in cnt
                else:
                    assert u not in witness, f"False positive {u} in {name} (strict={strict})"
            print(f"Filtering reduction [{name}, strict={strict}]: ALL targets matched, calls={calls} PASS")


if __name__ == "__main__":
    main()
