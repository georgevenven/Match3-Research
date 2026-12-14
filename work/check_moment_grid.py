"""Check the fixed-point shared-moment network against literal triples.

Each case uses a valid MomentMatch.Config, with a smaller precision than
the conservative uniform schedule. The decoder sees only the target and
the recovered 2s field elements. Requires python-flint==0.9.0.
"""
from collections import Counter
from math import comb
from fractions import Fraction
from check_channels_grid import get_bank
from check_moment_sums import (next_prime_gt, compute_sparsity_S, decode_candidates_bm_rational,
                               oracle_bruteforce_n3)
from check_matchk import format_ratio


def run(xs, M, s, strategy, counts, peak):
    n = len(xs)
    assert n >= 2 and M % n == 0 and all(0 <= x < M for x in xs)
    assert compute_sparsity_S(xs, n)[0] <= s
    p = next_prime_gt(max(2*M-1, n*n))
    size = (2*s+1)*p*(n*p+1)
    L = max(2, (size-1).bit_length())
    assert size <= (1 << L)
    bank = get_bank(n, n, L)
    R, Z = 1 << L, bank.S
    order = list(range(n))
    if strategy == "low":
        order.sort(key=lambda j: xs[j] % n)
        assert [xs[j] % n for j in order] == list(range(n))
    if strategy == "rank":
        order.sort(key=lambda j: xs[j])
        assert len(set(xs)) == n
    x = [xs[j] for j in order]
    T = 2*s

    def entry(t, y, z):
        return sum((comb(t, a) % p) * pow(y, a, p) * pow(z, t-a, p) for a in range(t+1))

    def combine(f):
        out = []
        for t in range(T):
            re = im = 0
            for a in range(t+1):
                u, v = f[a]
                w, z = f[t-a]
                coeff = comb(t, a) % p
                re += coeff * (u*w - v*z)
                im += coeff * (u*z + v*w)
            out.append((re // Z, im // Z))
        return out

    def one(pair, target_factor, key_factor):
        y = [key_factor*v for v in x]
        values = [[pow(v, a, p)*Z for v in y] for a in range(T)]
        keys = [v % n for v in y]
        streams = []
        for r in range(n):
            f = bank.bank_vec_int(r, keys, values, [[0]*n]*T)
            g = combine(f) if pair else f
            assert all(u*u+v*v <= (4*R*R*Z)**2 for u, v in g)
            streams.append(g)
        reals = [[g[t][0] for g in streams] for t in range(T)]
        imags = [[g[t][1] for g in streams] for t in range(T)]
        answers = []
        for xi in x:
            a = target_factor*xi
            f = bank.bank_vec_int(a % n, list(range(n)), reals, imags)
            samples = []
            for t, (u, v) in enumerate(f):
                q, h = u//n, v//n
                exact = (sum(entry(t, j, k) for j in y for k in y if (a+j+k)%n == 0) if pair
                         else sum(pow(j, t, p) for j in y if (a+j)%n == 0))
                loss = abs(q - Z*exact) + abs(h)
                assert 2*loss < Z and loss * R**5 <= Z*(1+R)
                peak[0] = max(peak[0], Fraction(loss, Z))
                rounded = (q+Z//2)//Z
                assert rounded == exact
                counts["before_field"] += 1
                counts["reduced"] += int(rounded >= p)
                samples.append(rounded % p)
            z0 = (-a) % M
            result = decode_candidates_bm_rational(samples, p, [z0, z0+M])
            assert result.recurrence_ok and not result.repeated_root
            answers.append(sum(result.counts.values()))
        return answers

    raw = one(True, 1, 1)
    first = one(False, 2, 1)
    same = one(False, 1, 2)
    distinct = [raw[i] - 2*first[i] - same[i] + 2*(3*x[i] % M == 0) for i in range(n)]
    truth, strict = oracle_bruteforce_n3(xs, M)
    assert raw == [truth[j] for j in order] and distinct == [strict[j] for j in order]
    counts["cases"] += 1
    counts["rows"] += n
    counts["strict_hits"] += sum(v > 0 for v in strict)
    print(f"  N={n} M={M} S={s} p={p} L={L} mode={strategy} reuse={truth} strict={strict}")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    # Support budgets are specified as inputs and are independently checked.
    data = [
        ([0, 0], 4, 1, "public"),
        ([2, 1], 4, 2, "low"),
        ([1, 1, 1], 3, 1, "public"),
        ([1, 1, 4], 6, 3, "public"),
        ([2, 3, 1], 6, 2, "low"),
        ([2, 5, 8], 9, 5, "rank"),
        ([7, 0, 1], 12, 3, "rank"),
        ([5, 9, 13], 27, 2, "low"),
        ([18, 18, 18], 27, 1, "public"),
        ([0, 4, 14], 27, 3, "low"),
        ([27, 27, 27], 81, 1, "public"),
        ([23, 27, 31], 81, 2, "low"),
        ([0, 1, 2, 5], 8, 3, "rank"),
        ([1, 4, 2, 1], 8, 3, "public"),
        ([1, 4, 2, 9], 16, 4, "rank"),
    ]
    counts = Counter()
    peak = [Fraction(0)]
    for x, m, s, mode in data:
        run(x, m, s, mode, counts, peak)
    assert counts["reduced"] > 0 and counts["strict_hits"] > 0
    print("Peak L1 residual =", format_ratio(peak[0].numerator, peak[0].denominator))
    print("PASS", dict(counts))


if __name__ == "__main__":
    main()
