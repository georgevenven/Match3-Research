"""Small exhaustive guardrails for the two mask conventions. Standard library only."""
from itertools import product


def target(xs, strict):
    m = len(xs)**4
    return any((xs[0] + xs[i] + xs[j]) % m == 0
               for i in range(len(xs)) for j in range(len(xs))
               if not strict or 0 < i < j)


def tags(n, w, a, b):
    return ([1] + [2+i if x else 1 for i, x in enumerate(a)] + [1]*w
            + [n**4-3-i if x else 1 for i, x in enumerate(b)]
            + [1]*(n-1-w-len(a)-len(b)))


def main():
    cases = masks = 0
    for n in range(4, 15):
        for w in range(n):
            k = (n-w-1)//2
            left = set(range(1, 1+k))
            right = set(range(1+k+w, 1+2*k+w))
            pairs = [(i,j) for i in range(n) for j in range(n) if abs(i-j) <= w]
            assert len(pairs) == n*(2*w+1)-w*(w+1)
            assert not any(i in left and j in right or i in right and j in left for i,j in pairs)
            assert n <= w+2+2*k
            masks += 1
            # Compare against a mixed difference of nonlinear local pair sums.
            def test_sum(z):
                return sum((17*i + 23*j + z[i]*z[j]) % 37 for i,j in pairs)
            zero = (0,)*k
            baseline = test_sum(tags(n,w,zero,zero))
            for a,b in product(product((0,1), repeat=k), repeat=2):
                z = tags(n,w,a,b)
                assert len(z) == n and all(0 <= v < n**4 for v in z)
                expected = any(x and y for x,y in zip(a,b))
                assert target(z,False) == target(z,True) == expected
                assert (test_sum(z) + baseline ==
                        test_sum(tags(n,w,a,zero)) + test_sum(tags(n,w,zero,b)))
                cases += 1
        for idx in range(1,n):
            z = [1]*n
            z[1 if idx != 1 else 2] = 2
            assert not target(z,False)
            z[idx] = n**4-3
            assert target(z,True)
    print(f"PASS {masks} windows, {cases} tag assignments, both index conventions")
    print("PASS pair count, separability, invisible-token flip")


if __name__ == "__main__":
    main()
