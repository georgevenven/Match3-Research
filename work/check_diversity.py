"""Independent arithmetic and finite-alphabet tests for Volume V.

Standard library. Enumerate every diversity, interval, bounded multiset,
and all assignments to the indicated finite hard families. No solver
constructs its answer by identifying which hard instance it was given.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt

stats = Counter()


def sq(d):
    return 1 + isqrt(d-1)


def slots(m, d):
    return min(sq(d), (m+d-1)//d)


def fits(m, b, d):
    return d <= b*b or m <= b*d


def limit(n, m):
    lo, hi = 0, sq(n)
    while lo + 1 < hi:
        b = (lo+hi)//2
        if m <= b*(b*b+1):
            hi = b
        else:
            lo = b
    return hi


def interval(n, m, a, z):
    return min(limit(z, m), (m+a-1)//a)


def kappa(n, m, d):
    return min(d, n+m-2*d)


def peak(n, m, a, z):
    return min(z, n+m-2*a, (n+m)//3)


def width(n, m, a, z):
    return min(z, n+m-2*a, (n+m+1)//3)


def arithmetic():
    for n, m in product(range(1, 97), range(1, 261)):
        u = limit(n, m)
        r = min(sq(n), next(j for j in range(1, 10) if m <= j**3))
        assert r-1 <= u <= r
        star = (u-1)**2+1
        assert 1 <= star <= min(n, m) and slots(m, star) == u
        assert not fits(m, u-1, star)
        stats["uniform"] += 1
        stats["saved_integer_slot"] += (u < r)
        for d in range(1, min(m,n)+1):
            b = slots(m, d)
            assert fits(m,b,d) and not fits(m,b-1,d) and b <= u
            assert b == (sq(d) if d**3 <= m**2 else (m+d-1)//d)
            j = 1 << (d.bit_length()-1)
            assert b <= interval(n,m,j,min(n,m,2*j-1)) <= 2*b
            stats["pointwise"] += 1
            if n > 36 or m > 45:
                continue
            best = high = 0
            for z in range(d, min(m,n)+1):
                best = max(best, slots(m,z))
                high = max(high, kappa(n,m,z))
                h = interval(n,m,d,z)
                assert h == best
                assert peak(n,m,d,z) == high
                assert high <= width(n,m,d,z) <= high+1
                if high >= 4:
                    assert h <= sq(high)
                if d == z:
                    assert width(n,m,d,d) == kappa(n,m,d)
                if z <= 2*d:
                    assert h <= 2*min(slots(m,d),slots(m,z))
                stats["intervals"] += 1
    for n in [2**30, 10**12+39, 10**30, 2**521-1]:
        for m in [n, n+1, isqrt(n**3), n*n, n**3, n**4]:
            b = limit(n,m)
            d = (b-1)**2+1
            assert slots(m,d) == b and 1 <= d <= min(n,m)
            assert fits(m,b,d) and not fits(m,b-1,d)
            stats["large_arithmetic"] += 1


def brute(x, m, strict, i=0):
    return sum((x[i]+u+v) % m == 0 and (not strict or i!=j and i!=k and j!=k)
               for j,u in enumerate(x) for k,v in enumerate(x))


def weights(f, m, strict, a):
    g = dict(f)
    g[a] -= strict
    return sum(c * (g.get((-a-b)%m,0) - int(strict and (-a-b)%m == b))
               for b,c in g.items())


def moments(x,p,t):
    return tuple(sum(pow(v,u,p) for v in x) % p for u in range(2*t))


def recover_tick(s, n):
    return (2*n+s)//(2*s)


def test_grid(x, m, p, k):
    n = len(x)
    L = 6*max(2, n.bit_length(), (m-1).bit_length())
    S = 1 << (192*L)
    assert max(n,m,p) <= 1 << L
    a = moments(x,p,k)
    for t,target in enumerate(a):
        v = sum(pow(b,t,p) for b in x)
        for mean in [(S//n)*v,(S*v)//n]:
            assert recover_tick(S,n*mean) % p == target
            stats["grid_moments"] += 1
    for v,c in Counter(x).items():
        assert recover_tick(S,c*(S//c)*v) == v
        # Each off-diagonal exp is at most 1/S. Include the output floor.
        for side in [-1,1]:
            assert recover_tick(S,S*v+side*(n*m+1)) == v
        stats["copy_labels"] += 1


def histogram():
    p = 17
    for n in range(1,9):
        for m in range(1,9):
            cap = min(n,m)
            tables = defaultdict(dict)
            for x in combinations_with_replacement(range(m),n):
                f = Counter(x)
                d = len(f)
                assert sum(f[j]!=1 for j in range(m)) <= n+m-2*d
                k = kappa(n,m,d)
                test_grid(x,m,p,k)
                full = moments(x,p,cap)
                for a in range(1,d+1):
                    for z in range(d,cap+1):
                        w = width(n,m,a,z)
                        code = full[:2*w]
                        g = tables[a,z].setdefault(code,f)
                        assert f == g, (a,z,code,x,g)
                        stats["histogram_decodes"] += 1
                for i,b in enumerate(x):
                    for strict in [False,True]:
                        c = weights(f,m,strict,b)
                        assert c == brute(x,m,strict,i)
                        assert 2*d <= m+4*strict or c > 0
                        stats["row_checks"] += 1
                stats["multisets"] += 1
    # Too small a prime can erase whole multiplicities.
    assert moments([1,1,1],3,1) == moments([2,2,2],3,1)
    # Knowing only the first moment and total cannot distinguish
    # {0,1,4} from {0,2,3}, despite a different count at 0.
    x,y = [0,1,4],[0,2,3]
    assert moments(x,p,1) == moments(y,p,1)
    assert brute(x,8,False) != brute(y,8,False)
    stats["histogram_negative_controls"] += 2


@cache
def allbits(r):
    return list(product((0,1), repeat=r))


def frame(n,m,d):
    r = (kappa(n,m,d)-1)//6
    if r < 1:
        return
    tags = set(range(1,3*r+1)) | set(range(m-3*r,m))
    offset = (d+4*r > m)
    if offset:
        base = sorted(tags | {0})
        base += [v for v in range(m) if v not in tags and v][:d-len(base)]
    else:
        base = [v for v in range(m) if v not in tags][:d-2*r]
    base += [0]*(n-len(base)-2*r)
    baseline = [brute(base,m,s)+4*r*offset for s in (False,True)]
    for a,b in product(allbits(r),repeat=2):
        x = base + [j+1+(1-v)*r for j,v in enumerate(a)]
        x += [m-j-1-(1-v)*2*r for j,v in enumerate(b)]
        assert len(x)==n and len(set(x))==d and x[0]==0
        common = sum(u*v for u,v in zip(a,b))
        for strict in (False,True):
            assert weights(Counter(x),m,strict,0) == baseline[strict]+2*common
        stats["full_frame" if offset else "empty_frame"] += 1


def hard():
    for d in range(7,27):
        for free,extra in product([0,1,3,4,8,18],[0,1,2,6,9]):
            frame(d+extra,d+free,d)
    for d in range(4,14):
        for m in range(2*d-4,2*d+8):
            for extra in (0,4):
                if m >= 2*d:
                    r = (d-2)//2
                    for a,b in product(allbits(r),repeat=2):
                        base = d-2*r
                        y = list(range(base))
                        y[0],y[1]=y[1],y[0]
                        y += [base+2*j+v for j,v in enumerate(a)]
                        y += [m-1-(base+2*j+1-v) for j,v in enumerate(b)]
                        x = y + y[:extra] if extra else y
                        assert len(x)==d+extra and x[0]==1 and len(set(x))==d
                        for strict in (False,True):
                            assert (brute(x,m,strict)>0) == (a!=b)
                        stats["half_pairs"] += 1
                if d>=6:
                    q = d-2
                    r = (q-4)//2
                    for a,b in product(allbits(r),repeat=2):
                        base = q-2*r
                        y = [m-3,q,*range(base)]
                        y += [base+2*j+v for j,v in enumerate(a)]
                        y += [m-(base+2*j+1-v) for j,v in enumerate(b)]
                        x = [(v+1)%m for v in y+[1]*extra]
                        assert len(x)==d+extra and x[0]==m-2 and len(set(x))==d
                        assert (brute(x,m,True)>0) == (a!=b)
                        stats["strict_pairs"] += 1
                        stats["last_strict_no"] += int(m+4==2*d and a==b)
                if m >= 2*d+5:
                    r = min((d-1)//2,(m-2*d-5)//2)
                    for a,b in product(allbits(r),repeat=2):
                        off = r+1
                        y = [3*off+j%(d-2*r) for j in range(d+extra-2*r)]
                        y += [j+1+(1-v)*r for j,v in enumerate(a)]
                        y += [m-j-1-(1-v)*2*r for j,v in enumerate(b)]
                        x = [(v-off)%m for v in y]
                        assert len(x)==d+extra and x[0]==2*off and len(set(x))==d
                        for strict in (False,True):
                            assert (brute(x,m,strict)>0) == any(u*v for u,v in zip(a,b))
                        stats["decision_disjoint"] += 1
    for m in range(1,14):
        for d in range(1,m+1):
            for x in combinations(range(m),d):
                for strict in (False,True):
                    if 2*d > m+4*strict:
                        for i in range(d):
                            assert brute(x,m,strict,i)>0
                            stats["forced"] += 1


if __name__=="__main__":
    arithmetic()
    print("Capacity tests",dict(stats),flush=True)
    histogram()
    print("Histogram checks complete",stats["multisets"],"multisets",flush=True)
    hard()
    print("PASS",dict(sorted(stats.items())))
