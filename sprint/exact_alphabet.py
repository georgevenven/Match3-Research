"""Finite exact tests for exact_alphabet.md. No external dependencies."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

tests = Counter()
rng = Random(76199531)


def counts(n, length):
    if length == 1:
        yield (n,)
        return
    for k in range(n + 1):
        for t in counts(n-k, length-1):
            yield (k,)+t


def pivots(rows):
    """Index of each chosen original row, pivot, and reduced vector."""
    basis = []
    for i, v in enumerate(rows):
        u = list(map(F, v))
        for _, j, r in basis:
            if u[j]:
                t = u[j]
                u = [x-t*y for x, y in zip(u, r)]
        j = next((j for j, a in enumerate(u) if a), None)
        if j is not None:
            basis.append((i,j,[x/u[j] for x in u]))
    return basis


def check_one(n, a, z):
    # Weights are monomials X^a_i. The z_i are Laurent-polynomial
    # numerators, so the v_i = z_i/X^a_i may depend on X.
    t = len(a)
    assert t == len(z)
    assert len(set(a)) in (t, t-1)
    if len(set(a)) == t-1:
        assert any(a[i] == a[j] and z[i] != z[j] for i in range(t) for j in range(i))
    else:
        assert len({tuple(sorted((k-b,v) for k,v in p.items())) for b,p in zip(a,z)})>1
    if n < t-1:
        return
    # Integer evaluation is injective on cross-differences because each
    # Laurent coefficient there has magnitude at most 2*n^2*max|z_ik|.
    h = max(abs(v) for p in z for v in p.values())
    B = 4*n*n*h+2
    shift = -min(0,min(a),min(k for p in z for k in p))
    U = [B**(i+shift) for i in a]
    V = [sum(v*B**(k+shift) for k,v in p.items()) for p in z]
    freq = Counter()
    simple = set()
    for q in counts(n-1,t):
        x = (q[0]+1,)+q[1:]
        w0 = sum(i*j for i,j in zip(U,x))
        z0 = sum(i*j for i,j in zip(V,x))
        y = F(z0,w0)
        freq[y] += 1
        # Form the coefficient matrix of the cross-product at this x.
        mat = defaultdict(lambda:[0]*t)
        for i in range(t):
            for j in range(t):
                for k,c in z[j].items():
                    mat[k+a[i]][i] += x[j]*c
                    mat[k+a[i]][j] -= x[i]*c
        rk = len(pivots(mat.values()))
        assert rk <= t-1
        if rk == t-1:
            simple.add(y)
        tests['histograms'] += 1
    assert sum(freq.values()) == comb(n+t-2,t-1)
    assert all(freq[k]==1 for k in simple)
    assert len(simple) >= comb(n,t-1)
    tests['answers with collisions'] += sum(x>1 for x in freq.values())
    tests['unique by rank'] += len(simple)
    tests['counting instances'] += 1


def count_test():
    for t in range(2,6):
        for n in (t-1,t+1,8,11):
            a = list(range(t))
            def payload(exps, values):
                return [{i:v} for i,v in zip(exps,values)]
            for bits in product((0,1),repeat=t):
                if bits[0] or not any(bits):
                    continue
                check_one(n,a,payload(a,bits))
                j = bits.index(1)
                pair = a.copy()
                pair[j]=pair[0]
                check_one(n,pair,payload(pair,bits))
            for trial in range(3):
                a = rng.sample(range(-5,8),t)
                z = [{-1:rng.randint(-4,4),0:rng.randint(-3,3),
                      2:rng.randint(-33,20)} for i in a]
                check_one(n,a,z)
                pair = a.copy()
                pair[0]=pair[1]
                check_one(n,pair,z)
    # A real collision, even with positive counts and distinct scores.
    for B in [3,11,67]:
        def mean(c):
            return F(c[1]*B+c[3]*B**3,sum(r*B**j for j,r in enumerate(c)))
        assert mean([1,1,3,3]) == mean([2,2,2,2])
    assert tests['answers with collisions']>0
    # More than one duplicate can invalidate the bound.
    n = 8
    assert n < comb(n,2)  # all weights equal, values 0,0,1 with a fixed zero


def level_test():
    for m in range(2,7):
        keys = [(0,)+tuple(int(i==j) for i in range(m-1)) for j in range(m-1)]
        keys += [(1,)+(0,)*(m-1)]
        keys = keys * 3
        queries = [(2,)+r for r in product((0,1), repeat=m-1)]
        levels = [[sum(x*y for x,y in zip(q,k)) for k in keys] for q in queries]
        tests['queries'] += len(queries)
        for R in levels:
            assert len(set(R)) <= 3
            if len(set(R))==3:
                assert all(keys[i][0]==keys[j][0] for i,x in enumerate(R)
                           for j,y in enumerate(R) if x==y)
        indicators = [tuple(int(x==r) for x in R) for R in levels for r in sorted(set(R))]
        chosen = pivots(indicators)
        assert len(chosen) <= 2*(m+1)
        for _ in range(12):
            hist = [rng.randrange(9) for k in keys]
            for vec in ([1]*len(keys),[k[0] for k in keys]):
                def dot(row):
                    return sum(u*v*h for u,v,h in zip(row,vec,hist))
                sent = {i:dot(indicators[i]) for i,j,r in chosen}
                reduced = []
                for i,j,r in chosen:
                    u = list(map(F,indicators[i]))
                    val = sent[i]
                    for (_,p,v),c in zip(chosen,reduced):
                        val -= u[p]*c
                        u = [x-u[p]*y for x,y in zip(u,v)]
                    reduced.append(val/u[j])
                for indicator in indicators:
                    u = list(map(F,indicator))
                    decoded = 0
                    for (i,j,r),c in zip(chosen,reduced):
                        decoded += u[j]*c
                        u = [x-u[j]*y for x,y in zip(u,r)]
                    assert not any(u) and decoded == dot(indicator)
                    tests['basis decodings'] += 1
    # The extrema probes recover the numerator and denominator.
    for _ in range(240):
        den = rng.randrange(1,100000)
        num = rng.randint(-2*den,5*den)
        a,b = rng.randrange(1,10),rng.randrange(1,10)
        lo,hi=F(num-2*a,den+a),F(num+5*b,den+b)
        assert lo<hi and (a*(lo+2)-b*(hi-5))/(hi-lo)==den
        assert lo*(den+a)+2*a==num
        tests['anchor inversions'] += 1


def boundary():
    for b in range(1,6):
        N = 2**b
        weights = [[2**((i&j).bit_count()) for i in range(N)] for j in range(N)]
        assert len(pivots(weights))==N and len(set(weights[-1]))==b+1
        tests['full rank kernels']+=1
        if b<=3:
            means = set()
            for x in counts(N,N):
                if x[-1]==0:
                    continue
                a = [u*v for u,v in zip(weights[-1],x)]
                lo = F(sum(a[1::2]),sum(a))
                assert lo.numerator<=N*N and lo.denominator<=N*N
                means.add(lo)
                tests['integer ratios']+=1
            assert len(means) <= (N*N+1)*N*N


def lattice():
    # Includes the center just outside a triangle corner, a remote center,
    # and affine skew with signed numerator and nonuniform positive weights.
    for n in [2,3,5,12,33,64,97,145]:
        for x,y,z in [((1,0),(2,0),(1,1)), ((10**12,1),(10**12,2),(10**12+1,1)),
                      ((7,9),(5,-41),(3,21)), ((10**6,9),(1,-2),(1,-3))]:
            (a,b),(c,d),(e,f) = x,y,z
            assert (c-a)*(f-b) != (d-b)*(e-a)
            h = Counter(F(n*b+i*(d-b)+j*(f-b),n*a+i*(c-a)+j*(e-a))
                        for i in range(n) for j in range(n-i))
            assert sum(h.values())==comb(n+1,2)
            assert sum(v for v in h.values() if v>=33)*6 < n*n
            assert len(h)*96>=n*n
            tests['lattice projections']+=1
    for m in range(2,8):
        for t in range(1,min(4,m)+1):
            S=[x for x in range(1<<m) if x.bit_count()==t]
            block=[[1 << (x&y).bit_count() for x in S] for y in S]
            assert len(pivots(block))==comb(m,t)
            tests['constant weight kernels']+=1
    for k in range(1,13):
        x=[F(i,13) for i in range(13)]
        v=[2*t-5 for t in x]
        w=[1/(1+F(k-5,7)*t) for t in x]
        if k!=5:
            slope=(w[-1]*v[-1]-w[0]*v[0])/(w[-1]-w[0])
            assert all(a*b==w[0]*v[0]+slope*(a-w[0]) for a,b in zip(w,v))
        tests['reciprocal profiles']+=1


if __name__ == '__main__':
    count_test()
    level_test()
    lattice()
    boundary()
    for a,b in sorted(tests.items()):
        print(a,b)
    print('PASS')

