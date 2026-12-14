"""Exact finite tests for interactive_depth.md. Uses standard Python only.

1. The sender sets are private. Basis indices and public instructions must
   suffice to recover the answers on every retained comparison, including ties.
2. The interpolation test deflates a nonzero polynomial error at a cluster
   of rational nodes. It checks the differential identity symbolically.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
from scalar_depth import inverse_and_det, mul, transpose, dot
from rational_depth import rank

stats = Counter()
rng = Random(8515925)


def basis(cols):
    b = []
    for i,c in enumerate(cols):
        if rank([cols[j] for j in b]+[c])>len(b):
            b.append(i)
    return b


def weighted(cols,weights):
    return [dot(row,weights) for row in transpose(cols)]


def reconstruction(cols,w):
    used = basis(cols)
    b = [cols[i] for i in used]
    if not b:
        return [F(0)]*len(cols[0])
    rows = transpose(b)
    sel = basis(rows)
    inv,det = inverse_and_det([rows[i] for i in sel])
    assert det
    coord = mul(inv, [transpose(cols)[i] for i in sel])
    assert mul(rows,coord) == [list(t) for t in transpose(cols)]
    return weighted(b,weighted(transpose(coord),w))


def test_span():
    # x=(t,t+c) puts the two projected keys in a single equivalence
    # class when their sums coincide. Ternary comparisons include zero.
    cuts = (F(-1),F(0),F(1,2),F(1))
    for c in (-2,0,3):
        for groups in (1,2,3):
            for trial in range(20):
                n = 8
                senders = [(a,g-a,F(rng.randint(-2,2))) for a,g in
                           [(rng.randrange(-5,5),rng.randrange(groups)) for _ in range(n)]]
                if trial==0:
                    senders = [(a,b,F(1,2)) for a,b,_ in senders]
                points = [(t,t+c,theta) for t in (-1,0,2) for theta in cuts]
                cols = [[F(2)**(a*x+b*y)*(v-theta) for x,y,theta in points]
                        for a,b,v in senders]
                w = [rng.randrange(1,8) for _ in range(n)]
                assert rank(cols) <= 2*groups
                mid = rng.randint(1,n-1)
                result = [x+y for x,y in zip(reconstruction(cols[:mid],w[:mid]),
                                              reconstruction(cols[mid:],w[mid:]))]
                assert result == weighted(cols,w)
                stats["reconstructed signs"] += len(result)
                stats["reconstructed ties"] += result.count(0)
    assert stats["reconstructed ties"]


def test_clip():
    # Both private sides contain a rank-deficient instance as well.
    for ys in [[(1,0),(0,1),(1,-1)], [(2,-1),(0,0),(-4,2)], [(0,0)]*3,
               [(3,1),(1,5),(-3,4),(2,3)]]:
        dim = rank(ys)
        if dim == 2:
            b = max(combinations(ys,2),key=lambda v: abs(inverse_and_det(v)[1]))
        else:
            b = [max(ys,key=lambda y:dot(y,y))] if dim else []
        for q in product(range(-6,7), repeat=2):
            for B in [0,1,4,8]:
                good = all(abs(dot(q,v))<=B for v in b)
                if all(abs(dot(q,v))<=B for v in ys):
                    assert good
                if good:
                    assert all(abs(dot(q,v))<=max(dim,1)*B for v in ys)
                    stats["public span enclosures"] += 1
                    if any(abs(dot(q,v))>B for v in ys):
                        stats["extra hypothetical demands"] += 1
    assert stats["extra hypothetical demands"]


def poly(a,t):
    return sum(x*t**j for j,x in enumerate(a))


def deflate(a,x):
    # (D-x)E
    return [(j+1)*u-x*v for j,(u,v) in enumerate(zip([*a[1:],0],a))]


def test_deflate():
    for h in range(2,6):
        for gap in (2,100,10**5):
            # include tightly clustered nodes and very large positive exponents
            t = [F(1)+F(j,10**6) for j in range(2*h)]
            a = [F((-1)**i,(1+gap)**(50*h)) for i in range(len(t))]
            v = [[ti**j for j in range(len(t))] for ti in t]
            inv,det = inverse_and_det(v)
            assert det
            y = [poly(a,ti) for ti in t]
            assert [dot(row,y) for row in inv] == a
            lam = [gap*(h-1-j) for j in range(h)]
            b = a
            for j,k in enumerate(lam):
                assert k>=0
                # d(e^-kt P) = e^-kt (D-k)P
                assert deflate(b,k) == [x-k*z for x,z in zip(deflate(b,0),b)]
                # Account for all derivative terms with a uniform operator bound.
                assert sum(map(abs,b)) <= (len(a)+lam[0])**j *sum(map(abs,a))
                for i in range(j):
                    assert prod(lam[i]-l for l in lam[:j]) == 0
                assert prod(k-l for l in lam[:j]) != 0
                stats["deflations with shifted error"] += 1
                b = deflate(b,k)


def test_block():
    # At N=8 the tag 10+10-4 wraps to zero. Keep this as a negative control.
    assert (2*2560-1024) % 8**4 == 0
    stats["tiny wrap controls"] += 1
    for n in range(2,6):
        N = 8*n
        K = 4*N*N
        t = -4*K-n+1
        for x,y in product(product((0,1),repeat=n),repeat=2):
            A = [(1 if x[i] else 7)*K+i for i in range(n)]
            B = [(3 if y[i] else 10)*K+n-1-i for i in range(n)]
            vals = A+B+[t,16*K]
            pairs = {(i,j) for i,v in enumerate(vals) for j,u in enumerate(vals)
                     if not (u+v+t)%N**4}
            want = {(i,n+i) for i in range(n) if x[i] and y[i]}
            assert pairs == want|{(j,i) for i,j in want}
            assert 2*(2*n+1)<N
            stats["all block assignments"] += 1


if __name__=="__main__":
    test_span()
    test_clip()
    test_deflate()
    test_block()
    for name in sorted(stats):
        print(name,stats[name])
    print("PASS")
