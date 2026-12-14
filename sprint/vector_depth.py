"""Finite checks for vector_depth.md. Only Python's standard library.

The zero and inversion tests use exact rational derivatives after the
exponential column factors are removed. They check algebraic steps; they
do not replace the geometric parameterization theorem.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product, combinations
from math import comb, prod
from rational_depth import rank
from scalar_depth import inverse_and_det, mul, transpose

stats = Counter()


def exp_jet(g):
    # The derivative array of exp(g(t)-g(0)), via y' = g' y.
    a = [F(1)]
    for j in range(1,len(g)):
        a.append(sum(comb(j-1,i)*g[i+1]*a[j-1-i] for i in range(j)))
    return a


def times(x,y):
    return [sum(comb(j,i)*x[i]*y[j-i] for i in range(j+1)) for j in range(len(x))]


def line_jet(node, slope, size):
    return [F(node), F(slope)] + [F(0)]*(size-2)


def test_derivatives():
    # On q=(t,t^2) and theta=t^3, the projected exponents are rational
    # quadratic functions of t. Use collisions of the first derivatives.
    keys = [(0,0),(0,1),(1,0),(-1,1),(-2,3)]
    for m in range(2,len(keys)+1):
        for keyset in combinations(keys,m):
            for paired in (False,True):
                size = m*(1+paired)
                good = 0
                for t in (F(0),F(1,3),F(-1,2),F(2),F(5,7)):
                    q1 = line_jet(t,1,size)
                    q2 = times(q1,q1)
                    theta = times(q1,q2)
                    cols = []
                    for a,b in keyset:
                        g = [a*x+b*y for x,y in zip(q1,q2)]
                        u = exp_jet(g)
                        cols.append(u)
                        if paired:
                            cols.append(times(theta,u))
                    w = transpose(cols)
                    inv,det = inverse_and_det(w)
                    if det:
                        good += 1
                        assert mul(w,inv) == [[F(i==j) for j in range(size)]
                                             for i in range(size)]
                        stats["invertible vector jets"] += 1
                    else:
                        stats["vanishing Wronskians excluded"] += 1
                assert good
    assert stats["vanishing Wronskians excluded"]>0


def test_projection():
    # A genuine codimension-two descent and the need to differentiate
    # a singular covering polynomial in the *free* coordinates.
    for x,y in product(range(-3,4), repeat=2):
        z = x*y
        # First equation P=z-xy. Free coordinates x,y. The next
        # equation is Q=(x^2+y-c)^2, with c specific to this test.
        c = x*x+y
        assert z-x*y == 0 and (x*x+y-c)**2 == 0
        first = [-y,-x,1]
        grad = [4*x*(x*x+y-c),2*(x*x+y-c),0]
        assert rank([first,grad])==1
        dy_grad = [4*x,2,0]
        assert rank([first,dy_grad])==2
        assert inverse_and_det([[first[2],first[1]],[dy_grad[2],dy_grad[1]]])[1]==2
        stats["regularized projection equations"] += 1
    # On a component with q2=q1+3 there are 60 keys but only 4
    # exponent classes. Use base 2 to check exact column proportionality.
    groups = {j: [(a,j-a) for a in range(-7,8)] for j in range(4)}
    for q in range(-6,7):
        for theta in range(-6,7):
            direct = 0
            folded = 0
            for j,ks in groups.items():
                av = bv = 0
                for i,(a,b) in enumerate(ks):
                    v = a*i-b
                    w = F(1,1+i)
                    direct += w*(v-theta)*F(2)**(q*a+(q+3)*b)
                    av += v*w*F(2)**(3*b)
                    bv += w*F(2)**(3*b)
                folded += (av-theta*bv)*F(2)**(q*j)
            assert direct==folded
            stats["exact class regroupings"] += 1


def test_directions():
    vectors = [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(-1,2,1),(3,2,-1)]
    for n in range(2,7):
        for vs in combinations(vectors,n):
            grid = range(n*n+3)
            # All differences nonzero as linear forms, avoid them at once.
            z = next(w for w in product(grid,repeat=3) if w[0]!=w[1]
                     and len({sum(x*y for x,y in zip(v,w)) for v in vs})==n)
            assert max(z)<=n*n+2
            stats["common separating directions"] += 1


def test_multivariate_relations():
    # Exact-cover examples on the rational surface z=xy. Check all
    # denominators directly for individually bounded exponent lists.
    nodes = [(F(i,5),F(j,7)) for i in range(6) for j in range(6)]
    for d in range(1,4):
        cols = list(product(range(d+1),repeat=3))
        a = []
        for x,y in nodes:
            point = (x,y,x*y)
            row = [prod(v**j for v,j in zip(point,ii)) for ii in cols]
            factor = prod(v.denominator**d for v in point)
            assert all((v*factor).denominator==1 for v in row)
            assert row[cols.index((1,1,0))]==row[cols.index((0,0,1))]
            a.append(row)
            stats["rational projection rows"] += 1
        assert rank(a)<len(cols)


if __name__=="__main__":
    test_derivatives()
    test_projection()
    test_directions()
    test_multivariate_relations()
    for k in sorted(stats):
        print(k,stats[k])
    print("PASS")
