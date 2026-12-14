"""Finite exact checks for rational_depth.md. Only Python's standard library.
Tests the determinant and branch mechanisms separately. The large rational
pairs used to check sharpness are synthetic witnesses for the finite steps.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from scalar_depth import inverse_and_det, mul, dot, transpose

stats = Counter()


def evaluation(t,y,d):
    return [t**i*y**j for i,j in product(range(d+1),repeat=2)]


def rank(a):
    a = [[F(x) for x in row] for row in a]
    j = 0
    for k in range(len(a[0])):
        p = next((p for p in range(j,len(a)) if a[p][k]),None)
        if p is None:
            continue
        a[p],a[j] = a[j],a[p]
        a[j] = [v/a[j][k] for v in a[j]]
        for u in range(j+1,len(a)):
            if a[u][k]:
                a[u] = [x-a[u][k]*y for x,y in zip(a[u],a[j])]
        j += 1
        if j == len(a):
            break
    return j


def determinant_tests():
    # y^2=t has rational points on two branches, including many rational
    # nodes with pairwise different denominators.
    for d in range(2,6):
        b = (d+1)**2
        nodes = [F(50+i,49+i) for i in range(b+5)]
        pairs = [(v*v,(-1)**j*v) for j,v in enumerate(nodes)]
        mat = [evaluation(t,y,d) for t,y in pairs]
        assert rank(mat) == b-d*(d-1)
        for (t,y),row in zip(pairs,mat):
            assert 1 <= t <= F(9,8)
            cleared = [a*(t.denominator*y.denominator)**d for a in row]
            assert all(a.denominator==1 for a in cleared)
            assert row[2] == row[d+1]
            stats["rational determinant rows"] += 1
    # Points that are arbitrarily close to a graph without a height
    # condition can still have maximal bidegree rank.
    for d in range(1,4):
        b = (d+1)**2
        ts = [1+F(j,8*b) for j in range(b)]
        m = [evaluation(t,F(1,10**30)*t**(d+1),d) for t in ts]
        assert inverse_and_det(m)[1] != 0
        stats["height counterexamples"] += 1


def power_branch(t0, y0, exponent, count):
    # Derivatives of the local branch y = c*t^exponent.
    y = [F(y0)]
    for j in range(count-1):
        y.append(y[-1]*(exponent-j)/t0)
    return y


def wronskian(lams,jets):
    n = 2*len(lams)
    cols = []
    for k in lams:
        cols.append([F(k)**r for r in range(n)])
        cols.append([sum(comb(r,l)*F(k)**(r-l)*jets[l]
                         for l in range(r+1)) for r in range(n)])
    return transpose(cols)


def derivative_tests():
    for m in range(1,6):
        for lams in ((-i for i in range(m)),(-F(i*i,71) for i in range(m)),
                     (-(i*10**7) for i in range(m))):
            ks = list(lams)
            for denom, power in [(1,1),(2,1),(3,2),(1,-1),(1,2)]:
                good = 0
                for offset in (43,48,55):
                    x = F(offset+1,offset)
                    t0 = x**denom
                    phi = power_branch(t0,x**power,F(power,denom),2*m)
                    # Verify the implicit branch against the polynomial
                    # by evaluating its jet, including higher coefficients.
                    def convolution(a,b):
                        return [sum(comb(r,k)*a[k]*b[r-k] for k in range(r+1))
                                for r in range(len(a))]
                    p = phi
                    for _ in range(denom-1):
                        p = convolution(p,phi)
                    assert p == power_branch(t0,t0**power,power,2*m)
                    w = wronskian(ks,phi)
                    inv,det = inverse_and_det(w)
                    if not det:
                        continue
                    good += 1
                    assert mul(inv,w)==[[F(i==j) for j in range(2*m)]
                                        for i in range(2*m)]
                    stats["invertible branch jets"] += 1
                assert good
    # An ordinary point of the algebraic branch can still be a zero of
    # the Wronskian. For y=(t-t*)^2, the determinant at t* vanishes.
    assert inverse_and_det(wronskian([0],[0,0]))[1] == 0
    assert inverse_and_det(wronskian([0],[F(1,64),F(1,4)]))[1] != 0
    stats["excluded regular points"] += 1


def block_counts():
    for h in range(2,7):
        # Use exact centered derivatives and rational nonzero column
        # scales. The inversion step holds for arbitrary positive scales.
        t0 = F(49,48)**2
        for root in (1,-1):
            phi = power_branch(t0, root*F(49,48), F(1,2), 2*h)
            w = wronskian([F(-j*j,7) for j in range(h)],phi)
            inv,det = inverse_and_det(w)
            assert det
            scales = [F(1,2**(j*j)) for j in range(h)]
            for filler in (0,h-1):
                for selected in product((1,2),repeat=h-1):
                    m = list(selected)
                    m.insert(filler,4*h-sum(selected))
                    beta = []
                    for j in range(h):
                        b = m[j]*scales[j]
                        beta += [b*(-1)**j*(1+j),-b]
                    r = [dot(row,beta) for row in w]
                    answer = [dot(row,r) for row in inv]
                    assert answer == beta
                    assert [-answer[2*j+1]/scales[j] for j in range(h)]==m
                    stats["coefficient recoveries"] += 1


def interpolation():
    for h in range(2,6):
        d = 4*h
        eps = F(1,2**(h+4))
        v = [[F(j)**k for k in range(d)] for j in range(d)]
        inv,det = inverse_and_det(v)
        assert det
        assert sum(abs(x) for row in inv for x in row) <= d*(d+1)**d
        coeffs = [F((-2)**k,factorial(k)) for k in range(d)]
        samples = [sum(c*(j*eps)**k for k,c in enumerate(coeffs))
                   for j in range(d)]
        for k in range(2*h):
            assert dot(inv[k],samples)*factorial(k)*eps**(-k) == (-2)**k
            stats["Taylor coefficients restored"] += 1


if __name__ == "__main__":
    determinant_tests()
    derivative_tests()
    block_counts()
    interpolation()
    for name in sorted(stats):
        print(name,stats[name])
    print("PASS")
