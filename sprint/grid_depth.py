"""Exact checks for grid_depth.md. Python 3.10+, standard library only."""
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from random import Random

rng = Random(34807022)


def mul(f, g):
    h = defaultdict(F)
    for (l, i), a in f.items():
        for (m, j), b in g.items():
            h[l+m, i+j] += a*b
    return {term:c for term,c in h.items() if c}


def expand(P, Z, T):
    # Dict keys of an exponential polynomial are (exponent, polynomial degree).
    d = max(j for _, j in P)
    g = defaultdict(F)
    for (i,j), c in P.items():
        u = {(F(0),i): F(c)}
        for k in range(d):
            u = mul(u,T if k<j else Z)
        for term, a in u.items():
            g[term] += a
    return {term:c for term,c in g.items() if c}


def derivative(f,l):
    return sum((c*factorial(i)*comb(l,i)*k**(l-i)
                for (k,i),c in f.items() if i<=l), F(0))


def diff(f):
    u = defaultdict(F)
    for (k,i),c in f.items():
        u[k,i] += c*k
        if i:
            u[k,i-1] += c*i
    return {term:c for term,c in u.items() if c}


def mod(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p


def decide(P,Z,T,A):
    g = expand(P,Z,T)
    d = max(j for _,j in P)
    dt = max(i for i,_ in P)
    y, z = sum(T.values())/sum(Z.values()), sum(Z.values())
    c = [sum((a*y**j*z**d for (k,j),a in P.items() if k==i),F(0))
         for i in range(dt+1)]
    for i,b in enumerate(c):
        assert b == sum((w for (_,k),w in g.items() if k==i), F(0))
        assert (A**d*b).denominator == 1
    j = next((i for i,w in enumerate(c) if w),None)
    if j is None:
        return False
    if len([k for k,_ in g])>0:
        # Choose the highest nonzero degree to exercise the iterated operator.
        j=max(i for i,w in enumerate(c) if w)
    p=next(p for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
           if p>dt and A%p and mod(c[j],p))
    u=g
    vals=[]
    for l in range(p*j+1):
        q=derivative(g,l)
        assert (A**(d+l)*q).denominator == 1
        assert q==sum((w for (_,i),w in u.items() if not i),F(0))
        vals.append(q)
        u=diff(u)
    f=sum((-1)**(j-i)*comb(j,i)*vals[p*i+(j-i)] for i in range(j+1))
    assert mod(f,p)==mod((-1)**j*factorial(j)*c[j],p)!=0
    assert any(abs(q)*A**(d+p*j)>=1 for q in vals)
    return p,j


def cases():
    valid=0
    maxord=0
    for i in range(110):
        A=rng.choice((3,8,12,15,16,30))
        Z,T=defaultdict(F),defaultdict(F)
        for _ in range(rng.randrange(2,6)):
            k=F(-rng.randrange(6),A)
            m=rng.randrange(1,7)
            Z[k,0]+=F(m*rng.randrange(1,A+1),A)
            T[k,0]+=F(m*rng.randrange(-A,A+1),A)
        # No assumption that P is smooth or irreducible.
        P={(i,j):rng.randrange(-5,6)
           for i in range(1+rng.randrange(1,5)) for j in range(3)}
        r=decide(P,Z,T,A)
        if r:
            valid+=1
            maxord=max(maxord,r[0]*r[1])
    print("arithmetic instances",valid,"maximum tested jet order",maxord)
    assert valid>=108 and maxord>=20
    # P(t,y_0) can vanish identically on the special fiber.
    Z={(F(-1),0):F(1),(F(0),0):F(1)}
    T={(F(-1),0):F(3),(F(0),0):F(3)}
    P={(0,1):1,(0,0):-3}
    assert decide(P,Z,T,1) is False and not expand(P,Z,T)
    # Adverse example with the first four jets all zero,
    # T/Z = tanh(t/2) and P(t,y)=y-t/2+t^3/24 up to scale.
    T={(F(-1),0):F(-1),(F(0),0):F(1)}
    P={(0,1):24,(1,0):-12,(3,0):1}
    g=expand(P,Z,T)
    assert all(derivative(g,i)==0 for i in range(5))
    assert derivative(g,5)!=0 and decide(P,Z,T,1)
    # Constant cut with order m at zero. The lemma deliberately excludes it.
    m=12
    g={(F(-i),0):F((-1)**i*comb(m,i)) for i in range(m+1)}
    assert all(derivative(g,l)==0 for l in range(m))
    assert derivative(g,m)==factorial(m)
    print("horizontal boundary, fifth-order contact and order-12 cancellation pass")


def analytic():
    # Evaluate the Lagrange error on |z| <= 1 for g(t)=(e^(-t)-1)^2-t.
    # A uniform contour bound is M=(e^8+1)^2+8 on |z|=8.
    checks=0
    with localcontext() as ctx:
        ctx.prec=240
        g=lambda t: ((-t).exp()-1)**2-t
        M=(Decimal(8).exp()+1)**2+8
        for u in (10,30,55,80):
            X=[1+Decimal(i)/u for i in range(u)]
            weights=[g(x)/prod_dec(x-y for y in X if y!=x) for x in X]
            for k in (-10,-7,0,3,8,10):
                z=Decimal(k)/10
                interp=sum(w*prod_dec(z-y for y in X if y!=x)
                           for w,x in zip(weights,X))
                assert abs(g(z)-interp)<=2*M/2**u
                checks+=1
    # Normalization erases magnitude at queries at distance much larger than L.
    # This is not a counterexample to the conclusion with the factor (1+B).
    with localcontext() as ctx:
        ctx.prec=100
        for b,t in product((400,600,800),map(Decimal,(1,2))):
            em=(-b*t).exp()
            assert em/(1+em)<Decimal(-300).exp() and F(1,2)!=0
    print("interpolation checks",checks,"large-spread controls",6)


def prod_dec(it):
    out=Decimal(1)
    for t in it:
        out*=t
    return out


if __name__=="__main__":
    cases()
    analytic()
    print("PASS")
