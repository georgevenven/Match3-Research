"""Exact tests for curve_depth.md using only Python's standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random
from scalar_depth import inverse_and_det, dot, mul, transpose
from rational_depth import rank

rng=Random(489117)
stats=Counter()


def det(a):
    return inverse_and_det(a)[1]


def exp_jet(p,t,m):
    # d^k/dt^k exp(p(t)) with exp(p(t0)) divided out.
    a=[sum(comb(j,k)*t**(j-k)*p[j] for j in range(k,len(p))) for k in range(m)]
    f=[F(1)]
    for k in range(1,m):
        f.append(sum(j*a[j]*f[k-j] for j in range(1,k+1))/k)
    return f


def jet_matrix(polys,t,paired):
    m=len(polys)*(1+int(paired))
    # Positive square root normalized by its value at the expansion point.
    phi=[F(1)]
    for k in range(1,m if paired else 1):
        phi.append(phi[-1]*(F(3,2)-k)/(k*t))
    cols=[]
    for p in polys:
        f=exp_jet(p,t,m)
        cols.append([factorial(l)*a for l,a in enumerate(f)])
        if paired:
            cols.append([factorial(l)*sum(f[j]*phi[l-j] for j in range(l+1))
                         for l in range(m)])
    return transpose(cols)


def complete(ds, a, paired):
    h=len(ds[0])
    m=(1+int(paired))*h
    s=len(ds)
    idx=next(S for S in combinations(range(h),s)
             if det([[d[i] for d in ds] for i in S]))
    B=[[d[i] for d in ds] for i in idx]
    assert abs(det(B))>=1
    v=[F(rng.randrange(-9,10),13) for _ in range(h)]
    w=[F(rng.randrange(1,8),9) for _ in range(h)]
    coeff=[w[i]*(-1 if paired else v[i]-2) for i in range(h)]
    cols=[]
    for d in ds:
        if paired:
            cols.append([x for i in range(h) for x in (w[i]*v[i]*d[i],-w[i]*d[i])])
        else:
            cols.append([coeff[i]*d[i] for i in range(h)])
    keep={2*i+1 if paired else i for i in idx}
    cols.extend([F(j==i) for j in range(m)] for i in range(m) if i not in keep)
    U=transpose(cols)
    assert abs(det(U))==abs(det(B))*prod(abs(coeff[i]) for i in idx)
    AU=mul(a,U)
    e=max(abs(x) for col in transpose(AU)[:s] for x in col)
    M=max(abs(x) for row in a for x in row)
    assert abs(det(AU))==abs(det(a)*det(U))<=factorial(m)*e**s*M**(m-s)
    stats["completed integer minors"]+=1


def pivots():
    for h,paired in product(range(2,7),[False,True]):
        for typ in range(5):
            if typ==0:
                P=[[F(0)]*4+[F(j)] for j in range(h)]
                assert det(jet_matrix(P,F(0),False))==0
                stats["critical Wronskians skipped"]+=1
            else:
                P=[[F(0),F(j-2,6),F(rng.randrange(-2,3),12),F(j*j,25)]
                   for j in range(h)]
            A=next(A for t in (F(1,4),F(1,9),F(4,9),F(1,16))
                   if det(A:=jet_matrix(P,t,paired)))
            stats["nonzero polynomial Wronskians"]+=1
            bucket=rng.randrange(1,h)
            B=[b for b in product((1,2),repeat=h) if sum(b)==h+bucket]
            rng.shuffle(B)
            ds=[]
            for b in B[1:]:
                d=[x-y for x,y in zip(b,B[0])]
                if rank(ds+[d])>len(ds):
                    ds.append(d)
            assert len(B)<=2**len(ds) and len(ds)==h-1
            complete(ds,A,paired)
            if len(ds)>1:
                complete(ds[:len(ds)//2],A,paired)
    # The least singular direction can be extremely small without
    # a large family of collisions. Units here are powers of two.
    for h in range(4,11):
        e=F(1,2**(h*h))
        images=Counter(tuple(x[:h-1]) for x in product((1,2),repeat=h))
        assert max(images.values())==2 and e<2**(-3*h)
        stats["one lost direction"]+=1


def geometry():
    for _ in range(80):
        n=rng.randrange(3,9)
        vals=[F(i,25) for i in range(1,n+1)]
        g=[(F(rng.randrange(-4,5)),F(rng.randrange(-4,5))) for _ in range(n)]
        span=rank(g)
        if span<2:
            continue
        b=max(combinations(g,2),key=lambda a:abs(det(a)))
        inv=inverse_and_det(b)[0]
        for u in g:
            assert max(map(abs,mul([u],inv)[0]))<=1
        stats["public basis enclosures"]+=1
        for t in vals:
            q=[t,t*t]
            B=max(abs(dot(q,i)) for i in b)
            assert max(abs(dot(q,i)) for i in g)<=2*B
            stats["retained parameters"]+=1
    # Several sender columns with identical centered polynomial. Any
    # evaluation vector in their group is in the indicated two-vector span.
    for k in range(1,7):
        theta=[F(i*i%7,5) for i in range(14)]
        nb=[[F(1+rng.randrange(101),23) for j in theta] for _ in range(k)]
        cols=[]
        for i in range(4*k):
            a=F(rng.randrange(1,6),6)
            cols.append([a*(F(i,6)-t)*e for e,t in zip(nb[i%k],theta)])
        assert rank(cols)<=2*k
        stats["group rank caps"]+=1


if __name__=="__main__":
    pivots()
    geometry()
    for k,v in sorted(stats.items()):
        print(k,v)
    print("PASS")
