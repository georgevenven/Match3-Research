"""Rational and integer regression tests of curvature.md.
This tests the counting and comparison identities, not the point-location
complexity theorem or the truth of any lower bound by extrapolation.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from random import Random

rng = Random(281715)
tests = Counter()


def det(mat):
    if not mat:
        return 1
    return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in mat[1:]])
               for j,v in enumerate(mat[0]) if v)


def floor(x):
    return x.numerator//x.denominator


def mobius_check(points):
    # Integer points (j,z), taken from a perturbed graph.
    if len(points)<3:
        return
    assert len(set(j for j,z in points))==len(points)
    assert len(set(z for j,z in points))==len(points)
    rows=[[1,j,z,j*z] for j,z in points]
    base=rows[:3]
    assert det([r[:3] for r in base])!=0
    minors=[(-1)**j*det([r[:j]+r[j+1:] for r in base]) for j in range(4)]
    beta,alpha,nd,ng=minors
    gamma,delta=-ng,-nd
    D=gamma*beta-alpha*delta
    assert gamma!=0 and D!=0
    divisors=set()
    for j,z in points:
        assert (gamma*j+delta)*z==alpha*j+beta
        assert (gamma*j+delta)*(gamma*z-alpha)==D
        assert D%(gamma*j+delta)==0
        divisors.add(gamma*j+delta)
    assert len(divisors)==len(points)
    for r in rows[3:]:
        assert det(base+[r])==0
        tests['four-point determinants']+=1
    tests['graphs reconstructed']+=1
    tests['signed divisors']+=len(points)


def near_integer_graphs():
    # H/j has many hits, including both signs. A rational perturbation
    # makes every hit non-exact without changing the integer reconstruction.
    for H in [60,120,360,840,2520,5040,27720,55440]:
        for s in (0,1,-1):
            for flip in (-1,1):
                a=F(s,10**30)
                b=F(-s,10**35)
                pts=[]
                for j in range(1,250):
                    y=(flip*H+a)/(j+b)+7
                    z=floor(y+F(1,2))
                    ok=abs(y-z)<=F(1,10**24)
                    assert ok==(H%j==0)
                    if ok:
                        pts.append((j,z))
                        tests['perturbed hits' if y!=z else 'exact hits']+=1
                mobius_check(pts)
    # A line can give arbitrarily many integer hits in the absence of
    # denominator variation. Near-flat curves require relative tolerance.
    eps=F(1,10**30)
    assert all(abs(F(j,1)/(1+j*eps)-j)<F(1,10**21) for j in range(200))
    assert det([[1,k,k] for k in range(3)])==0
    tests['affine obstruction']+=1


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def directions(w,v):
    def pair(a):
        h,l=a.index(max(a)),a.index(min(a))
        return tuple(int(i==h)-int(i==l) for i in range(len(a)))
    p,q=pair(w),pair(v)
    return [tuple(x+k*y for x,y in zip(p,q)) for k in (0,1,-1)]


def cube(w,v,b):
    s=len(w)
    rho,delta=max(w)-min(w),max(v)-min(v)
    assert min(w)>0 and rho>0 and delta>0
    N=(b+1)*s+4
    A=F(1,min(w))
    assert max(w)==1
    ulist=directions(w,v)
    def valid(u,f):
        return 2*abs(dot(u,w))>=rho and 2*A*abs(dot(u,[x*(y-f) for x,y in zip(w,v)]))>=delta
    def inside(c):
        return all(0<=x<=b for x in c)
    def actual(c):
        C=[1+x for x in c]
        C[0]+=N-sum(C)
        assert min(C)>=1 and sum(C)==N
        return dot(C,[x*y for x,y in zip(w,v)]),dot(w,C)
    points=list(product(range(b+1),repeat=s))
    totals={c:actual(c) for c in points}
    covered=set()
    for u in ulist:
        if not any(u):
            tests['zero directions omitted']+=1
            continue
        assert sum(u)==0 and sum(map(abs,u))<=4
        lines=0
        reached=set()
        for c in points:
            if inside([x-y for x,y in zip(c,u)]):
                continue
            lines+=1
            a=c
            prog=[]
            while inside(a):
                assert a not in reached
                reached.add(a)
                prog.append(a)
                a=tuple(x+y for x,y in zip(a,u))
            assert len(prog)<=b+1
            P=[totals[x][0] for x in prog]
            Z=[totals[x][1] for x in prog]
            f=[x/y for x,y in zip(P,Z)]
            P1=dot(u,[x*y for x,y in zip(w,v)])
            Z1=dot(u,w)
            D=P1*Z[0]-P[0]*Z1
            viable=False
            for j,x in enumerate(prog):
                assert P[j]==P[0]+P1*j and Z[j]==Z[0]+Z1*j
                if valid(u,f[j]):
                    assert abs(D)*2*A*A>=delta*N
                    covered.add(x)
                    viable=True
            if not viable:
                tests['unneeded lines']+=1
                continue
            for i,j in combinations(range(len(f)),2):
                assert (f[j]-f[i])/(j-i)==D/(Z[i]*Z[j])
                tests['first differences']+=1
            for i,j,k in combinations(range(len(f)),3):
                val=((f[k]-f[j])/(k-j)-(f[j]-f[i])/(j-i))/(k-i)
                assert val==-D*Z1/(Z[i]*Z[j]*Z[k])
                assert 4*A*A*N*N*abs(val)>=delta*rho
                tests['second differences']+=1
            hits=[]
            for j,x in enumerate(f):
                z=floor(60*x+F(1,2))
                if abs(x-F(z,60))<=rho*delta*F(1,N**40):
                    hits.append((j,z))
            mobius_check(hits)
        assert reached==set(points)
        assert lines<=sum(map(abs,u))*(b+1)**(s-1)
        tests['integer progressions']+=lines
    assert covered==set(points)
    tests['covered count vectors']+=len(covered)


def taylor():
    # Enclose exp(x) with a degree-9 expansion on [-1,1]. An independent
    # degree-50 rational enclosure tests both sides of each proposed sign.
    def poly(x,d):
        return sum(x**j/F(factorial(j)) for j in range(d))
    for trial in range(70):
        s=5
        scores=[F(0)]+[F(rng.randint(-3,3),3) for _ in range(s-1)]
        if trial%7==0:
            scores=[F(0)]*s
        if trial%11==0:
            scores=[x*F(1,10**20) for x in scores]
        v=[F(rng.randint(-4,5)) for _ in range(s)]
        if trial%9==0:
            v=[F(2)]*s
        c=[rng.randint(1,5) for _ in range(s)]
        # Pair repeated scores to force exact nonconstant equality at 0.
        if trial%13==0:
            scores=[F(0),F(1),F(1),-F(1),-F(1)]
            v=[F(0),F(3),F(-3),F(1),F(-1)]
            c=[2,2,2,3,3]
        approx=[poly(x,10) for x in scores]
        err=[3*x**10/F(factorial(10)) for x in scores]
        fine=[poly(x,51) for x in scores]
        fine_err=[3*abs(x)**51/F(factorial(51)) for x in scores]
        for j in range(-8,11):
            th=F(j,2)
            if not min(v)<=th<=max(v):
                continue
            Y=dot(approx,[k*(y-th) for k,y in zip(c,v)])
            E=dot(err,[k*(abs(y-v[0])+abs(v[0]-th)) for k,y in zip(c,v)])
            exact=dot(fine,[k*(y-th) for k,y in zip(c,v)])
            rad=dot(fine_err,[k*abs(y-th) for k,y in zip(c,v)])
            assert Y-E<=exact-rad<=exact+rad<=Y+E
            if E==0:
                tests['zero-width cases']+=1
                assert exact==Y
            elif Y-E<0<=Y+E:
                tests['ambiguous signs']+=1
            if Y==E==0:
                tests['settled exact ties']+=1
            tests['enclosures']+=1
    assert tests['ambiguous signs']>0 and tests['settled exact ties']>0


def embedding():
    for n in (1,2,3,4):
        N=5*(2*n+1)+4
        M=N**4
        K=4*N*N
        t=(-4*K-n+1)%M
        for xy in product(range(2),repeat=2*n):
            vals=[t]+[(1 if xy[i] else 7)*K+i for i in range(n)]
            vals+=[(3 if xy[n+i] else 10)*K+n-1-i for i in range(n)]
            count=[1+rng.randrange(5) for _ in vals]
            arr=[v for v,k in zip(vals,count) for _ in range(k)]+[t]*(N-sum(count))
            assert arr[0]==t and len(arr)==N
            A=set(arr)
            hit=any((-t-y)%M in A for y in A)
            assert hit==any(xy[i] and xy[n+i] for i in range(n))
            for y in A:
                if (-t-y)%M in A:
                    assert len({y,(-t-y)%M,t})==3
            tests['embedded instances']+=1


def unbounded_lines():
    # Unit-scale normalization on top, arbitrarily tiny second signal.
    for exponent in [1,18,440,2000]:
        for xx in [0,1,2]:
            w=[F(1),F(1,2**exponent),F(1,2**(exponent+4)),F(1,2**(exponent+5))]
            v=[[7,0,22,-3],[7,7,7,-3],[0,1,-16,0]][xx]
            g0=max(a*abs(x-v[0]) for a,x in zip(w,v))
            u=[tuple(int(i==j)-int(i==k) for i in range(4))
               for j,k in combinations(range(4),2)]
            rho=max(w)-min(w)
            p=max(u,key=lambda r:sum(a*t for a,t in zip(w,r)))
            dual=lambda r:(sum(t*a for t,a in zip(r,w)),sum(t*a*x for t,a,x in zip(r,w,v)))
            b1,b2=max(combinations(u,2),key=lambda g:abs(det([dual(r) for r in g])))
            assert det([dual(b1),dual(b2)])
            dirs=[p]+[tuple(t+sign*s for t,s in zip(p,r)) for r in [b1,b2] for sign in [-1,1]]
            for c in product([1,2,3],repeat=4):
                W=sum(a*t for a,t in zip(w,c))
                f=sum(a*t*x for a,t,x in zip(w,c,v))/W
                assert any(abs(b)>=rho/2 and abs(d-f*b)>=g0/8 for b,d in map(dual,dirs))
                assert abs(f-v[0])<=sum(c)*g0
                t=next(i for i in range(4) if v[i]!=v[0])
                for theta in [v[0],f,v[0]+g0]:
                    lhs=sum(a*j*(x-theta) for a,j,x in zip(w,c,v))
                    rhs=(v[0]-theta)*W+w[t]*sum((a/w[t])*j*(x-v[0]) for a,x,j in zip(w,v,c) if x!=v[0])
                    assert lhs==rhs
                tests['unbounded anchor and directions']+=1


if __name__=='__main__':
    embedding()
    unbounded_lines()
    near_integer_graphs()
    taylor()
    cube([F(1),F(1,2),F(1,4)],[1,-2,5],6)
    cube([F(1),F(1,3),F(1,2)],[5,-1,2],6)
    cube([F(1),F(1,3),F(1,2),F(1)],[0,2,-1,7],4)
    cube([F(1),F(1)-F(1,10**44),F(1)],[0,2,1],4)
    for label,num in sorted(tests.items()):
        print(label,num)
    print('PASS')

