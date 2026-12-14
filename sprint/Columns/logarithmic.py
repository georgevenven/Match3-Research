#!/usr/bin/env python3
"""Finite checks for logarithmic.md. Standard library, no external I/O.

The hemisphere and rectangle tests check finite reductions. They do not
establish the continuous Yao-Yao theorem or an asymptotic communication bound.
"""
from collections import Counter, defaultdict
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, comb, log, log2
from random import Random

random = Random(20261214)

def dot(u, v):
    return sum(x*y for x, y in zip(u, v))

def largest(items, key):
    groups = defaultdict(list)
    for x in items:
        groups[key(x)].append(x)
    a, b = max(groups.items(), key=lambda pair: len(pair[1]))
    return a, b

def cube_tests():
    # Yao-Yao cones are orthants here. Include zero coordinates and exact ties,
    # plus an invertible change of basis producing oblique cones.
    n = 0
    for d in range(1, 6):
        binary = list(product((-1, 1), repeat=d))
        basis = [[(3 if i==j else 0) + int(j>=i) for j in range(d)]
                 for i in range(d)]
        def point(sig, k):
            ds = [a*((k+i)%4) for i,a in enumerate(sig)]
            return tuple(dot(col, ds) for col in zip(*basis))
        parts = {sig: [point(sig,k) for k in range(4)] for sig in binary}
        for q in product(range(-1,2), repeat=d):
            hi = tuple(1 if dot(row,q)>=0 else -1 for row in basis)
            lo = tuple(-x for x in hi)
            assert min(dot(q,p) for p in parts[hi])>=0
            assert max(dot(q,p) for p in parts[lo])<=0
            for cut in (-999,-1,0,1,777):
                s = hi if cut<=0 else lo
                assert all((dot(q,p)>=cut if cut<=0 else dot(q,p)<=cut)
                           for p in parts[s])
                n += 1
    print('1. Oblique cone orders, degenerate labels and weak halfspaces:', n)

def split_1d(X,Y,q,k,cut=None):
    # Exact discrete median construction with a label in both weak halves
    # when the number is odd. Pairs may tie at every level.
    y = sorted(Y,key=k)
    m = (len(y)+1)//2
    halves = [y[:m],y[-m:]]
    if cut is None:
        pair, X1 = largest(X,lambda x: (0,1) if q(x)>=0 else (1,0))
        Y1 = halves[pair[0]]
        ref = halves[pair[1]][0]
        assert len(X1)*4>=len(X) and len(Y1)*2>=len(Y)
        assert all(q(x)*(k(z)-k(ref))<=0 for x in X1 for z in Y1)
        return X1,Y1,ref
    def side(x):
        # A weak high or low set, as dictated by the cut.
        deep = q(x)*k(y[m-1])<=cut(x)
        return (int((q(x)<0)==deep),deep)
    (idx,far),X1 = largest(X,side)
    Y1 = halves[idx]
    assert len(X1)*4>=len(X) and len(Y1)*2>=len(Y)
    assert all((q(x)*k(z)<=cut(x) if far else q(x)*k(z)>=cut(x))
               for x in X1 for z in Y1)
    return X1,Y1,far

def directed(X,Y,q,k,value,gap):
    X,Y,z0 = split_1d(X,Y,q,k)
    def sig(y):
        return tuple(a==b for a,b in zip(value(z0),value(y)))
    old = len(Y)
    mask,Y = largest(Y,sig)
    assert len(Y) * (1<<len(mask)) >= old
    X,Y,z1 = split_1d(X,Y,q,k)
    X,Y,far = split_1d(X,Y,q,k,lambda x: q(x)*k(z1)-gap)
    for y in Y:
        assert sig(y)==sig(z1)
        for x in X:
            diff = q(x)*(k(z1)-k(y))
            assert q(x)*(k(z0)-k(z1))>=0 and diff>=0
            assert (diff>=gap if far else diff<=gap)
    return X,Y,(z0,z1),far

def reciprocal():
    # Use many colliding keys and many coincident values on disjoint alphabets.
    # The restriction may include a reference in the retained group until the
    # public labels are deleted. This is a sign-order test, not a price estimate.
    n = 960
    found = Counter()
    for a in range(10):
        size = 2*n
        table = [(random.choice([-4,-1,0,5]),random.randrange(-10,11),
                  (random.randrange(4),random.randrange(5))) for _ in range(size)]
        def q(z): return table[z][0]
        def k(z): return table[z][1]
        def v(z): return table[z][2]
        gap = [2,4,20,50,99][a%5]
        A,B = list(range(n)),list(range(n,size))
        A,B,U,far = directed(A,B,q,k,v,gap)
        B,A,V,far2 = directed(B,A,q,k,v,gap)
        for X,Y,(z0,z1),branch in ((A,B,U,far),(B,A,V,far2)):
            assert len(X)*(2**11)>=n
            for x,y in product(X,Y):
                assert q(x)*k(z0)>=q(x)*k(z1)>=q(x)*k(y)
                assert all(v(z0)[i]!=v(z1)[i] or v(y)[i]==v(z1)[i] for i in (0,1))
                diff = q(x)*(k(z1)-k(y))
                assert diff>=gap if branch else diff<=gap
            found['far' if branch else 'near'] += 1
        # Each geometric label stands for a consecutive block with identical
        # features. Even two singleton geometric classes now have enough
        # different offsets. Use the first member as the public reference.
        A = {16*x+i for x in A for i in range(16)}-{16*z for z in V}
        B = {16*y+i for y in B for i in range(16)}-{16*z for z in U}
        sums = Counter(x+y for x in A for y in B)
        for x,y in product(U,V):
            sums.pop(16*(x+y),None)
        t,c = sums.most_common(1)[0]
        assert c>=9
        # A private symbol used in the encoding must be an endpoint of a
        # retained sum-t pair. Other members of the classes are unused.
        pairs = [(x,t-x) for x in A if t-x in B]
        assert len(pairs)==c
        assert all(x not in {16*z for z in V} and y not in {16*z for z in U}
                   for x,y in pairs)
    assert found['near'] and found['far']
    print('2. Reciprocal restrictions with two references and no public collisions:',dict(found))

def tags():
    N=44
    mod=N**4
    L=mod//100
    x,y=(4*L,12*L)
    left = [x+i for i in (0,1,3,4,7,10,12,15,18)]
    right = [y+25-(z-x) for z in left]
    target=mod-16*L-25
    refs=[x+20,x+22,y+42,y+44]
    count=0
    for a,b in product(product(range(2),repeat=3),repeat=2):
        actual=[left[i if a[i] else i+3] for i in range(3)]
        actual+=[right[i if b[i] else i+6] for i in range(3)]
        actual+=refs+[target]
        assert len(set(actual))==len(actual)
        for _ in range(3):
            slots=[z for z in actual for _ in range(random.randrange(1,N//len(actual)+1))]
            slots += [target]*(N-len(slots))
            i=slots.index(target)
            hit = any(x and y for x,y in zip(a,b))
            for strict in (0,1):
                outcome=any((target+slots[j]+slots[k])%mod==0
                            for j in range(N) for k in range(N)
                            if not strict or len({i,j,k})==3)
                assert outcome==hit
                count+=1
    print('3. Exhaustive private bits, variable target count, filler, both rules:',count)

def near_and_far():
    cases=0
    with localcontext() as c:
        c.prec=310
        N=100
        delta=D(30)*D(2*N).ln()
        deg=ceil(4*delta)
        xi=D(N)**(-30)
        for x in [D(0),D('1e-130'),D('1e-35'),D('.02'),D('1.0'),delta/D(2),delta]:
            t=D(1)
            poly=D(0)
            for i in range(1,deg+1):
                t*=-x/D(i)
                poly+=t
            true=(-x).exp()-1
            assert abs(poly-true)<=xi*abs(true)
            for v0,v1,vy in [(0,0,0),(-10,-10,-10),(0,1,90),(4,-1,-4)]:
                for th in [D(0),D(v0),D(v1),D(vy),D(v0)+D('1e-200')]:
                    # The two references may be tied in score, down to spread zero.
                    for excess in [D(0),D('1e-95'),D(3),D(600)]:
                        w0,w1=D(1),(-excess).exp()
                        rho=1-(-x-excess).exp()
                        A=max(w0*abs(v0-th),w1*abs(v1-th))
                        assert w1*abs(vy-th)<=4*N*N*A
                        E=4*N*N*xi*abs(w1*poly*(vy-th))
                        assert E<=D(N)**(-18)*rho*A
                        Wfar=(-delta-x-excess).exp()
                        dropped=N*Wfar*abs(vy-th)
                        radius=4*N**3*(-delta).exp()*A
                        assert dropped<=radius<=D(N)**(-18)*(1-Wfar)*A
                        cases+=1
        # One reference at the cut gives zero radius while a far private
        # sender has a nonzero term. A second reference with this same value
        # does not repair it. The equality-pattern split is necessary here.
        assert D(0)*abs(3-3)==0 and D(-800).exp()*(5-3)>0
        bad0,bad1,y,cut=3,3,5,3
        assert max(abs(bad0-cut),abs(bad1-cut))==0<abs(y-cut)
        # Violating the spacing premise invalidates (3).
        assert 1>4*N*N*D('1e-200')
    print('4. Taylor residual, 1e-130 spread, reference at cut and exact ties:', cases)

def basis():
    # Test an occupied maximum-volume basis including a constant column.
    X=[Q(x,7) for x in [-12,-8,-4,-3,-1,0]]
    v=[Q(-1),Q(1),Q(2),Q(1),Q(-1),Q(2)]
    columns=[(1,x,x*x,y,x*y,x*x*y) for x,y in zip(X,v)]
    columns += [columns[2],columns[0],(1,Q(-2,7),Q(4,49),0,0,0)]
    def det(r):
        A=[list(map(Q,row)) for row in r]
        z=Q(1)
        for i in range(len(A)):
            a=next((j for j in range(i,len(A)) if A[j][i]),None)
            if a is None:return 0
            if a!=i:
                A[i],A[a]=A[a],A[i]
                z=-z
            z*=A[i][i]
            for j in range(i+1,len(A)):
                x=A[j][i]/A[i][i]
                A[j]=[u-x*t for u,t in zip(A[j],A[i])]
        return z
    I=max(combinations(columns,6),key=lambda i:abs(det(i)))
    scale=det(I)
    assert scale
    weights=[random.randint(1,16) for _ in columns]
    coordinates=[Q(0)]*6
    for x,k in zip(columns,weights):
        u=[det(I[:j]+(x,)+I[j+1:])/scale for j in range(6)]
        assert max(map(abs,u))<=1
        assert tuple(dot(r,u) for r in zip(*I))==x
        coordinates=[a+k*b for a,b in zip(coordinates,u)]
    for _ in range(100):
        l=[random.randrange(-1000,1000) for _ in range(6)]
        original=dot(weights,[dot(l,x) for x in columns])
        tol=Q(1,10**9)
        approx=dot([round(a/tol)*tol for a in coordinates],[dot(l,x) for x in I])
        assert abs(approx-original)<=6*tol*max(abs(dot(l,x)) for x in I)
    print('5. Rational maximum-volume reconstruction and cut radii: 100')

def loss():
    tests=0
    for a in [1,2,8,30,100,1000]:
        g=log2(256*(a+4))
        for nbits in (128,256,1024,4096):
            deg=ceil(4*(6*a+24)*(nbits+1)*log(2))
            assert deg<=32*(a+4)*nbits
            m=int(nbits/(2*g))
            assert 10*m<=0.5*nbits
            assert comb(m+deg,m)**100 < 1<<(67*nbits)
            tests+=1
    print('6. Explicit degree and dimension loss bounds:',tests)
if __name__=='__main__':
    cube_tests()
    reciprocal()
    tags()
    near_and_far()
    basis()
    loss()
    print("PASS")

