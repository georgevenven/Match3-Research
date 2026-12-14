#!/usr/bin/env python3
"""Finite regressions for smoothing.md. Small exact tests, no asymptotic simulation."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, prod
from random import Random

rng = Random(310041)
ONE = {0: Q(1)}

def plus(*laws):
    out = defaultdict(Q)
    for law in laws:
        for v, p in law.items():
            out[v] += p
    return {v:p for v,p in out.items() if p}

def scaled(law, c):
    return {k:c*p for k,p in law.items() if c*p}

def minus(a,b):
    return plus(a,scaled(b,-1))

def mul(*laws):
    out = ONE
    for law in laws:
        z = defaultdict(Q)
        for u,p in out.items():
            for v,q in law.items():
                z[u+v] += p*q
        out = {k:v for k,v in z.items() if v}
    return out

def power(law,k):
    return mul(*([law]*k))

def norm(law):
    return sum(map(abs,law.values()),Q(0))

def atom(x):
    return {x: Q(1)}

def tags():
    seen = 0
    # Finite identities tested with free T,n, and sufficiently large M.
    for n,T in [(1,3),(2,2),(3,1)]:
        N = 4*n*T+2
        M,h = N**4,n*n
        for signs in product(range(2),repeat=2*n):
            for copies in product(range(1,T+1),repeat=2*n):
                A=[2*h+i+h*signs[i] for i in range(n)]
                B=[8*h+n*j-h*signs[n+j] for j in range(n)]
                data=[x for x,l in zip(A+B,copies) for _ in range(l)]
                for u,v in product(range(n),repeat=2):
                    t=(-10*h-u-n*v)%M
                    rows=[t]+data+[30*h]*(N-1-len(data))
                    hits=[(i,j) for i,a in enumerate(rows) for j,b in enumerate(rows)
                          if (t+a+b)%M==0]
                    yes = signs[u]==signs[n+v]
                    assert len(hits)==2*copies[u]*copies[n+v]*yes
                    assert all(i*j and i!=j for i,j in hits)
                    # Query-specific rank-three routing defeats the restricted family.
                    # C=4 log N, so every weight here is rational. A one-bit
                    # cut at 1/2 is also determined by any even external grid.
                    bits=[]
                    for idx,src,offset in [(u,A,0),(v,B,n)]:
                        weights=[Q(1,N**(4*((src.index(x) if x in src else n)-idx)**2))
                                 for x in rows]
                        value=sum(w*signs[offset+src.index(x)]
                                  for w,x in zip(weights,rows) if x in src)/sum(weights)
                        bits.append(int(value*2 >= 1))
                    assert (bits[0]==bits[1])==yes
                    seen += 1
    print(f"1. Tags, strict and reuse, and two fresh target reads: {seen} instances")

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def solve(columns,y):
    if not columns:
        return None if any(y) else []
    rows=[list(map(Q,t))+[Q(v)] for t,v in zip(zip(*columns),y)]
    r=0
    for j in range(len(columns)):
        i=next((i for i in range(r,len(rows)) if rows[i][j]),None)
        if i is None:
            return None
        rows[i],rows[r]=rows[r],rows[i]
        rows[r]=[x/rows[r][j] for x in rows[r]]
        for i in range(len(rows)):
            if i!=r:
                rows[i]=[u-rows[i][j]*v for u,v in zip(rows[i],rows[r])]
        r+=1
    if any(row[-1] for row in rows[r:]):
        return None
    return [row[-1] for row in rows[:r]]

def direction_sketch(w,rho):
    subset={Q(0):()}
    chosen=[]
    n=len(w)//2
    for j in range(n):
        for k in [2*j,2*j+1]:
            if all(abs(a+w[k]-b)>2*rho for a in subset for b in subset):
                chosen.append(k)
                subset={a+w[k]*delta:c+(delta,) for delta in (0,1)
                        for a,c in subset.items()}
                break
    extra=[k^1 for k in chosen]
    basis=[w[k] for k in chosen+extra]
    code=[]
    for k,v in enumerate(w):
        if k in chosen+extra:
            row=[int(a==k) for a in chosen+extra]
        else:
            row=next([i-j for i,j in zip(c,d)]+[0]*len(extra)
                     for a,c in subset.items() for b,d in subset.items()
                     if abs(v-(a-b))<=2*rho)
        assert all(z in (-1,0,1) for z in row)
        assert abs(dot(row,basis)-v)<=2*rho
        code.append(row)
    return basis,code

def sketches():
    # All cuts share a two-dimensional span, some have atoms and others
    # require an approximation.  Find a maximum-volume quotient basis
    # using the determinant exchange criterion on this tiny list.
    cases=nonzero=ties=0
    for T in [2,3]:
        I=3
        draws=[tuple(z for bit,l in item for z in ((1-bit)*l,bit*l))
               for item in product(list(product(range(2),range(1,T+1))),repeat=I)]
        for u,v in [([1,1,-1,-1,3,3],[1,2,5,7,35,95]),
                    ([2,2,2,2,2,2],[0]*6),([0]*6,[0]*6),
                    ([1,2,4,8,16,33],[4,4,5,5,10,10]),
                    ([1,1,1,1,1,1],[1,1,1,1,1,1])]:
            ws=[tuple(a-s*b for a,b in zip(u,v)) for s in (Q(0),Q(1),Q(1,10**42),Q(-147,23))]
            for need in (1,4,9):
                rs=[]
                for w in ws:
                    support=sorted(dot(d,w) for d in draws)
                    rs.append(min(b-a for a,b in zip(support,support[need-1:]))/2)
                zero=[]
                for j,r in enumerate(rs):
                    if not r and solve([ws[i] for i in zero],ws[j]) is None:
                        zero.append(j)
                good=None
                for count in range(3-len(zero)):
                    for chosen in combinations([i for i,r in enumerate(rs) if r],count):
                        ids=zero+list(chosen)
                        cs=[solve([ws[i] for i in ids],w) for w in ws]
                        if all(c is not None and all(abs(c[l])*rs[j]<=rs[i]
                                for l,j in enumerate(ids)) for i,c in enumerate(cs)):
                            good=ids,cs
                            break
                    if good:
                        break
                assert good
                ids,cs=good
                dictionaries=[direction_sketch(ws[i],rs[i]) for i in ids]
                for d in draws:
                    vals=[dot(b,[dot(d,col) for col in zip(*c)])
                          for b,c in dictionaries]
                    for w,r,c in zip(ws,rs,cs):
                        act=dot(d,w)
                        est=dot(c,vals)
                        assert abs(act-est)<=4*I*T*r
                        nonzero += (act!=est)
                        for offset in [0,-act,-act+Q(1,10**70)]:
                            if not r or abs(act+offset)>4*I*T*r:
                                assert (act+offset>=0)==(est+offset>=0)
                                assert (act+offset>0)==(est+offset>0)
                                ties+=int(act+offset==0)
                        cases+=1
    assert nonzero and ties
    print(f"2. Quotient bases and signed integer sketches: {cases} cuts, {nonzero} inexact sums, {ties} exact ties")

def smoothing():
    trial=0
    for T,weights in [(8,[1]),(9,[1,-3]),(12,[2,-3,1])]:
        shift=sum(weights[::2])-sum(weights[1::2])
        pi=mul(*[{j*w:Q(1,T) for j in range(1,T+1)} for w in weights])
        base={z:min(p,pi.get(z+shift,0)) for z,p in pi.items() if pi.get(z+shift,0)}
        c=norm(base)
        rem=minus(pi,scaled(plus(base,mul(base,atom(shift))),Q(1,2)))
        assert c>=Q(T-1,T)**len(weights)>=Q(3,4)
        assert all(z>=0 for z in rem.values()) and norm(rem)==1-c
        D=minus(atom(shift),ONE)
        for g in [1,2,4,8]:
            bd=sum(comb(g,m)*c**m*(1-c)**(g-m)*Q(2*comb(m,m//2),2**m)
                   for m in range(g+1))
            assert norm(mul(D,power(pi,g)))<=bd
            trial+=1
    print(f"3. Count-box overlap, Bernoulli decomposition and smoothing: {trial} trials")

def expansion():
    checks=0
    for K in range(1,5):
        for _ in range(14):
            w=[rng.choice([-3,-1,1,3]) for i in range(rng.randrange(0,8))]
            D=[minus(atom(x),ONE) for x in w]
            low=plus(*(mul(*(D[j] for j in S)) for k in range(K)
                       for S in combinations(range(len(w)),k)))
            high=plus(*(mul(*(D[j] for j in S),atom(sum(w[max(S)+1:])))
                        for S in combinations(range(len(w)),K)))
            assert plus(low,high)==atom(sum(w))
            for a in [1,3]:
                negD=minus(ONE,atom(a))
                assert plus(*(power(negD,k) for k in range(K)),
                            mul(power(negD,K),atom(-a)))==atom(-a)
            checks+=1
    mus=[{i:Q(1,3) for i in coords} for coords in [(-3,0,4),(1,3,5),(-7,-6,1)]]
    for i,mu_i in enumerate(mus):
        others=mul(*(p for j,p in enumerate(mus) if j!=i))
        nu_i={x:Q(2*j-2,6) for j,x in enumerate(mu_i)}
        xi_i=mul(nu_i,others)
        for K in range(1,9):
            diff=minus(ONE,mu_i)
            approx=mul(nu_i,plus(*(power(diff,j) for j in range(K))),others,mu_i)
            assert minus(xi_i,approx)==mul(nu_i,power(diff,K),others)
            checks+=1
    print(f"4. Signed translation remainder and division-free expansion: {checks} identities")

def projection():
    n=4
    cube=list(product([-1,1],repeat=2*n))
    stats=[tuple(x[i]*x[j+n] for i,j in product(range(n),repeat=2)) for x in cube]
    cols=[tuple(rng.randint(-3,3) for _ in range(n*n)) for _ in range(6)]
    ortho=[]
    for v in cols:
        u=v
        for a in ortho:
            c=Q(dot(u,a),dot(a,a))
            u=tuple(x-c*y for x,y in zip(u,a))
        assert any(u)
        ortho.append(u)
    leverage=[sum(Q(v[i]**2,dot(v,v)) for v in ortho) for i in range(n*n)]
    assert sum(leverage)==len(ortho)
    for i in range(n*n):
        # Weight one corner extremely heavily to exercise nonuniform margins.
        G=[x[i]*(10**9 if j==i else rng.randint(1,100)) for j,x in enumerate(stats)]
        H=[sum(g*z for g,z in zip(G,c)) for c in zip(*stats)]
        assert H[i]==sum(map(abs,G))
        assert dot(H,H)<=n*n*H[i]**2
        P=[sum(Q(dot(H,v)*v[j],dot(v,v)) for v in ortho) for j in range(n*n)]
        assert P[i]**2<=leverage[i]*dot(P,P)
        assert dot(P,P)+sum((a-b)**2 for a,b in zip(H,P))==dot(H,H)
    print("5. Signed margins, orthogonal projection, trace and squared leverage: 16 addresses")

if __name__=="__main__":
    tags()
    sketches()
    smoothing()
    expansion()
    projection()
    print("PASS")

