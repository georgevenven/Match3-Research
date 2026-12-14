#!/usr/bin/env python3
"""Finite algebra and control examples for winner.md. No external packages."""
from itertools import product, combinations, combinations_with_replacement
from collections import defaultdict
from fractions import Fraction as F
from random import Random
from math import factorial

def check_labels():
    checked = 0
    for u in range(2, 6):
        # Scale physical length up to put the complete count box in range.
        n = u*u
        N = 64*n*n
        M = N**4
        for matrix in [False, True]:
            h = 10*u**3 if matrix else 4*n
            K = 10*h
            if matrix:
                A = {(a,i,e): K+2*u*a+i+e*h for a,i,e in product(range(u),range(u),range(2))}
                B = {(b,j,f): 3*K+2*u*u*b-j-f*h for b,j,f in product(range(u),range(u),range(2))}
                targets = {(a,b): -4*K-2*u*a-2*u*u*b for a,b in product(range(u),repeat=2)}
                def hit(x,y,t):
                    return (x[0],y[0])==t and x[1:]==y[1:]
            else:
                A = {(i,e): K+i+e*h for i,e in product(range(n),range(2))}
                B = {(j,f): 3*K+j-f*h for j,f in product(range(n),range(2))}
                targets = {t: -4*K-t for t in range(2*n-1)}
                def hit(x,y,t):
                    return x[0]+y[0]==t and x[1]==y[1]
            W = list(A.values())+list(B.values())+list(targets.values())+[13*K]
            assert len(set(w%M for w in W))==len(W)
            assert 4*n*(len(W)+1)+len(targets)<=N
            for t,target in targets.items():
                true = {(x,y) for x,y in combinations_with_replacement(W,2) if (target+x+y)%M==0}
                assert true == {(a,b) for i,a in A.items() for j,b in B.items() if hit(i,j,t)}
                assert all(x!=y and target not in (x,y) for x,y in true)
                checked+=len(W)*(len(W)+1)//2
    print("Tag checks, including every pair with replacement and cross-target collisions",checked)

def signed_expressions(rows, n):
    # A nonzero coefficient in any signed zero-sum vector certifies non-marking.
    can = {}
    for v in product([-1,0,1],repeat=n):
        if any(sum(x*y for x,y in zip(v,row)) for row in rows):
            continue
        for i,x in enumerate(v):
            if x==1:
                can[i] = v
    return can

def check_marks():
    rng = Random(51)
    checked=0
    for ns in range(2,7):
        for _ in range(14):
            rows=[[rng.randrange(-2,3) for i in range(ns)] for j in range(4)]
            marked={}
            for s in range(5):
                for U in combinations(range(4),s):
                    may=signed_expressions([rows[z] for z in U],ns)
                    S=marked[U]=set(range(ns))-set(may)
                    assert all(marked[P]<=S for P in combinations(U,max(s-1,0)))
                    sums = {tuple(sum(rows[z][i] for i,f in zip(sorted(S),flags) if f)
                                  for z in U) for flags in product(range(2),repeat=len(S))}
                    assert len(sums)==2**len(S)<=(4*ns+1)**s
                    checked+=1
    print("Signed relations, monotonicity and exact subset-sum capacity",checked)

def masks():
    # Coupled law for one special slot on a length-4 matching.
    p = F(1,32)
    joint = defaultdict(F)
    for ds in product(range(3),repeat=3):
        a,b = [1],[1]
        wgt=F(1)
        for d in ds:
            a.append(int(d==1))
            b.append(int(d==2))
            wgt*=p if d else 1-2*p
        joint[tuple(a),tuple(b)]+=wgt
        assert sum(x*y for x,y in zip(a,b))==1
    assert sum(joint.values())==1
    law={bits:p**(sum(bits)-1)*(1-p)**(4-sum(bits))
         for bits in product(range(2),repeat=4) if bits[0]}
    for a in law:
        assert sum(v for (x,y),v in joint.items() if a==x)==law[a]
        assert sum(v for (x,y),v in joint.items() if a==y)==law[a]
    # alpha = 3/4. Use the fourth power, so there is no floating-point tolerance.
    events = [{b for i,b in enumerate(law) if (u>>i)&1} for u in range(256)]
    masses=[sum(law[b] for b in ev) for ev in events]
    for a,E in enumerate(events):
        proj={y:sum(v for (x,z),v in joint.items() if x in E and z==y) for y in law}
        for b,G in enumerate(events):
            assert sum(proj[y] for y in G)**4 <= (masses[a]*masses[b])**3
    print("All event pairs for the correlated-mask inequality",len(events)**2)

def pack():
    rng=Random(790)
    # Exact covers for two lists of size 3 and three possible workers.
    # Give Bob an arbitrary global set of workers for free.
    n,m=3,3
    count=0
    for _ in range(90):
        X={}; Y={}
        H={rng.randrange(m)}
        for side in (X,Y):
            rows=[[rng.randrange(-1,2) for i in range(n)] for _ in range(m+2*n-1)]
            free = H if side is Y else set()
            cache={}
            for t in range(2*n-1):
                for k in range(3):
                    for S in combinations(sorted(set(range(m))-free),k):
                        seen=set(S)|free|{t+m}
                        cache[t,S]=set(signed_expressions([rows[z] for z in seen],n))
            for i in range(n):
                C,D=set(),set()
                for (t,S),unmarked in cache.items():
                    if i not in unmarked and not (set(S)&C) and t not in D:
                        C.update(S)
                        D.add(t)
                assert not C&free
                for (t,S),unmarked in cache.items():
                    assert i in unmarked or t in D or set(S)&C
                side[i]=(C,D,rows)
        for i,j in product(range(n),repeat=2):
            C,D,xa=X[i]
            E,F0,ya=Y[j]
            t=i+j
            if t in D or t in F0 or C&E:
                continue
            for z,w in combinations_with_replacement(range(m),2):
                if (z in C)!=(w in C):
                    continue
                R=ya if z in C else xa
                assert (j if z in C else i) in signed_expressions([R[z],R[w],R[t+m]],n)
            count+=1
    # The tiny generic examples can have no good edge, so add structured cases.
    for free in [set(),{0},{1},{0,2}]:
        rows=[[1,0,0],[0,1,0],[1,1,0]]
        for C in [set(),{0,1,2},{0,1},{2}]:
            for z,w in combinations_with_replacement(range(m),2):
                if (z in C)==(w in C):
                    assert 2 in signed_expressions([rows[z],rows[w]]+[rows[h] for h in free],3)
                    count+=1
    print("Hyperedge cover, same-pool pairs and extra fixed lists",count)

def pool(d):
    # Joint compensation is necessary in this example.
    # The nuisance vector has one entry per unordered pair.
    # Worker w sees the special bit minus the sum on incident coordinates.
    edges=list(combinations(range(d),2))
    def comp(z,w):
        return edges.index(tuple(sorted((z,w if z!=w else (w+1)%d))))
    def observe(bit,x,z):
        return bit-sum(x[l] for l,e in enumerate(edges) if z in e)
    def image(state):
        omit,r=state
        x=[0]*len(edges)
        for z,w in enumerate(r):
            if z!=omit:
                x[comp(z,w)]-=1
        return int(omit>=0),tuple(x)
    def step(state,z):
        omit,r=state
        if omit<0:
            return z,r
        s=list(r)
        s[omit]=z
        return -1,tuple(s)
    states=[(o,r) for o in range(-1,d) for r in product(range(d),repeat=d)]
    for state in states:
        bit,x=image(state)
        assert all(abs(c)<=d for c in x)
        for z in range(d):
            bit2,y=image(step(state,z))
            assert bit+bit2==1
            assert observe(bit,x,z)==observe(bit2,y,z)
    return states,observe,step,image

def game():
    A,oa,sa,ia=pool(3)
    B,ob,sb,ib=pool(3)
    # No single compensator works in a pool of three, by parity.
    assert all(2*sum(v)!=3 for v in product(range(-4,5),repeat=3))
    # In each fixed world compare every outgoing move for arbitrary priority tables.
    rng=Random(24)
    def lookup(o,v,z):
        # Can see the other pool without restriction.
        b,x=o
        return (z,oa(b,x,z%3),v)
    tables={}
    failures=checked=0
    for _ in range(2):
        tables.clear()
        def proposals(st):
            a,b=st
            s,t=ia(a),ib(b)
            out=[]
            for z in range(6):
                key=lookup(s,t,z) if z<3 else lookup(t,s,z)
                if key not in tables:
                    tables[key]=(rng.randrange(3),z,rng.randrange(2))
                out.append(tables[key])
            return out
        for state in product(A,B):
            zmax=max(proposals(state))
            true=int(ia(state[0])[0]==ib(state[1])[0])
            for z,p in enumerate(proposals(state)):
                nxt=(sa(state[0],z),state[1]) if z<3 else (state[0],sb(state[1],z-3))
                assert p==proposals(nxt)[z]
                assert true!=int(ia(nxt[0])[0]==ib(nxt[1])[0])
                if p==zmax and p[2]==true and max(proposals(nxt))[2]!=true:
                    assert max(proposals(nxt))>p
                checked+=1
            failures+=int(zmax[2]!=true)
    assert failures>0
    print("Every omitted-slot move in two three-worker pools, including ties",checked)
    # Pairwise availability of separate one-worker compensators does not suffice.
    # Worker records u and u + bit determine the bit by their priority comparison.
    for u in range(-20,21):
        for bit in (0,1):
            assert max((2*u+1,0),(2*(u+bit),1))[1]==bit
    print("Negative control for replacing a joint compensator by individual ones")

def margin():
    for N in (7,13):
        den=N**8
        for v,w,u in product(range(1,N+1),repeat=3):
            vals=[F(w,3),F(u,5),-F(v,7)]
            weights=[F(v,5),F(w,4),F(u,3)]
            nums=[a*b for a,b in zip(vals,weights)]
            raw=sum(nums)/sum(weights)
            rounded=F(sum(round(v*den) for v in nums),sum(round(v*den) for v in weights))
            assert abs(raw-rounded)<F(1,N)
            for cut in [0,1,-1]:
                if abs(raw-cut)>=F(1,N):
                    assert (rounded>cut)==(raw>cut)
    print("Rational coefficient rounding and margin recovery")

if __name__=="__main__":
    check_labels()
    check_marks()
    masks()
    pack()
    game()
    margin()
    print("PASS")
