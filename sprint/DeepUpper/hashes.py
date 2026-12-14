#!/usr/bin/env python3
"""Finite checks for hashes.md. Invoke with the compiled tick_worker.cpp.
The literal cases exercise the complete final head with a deliberately small
test family satisfying the promised collision inequalities at that receiver.
They do not claim a universal hash family of this small size.
"""
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import prod
from pathlib import Path
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parent))
from polynomial import Ticks, emit_multiplier, stage12, reference

def digits(x,b,d):
    assert 0<=x<b**d
    return tuple(x//b**i%b for i in range(d))

def carries(M,b,d):
    return {tuple(r+b*h-l for r,l,h in zip(digits(w*M,b,d),a,a[1:]))
            for w in range(3) for z in product(range(3),repeat=d-1)
            for a in [(0,*z,0)]}

def rank(A,p):
    B=[list(row) for row in A]
    i=0
    for j in range(len(B[0])):
        pivot=next((k for k in range(i,len(B)) if B[k][j]%p),None)
        if pivot is None:
            continue
        B[pivot],B[i]=B[i],B[pivot]
        v=pow(B[i][j],-1,p)
        B[i]=[(x*v)%p for x in B[i]]
        for k in range(i+1,len(B)):
            B[k]=[(x-B[k][j]*y)%p for x,y in zip(B[k],B[i])]
        i+=1
    return i

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def test_digits():
    checked=0
    for M,b,d in [(7,2,4),(11,3,3),(13,6,2),(16,4,3),(17,3,4)]:
        C=carries(M,b,d)
        assert len(C)<=3**d
        V=[digits(i,b,d) for i in range(M)]
        for t,y,z in product(range(M),repeat=3):
            vec=tuple(sum(xx) for xx in zip(V[t],V[y],V[z]))
            assert (vec in C)==((t+y+z)%M==0)
            checked+=1
    b,d,p=2,3,23
    cube=list(product(range(b),repeat=d))
    for v in [(0,0,0),(-2,3,-1),(1,-1,2)]:
        D=[tuple(x+y for x,y in zip(z,v)) for z in cube]
        D=[z for z in D if any(x%p for x in z)]
        hits=[0]*(len(D)+1)
        for a in product(range(p),repeat=d):
            z=[k for k in D if not dot(k,a)%p]
            hits[len(z)]+=1
            if z:
                assert len(z)<=b**rank(z,p)
        assert sum(i*c for i,c in enumerate(hits))==len(D)*p**(d-1)
        for u in (1,2,3):
            assert sum(hits[b**u+1:])*p**u<=len(D)**u*p**d
    print("1. Exact digit/carry equivalence on",checked,"triples. Rank tail, 3 translated cubes over F_23.")

def tags(s):
    # A small sphere, as in the proof. We need at most 24 tags for these tests.
    b=2
    while True:
        bins=defaultdict(list)
        D=(3*b)**4
        for v in product(range(b),repeat=4):
            a=bins[dot(v,v)]
            a.append(D+sum(x*(3*b)**i for i,x in enumerate(v)))
            if len(a)==s:
                assert all(x==y==z==w or x+y+z!=3*w for x,y,z,w in
                           product(a,repeat=4))
                return D,a
        b+=1

def features(hist,t,p,trials,D,tag):
    n=sum(hist.values())
    l=(n-1).bit_length()
    Q=8*p
    A=100*Q*D
    q=[]
    k={y:[] for y in hist}
    assert len(tag)==len(trials)*(l+1)
    for i,(roles,ht,h) in enumerate(trials):
        for j in range(l+1):
            a=tag[i*(l+1)+j]
            if roles[t]=="T":
                q.append((A+Q*a+ht[t],1))
            for y,c in hist.items():
                if c>1<<j:
                    continue
                if roles[y]=="Y":
                    k[y].append((A+Q*a+2*h[y],1<<(l-j)))
                if roles[y]=="Z":
                    k[y].append((A-3*Q*a+2*h[y],1))
    return q,k,A

def weight(c,d,l):
    return sum(1<<(l-j) for j in range(l+1) if max(c,d)<=1<<j)

def conv(x,y):
    z=Counter()
    for i,a in x:
        for j,b in y:
            z[i+j]+=a*b
    return z

def three(x,y,A,p):
    return sum(a*y.get(4*A+2*w*p-i,0) for i,a in x.items() for w in range(3))

def check_packing(hist,t,p,trials,D,tag):
    n=sum(hist.values())
    l=(n-1).bit_length()
    q,k,A=features(hist,t,p,trials,D,tag)
    u={y:conv(q,pts) for y,pts in k.items()}
    F1=Counter()
    for y,qk in u.items():
        assert all(19*A<=10*w<=21*A for w in qk)
        F1.update({a:b*hist[y] for a,b in qk.items()})
    Ds={}
    for y in hist:
        Ds[y]=0
        for z,c in hist.items():
            hits=sum(roles[t]=="T" and {roles[y],roles[z]}=={"Y","Z"}
                 and not (ht[t]+h[y]+h[z])%p for roles,ht,h in trials)
            coeff=three(u[y],u[z],A,p)
            assert coeff==hits*weight(hist[y],c,l)
            if len({t,y,z})<3:
                assert not coeff
            Ds[y]+=c*coeff
    total=sum(hist[y]*d for y,d in Ds.items())
    centered={y:2*total-2*n*d for y,d in Ds.items()}
    F2=sum(hist[y]*three(u[y],u[y],A,p) for y in hist)
    for y in hist:
        got=(n*n*three(u[y],u[y],A,p)-2*n*three(u[y],F1,A,p)
             +2*three(F1,F1,A,p)-n*F2)
        assert got==centered[y]
    return centered

def test_packing():
    rng=Random(4009)
    tests=0
    for n in (3,5,8,9,17):
        D,tags0=tags(4*((n-1).bit_length()+1))
        for r in range(15):
            hist=Counter(rng.choices(range(n+2),k=n))
            p=5
            trials=[({y:rng.choice("TYZ") for y in hist},
                     {y:rng.randrange(p) for y in hist},
                     {y:rng.randrange(p) for y in hist}) for _ in range(4)]
            for t in hist:
                b=check_packing(hist,t,p,trials,D,tags0)
                assert sum(hist[y]*v for y,v in b.items())==0
                tests+=1
    for l in range(1,10):
        B=1<<l
        for c,d in product(range(1,B+1),repeat=2):
            w=weight(c,d,l)
            assert B<=2*max(c,d)*w<=4*B
    print("2. Mixed-tag interference, centered coefficient and collision counts:",tests,"receivers. Multiplicity bounds through 512.")

def scales(n,B,R):
    if n>=2048:
        return [F(256,n*n*B*R)]
    return [F(3,2)**i/(16*n*n*B*R) for i in range(22)]

def valid_test(hist,M,t,noise):
    # Inject all true triples exactly at the lower color bound and
    # independent worst-case noise on a false symmetric subset.
    n=sum(hist.values())
    l=(n-1).bit_length()
    B=1<<l
    R=5400000
    ds={y:0 for y in hist}
    pairs=list(hist)
    for i,y in enumerate(pairs):
        if y==t:
            continue
        for j in range(i):
            z=pairs[j]
            if z==t:
                continue
            count=((R if noise%2 else R//54) if not (t+y+z)%M
                   else (R//100000)//len(hist) if noise>=2 else 0)
            ds[y]+=hist[z]*weight(hist[y],hist[z],l)*count
            ds[z]+=hist[y]*weight(hist[y],hist[z],l)*count
    total=sum(hist[y]*dy for y,dy in ds.items())
    by=[2*total-2*n*dy for dy in ds.values()]
    yes=any(len({t,y,z})==3 and (t+y+z)%M==0 for y in hist for z in hist)
    A=max(map(abs,by))
    cap=n*B*R
    if yes:
        assert cap<=108*A and A<=5*cap
    else:
        assert A*100000<=4*cap
    # Quantify over all independent perturbations in the stated bound.
    detected=False
    for ratio in scales(n,B,R):
        lo,hi=F(199,200*n),F(201,200*n)
        if not yes:
            assert 0<lo-A*ratio and hi+A*ratio<1
        if hi<ratio*A and hi+ratio*A<1:
            detected=True
    assert detected==yes
    return detected

def test_votes():
    cnt=0
    for n,M in [(3,8),(4,6),(5,5),(6,5),(7,5)]:
        for xs in combinations_with_replacement(range(M),n):
            hist=Counter(xs)
            info=stage12(hist,n,M,1<<192)
            ans={}
            for t,(_,_,_,rep,strict) in info.items():
                hit=valid_test(hist,M,t,cnt%4)
                ans[t]=(bool(rep or hit),bool(strict or hit))
                cnt+=1
            reference(xs,ans,M)
    for n in (19,255,2047,2048,2049,4096,12345):
        M=n**4
        for c in (1,n//2,n-2):
            for w in (0,1):
                hist=Counter({2:c,5:n-1-c,M-7-w:1})
                for t,noise in product(hist,range(4)):
                    valid_test(hist,M,t,noise)
    print("3. Both index conventions on",cnt,"marked multisets. Noise, scale boundary and heavy repeats through N=12345.")

def literal(exe):
    # All-positive and all-negative distinct tests at t=1, with one
    # color partition and one hash. These are small *valid* trial lists
    # at this receiver, not samples from the asymptotic law.
    n,M,p=3,81,2
    D,tag=5,[5,6,9]
    assert all(x==y==z==w or x+y+z!=3*w for x,y,z,w in product(tag,repeat=4))
    B,R=4,1
    G=2**60*n**10*B*R*(1+len(tag)**2*B)**4
    A=100*8*p*D
    worker=Ticks(exe,n,G,8*A)
    outcomes=[]
    for z in (78,77):
        hist=Counter([1,2,z])
        trials=[({1:"T",2:"Y",z:"Z"},{1:0},{2:1,z:z==78})]
        b=check_packing(hist,1,p,trials,D,tag)
        q,k,_=features(hist,1,p,trials,D,tag)
        vals=[]
        for ratio in scales(n,B,R):
            for sign in (1,-1):
                r=sign*2*n**3*ratio
                vals.append(emit_multiplier([(4*A+2*w*p,r.numerator)
                                           for w in range(3)],r.denominator,1))
        raw=worker.run(q,[(c,k[y]) for y,c in hist.items()],vals)
        # Worker returned Y-(C+1). Test Y-C.
        assert all(1-n<=v+1<=1 for v in raw)
        result=any(v+1 for v in raw)
        assert result==(z==78)
        assert (max(map(abs,b.values()))>0)==result
        outcomes.append((z,int(result)))
    worker.close()
    print("4. Literal signed FullHead, N=3 M=81 t=1 y=2, 44 scales/signs, frac_bits=%d, (z,decision)=%s"%(worker.bits,outcomes))

if __name__=="__main__":
    test_digits()
    test_packing()
    test_votes()
    if len(sys.argv)!=2:
        raise SystemExit("supply the executable compiled from tick_worker.cpp for all checks")
    literal(sys.argv[1])
    print("PASS")
