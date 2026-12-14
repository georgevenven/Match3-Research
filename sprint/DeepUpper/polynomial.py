#!/usr/bin/env python3
"""End-to-end finite checks for polynomial.md.

Build tick_worker.cpp as described in its header. Run
python3 -I polynomial.py /tmp/match3-ticks
No random oracle or floating-point approximation of exp is used.
Each row in the check is indexed by its symbol because all physical
copies have identical states. Counts are used in each physical sum.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial
from random import Random
from subprocess import Popen, PIPE
import sys

def prime(n):
    while True:
        a=2
        while a*a<=n and n%a:
            a+=1
        if a*a>n:
            return n
        n+=1

def log_table(p):
    for g in range(2,p):
        x,L=1,{}
        while x not in L:
            L[x]=len(L)
            x=x*g%p
        if len(L)==p-1:
            return g,L
    raise AssertionError("missing primitive root")

def emit_poly(a):
    return " ".join([str(len(a))]+[f"{j} {v}" for j,v in a])
def emit_multiplier(a,den,shift=0):
    return f"{emit_poly(a)} {den} {shift}"

class Ticks:
    def __init__(self,exe,n,G,depth):
        self.proc = Popen([exe],stdin=PIPE,stdout=PIPE,text=True)
        self.proc.stdin.write(f"grid {G} {depth}\n")
        self.bits = 192*(((pow(G,depth)-1).bit_length()+95)//96)
        self.N=n
        self.cache={}
        self.raw=0
    def run(self,q,rows,values):
        # Every sender gets a single feature and the same value vector.
        key=(tuple(q),tuple((c,tuple(k)) for c,k in rows),tuple(values))
        if key in self.cache:
            return self.cache[key]
        tokens=[f"head {len(rows)} {len(values)}",emit_poly(q)]
        tokens.extend(f"{c} {emit_poly(k)}" for c,k in rows)
        tokens+=values
        self.proc.stdin.write(" ".join(tokens)+"\n")
        self.proc.stdin.flush()
        ret=self.proc.stdout.readline()
        assert ret,"GMP evaluator terminated prematurely"
        b,*outputs=map(int,ret.split())
        assert b==self.bits and len(outputs)==len(values)
        assert all(-self.N<=o<=0 for o in outputs)
        self.raw+=1
        self.cache[key]=outputs
        return outputs
    def close(self):
        self.proc.stdin.write("end\n")
        self.proc.stdin.close()
        assert self.proc.wait()==0

def nearest_div(y,S):
    return (2*y+S)//(2*S)

def count_ticks(c,n,S):
    code=0 if not c else c*((S//c)*(factorial(n)-1)//S)
    assert code==(factorial(n)-c if c else 0)
    return (factorial(n)-code) if code else 0

def eqmean(values,c,S):
    # values is a list of (multiplicity, integer) tuples on the zero-score set.
    # Empty S/0 in a FullHead is totalized as zero.
    if not c:
        return 0
    return sum(m*v*(S//c) for m,v in values)

def fetch(rows,key,v,S):
    vals=[(m,v(t)) for t,m in rows.items() if key(t)]
    c=sum(m for m,x in vals)
    if not c:
        return 0
    return nearest_div(eqmean(vals,c,S),S)

def prefix(x,width,k):
    return x>>(width-k)

def stage12(hist,N,M,S):
    width=(M-1).bit_length()
    old={}
    for t in hist:
        tx=fetch(hist,lambda y:y==t,lambda y:y,S)
        assert tx==t
        all_counts=[]
        for k in range(width+1):
            all_counts.append(count_ticks(sum(c for y,c in hist.items()
                if prefix(y,width,k)==prefix(t,width,k)),N,S))
        # The other six heads have one possible root apiece.
        r={}
        for w in range(3):
            for a,b in [(2,1),(1,2)]:
                v=w*M-a*t
                count=count_ticks(sum(c for y,c in hist.items() if b*y==v),N,S)
                if v%b==0 and 0<=v//b<M and count:
                    r[v//b]=count
        c=all_counts[-1]
        candidates={**r,t:c}
        repeated=0
        strict=False
        for y,my in candidates.items():
            z=(-t-y)%M
            if z not in candidates or len({t,y,z})==3:
                continue
            repeated+=my
            strict |= all(candidates[x]>=v for x,v in Counter([t,y,z]).items())
        old[t]=(c,all_counts,repeated,strict)
    base={}
    for t in hist:
        c,counts,repeated,strict=old[t]
        rank=0
        for k in range(width):
            pref=prefix(t,width,k)
            block=[(v,(N+1)//old[y][0],prefix(y,width,k+1)%2)
                   for y,v in hist.items() if prefix(y,width,k)==pref]
            def distinct(selector):
                ticks=eqmean([(m,a*selector(b)) for m,a,b in block],counts[k],S)
                total=nearest_div(ticks*counts[k],S)
                return (total+N)//(N+1)
            if k==0:
                d=distinct(lambda b:1)
            if prefix(t,width,k+1)%2:
                rank+=distinct(lambda b:1-b)
        assert d==len(hist) and rank==sum(y<t for y in hist)
        assert c==hist[t]
        base[t]=(c,rank,d,repeated,strict)
    return base

def distinct_sum(n,request,own,hist,base,f,bits,worker):
    # f is a public table of (request, single-sender state).
    def scaled(j,y):
        return (n+1)*f(j,y)//base[y][0]
    out=0
    for k in range(bits):
        def bit(j,y):
            return (scaled(j,y)>>k)&1
        if worker is not None:
            q=[(4*n+request,1)]
            rows=[(c,[(n-j,1) for j in range(n) if bit(j,y)]) for y,c in hist.items()]
            vals=[emit_multiplier([(5*n,n)],1,h) for h in range(3)]
            # Worker returns Y_h-(C+h).
            centered=worker.run(q,rows,vals)
            votes=[(-a-h)%n for h,a in enumerate(centered)]
            residue,mx=Counter(votes).most_common(1)[0]
            assert mx>=2
            actual=residue if residue else n*bit(request,own)
            check=sum(c*bit(request,y) for y,c in hist.items())
            assert actual==check
        else:
            actual=sum(c*bit(request,y) for y,c in hist.items())
        out+=actual<<k
    result=(out+n)//(n+1)
    assert result==sum(f(request,y) for y in hist)
    return result

def multiply(x,y,p):
    z=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[i+j]=(z[i+j]+a*b)%p
    return z

@lru_cache(None)
def lagrange(M,d,p,i):
    z=[1]
    norm=1
    for j in range(d):
        if j!=i:
            z=multiply(z,[-M-j,1],p)
            norm=norm*(i-j)%p
    return tuple(a*pow(norm,-1,p)%p for a in z)

def stage34(hist,base,n,M,p,worker,gt):
    d=len(hist)
    g,L=gt
    bits=((n+1)*p).bit_length()
    values={}
    for t in hist:
        i=base[t][1]
        total=distinct_sum(n,i,t,hist,base,lambda j,y:L[M+j-y] if j<d else 0,bits,worker)
        values[t]=pow(g,total,p)
    def summand(j,y):
        i=base[y][1]
        return lagrange(M,d,p,i)[j]*(values[y]-pow(M+i,d,p))%p if j<d else 0
    coeff={t:distinct_sum(n,base[t][1],t,hist,base,summand,bits,worker)%p for t in hist}
    check=[1]
    for y in hist:
        check=multiply(check,[-y,1],p)
    assert [coeff[t] for t in sorted(hist)]+[1]==check
    return coeff

def powers(a,d,p):
    return [pow(a,i,p)*pow(factorial(i),-1,p)%p for i in range(d+1)]

def place(phase,hist,base,coeff,S,p):
    # roles and all requests are computed from public d and own distinct rank
    d=len(hist)
    b0=d//3
    start=phase*b0
    b=min(b0,d-start)
    assert 0<b<=d//3
    P=[(start+i)%d for i in range(b)]
    B=[(x+b)%d for x in P]
    H=sorted(set(range(d))-set(P)-set(B))
    assert H and len(set(P+B+H))==d
    roles={}
    for y,c in hist.items():
        i=base[y][1]
        if i in P or i in B:
            role="P" if i in P else "B"
            x=y if i in P else fetch(hist,lambda z:base[z][1]==P[B.index(i)],lambda z:z,S)
            coeffs=[v*(1 if role=="P" else -1)*pow(c,-1,p)%p for v in powers(-x,d,p)]
            roles[y]=role,coeffs
        else:
            hs=[0]*(d+1)
            count=0
            for j in range(H.index(i),d+1,len(H)):
                aj=1 if j==d else fetch(hist,lambda z:base[z][1]==j,lambda z:coeff[z],S)
                hs[d-j]=factorial(j)*aj*pow(c,-1,p)%p
                count+=1
            assert count<=4
            roles[y]="H",hs
    return roles

def prodcoeff(a,b,j,p):
    return sum(x*b[j-i] for i,x in enumerate(a[:j+1]) if j-i<len(b))%p

def phase_count(n,M,p,t,w,hist,roles,worker):
    d=len(hist)
    s=w*M-t
    Q=powers(s*pow(2,-1,p),d,p)
    q2=multiply(Q,Q,p)
    hg=[sum(hist[y]*a[i] for y,(r,a) in roles.items() if r!="H")%p for i in range(d+1)]
    hh=[sum(hist[y]*a[i] for y,(r,a) in roles.items() if r=="H")%p for i in range(d+1)]
    assert not any(hg)
    hit=0
    for y,(role,a) in roles.items():
        aux=hg if role=="H" else hh
        k=prodcoeff(q2,multiply(a,aux,p),d,p)
        if role=="P":
            assert (k==0)==(s-y in hist)
            if not k:
                hit+=hist[y]
    if worker is None:
        return hit
    q=[(12*n+i,v) for i,v in enumerate(Q) if v]
    rows=[]
    for y,(role,a) in roles.items():
        keys=[((18 if role=="H" else 12)*n+i,v) for i,v in enumerate(a) if v]
        if role=="H":
            keys.append((24*n,1))
        if role!="B":
            keys.append((27*n,1))
        rows.append((hist[y],keys))
    # C = 2 n^3/p G^D + n/(4p) G^flag
    vals=[emit_multiplier([(54*n+d,8*n**3),(b*n,n)],4*p) for b in (36,39)]
    plus,minus=worker.run(q,rows,vals)
    assert plus-minus==hit,(plus,minus,hit,n,t,w)
    return plus-minus

def solve(xs,M,p,gt,S,worker):
    n=len(xs)
    hist=Counter(xs)
    d=len(hist)
    base=stage12(hist,n,M,S)
    coeff=stage34(hist,base,n,M,p,worker,gt)
    pairs={y:0 for y in hist}
    if d>2:
        for ph in range((d+d//3-1)//(d//3)):
            roles=place(ph,hist,base,coeff,S,p)
            for w in range(3):
                for t in hist:
                    pairs[t]+=phase_count(n,M,p,t,w,hist,roles,worker)
    answers={}
    for t,(_,_,_,repeats,strict) in base.items():
        if d>=3:
            assert pairs[t]==sum(v for y,v in hist.items() if (-t-y)%M in hist)
        answers[t]=(bool(repeats or pairs[t]>repeats), bool(strict or pairs[t]>repeats))
    reference(xs,answers,M)
    return answers

def reference(xs,ans,M):
    for i,t in enumerate(xs):
        matches=[(j,k) for j,y in enumerate(xs) for k,z in enumerate(xs) if (t+y+z)%M==0]
        assert ans[t]==(bool(matches),any(len({i,j,k})==3 for j,k in matches)),(xs,t,ans[t])

def test_votes():
    for n in range(3,100):
        for count in range(n+1):
            for err in (-n,-1,0,1):
                slots=[]
                for h in range(3):
                    s=count+h
                    y=n*(s//n)-count+(err if s%n==0 else 0)
                    slots.append((-y)%n)
                assert Counter(slots).most_common(1)[0][0]==count%n
    print("1. All count residues, zero/full ambiguity and corrupted tie slots, N=3..99")

def fast():
    tests=0
    for n,M in [(3,8),(4,6),(5,5),(6,5),(7,5)]:
        p=prime(4*M+1)
        gt=log_table(p)
        for xs in combinations_with_replacement(range(M),n):
            solve(xs,M,p,gt,1<<128,None)
            tests+=1
    print("2. Exhaustive small multiset tests (symbolic field extraction), both conventions:",tests)
    rng=Random(481)
    count=0
    for n in range(3,11):
        M=n**4
        p=prime(4*M+1)
        gt=log_table(p)
        for j in range(17):
            a,b=rng.sample(range(M),2)
            xs=[a,b,(-a-b)%M]+[rng.randrange(M) for _ in range(n-3)]
            if j%3==0:
                xs[-1]=a
            if j%4==0:
                xs=[a]*(n-2)+[b,(-2*a)%M]
            if j%5==0:
                xs[-2:]=[0,0]
            solve(xs,M,p,gt,1<<192,None)
            count+=1
    print("3. Quartic planted, wraps, strict-only differences and duplicates (symbolic):",count)

def literal(exe):
    for n,cases in [
        (3,[(1,2,78),(1,2,77),(80,79,3),(0,0,1),(0,0,0)]),
        (4,[(3,7,246,7),(10,10,236,40),(0,1,7,3)]),
        (5,[(0,0,1,624,1),(2,9,14,600,400)]),
        (6,[(2,3,1291,4,5,6)]),
    ]:
        M=n**4
        p=prime(4*M+1)
        gt=log_table(p)
        G=2**40*n**12*p**8
        heads=Ticks(exe,n,G,80*n)
        S=1<<heads.bits
        results=[]
        for xs in cases:
            ans=solve(xs,M,p,gt,S,heads)
            results.append("/".join("".join(str(int(ans[t][j])) for t in xs) for j in (0,1)))
        heads.close()
        print("4. Literal N=%s M=%s p=%s frac_bits=%s packed_evaluations=%s reuse/strict=%s"
              %(n,M,p,heads.bits,heads.raw,",".join(results)),flush=True)

if __name__=="__main__":
    test_votes()
    fast()
    if len(sys.argv)==2:
        literal(sys.argv[1])
    else:
        raise SystemExit("supply the executable compiled from tick_worker.cpp for all checks")
    print("PASS")

