"""Deterministic simultaneous representative selection from Boolean masks.
All counters for skipped constant-true/false or duplicate jobs are explicit.
No external packages. Run python3 -B sprint/select_witness.py.
"""
from collections import Counter
from itertools import product
from math import isqrt
from random import Random
import masks

def prime(t):
    return next(p for p in range(max(t,2),2*t+1)
                if all(p%i for i in range(2,isqrt(p)+1)))

def ceilroot(n,k):
    L,R=0,n
    while L+1<R:
        m=(L+R)//2
        if m**k>=n:R=m
        else:L=m
    return R

def parameters(n,M,k):
    A=ceilroot(n,k)
    # Encode v by at most d+1 base-p digits. The binary expansion
    # also works and gives d <= ceil(log2 M).
    for d in range(1,(M-1).bit_length()+1):
        m=2*k*A*(2*d+1)
        p=prime(2*A*m)
        if M<=p**(d+1):
            return A,d,m,p
    raise ValueError

def poly(v,p,a):
    h=0; t=1
    while v:
        h+=t*(v%p)
        t=t*a%p
        v//=p
    return h%p

def recover(oz,oo,high):
    # oz,oo are bit vectors of Boolean test results for 0,1 respectively.
    if oz|oo==high and oz&oo==0:return oo
    return None

class Responses:
    """Oracle for small experiments. Validate every distinct mask by the
    exact deterministic ordinary-Boolean reduction, including input duplicates.
    """
    def __init__(self,X):
        self.X=X;self.M=len(X)**4;self.cache={}
        self.idx={x:i for i,x in enumerate(X)}
    def query(self,src):
        key=frozenset(src)
        if key not in self.cache:
            if self.M<90:y=masks.small_query(self.X,self.M,key.__contains__)
            else:y=masks.mask_by_tags(self.X,self.M,[int(v in key) for v in self.X])
            assert y==tuple(bool(key & s) for s in masks.exact(self.X,self.M))
            self.cache[key]=y
        return self.cache[key]

def buckets(U,p,a):
    F={}
    for v in U:
        y=poly(v,p,a)
        F.setdefault(y,set()).add(v)
    return F

def physical_step(oracle,active,U,deg,m,p,trace):
    # Early stopping when every active target is solved is for the
    # simulator only. The padded circuit may compute all masks.
    D=(oracle.M-1).bit_length()
    high=(1<<D)-1; pending=set(active); recovered={}
    occ=[{} for i in range(p)]
    for a in range(p):
        B=buckets(U,p,a)
        for y,K in B.items():
            t0=[0]*len(oracle.X);t1=t0[:]
            for j in range(D):
                for e,reply in enumerate([t0,t1]):
                    z=oracle.query(v for v in K if (v>>j)&1==e)
                    for i in pending:reply[i]|=int(z[i])<<j
                    trace['mask reads incl. cache']+=1
            for i in list(pending):
                if t0[i]|t1[i]:occ[a].setdefault(i,set()).add(y)
                hit=recover(t0[i],t1[i],high)
                if hit is not None:
                    recovered[i]=hit; pending.remove(i)
            if not pending:return recovered,None,None
    # This path is deliberately stressed in the large structured run below.
    a=pick_hash(p,deg,Counter({i:1 for i in pending}),occ)
    return recovered,a,occ[a]

def pick_hash(p,deg,live,occ):
    score=[]
    for a in range(p):
        score.append(sum(n*((p+len(occ[a][i])-1)//len(occ[a][i])) for i,n in live.items()))
    lim=(2*deg+1)*sum(live.values())
    assert sum(score)<=p*lim
    return next(a for a,q in enumerate(score) if q<=lim)

def choose(U,A,k,p,m,a,live,occupied):
    # All statistics are sums over physical rows. live and U are just
    # run-length encodings in this simulator. The circuit needs no ranks.
    w=Counter()
    for v,c in U.items():w[poly(v,p,a)]+=c
    R=sum(live.values());total=sum(w.values())
    for r in range(p):
        # r=0 gives either the whole support or the empty mask.
        if r==0:continue
        inv=pow(r,-1,p)
        for t in range(p):
            cover={(u-t)*inv%p for u in range(m)}
            keep=sum(w[y] for y in cover)
            lost={i for i in live if occupied[i].isdisjoint(cover)}
            misses=sum(live[i] for i in lost)
            if keep*A<=total and misses*k*A<=R:
                V=Counter({v:c for v,c in U.items() if poly(v,p,a) in cover})
                assert sum(V.values())==keep
                return V,lost,(a,r,t,total,keep,R,misses)
    raise AssertionError('no admissible choice')

def real_small(X,k,trace):
    n=len(X);M=n**4
    if n==1: return [0]
    A,d,m,p=parameters(n,M,k)
    oracle=Responses(X)
    pending={i for i,hit in enumerate(masks.oracle(X,M)) if hit}
    out=[None]*n
    for _ in range(k+1):
        old=len(pending);live=pending.copy();U=Counter(X)
        if not old:break
        for j in range(k+1):
            found,a,occ=physical_step(oracle,live,U,d,m,p,trace)
            for i,v in found.items():
                pending.remove(i);live.remove(i);out[i]=v
            if not live:break
            assert j<k
            U,lost,rec=choose(U,A,k,p,m,a,Counter({i:1 for i in live}),occ)
            live-=lost
            if not live:break
        assert len(pending)*A<=old
    assert not pending
    for i,v in enumerate(out):
        s=masks.direct(X,M,i)
        assert v in s if s else v is None
    trace.update({'distinct masks executed':len(oracle.cache),'vectors':1,
                  'rows':n,'positive':sum(v is not None for v in out)})
    return out

def checks():
    # Actual same-length masked calls on small examples, with cache.
    trace=Counter(); rng=Random(20261214);masks.stats.clear()
    for n in range(2,12):
        M=n**4
        for j in range(8):
            X=[rng.randrange(M) for _ in range(n)]
            if j==0:X=[q*n**3 for q in range(n)]
            if j==1:X=[0]*n
            if j==2:X=[1]*(n-1)+[M-2]
            if j==3:X=[M//3]*n
            if j==4:X=[0,1,M-1][:n]+[1]*max(n-3,0)
            if j>=5:X[-1]=(-X[0]-X[1])%M
            real_small(X,max(1,(n-1).bit_length()),trace)
    print('actual masked calls',dict(trace),dict(masks.stats))
    for k in range(1,12):
        for n in range(2,182):
            A,d,m,p=parameters(n,n**4,k)
            assert (A-1)**k<n<=A**k and 2*A*m<=p<=4*A*m and n**4<=p**(d+1)
    print('public parameter checks',11*180)
    # Exhaustively check pairwise independence, zero-hit set and source
    # size bounds for affine interval masks over small fields.
    test=Counter()
    for p in (2,3,5,7,11):
        for x in range(p):
            for y in range(x+1,p):
                assert len({((r*x+t)%p,(r*y+t)%p) for r,t in product(range(p),repeat=2)})==p*p
                test['affine pairs']+=1
        for m in range(1,p):
            C=[sum(1<<y for y in range(p) if (r*y+t)%p<m) for r,t in product(range(p),repeat=2)]
            for mask in range(1,1<<p):
                u=mask.bit_count()
                hits=[(mask&c).bit_count() for c in C]
                assert sum(hits)==m*p*u
                assert sum(h*(h-1) for h in hits)==u*(u-1)*m*m
                assert hits.count(0)*m*u<=p*p*(p-m)
                test['nonempty subsets']+=1
    # Check reciprocal bounds by exhaustive small polynomial supports,
    # including sets with unavoidable collisions at every hash.
    for p,d in [(2,2),(3,1),(5,1)]:
        polys=[[poly(v,p,a) for a in range(p)] for v in range(min(14,p**(d+1)))]
        for mask in range(1,1<<len(polys)):
            words=[h for j,h in enumerate(polys) if mask>>j&1]
            counts=[Counter(row) for row in zip(*words)]
            s=len(words)
            coll=sum(c*(c-1) for C in counts for c in C.values())
            assert coll<=d*s*(s-1)
            if all(min(C.values())>=2 for C in counts):
                assert p*s<=coll
                assert sum((p+len(C)-1)//len(C) for C in counts)<=(2*d+1)*p
                test['no singleton']+=1
            test['supports']+=1
    print('exhaustive moment inequalities',dict(test))


def large_retry():
    # A real all-positive quartic instance. All copies of each target are
    # identical. With only the first pass the rare target is left unsolved.
    k=16; n=1<<k; M=n**4
    A,d,m,p=parameters(n,M,k)
    K=10*p*p
    lower=2*m+6
    rare=M-3*K-lower-p*(p-1);common=M-12*K-(2*p-1)
    A0={K+u+p*v for u,v in product((m+2,m+3),range(p))}
    B0={M-rare-u for u in A0}
    A1={4*K+u+p*v for u,v in product(range(p),range(2))}
    B1={M-common-u for u in A1}
    S={rare:A0|B0,common:A1|B1}
    support=set.union(*S.values(),{rare,common})
    weights=Counter(support);weights[common]+=n-len(support)
    assert len(support)==8*p+2 and min(weights.values())>=1
    assert sum(weights.values())==n
    # Exhaust the six role classes independently by interval endpoints.
    # Each allowed pair is complementary and bijective by the two formulas.
    classes=[A0,B0,{rare},A1,B1,{common}]
    bounds=[(min(z),max(z)) for z in classes]
    for I,J,L in product(range(6),repeat=3):
        l,h=map(sum,zip(bounds[I],bounds[J],bounds[L]))
        assert any(l<=w*M<=h for w in range(3))==(sorted((I,J,L)) in [[0,1,2],[3,4,5]])
    for u in S:
        assert {v for v in support if (-u-v)%M in support}==S[u]
    # Every endpoint other than the two targets has exactly two partner
    # values, the target and the other endpoint. Verify that the first
    # or second hash already separates them, including repeated targets.
    for t,Y in S.items():
        for v in Y:
            w=(-t-v)%M
            assert t in weights and v in weights and w in weights
            assert any(poly(t,p,a)!=poly(w,p,a) for a in (0,1,2,3,4,5))
    print('retry construction',{'N':n,'M':M,'k':k,'A':A,'degree':d,'prime':p,
                                 'interval':m,'support':len(support),
                                 'rare rows':weights[rare],'common rows':weights[common]})
    # These are the exact occupied bucket sets returned by paired bit
    # predicates. For a!=0 each of four parallel lines in S[rare]
    # maps bijectively over F_p as its middle digit varies. For S[common]
    # the four parallel lines are bijections for every a via the low digit.
    whole=set(range(p))
    partial={poly(v,p,0) for v in S[rare]}
    assert len(partial)==3 and min(partial)>=m
    for t,Y in S.items():
        for seed in (0,1,2,7,p//2,p-1):
            C=Counter(poly(v,p,seed) for v in Y)
            expected=partial if t==rare and seed==0 else whole
            assert C.keys()==expected and min(C.values())>=2
    occ=[{rare:partial if a==0 else whole,common:whole} for a in range(p)]
    def find(T,U):
        # Compute the exact two bit-reply vectors of every nonempty class
        # by OR and AND over the true support, then decode from the vectors.
        high=(1<<(M-1).bit_length())-1
        for a in range(p):
            seen={}
            for v in T&U.keys():
                y=poly(v,p,a)
                oz,oo=seen.get(y,(0,0))
                seen[y]=(oz|(high^v),oo|v)
            for y in sorted(seen):
                z=recover(*seen[y],high)
                if z is not None:
                    assert {v for v in T&U.keys() if poly(v,p,a)==y}=={z}
                    return z,a
        raise AssertionError('did not recover')
    pending=Counter({t:weights[t] for t in S})
    for stage in (1,2):
        a=pick_hash(p,d,pending,occ)
        V,lost,record=choose(weights,A,k,p,m,a,pending,occ[a])
        assert lost==({rare} if stage==1 else set())
        print('pass',stage,'(a,r,t,before,after,live,lost)',record)
        for t in pending.keys()-lost:
            z,h=find(S[t],V)
            assert z in support and (-t-z)%M in support
            print('  certified value and mate',z,(-t-z)%M,'at hash',h)
        pending=Counter({t:pending[t] for t in lost})
    assert not pending
    print('all',n,'rows certified. First-pass-only negative control leaves exactly one unresolved.')

if __name__=='__main__':
    checks()
    large_retry()
    print('PASS')

