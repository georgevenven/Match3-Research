"""Boolean -> witness on exactly N rows modulo M=N^4. Standard library.
The deterministic tag version is an independent same-length masked query.
The faster shift version has a per-target certificate before decoding.
"""
from itertools import product,combinations_with_replacement
from collections import Counter
from random import Random

stats=Counter()
def oracle(x,M):
    # Evaluate the exact Boolean oracle at all rows. Index reuse is intentional.
    S=set(x)
    return tuple(any((-a-b)%M in S for b in S) for a in x)
def exact(x,M):
    S=set(x)
    return [set(v for v in S if (-u-v)%M in S) for u in x]
def direct(x,M,i):
    return {u for u in x for v in x if (x[i]+u+v)%M==0}
def mark_ans(x,M,f):
    return tuple(any(f[j] and (-u-v)%M in set(x) for j,v in enumerate(x)) for u in x)
def mask_by_tags(x,M,f,full=False):
    """Each live call is the original N-row oracle on a pointwise relabeling.
    With full=True execute the entire padded 360-label schedule. Otherwise
    an oracle simulator prunes unused class pairs and unused reply slots.
    """
    n=len(x)
    if M==1:return tuple(map(bool,f))
    if M<90:
        assert 3<M
        # Here we use value filters only and the marked support is public
        # from the filter truth table and membership probes (see small_query).
        raise ValueError("use small_query with a filter function")
    b=M//90; tags=tuple(2*(u//b)+v for u,v in zip(x,f))
    assert max(tags)<360
    pairs=combinations_with_replacement(range(360) if full else sorted(set(tags)),2)
    ans=[False]*n
    for u,v in pairs:
        if not(u%2 or v%2):continue
        g=2 if u==v else 4
        marks=[1 if z==u else 3 if z==v else 0 for z in tags]
        base=[(3*(w%b+3*b*h))%M for w,h in zip(x,marks)]
        use={}
        for i,a in enumerate(x):
            if not full and ans[i]:continue
            for w in range(3):
                t=w*M
                c=t//b-(a//b+u//2+v//2)
                if 0<=c<=2:use.setdefault((w,c,marks[i]),[]).append(i)
        jobs=product(range(3),range(3),(0,1,3)) if full else use
        for w,c,m in jobs:
            sub=(w*M)%b+c*b+3*b*(g+m)
            y=tuple((z-sub)%M for z in base)
            reply=oracle(y,M)
            stats['full tags' if full else 'pruned tags']+=1
            for i in use.get((w,c,m),[]):ans[i]|=reply[i]
    return tuple(ans)
def small_query(x,M,F):
    if M==1:return tuple(F(u) for u in x)
    assert 3<M<90
    answers=[oracle(tuple(M-2 if u==v else 1 for u in x),M) for v in range(M)]
    def present(i,v):
        return x[i]==v or answers[v][i]
    return tuple(any(F(v) and present(i,v) and present(i,(-u-v)%M) for v in range(M))
                 for i,u in enumerate(x))
def guards(x,M,r):
    return {d:oracle([(a-d*r)%M for a in x],M) for d in (-1,1,2)}
def valid(g,i):return not any(z[i] for z in g.values())
def masked(x,M,f,r):
    y={h:oracle([(a+(3*t-h)*r)%M for a,t in zip(x,f)],M) for h in (1,2,3)}
    return tuple(y[1+t][i] or y[2+t][i] for i,t in enumerate(f))
def exhaust():
    rng=Random(30707)
    counts=Counter()
    need={}
    for n in range(1,10):
        M=n**4
        for k in range(16):
            x=[rng.randrange(M) for _ in range(n)]
            if n>=3:x[-1]=(-x[0]-x[1])%M
            if k==1:x=[0]*n
            if k==2:x=[M//3]*n
            if k==3:x=[0,1,M-1][:n]+[1]*max(n-3,0)
            if k==4 and n>=4:x[3]=x[0]
            if k==5 and n>=4:x[0]=M-2;x[2]=x[1]=1
            if k==6 and n>=4:x[0]=1;x[2]=M-2
            assert exact(x,M)==[direct(x,M,i) for i in range(n)]
            support=sorted(set(x))
            for bits in product((0,1),repeat=len(support)):
                mapping=dict(zip(support,bits))
                F=lambda a: mapping.get(a,0)
                f=tuple(map(F,x))
                expected=mark_ans(x,M,f)
                if M>=90:
                    assert mask_by_tags(x,M,f)==expected
                    counts['tag masks']+=1
                else:
                    assert small_query(x,M,F)==expected
                    counts['small masks']+=1
                counts['tag or small row checks']+=n
        if n==4:
            x=[255,2,1,0]; f=(0,1,1,0)
            assert mask_by_tags(x,M,f,True)==mark_ans(x,M,f)
            assert stats['full tags']==27*((360*361-180*181)//2)
    print('exact deterministic mask',dict(counts),dict(stats),flush=True)
    for n in [2,3,4,5,6,8,11,15]:
        M=n**4
        for case in range(5):
            x=[rng.randrange(M) for _ in range(n)]
            if case==0:x=[0]*n
            if case==1:x[-1]=(-x[0]-x[1])%M
            nums=[0]*n
            # Count all r algebraically from the forbidden residue sets.
            forbidden=[{(u+v+w)%M for v in x for w in x} for u in x]
            for r in range(M):
                bad=[any((3*d*r)%M in S for d in (-1,1,2)) for S in forbidden]
                for i,k in enumerate(bad):nums[i]+=k
                if n>5 and r%max(1,M//60):continue
                G=guards(x,M,r)
                assert [not valid(G,i) for i in range(n)]==bad
                if n<=4:
                    masks=product((0,1),repeat=n) # independent index masks incl. duplicates
                else:
                    masks=[tuple(rng.randrange(2) for _ in x)]
                for F in masks:
                    ans=masked(x,M,F,r)
                    target=mark_ans(x,M,F)
                    for i,(truth,y) in enumerate(zip(target,ans)):
                        counts['shift row checks']+=1
                        assert not truth or y
                        if bad[i]:
                            if y and not truth:
                                counts['unprotected false positives']+=1
                                which=tuple(d for d,w in G.items() if w[i])
                                if len(which)==1:need.setdefault(which[0],(x,r,i,F))
                        else:
                            counts['certified rows']+=1
                            assert truth==y
            h=4 if n==2 else 12
            assert all(q<=h*n*(n+1)//2 for q in nums)
            if n>=4:assert max(nums)*2<=M
            counts['shift population checks']+=M*n
    assert len(need)==3,need
    print('shifts',dict(counts),flush=True)
    for d in sorted(need):print('omitting guard',d,'fails on (x,r,i,filter)',need[d])


def singleton(replies):
    """Both polarities are necessary. None denotes empty OR tied."""
    z=0
    for l,(zero,one) in enumerate(replies):
        if bool(zero)==bool(one): return None
        z+=int(bool(one))<<l
    return z

def sample(x,rng,trials,use_tags=False):
    n=len(x); M=n**4; D=(M-1).bit_length(); J=(2*n-1).bit_length()
    truth=exact(x,M)
    yes=oracle(x,M)
    out=[None]*n
    if n==1: return [0]
    # Generate all public randomness independently of the oracle replies.
    coins=[(rng.randrange(M), [rng.randrange(1<<(D+1)) for _ in range(J)])
           for _ in range(trials)]
    for r,seed in coins:
        use=use_tags or n<4
        valid_row=([True]*n if use else [valid(g,i) for g in [guards(x,M,r)] for i in range(n)])
        if not use: stats['guard calls']+=3
        U=tuple(True for _ in x)
        for j in range(J+1):
            if j:
                U=tuple(b and not ((seed[j-1] & (a|(1<<D))).bit_count()%2)
                        for a,b in zip(x,U))
            reply=[]
            for l,t in product(range(D),(0,1)):
                F=tuple(int(b and ((a>>l)&1)==t) for a,b in zip(x,U))
                if use:
                    if n<4:
                        T={a for a,b in zip(x,F) if b}
                        y=small_query(x,M,T.__contains__)
                    else:
                        y=mask_by_tags(x,M,F)
                else:
                    y=masked(x,M,F,r)
                    stats['shift oracle calls']+=3
                stats['isolation masks']+=1
                reply.append(y)
            for i in range(n):
                if not valid_row[i]:continue
                v=singleton((reply[2*l][i],reply[2*l+1][i]) for l in range(D))
                actually={a for a,b in zip(x,U) if b and a in truth[i]}
                assert v==(next(iter(actually)) if len(actually)==1 else None)
                stats['isolation certified slices']+=1
                if v is not None and out[i] is None:
                    out[i]=v
    assert all((not b)==(not T) and (v is None or (b and v in T and (-a-v)%M in set(x)))
               for a,b,v,T in zip(x,yes,out,truth))
    return out

def random_tests():
    rng=Random(72397)
    for d in range(1,6):
        # Exact enumeration for small affine families. Includes v=0.
        pairs=[(0,1),((1<<d)-2,(1<<d)-1),(0,(1<<d)-1)]
        for j in range(1,4):
            for a,b in pairs:
                if j*d>12:continue
                S=Counter()
                for rows in product(range(2<<d),repeat=j):
                    def value(v):
                        return sum((((v|(1<<d))&r).bit_count()%2)<<t for t,r in enumerate(rows))
                    S[value(a),value(b)]+=1
                assert len(S)==4**j and 1==len(set(S.values()))
                stats['exact independence checks']+=1
    for d in range(1,5):
        for bits in range(1,1<<(1<<d)):
            A=[v for v in range(1<<d) if bits>>v&1]
            y=singleton(tuple(any((a>>j)&1==e for a in A) for e in (0,1)) for j in range(d))
            assert (y==A[0]) if len(A)==1 else y is None
            stats['singleton sets']+=1
    # A naively stitched output from merely ORing 1-bits need not be present.
    assert (1|2)==3 and 3 not in {1,2}
    for s in range(1,100001):
        j=((3*s+1)//2-1).bit_length()
        assert 3*s<=2*(1<<j) and (1<<j)<3*s
        assert 9*(s*(1<<j)-s*(s-1))>=2*4**j
    print('affine prefix and singleton checks',stats['exact independence checks'],
          stats['singleton sets'],'isolation bound for s=1..100000')
    for n in (2,3,4,5,6,7,8,11,15,16,21,30,32,64):
        M=n**4
        x=[rng.randrange(M) for _ in range(n)];x[-1]=(-x[0]-x[1])%M
        cases=[[i*n**3 for i in range(n)],x,[M//3]*n,[1]*(n-1)+[M-2]]
        if n%3==0:cases.append([0,M//3,2*M//3]*(n//3))
        for j,X in enumerate(cases):
            trials=3*((n-1).bit_length()+3)
            y=sample(X,rng,trials,n<=6 and j==1)
            true=oracle(X,M)
            assert true==tuple(v is not None for v in y),(n,j)
            stats['vectors']+=1;stats['targets']+=n;stats['positive']+=sum(true)
    # Show failure is detectable if a draw is bad. All other answers sound.
    misses=0
    for _ in range(60):
        n=8;x=[i*n**3 for i in range(n)]
        y=sample(x,rng,1)
        misses+=sum(a is None for a in y)
    assert misses>0
    print('random selection',dict(stats),'known unresolved positive rows in 60 one-draw controls',misses)

if __name__=='__main__':
    exhaust()
    stats.clear()
    random_tests()
    print('PASS')

