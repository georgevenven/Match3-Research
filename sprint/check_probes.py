"""Deterministic stress tests of the adaptive-probe reduction.
Each test evaluates a finite premise. The asymptotic theorem is in probes.md.
"""
from itertools import combinations,permutations,product
from math import comb,exp,log,isqrt
from random import Random
from collections import Counter
rng=Random(115811)

def sidon(n):
    return [2*n*i+i*i%n for i in range(n)]

def inputs(n,N):
    V=sidon(n); t=N-2*n; H=4*n*n; K=20*n*n; M=N**4
    D=rng.sample(range(6*n*n),n)
    Q=rng.sample(range(2*n*n,6*n*n),t)
    a=[K+d for d in D]; b=[3*K+v for v in V]; c=[M-4*K-q for q in Q]
    x=a+b+c
    assert len(set(x))==len(x)==N and min(x)>=0 and max(x)<M
    pos={u:i for i,u in enumerate(x)}
    want={s for s,q in enumerate(Q) if any(q-d in V for d in D)}
    have=set()
    for s,w in enumerate(c):
        for i,v in enumerate(x):
            j=pos.get((-w-v)%M,None)
            if j is not None:
                i,j=sorted([i,j])
                assert i<n<=j<2*n and i!=j and D[i]+V[j-n]==Q[s]
                have.add(s)
    assert want==have
    counts['rows']+=N
    counts['targets']+=t
    counts['hits']+=len(have)
    counts['instances']+=1

def geom(n):
    v=sidon(n); D=6*n*n
    assert max(v)<2*n*n
    diff=Counter(a-b for a,b in permutations(v,2))
    assert max(diff.values())==1
    qs=range(2*n*n,D)
    m=n//2
    tests=combinations(qs,m) if n<=7 else (rng.sample(qs,m) for _ in range(100))
    for qs1 in tests:
        forb={q-y for q in qs1 for y in v}
        assert len(forb)>=m*n-m*(m-1)//2 and 4*len(forb)>=3*m*n
        assert min(forb)>=0 and max(forb)<D
        assert comb(D-len(forb),n)/comb(D,n)<=exp(-m/8)
        counts['negative sets']+=1
    for N in (4*n,4*n+1,5*n,8*n-1):
        for _ in range(8):inputs(n,N)

def adaptive():
    # A RAM query with two actual adaptive probes. Different inputs change
    # the second address. Replay from exactly the visible cell subtable.
    for words in product(range(2),repeat=6):
        n=6
        def run(q,U):
            a=q%n
            if a not in U:return None
            y=U[a]
            b=(a+1+(q//n+2*y)%(n-1))%n
            if b not in U:return None
            return (y^U[b]^((q//3)%2),a,b)
        truth={q:run(q,dict(enumerate(words))) for q in range(36)}
        for k in (2,3,5):
            got=Counter()
            for S in combinations(range(n),k):
                cells={i:words[i] for i in S}
                for q,expected in truth.items():
                    out=run(q,cells)
                    assert (out==expected)==set(expected[1:]).issubset(S)
                    if out is not None:
                        got[q]+=1
                        assert out==expected
                    counts['partial replays']+=1
            assert all(got[q]==comb(n-2,k-2) for q in truth)
    # With replacement vs without. For deterministic position-dependent
    # error tables, the conditioning loss is exactly the inverse probability
    # of obtaining a distinct tuple under independent sampling.
    for t in (1,2,3,4):
        H=6
        for _ in range(25):
            ok=[[rng.randrange(2) for j in range(H)] for i in range(t)]
            success=sum(all(ok[i][q] for i,q in enumerate(P)) for P in permutations(range(H),t))
            total=1
            for r in ok:total*=sum(r)
            assert success<=total<=H**t
            counts['position tables']+=1

def finite():
    # Constants for a fixed Bernoulli thinning or exact-size sample.
    for n in (3,5,7,11,17,31,127,257,1009,99991,1000000007):
        H=4*n*n; N=4*n
        for r in range(1,6):
            # choose k by exact integer search
            lo,hi=r,N
            while lo<hi:
                k=(lo+hi)//2
                if H*comb(k,r)>=n*comb(N,r):hi=k
                else:lo=k+1
            assert H*comb(hi,r)>=n*comb(N,r)
            assert hi<=r+N*(n/H)**(1/r)+1
        counts['budget checks']+=5
    e=1/128
    assert -e*log(e)-(1-e)*log(1-e)-(1-e)/8 < -1/16
    assert (3/4-257/2048)>1/2


def curve(n):
    # For small primes the full exhaustive geometry, including every carry.
    # For larger ones use selected decks and translated parabola or interval U.
    G=list(product(range(n),repeat=2))
    V=[(x,x*x%n) for x in range(n)]
    K=30*n*n
    def enc(x):return x[0]+3*n*x[1]
    def add(x,v):return ((x[0]+v[0])%n,(x[1]+v[1])%n)
    D2=[3*K+enc((a-s,b-t)) for a,b in V for s,t in product((0,n),repeat=2)]
    assert len(set(D2))==4*n
    side=12*n
    M=side**4
    diff=Counter(((a-c)%n,(b-d)%n) for (a,b),(c,d) in permutations(V,2))
    assert max(diff.values())==1
    for x in G:
        have={K+enc(x)+v for v in D2}
        assert {u for u in G if enc(u)+4*K in have}=={add(x,v) for v in V}
        counts['carry rows']+=1
    if n>=13:
        X=rng.sample(G,n//4)
        U=rng.sample(G,side-4*n-len(X))
        D1=[K+enc(x) for x in X]
        Q=[M-4*K-enc(u) for u in U]
        tokens=set(D1+D2+Q)
        assert len(tokens)==side
        pos={add(x,v) for x in X for v in V}
        for u,y in zip(U,Q):
            assert (u in pos)==any((-y-v)%M in tokens for v in tokens)
        # Isolated cyclic indexing instance and padding of both data lists.
        A=D1+[10*K+v for v in range(side-len(X))]
        B=D2+[12*K+v for v in range(side-4*n)]
        sums={(a+b)%(40*K) for a in A for b in B}
        assert {u for u in G if (enc(u)+4*K) in sums}==pos
        counts['cyclic queries']+=len(G)
    deck=[set(G[:z]) for z in (1,n,n*n//2,n*n-1,n*n)]
    deck+=[{add(x,v) for v in V} for x in G[:3]]
    deck+=[set(rng.sample(G,rng.randint(1,len(G)))) for _ in range(12)]
    if n==3:deck+=[set(a) for s in range(1,len(G)+1) for a in combinations(G,s)]
    for U in deck:
        m=len(U)
        zs=[sum(add(x,v) in U for v in V) for x in G]
        assert sum(zs)==n*m and sum(z*(z-1) for z in zs)<=m*(m-1)
        assert sum((n*z-m)**2 for z in zs)<=n**3*m
        counts['variance checks']+=1
    # An overlarge test set can contain many positives. Independently
    # check the charging rule on histories with all, partial and no coverage.
    if n>=13:
        for _ in range(65):
            X=rng.choices(G,k=n//4)
            covered={add(x,v) for x in X for v in V}
            for U in [set(G),set(G)-covered,set(G)-set(sorted(covered)[::2])]:
                m=len(U)
                remaining=U.copy()
                bad=0
                for x in X:
                    z={add(x,v) for v in V} & remaining
                    if 6*len(remaining)>=5*m and 4*n*len(z)<3*m:bad+=1
                    remaining-=z
                if 6*len(remaining)>=5*m:
                    assert bad>=n//4-2*n//9
                    counts['charged histories']+=1
                else:counts['unrestricted histories']+=1

def varying_paths():
    # Force repeated reads, empty paths, early exits and adaptive addresses.
    # A partial replay must also fetch deterministic padding, even after
    # the real decision has been made. Only then is capture probability equal.
    def run(q,mem,pad):
        seen=set()
        a=q%7
        value=0
        for i in range(q%4):
            if a not in mem:return None
            value^=mem[a]
            seen.add(a)
            if value and q%2:break
            a=(a+(q%3)*value)%7
        if pad:
            for j in range(7):
                if len(seen)==3:break
                if j not in seen:
                    if j not in mem:return None
                    seen.add(j)
        return value
    for W in product(range(2),repeat=7):
        full=dict(enumerate(W))
        truth=[int(i%4==0) for i in range(28)]
        expected=[run(q,full,False) for q in range(28)]
        for pad in (False,True):
            hits=[0]*28
            total=0
            for S in combinations(range(7),5):
                mem={i:W[i] for i in S}
                out=[run(q,mem,pad) for q in range(28)]
                for i,v in enumerate(out):
                    if v is not None:
                        hits[i]+=1
                        assert v==expected[i]
                        if not v:total+=1-6*truth[i]
            if pad:
                assert set(hits)=={comb(4,2)}
                assert total==comb(4,2)*sum(1-6*t for t,v in zip(truth,expected) if not v)
                counts['padded replays']+=len(hits)*comb(7,5)
            else:
                assert len(set(hits))>1
                counts['bad unpadded']+=1
    # Large t in the proof is symbolic. Check the two exponent inequalities
    # by integer arithmetic, including their first possible values.
    for r in [1,2,3,5,12,40,200]:
        t=1<<(40*r)
        assert 2**10*144*2**(20*r)<t
        low=(1<<(80*r))
        assert 48*t<low and 2*r+2<=low
    assert 2*3-5*1==1  # Expected score numerator, denominator 12.
    assert any(len({((i-j)%n,(i*i-j*j)%n) for i,j in permutations(range(n),2)})<n*(n-1) for n in (4,8,9))


counts=Counter()
for n in (3,5,7,11,13,17,31,61,101,127):geom(n)
adaptive()
finite()
# Composite or improperly encoded sets and unsound negative tests.
assert any(max(Counter(x-y for x,y in permutations(sidon(n),2)).values())>1 for n in (4,6,8,9))
assert len({q-v for q in range(10) for v in range(20)})<3*10*20/4
# A full scan can accept a witness in a hidden row, even though every
# revealed row is unchanged. Replaying only two queried states would fail.
A=[0,1,2]; V=sidon(3); q=22
assert all(q-a not in V for a in A)
A[2]=q-V[0]
assert any(q-a in V for a in A)
for n in (3,5,7,13,17,23,31,43):curve(n)
varying_paths()
print(dict(counts))
print('Controls triggered: composite set, interval-difference collapse, omitted full-scan witness, biased unpadded sampling.')
print('PASS')
