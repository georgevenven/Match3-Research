"""Independent executable check of WitnessBridge. Python standard library.
Repeated masks are cached. Empty or inapplicable padded jobs are skipped;
masks.py separately checks an unpruned admissible schedule.
"""
from itertools import product
from collections import Counter
from random import Random
from select_witness import prime, Responses
from masks import oracle, singleton, direct, stats

def parameters(n):
    L=(n-1).bit_length()
    p=prime(n**4+1)
    assert n**4<=p<=1<<(24*L) and p>=3*n
    # The theorem permits smaller D when p <= 2^D.
    return p,(p-1).bit_length(),12*L

def transmitted(vs,D,M):
    data=[[0 if v>>t&1 else 1 for v in vs] for t in range(D)]
    replies=[oracle(y,M) for y in data]
    return tuple(sum(flag<<t for t,flag in enumerate(row)) for row in zip(*replies))

def trial(x,p,D,draws,count):
    n=len(x);M=n**4
    out0=oracle(x,M)
    point=transmitted(x,D,M)
    assert point==tuple(x)
    masks=Responses(x)
    found=[None]*n
    O=[direct(x,M,i) for i in range(n)]
    for a,c in draws:
        order={z:(a*z+c)%p for z in x}
        for j in range(D+1):
            U={z for z in order if order[z]<1<<j}
            tests=[masks.query(v for v in U if v>>t&1==k) for t in range(D) for k in (0,1)]
            count['logical masks']+=2*D
            for i in range(n):
                v=singleton((tests[2*t][i],tests[2*t+1][i]) for t in range(D))
                T=O[i]&U
                assert (v==next(iter(T))) if len(T)==1 else v is None
                if v is not None and found[i] is None:found[i]=v
    output=tuple(0 if not yes else 1 if v is None else 2+v*M+(-w-v)%M
                 for yes,v,w in zip(out0,found,point))
    for i,y in enumerate(output):
        if y==0:assert not O[i]
        elif y==1:assert O[i]
        else:
            v,w=divmod(y-2,M)
            assert v in O[i] and w in x and (point[i]+v+w)%M==0
    count['distinct masks per run, summed']+=len(masks.cache)
    return output

def exhaustive():
    # Exact bad-draw fractions at small primes. Compare with the entire
    # all-level isolation condition as well as one analytically chosen level.
    from fractions import Fraction
    worst=Fraction(0); tests=0
    for p in (3,5,7,11,13,17,19):
        n=min(10,p)
        for mask in range(1,1<<n):
            vs=[i for i in range(n) if mask>>i&1]
            s=len(vs)
            if 3*s>p:continue
            j=next(j for j in range(p.bit_length()) if p<=3*(s<<j))
            assert p<=3*(s<<j)<=2*p
            bad=allbad=0
            for a,c in product(range(p),repeat=2):
                q=sorted((a*v+c)%p for v in vs)
                bad+=int(sum(t<1<<j for t in q)!=1)
                allbad+=int(len(q)>=2 and q[0].bit_length()==q[1].bit_length())
            assert allbad<=bad and 9*bad<=7*p*p
            tests+=1;worst=max(worst,Fraction(allbad,p*p))
    print('exact affine enumeration',tests,'sets. Worst all-level one-draw failure',worst)

def matrices():
    # Dense multi-head layers on exact finite binary data. At zero
    # temperature gap below one grid tick, off-diagonal weights floor
    # to 0. Compare block-diagonal and independent evaluation, including
    # summed heads. The proof does not require this special logit form.
    from fractions import Fraction
    rng=Random(918)
    facts=Counter()
    def one(X,W,scale,fixed):
        n,m=len(X),len(X[0]); raw=[[0]*m for _ in X]
        def project(A):
            return [[sum(a*b for a,b in zip(x,row)) for row in A] for x in X]
        for Q,K,V in W:
            assert all(v==0 for row in Q+K for v in row)
            # Uniform attention permits exact rational calculations.
            Y=project(V)
            for i in range(n):
                for o in range(m):
                    val=sum(y[o] for y in Y)
                    y=(scale//n)*val if fixed else (val*scale)//n
                    raw[i][o]+=Fraction(y,scale)
                    facts['head coordinates']+=1
        return raw
    for n,m,h,jobs in [(4,2,1,2),(6,3,2,4),(7,4,3,3)]:
        for fixed in (False,True):
            for scale in (32,1024):
                X=[[[rng.randrange(10) for _ in range(m)] for _ in range(n)] for _ in range(jobs)]
                zero=[[0]*m for _ in range(m)]
                W=[(zero,zero,[[rng.randint(-2,2) for _ in range(m)] for _ in range(m)]) for _ in range(h)]
                W2=[]
                for job,(Q,K,V) in product(range(jobs),W):
                    D=[[V[i%m][j%m] if i//m==j//m==job else 0 for j in range(jobs*m)] for i in range(jobs*m)]
                    Z=[[0]*(jobs*m) for _ in range(jobs*m)]
                    W2.append((Z,Z,D))
                def concat(data):return [sum(row,[]) for row in zip(*data)]
                assert concat([one(B,W,scale,fixed) for B in X])==one(concat(X),W2,scale,fixed)
                facts['layers']+=1
    print('exact uniform matrix sanity check',dict(facts))

def main():
    rng=Random(1113);count=Counter()
    stats.clear()
    for n in (4,5,6,7,9,11,13,16,20,24):
        M=n**4;p,D,r=parameters(n)
        X=[rng.randrange(M) for _ in range(n)];X[-1]=(-X[0]-X[1])%M
        examples=[X,[0]*n,[n**3*j for j in range(n)],[1]*(n-1)+[M-2],
                  [M//3]*n,[0,1,M-1]+[M-1]*(n-3)]
        if n%3==0:examples.append([0,M//3,2*M//3]*(n//3))
        for X in examples:
            draws=[(rng.randrange(p),rng.randrange(p)) for _ in range(r)]
            y=trial(X,p,D,draws,count)
            assert 1 not in y
            count['inputs']+=1;count['targets']+=n;count['positive targets']+=sum(a>1 for a in y)
            if X==examples[0]:
                ix=list(range(n));rng.shuffle(ix)
                assert trial([X[i] for i in ix],p,D,draws,count)==tuple(y[i] for i in ix)
                count['permutations']+=1
        # The zero affine map never isolates a value from a set of size >1.
        Y=trial(examples[2],p,D,[(0,0)]*2,Counter())
        assert set(Y)=={1}
        count['all-fail seed controls']+=n
    print('same-length batch decoder',dict(count))
    print('uncached applicable Boolean calls, incl. controls',dict(stats))
    print('PASS')

if __name__=='__main__':
    exhaustive()
    matrices()
    main()
