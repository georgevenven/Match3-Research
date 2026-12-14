"""Finite checks for the coded single-worker reporting lower bound.
Exhaustive over small supports, plus nonlinear, prefix, and adaptive assignments.
No restrictions on the depth or which bits an encoding can read.
"""
from itertools import product
from random import Random
from collections import Counter

def tags(N,x):
    n=N//4
    A=[n+i+(0 if x>>i&1 else 16*n) for i in range(n)]
    B=[5*n+i+(0 if x>>i&1 else 16*n) for i in range(n)]
    C=[N**4-6*n-i for i in range(2*n)]
    X=A+B+C+list(range(10*n,10*n+(N-4*n)))
    assert len(set(X))==N and min(X)>=0 and max(X)<N**4
    for i,j in product(range(n), repeat=2):
        assert ((A[i]+B[j]+C[i+j])%N**4==0)==bool(x>>i & x>>j & 1)
    return x.bit_count()**2

def evaluate(table,b):
    inputs=len(table)
    assert inputs&(inputs-1)==0 and max(table)<(1<<b) and min(table)>=0
    common={}; freq=Counter(table)
    for x,r in enumerate(table):common[r]=common.get(r,inputs-1)&x
    total=0
    for r,m in freq.items():
        k=common[r].bit_count()
        assert m*(1<<k)<=inputs
        assert m*(1<<b)*k*k<=m*(1<<b)*b*b+(2*b+2)*inputs
        total+=m*k*k
    assert total<=(b*b+2*b+2)*inputs
    if b>=2:assert total<=b*b*inputs
    return [common[r] for r in table],total
def trials():
    for b in range(2,121):
        for k in range(241):
            assert (k*k+2*b+1)*(1<<b)<=b*b*(1<<b)+(2*b+1)*(1<<k)
    T=0; R=0
    for N in range(4,52):
        n=N//4
        c=sum(tags(N,x) for x in range(1<<n))
        assert 4*c==n*(n+1)*(1<<n)
        T+=1<<n
    print('quartic all-distinct supports:',T,'(N=4..51)')
    for n,b in [(1,1),(2,1),(3,1),(2,2),(3,2)]:
        top=0
        for f in product(range(1<<b),repeat=1<<n):
            _,u=evaluate(f,b); top=max(top,u); R+=1
        print('exhaustive n,b,maximal total forced pairs across inputs:',n,b,top)
    print('arbitrary encoders:',R)
    rng=Random(7910)
    # Extreme decoders output a rare symbol that certifies every pair.
    for n in [4,6,8,12,15]:
        X=range(1<<n)
        for b in [1,2,3,4,6]:
            q=1<<b
            for f in ([int(x==(1<<n)-1) for x in X],[x%q for x in X],
                      [x%q if x.bit_count()*2>=n else (x//q)%q for x in X],
                      [rng.randrange(q) for x in X],
                      [sum(1<<j for j in range(b) if x>>(j%n)&x>>((j+4)%n)&1) for x in X]):
                evaluate(f,b)
    for n in range(2,11):
        # Tape cells may be scattered in any order across the N workers and rounds.
        # Give the worker the flags on any two groups of coordinates. Permit codes
        # to depend on support density and use any assigned positive certificates.
        X=range(1<<n)
        for k in [1,2,3]:
            groups=[list(range(i,min(i+k,n))) for i in range(0,n,k)]
            cells=[]
            b=1+2*k
            for i,u in enumerate(groups):
                for v in groups[i:]:
                    T=[sum(((x>>j)&1)<<z for z,j in enumerate(u+v)) for x in X]
                    T=[(q^((1<<(2*k))-1))+(1<<(2*k)) if x.bit_count()&1 else q
                       for x,q in enumerate(T)]
                    cells.append(evaluate(T,b)[0])
            for x in X:
                for i,j in product(range(n), repeat=2):
                    two=(1<<i)|(1<<j)
                    if x&two==two:
                        candidates=[c for c in cells if c[x]&two==two]
                        assert candidates and rng.choice(candidates)[x]&two==two
            assert n*n<=4*len(cells)*b*b
    print('nonlinear, rare-symbol, secret and adaptive positive tests: PASS')

if __name__=='__main__':trials()
