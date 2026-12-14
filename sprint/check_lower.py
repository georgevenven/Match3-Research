"""Finite checks of the two restricted lower bounds. No statistical lower bound is inferred."""
from itertools import product, combinations
from random import Random
from math import isqrt
rng=Random(481516)

def disj(n,t,r,x,y):
    assert n>=16 and (2*r+1)*t<=n and min(t,r)>0
    m=n**4
    P=t*r
    K=4*n*n
    a=[(1 if x[z] else 7)*K+z for z in range(P)]
    b=[(3 if y[z] else 10)*K+P*(z//r)+P-1-z for z in range(P)]
    q=[m-4*K-P*i-P+1 for i in range(t)]
    pad=[16*K+i for i in range(n-2*P-t)]
    return a+b+q+pad

def check(n,t,r,xy):
    P=t*r
    x,y=xy[:P],xy[P:]
    z=disj(n,t,r,x,y)
    m=n**4
    loc={v:j for j,v in enumerate(z)}
    assert len(loc)==n and max(z)<m and min(z)>=0
    found={tuple(sorted((i,j,loc[(-a-b)%m]))) for i,a in enumerate(z) for j,b in enumerate(z) if (-a-b)%m in loc}
    good={(i,P+i,2*P+i//r) for i in range(P) if x[i] and y[i]}
    assert found==good
    return len(good)

def xor(n,x,y,qs):
    h=n*n
    assert len(qs)==2*n
    N=4*n
    m=N**4
    z=[(2+x[i])*h+i for i in range(n)]+[(8-y[j])*h+n*j for j in range(n)]+[m-10*h-i-n*j for i,j in qs]
    assert len(set(z))==N and min(z)>=0 and max(z)<m
    loc={v:j for j,v in enumerate(z)}
    for l,(i,j) in enumerate(qs):
        actual={(a,loc[(-v-z[l+2*n])%m]) for a,v in enumerate(z) if (-v-z[l+2*n])%m in loc}
        expected={(i,n+j),(n+j,i)} if x[i]==y[j] else set()
        assert actual==expected
        # Violation of the OR restriction. Two scalar replies suffice.
        assert (x[i]+y[j]!=1)==bool(expected)
    return sum(x[i]==y[j] for i,j in qs)

def orient(n,edges):
    m=len(edges)
    deg=[0]*(2*n)
    for i,j in edges:
        deg[i]+=1
        deg[n+j]+=1
    inc=[0]*(2*n)
    for i,j in edges:
        inc[i if deg[i]<=deg[n+j] else n+j]+=1
    assert max(inc)<=isqrt(m) and sum(inc)==m
    return max(inc)

def distinguish(n):
    # Exhaust all Boolean pairs. For any claimed coordinate graph, count
    # X,Y for which each edge lands on an equality. A public rank test.
    cells=list(product(range(n),repeat=2))
    edges=list(range(1<<(n*n)))
    grid=[0]*(n*n+1)
    yes=[sum(1<<a for a,(i,j) in enumerate(cells) if bits[i]==bits[n+j])
         for bits in product((0,1),repeat=2*n)]
    for e in edges:
        g=[c for k,c in enumerate(cells) if e>>k&1]
        size=len(g)
        orient(n,g)
        good=sum(e&~p==0 for p in yes)
        assert good==(1<<2*n) or good*(1<<max(1,isqrt(4*size)-1))<=1<<2*n
        grid[size]=max(grid[size],good)
    return grid

if __name__=='__main__':
    count=total=hits=0
    for t,r in [(1,1),(1,2),(2,2),(1,5),(5,1),(3,2),(2,3)]:
        N=max(16,t*(2*r+1))
        for bits in product((0,1),repeat=2*t*r):
            count+=1
            total+=t
            hits+=check(N,t,r,bits)
    for _ in range(300):
        N=rng.randrange(16,261)
        t=rng.randrange(1,N//3+1)
        r=rng.randrange(1,(N//t-1)//2+1)
        count+=1
        total+=t
        hits+=check(N,t,r,[rng.randrange(2) for _ in range(2*t*r)])
    print('DISJ product. All triples checked, distinct rows. cases',count,'public outputs',total,'true triples',hits)
    cases=rows=pos=0
    for n in (2,3):
        cells=list(product(range(n),repeat=2))
        for bits in product((0,1),repeat=2*n):
            for q in combinations(cells,2*n):
                cases+=1
                rows+=2*n
                pos+=xor(n,bits[:n],bits[n:],q)
    for n in (4,7,19,64,120):
        for _ in range(18):
            bits=[rng.randrange(2) for _ in range(2*n)]
            q=rng.sample(list(product(range(n),repeat=2)),2*n)
            pos+=xor(n,bits[:n],bits[n:],q)
            cases+=1
            rows+=2*n
    print('Equality batch. unique query witnesses. cases',cases,'queries',rows,'positive',pos)
    for n in (2,3,4):
        print('orientation, maximum zero-error signings by graph size',n,distinguish(n))
    print('Negative control. Two one-bit replies and equality readout answered every query correctly.')
    print('PASS')
