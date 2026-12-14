"""Adversarial checks for the two-cell positive-certificate theorem.
All witnesses are actual quartic matches. No public assignment of probes is assumed.
A deterministic cell can depend on all 4n independent input bits.
"""
from itertools import product, combinations
from math import ceil,log2
from random import Random
from collections import defaultdict,Counter
def triple_masks(n):
    return [(1<<i)|(1<<(n+j))|(1<<(2*n+i+j)) for i,j in product(range(n),repeat=2)]

def quartic(n,X):
    N=4*n; M=N**4
    a=[4*n+i+(0 if X>>i&1 else 30*n) for i in range(n)]
    b=[12*n+j+(0 if X>>(n+j)&1 else 30*n) for j in range(n)]
    c=[M-16*n-k-(0 if X>>(2*n+k)&1 else 100*n) for k in range(2*n)]
    assert len(set(a+b+c))==N and min(a+b+c)>0 and max(a+b+c)<M
    Mx=triple_masks(n)
    sols={(i,j,k) for i,j,k in product(range(n),range(n),range(2*n))
          if (a[i]+b[j]+c[k])%M==0}
    assert sols=={(t//n,t%n,t//n+t%n) for t,m in enumerate(Mx) if (m&X)==m}
    return len(sols)

def encoder_checks():
    n=3; N=4*n; W=2; R=6; m=triple_masks(n); rng=Random(264)
    Z=list(range(1<<N)); bits=(1<<N)-1
    def systematic(x):return tuple((x>>(2*r))&3 for r in range(R))
    def nonlinear(x):
        raw=systematic(x)
        return tuple((z if z==3 else (z^(raw[(i+1)%R]&1))) for i,z in enumerate(raw))
    def coded(x):
        # Store many ANDs and an input-dependent selector jointly in coded cells.
        q=[int((x&r)==r) for r in m]
        return tuple((q[j]+2*q[(j+3)%9])^(q[j-1] & q[j] & 1) for j in range(R))
    def secret(x):
        raw=systematic(x)
        return (raw[0],)+tuple(z^raw[0] for z in raw[1:])
    def direct(x):
        # Only final Boolean outputs for the A and B rows (others suppressed).
        q=[int((x&r)==r) for r in m]
        return tuple(int(any(q[j::3]))+2*int(any(q[3*j:3*j+3])) for j in range(3))+(0,0,0)
    for fn in (systematic,nonlinear,secret,coded,direct):
        table=[fn(x) for x in Z]
        forced={}
        for r in range(1,R+1):
            for U in combinations(range(R),r):
                D=defaultdict(lambda:bits)
                f=[tuple(c[i] for i in U) for c in table]
                for x,val in enumerate(f):D[val]&=x
                forced[U]=[D[val] for val in f]
                # Exact excess forced-information tail. Check every threshold.
                sizes=Counter(a.bit_count() for a in forced[U])
                for t in range(r*W+1,N+1):
                    assert sum(v for k,v in sizes.items() if k>=t)<=1<<(N+r*W-t)
        pairs=list(combinations(range(R),2))
        found=total=multi=0
        for x in Z:
            for z in m:
                if x&z!=z:continue
                total+=1
                P=[pair for pair in pairs if (forced[pair][x]&z)==z]
                if not P:continue
                found+=1
                multi+=int(len(P)>=2)
                # Address chosen after seeing x, and may differ per positive triple.
                i,j=rng.choice(P)
                assert all((forced[V][x]&z)==z for V in forced if i in V and j in V)
        print(fn.__name__,'valid certificates',found,'of',total,'multiple choices',multi)
        if fn==direct:assert 0<found<total

def graph_check():
    # Check the second-moment inequality on every induced subgraph of random
    # weighted graphs, including hubs and multiple edges on a fixed pair.
    rng=Random(5617); R=8; count=0
    for _ in range(250):
        edges={e:rng.randrange(14) for e in combinations(range(R),2) if rng.randrange(3)}
        if not any(edges.values()):continue
        E=sum(edges.values());L=max(edges.values())
        D=max(sum(w for e,w in edges.items() if i in e) for i in range(R))
        for a in [1,2,5]:
            b=6
            moment=ev=prob=0
            for x in range(1<<R):
                z=sum(w for (i,j),w in edges.items() if (x>>i&1) and (x>>j&1))
                w=a**x.bit_count()*(b-a)**(R-x.bit_count())
                moment+=w*z*z;ev+=w*z;prob+=w*int(z>0)
            assert ev==E*a*a*b**(R-2)
            assert moment<=ev*(E*a*a+2*D*a*b+L*b*b)//(b*b)
            assert ev*ev<=moment*prob
            count+=1
    print('weighted second moments verified on',count,'finite distributions')

if __name__=='__main__':
    rng=Random(8818)
    for n in [1,2,3,4]:
        T=sum(quartic(n,x) for x in range(1<<(4*n)))
        assert 8*T==n*n*(1<<(4*n))
        print('quartic n',n,'input patterns',1<<(4*n),'prescribed hits',T)
    for n in [5,7,11,16]:
        for _ in range(30):quartic(n,rng.randrange(1<<(4*n)))
    encoder_checks();graph_check()
    print('PASS')
