"""Finite tests of the sampling and change-of-variables proof in random_values.md.
Leverage tests and centered-energy checks are rational. Logs in the
capped features are taken only of dyadic powers. No external packages.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random

tests = Counter()
rng = Random(271286)


def gram(rows, indices):
    p = len(rows[0])
    ii = list(indices)
    return [[sum(rows[i][j]*rows[i][k] for i in ii) for j in range(p)]
            for k in range(p)]


def block(G, cols):
    return [[G[i][j] for j in cols] for i in cols]


def solve(G):
    s = len(G)
    A = [[F(x) for x in row]+[F(i==j) for j in range(s)] for i,row in enumerate(G)]
    pivots = []
    for j in range(s):
        r = len(pivots)
        i = next((i for i in range(r,s) if A[i][j]),None)
        if i is None:
            continue
        A[i],A[r] = A[r],A[i]
        A[r] = [x/A[r][j] for x in A[r]]
        for i in range(s):
            if i!=r and A[i][j]:
                A[i] = [x-A[i][j]*y for x,y in zip(A[i],A[r])]
        pivots.append(j)
    if len(pivots)<s:
        # Restrict to independent columns of the design, preserving
        # the projection onto its column space.
        return pivots, solve(block(G,pivots))[1]
    return pivots,[row[s:] for row in A]


def psd(G):
    if not G:
        return True
    a = G[0][0]
    if a<0:
        return False
    if a==0 and any(G[0]):
        return False
    return psd([[F(G[i][j])-F(G[i][0]*G[0][j],a) if a else G[i][j]
                 for j in range(1,len(G))] for i in range(1,len(G))])


def lower_gram(rows,pub,keep):
    U = gram(rows,pub)
    V = gram(rows,keep)
    return psd([[3*x-y for x,y in zip(a,b)] for a,b in zip(U,V)])


def trim(rows,pub,delta):
    live = set(range(len(rows)))
    prv = live-pub
    pinned = set()
    last = {}
    while True:
        cols,inv = solve(gram(rows,live))
        def lev(i):
            w = [rows[i][j] for j in cols]
            return sum(x*y*inv[a][b] for a,x in enumerate(w) for b,y in enumerate(w))
        h = {i:lev(i) for i in sorted(live)}
        assert sum(h.values())==len(cols)
        if not cols:
            tests['zero Gram matrices']+=1
        if len(cols)<len(rows[0]):
            tests['singular Gram matrices']+=1
        for i,v in h.items():
            if i in last:
                assert last[i]<=v
                tests['monotonicity checks']+=1
        last = h
        # Never read a label until the row has been chosen.
        j = next((i for i in h if i not in pinned and h[i]>delta),None)
        if j is None:
            break
        if j in pub:
            pinned.add(j)
        else:
            live.remove(j)
            tests['deleted alternatives']+=1
        assert delta*len(pinned)<=len(cols)
    if live-pub:
        assert max(h[i] for i in live-pub)<=delta
    return prv&live


def enumeration():
    # Use large delta for tiny finite populations. Failures of the final
    # covariance test are allowed and counted; the protocol would abort.
    for n in (2,3):
        m=3*n
        designs = [
            [[0,0] for _ in range(m)],
            [[1,(-1)**i,2] for i in range(m)],
            [[1,i%3,3*(i%3)] for i in range(m)],
            [[1,int(i<2),int(i==3)] for i in range(m)],
            [[1,i,50*int(i==0)] for i in range(m)],
        ]
        for rows in designs:
            for U in combinations(range(m),2*n):
                pub=set(U)
                keep=trim(rows,pub,F(2,5))
                good=lower_gram(rows,pub,keep)
                tests['certified splits' if good else 'aborting splits']+=1
                if not lower_gram(rows,pub,set(range(m))-pub) and good:
                    tests['splits repaired by revelation']+=1
    assert tests['splits repaired by revelation']>0


def pow2(k):
    return F(2)**k


def logtwo(x):
    x=F(x)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    assert x==pow2(k)
    return k


def tail_check(v,pub,keep):
    P=sorted(v[i] for i in pub)
    Q=sorted(v[i] for i in keep)
    for u in set(v):
        assert sum(z<=u for z in Q)<=3*sum(z<=u for z in P)
        assert sum(z>=u for z in Q)<=3*sum(z>=u for z in P)


def energy():
    # Features in log base 2 make the entire Gram calculation rational.
    # The proof works for either base when the constants are adjusted.
    for side in (-1,1):
        for rare in ('none','flat','large','low','negative','tiny','mixed'):
            n=1400 if rare=='large' else 160
            A=8
            pub=set(range(2*n))
            prv=set(range(2*n,3*n))
            ks=[rng.randrange(4) for _ in range(3*n)]
            v=[side*pow2(k) for k in ks]
            if rare=='large':
                for j in (10,2*n+3):
                    ks[j]=3
                    v[j]=side*32
            if rare=='low':
                for j in (10,2*n+3):
                    v[j]=0
            if rare=='negative':
                for j in (10,2*n+3):
                    v[j]=-side*pow2(ks[j])
            if rare=='tiny':
                for j in (10,2*n+3):
                    v[j]=side*pow2(-90)
            if rare=='flat':
                for j in (10,2*n+3):
                    v[j]*=2
            if rare=='mixed':
                v=[-u if j%2 else u for j,u in enumerate(v)]
            v[-1]=side*pow2(70)
            D=sorted(map(abs,v))[len(v)//2]
            f=D/(8*A)
            features=[[1,k,logtwo(max(f,u)),logtwo(max(f,-u))] for k,u in zip(ks,v)]
            keep=trim(features,pub,F(3,5))-{len(v)-1}
            tail_check(v,pub,keep)
            assert lower_gram(features,pub,keep)
            for q in (0,1):
                g=[y*pow2(-q*k) for k,y in zip(ks,v)]
                a=sum(g[i] for i in pub)/len(pub)
                E=sum((g[i]-a)**2 for i in pub)
                R=sum((g[i]-a)**2 for i in keep)
                assert R<=10000*A*A*16*E
                if E==0:
                    assert R==0
                    tests['exact residual zeros']+=1
                if 256*E>=len(pub)*a*a:
                    tests['far from constant']+=1
                    continue
                h=abs(a)
                sig=1 if a>0 else -1
                assert h/2<=D<=2*A*h and h/(16*A)<=f<=h/4
                for i in keep:
                    u=sig*v[i]
                    if u<f:
                        tests['lower clipped tail']+=1
                    elif u>2*A*h:
                        tests['upper tail']+=1
                    else:
                        tests['log recovery']+=1
                tests['nearly constant']+=1
    assert tests['upper tail'] and tests['lower clipped tail'] and tests['log recovery']


def cancellation():
    # One known exceptional row sets the public sum exactly to zero.
    # A q-dependent light row of slightly different weight can flip its
    # sign despite identical v values: the key column must be tested.
    n=48
    m=73
    case=[1]*(3*n)
    pub=set(range(2*n))
    hidden=2*n+1
    rare=3*n-1
    case[rare]=-2*(2*n*m+n-1)
    k=[int(i==hidden or i==rare) for i in range(3*n)]
    g=[u*pow2(-e) for u,e in zip(case,k)]
    assert m*sum(g[i] for i in pub)+sum(g[i] for i in range(2*n,3*n))==-F(1,2)
    assert m*sum(g[i] for i in pub)+(n-1)+g[rare]==0
    # The rare value and the different private log-weight are exposed.
    features=[[1,e,logtwo(max(F(1,16),x))] for x,e in zip(case,k)]
    keep=trim(features,pub,F(1,4))
    assert hidden not in keep and rare not in keep
    assert lower_gram(features,pub,keep)
    assert all(g[i]==1 for i in keep)
    tests['necessary key exposures']+=1


if __name__=='__main__':
    enumeration()
    energy()
    cancellation()
    for label,num in sorted(tests.items()):
        print(label,num)
    print('PASS')
