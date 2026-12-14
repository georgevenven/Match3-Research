#!/usr/bin/env python3
"""Exact finite checks of actual.md, hybrid.md and rigidity.md. No packages needed.

The asymptotic results are mathematical proofs. The computations below address
small-instance mistakes, including what can go wrong on false certificates.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod, log2
from random import Random

rng = Random(0xC011111)
def rref(A):
    a = [list(map(Q,r)) for r in A]
    ids = []
    if not a:
        return a,ids
    for c in range(len(a[0])):
        i = len(ids)
        j = next((j for j in range(i,len(a)) if a[j][c]),None)
        if j is None:
            continue
        ids.append(c)
        a[i],a[j] = a[j],a[i]
        a[i] = [v/a[i][c] for v in a[i]]
        for j in range(len(a)):
            if i!=j and a[j][c]:
                a[j] = [v-a[j][c]*u for v,u in zip(a[j],a[i])]
    return a,ids

def rank(A):
    return len(rref(A)[1])

def cols(A,js):
    return [[row[j] for j in js] for row in A]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def combine(x, A):
    return [dot(x,c) for c in zip(*A)]

def solve(P, row, minor):
    r,piv = rref([[p[j] for p in P]+[row[j]] for j in minor])
    assert piv == list(range(len(P)))
    return tuple(ri[-1] for ri in r)

def test_tags():
    cases = 0
    for t,n,N in [(1,3,16),(2,2,16),(4,1,17),(2,3,16)]:
        k = 4*N*N
        d = t*n
        ts = [(-4*k-d*i-d+1)%(N**4) for i in range(t)]
        for xy in product((0,1), repeat=2*d):
            x,y = xy[:d],xy[d:]
            A = [(1 if x[j] else 7)*k+j for j in range(d)]
            B = [(3 if y[j] else 10)*k+d*(j//n)+d-1-j for j in range(d)]
            a = ts+A+B+[16*k+j for j in range(N-2*d-t)]
            assert len(a) == len(set(a)) == N
            pos = {v:i for i,v in enumerate(a)}
            for i,v in enumerate(ts):
                got = {(j,pos[(-v-u)%N**4]) for j,u in enumerate(a) if (-v-u)%N**4 in pos}
                exp = {(t+j,t+d+j) for j in range(i*n,(i+1)*n) if x[j] and y[j]}
                assert got == exp | {(b,a) for a,b in exp}
                assert all(len({i,b,c})==3 for b,c in got)
            cases += 1
    print("1. Distinct quartic tags and all witness pairs, including padding:",cases)

def test_columns():
    trials = 0
    for _ in range(120):
        t,n,h,m,q = 7,25,2,2,rng.randrange(1,4)
        r = h*(1+m)*q
        A = [[] for _ in range(n)]
        for head in range(h):
            Y = [[rng.randrange(1,13) for _ in range(n)] for _ in range(q)]
            V = [[1 for _ in range(n)]]+[[rng.randrange(-4,6) for _ in range(n)] for _ in range(m)]
            for i in range(t):
                w = combine([rng.randrange(1,17) for _ in range(q)],Y)
                for j in range(n):
                    A[j].extend(w[j]*v[j] for v in V)
        F = list(zip(*A))
        js = rref(F)[1]
        assert len(js)<=r
        P = [A[j] for j in js]
        y = [sum(row) for row in F]
        c = solve(P,y,rref(P)[1])
        assert combine(c,P)==y
        # All denominators positive and all exact-grid ties are retained.
        for u in range(0,len(y),m+1):
            assert y[u]>0
            for v in y[u+1:u+m+1]:
                a = (v*37)//y[u]
                assert a*y[u] <= v*37 < (a+1)*y[u]
        trials += 1
    # Correctness of a single parametric prediction list at zero and at ties.
    forms = [(1,0),(-1,0),(2,-4),(1,-2),(0,0),(0,-2)]
    pts = sorted({Q(-b,a) for a,b in forms if a})
    cells = [pts[0]-1,pts[-1]+1]+pts+[(x+y)/2 for x,y in zip(pts,pts[1:])]
    sig = lambda x: tuple((a*x+b>0)-(a*x+b<0) for a,b in forms)
    table = {sig(x) for x in cells}
    assert len(table)==2*len(pts)+1<= (1+len(forms))**2
    assert all(sig(Q(x,37)) in table for x in range(-200,201))
    assert sig(0)!=sig(Q(1,100)) and sig(0)!=sig(Q(-1,100))
    print("2. Actual-column certificates, exact signs, changed bases and ties:",trials)

def subsets(A,k):
    for n in range(min(len(A),k)+1):
        yield from combinations(A,n)
def invert(f,B,K):
    return sum((-1)**(len(S)-len(A))*f(A) for S in subsets(B,K) for A in subsets(S,len(S)))
def test_truncation():
    # Wrong rank guesses can exceed the list cap. Only the absolute bound
    # and not the parity identity should be used there.
    got = off = peak = 0
    for n in range(1,8):
        elems = tuple(range(n))
        values = {a:rng.randrange(1<<4) for a in subsets(elems,n)}
        for mask in (1,3,5,15):
            f = lambda a: (-1)**((values[a]&mask).bit_count())
            for B in subsets(elems,n):
                for K in range(n+1):
                    z = invert(f,B,K)
                    assert abs(z) <= (1+2*n)**K
                    if K >= len(B):
                        got+=1
                        assert z==f(B)
                    elif abs(z)>1:
                        peak = max(peak,abs(z))
                        off+=1
    # The full parity identity on a valid input does not justify clipping
    # on a failed certificate.
    assert peak>30 and off>0
    print("3. Subset inversion:",got,"valid identities,",off,"off-cap blowups, max",peak)

def greedy(P):
    cols_left = list(range(len(P[0])))
    out = []
    while cols_left:
        piv = rref(cols(P,cols_left))[1]
        if len(piv) < len(P):
            break
        js = [cols_left[j] for j in piv]
        out.append(js)
        cols_left = [j for j in cols_left if j not in js]
    return out,cols_left

def majority(c):
    item,freq = Counter(c).most_common(1)[0]
    assert freq*2>len(c)
    return item
def test_certificates():
    trials=0
    for s,l in product((1,2,3,4),(0,1,2)):
        need = 2*(s+1)*l+1
        n = s*(need+5)
        for _ in range(13):
            # Positive observations with a possibly signed combination.
            xs = list(range(1,n+1))
            rng.shuffle(xs)
            F = [[x**d for x in xs] for d in range(s)]
            alpha = [[rng.randrange(1,9) for d in range(s)] for _ in range(4)]
            alpha.append(([3,-1]+[3]*(s-2)) if s>=3 else [2]*s)
            assert all(min(combine(a,F))>0 for a in alpha)
            W = [row[:] for row in F]+[combine(a,F) for a in alpha]
            for row in W:
                for j in rng.sample(range(n),l):
                    row[j] += rng.randrange(1,10**6)
            P = W[:s]
            minors,left = greedy(P)
            assert len(minors)>=need
            for a,row in zip(alpha,W[s:]):
                out = majority([solve(P,row,mn) for mn in minors[:need]])
                assert tuple(a)==out
                base = combine(out,P)
                e = [v-b for v,b in zip(row,base)]
                assert sum(bool(x) for x in e)<=(s+1)*l
                # Recover all head totals, even with a signed correction.
                for v in ([1]*n,[rng.randint(-10,10) for _ in row]):
                    assert dot(row,v)==dot(out,[dot(p,v) for p in P])+dot(e,v)
                if s==1:
                    assert majority([Q(row[j],P[0][j]) for j in range(4*l+1)])==a[0]
                trials+=1
    # One fewer sampled column permits a tie at rank one.
    for l in (1,2,5):
        A,B = [1]*(4*l),[2]*(4*l)
        for j in range(l):
            A[j] = 2
            B[j+l] = 1
        c=Counter(Q(y,x) for x,y in zip(A,B))
        assert c[1]==c[2]==2*l
    # Even a full-rank positive observed matrix can have a hidden rank-one fit.
    n=17
    W=[[1+(i==j) for j in range(n)] for i in range(n)]
    assert rank(W)==n and all(majority([Q(a,b) for a,b in zip(row[:5],W[0][:5])])==1 for row in W)
    print("4. Robust row certificates, ratios, signed residuals and floor totals:",trials)

def test_rank_drop():
    trials = 0
    # Even with an actual rank s fit, few columns can support the last direction.
    for s,l in product((2,3,4),(1,2)):
        n = (4*s*s+5)*l
        F = [[x**d for x in range(2,n+2)] for d in range(s-1)]+[[1+(j<l) for j in range(n)]]
        F += [combine([rng.randrange(1,5) for _ in range(s)],F) for _ in range(4)]
        W=[row[:] for row in F]
        for row in W:
            for j in rng.sample(range(n),l):
                row[j]+=rng.randint(10,100)
        assert rank(F)==s
        for I in combinations(range(len(F)),s):
            P = [W[i] for i in I]
            M,left=greedy(P)
            assert len(M)<=2*(s+1)*l
            assert rank(cols(P,left))<s
            if rank([F[i] for i in I])<s:
                continue
            good = [j for j in left if all(W[i][j]==F[i][j] for i in I)]
            assert rank(cols(F,good))<s
            assert n-len(good)+l <= (2*s*(s+1)+s+1)*l
            trials+=1
    print("5. Disjoint-minor failure and simultaneous rank drop:",trials)

def test_dual():
    # Exact explicit signed OR witness on 0,1,400,1600,...,400(d-1)^2.
    for d in range(1,39):
        xx=[0,1]+[400*j*j for j in range(1,d)]
        mass=[Q(1,prod(x-y for y in xx if x!=y)) for x in xx]
        mass=[v/mass[0] for v in mass]
        assert all(sum(a*(x**j) for a,x in zip(mass,xx))==0 for j in range(d))
        assert sum(map(abs,mass[2:]))<Q(1,99)
        assert 2*mass[0]-sum(mass)>Q(98,100)*sum(map(abs,mass))
        assert all(abs(mass[j+1])<=Q(2,400*j*j-1) for j in range(1,d))
    # Orthogonal Fourier blocks of the 4x4 selector. GG^T has two equal
    # nonzero eigenvalues 8, so the squared norm relative to J is 1/2.
    G = [[(-1)**(x[i]^w) for i,w in product(range(2),repeat=2)] for x in product(range(2),repeat=2)]
    assert all(sum(r)==0 for r in G+list(zip(*G)))
    gram = [[dot(x,y) for y in G] for x in G]
    assert rank(G)==rank(gram)==2
    assert [[dot(x,y) for y in gram] for x in gram]==[[8*v for v in row] for row in gram]
    H=lambda x: -x*log2(x)-(1-x)*log2(1-x)
    assert H(1/32)+H(1/8)<.75
    print("6. Explicit OR dual: d=1..38, exact cancellation, selector Gram and entropy bounds")

if __name__=="__main__":
    test_tags()
    test_columns()
    test_truncation()
    test_certificates()
    test_rank_drop()
    test_dual()
    print("PASS")

