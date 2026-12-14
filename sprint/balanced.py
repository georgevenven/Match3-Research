"""Finite tests of balanced.md, including failure modes.
All decision checks below use integers or fractions.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

R = Random(927773)
tests = Counter()


def balanced_signs(L):
    for pos in combinations(range(L), L//2):
        yield tuple(1 if l in pos else -1 for l in range(L))


def moments():
    for L in range(2, 13, 2):
        vecs = list(balanced_signs(L))
        for _ in range(16):
            g = [R.choice((1, 2, 1, -1, 10**12)) for l in range(L)]
            z = [sum(x*y for x,y in zip(g,v)) for v in vecs]
            d2 = sum(x*x for x in g)-F(sum(g)**2, L)
            assert sum(z) == 0
            assert sum(x*x for x in z) == len(z)*d2*L/(L-1)
            assert sum(x**4 for x in z) <= len(z)*12*d2**2
            assert 64*sum(4*x*x >= d2 for x in z) >= 3*len(z)
            tests['balanced signs'] += len(z)


def tails():
    for n in range(1, 9):
        for s in combinations(range(2*n),n):
            # Use a finite cutoff of two for the removal logic. We do not
            # assume the prefix estimate for a permutation that fails it.
            merged = [i in s for i in range(2*n)]
            good = all(4*sum(row[:k]) >= k for row in (merged, merged[::-1])
                       for k in range(2,2*n+1))
            if not good:
                continue
            for cut in (-1,0,1,2,4,10,99):
                for entries in ([i//3 for i in range(2*n)],
                                [(-10**6 if i == 0 else 5) for i in range(2*n)]):
                    public = [x for x,b in zip(entries,merged) if b]
                    aux = [x for x,b in zip(entries,merged) if not b][2:-2]
                    assert sum((x-cut)**2 for x in aux)<=3*sum((x-cut)**2 for x in public)
                    tests['tied reference tails'] += 1
    # A hidden large coordinate outside the reference range can dominate.
    assert sum(x*x for x in [10**12]) > 3*sum(x*x for x in [1]*100)
    tests['outlier controls'] += 1


def choose_lists():
    # Use the same large quartic modulus construction as the proof.
    n = 2200
    L = 2*n
    b = 10**6
    N = 2*n+1+b*L+33
    M = N**4
    t = R.randrange(M)
    U = [R.randrange(M) for _ in range(L)]
    a,b0,a1 = [[R.randrange(M) for _ in range(L)] for _ in range(3)]
    lists = [a,a1,b0,[(-t-v) % M for v in a1]]
    symbols = set(U+[t]+sum(lists, []))
    assert len(symbols) == 5*L+1
    hits = {v for v in symbols if (-v-t) % M in symbols}
    assert hits == set(a1+lists[3])
    tables = (lambda y:y%23,lambda y:(y>>13)%7-4,
              lambda y:(10**12 if y == a1[-1] else 0),
              lambda y: RANK[y])
    RANK = {y:j for j,y in enumerate(sorted(symbols))}
    banned = set()
    cutoff = 60
    for fn in tables:
        assert min(map(fn,U)) <= fn(t) <= max(map(fn,U))
        for seq in lists:
            coins = [R.random() for _ in seq]
            m = [(fn(u),R.random(),True) for u in U]+[(fn(x),c,False) for x,c in zip(seq,coins)]
            ordered = [b for _,_,b in sorted(m)]
            for order in (ordered,ordered[::-1]):
                refs = 0
                for k,j in enumerate(order,1):
                    refs += j
                    if k>=cutoff:
                        assert refs*4 >= k
            # Remove all extremes tied at the cutoff only through the finite
            # sorted positions. Strict tails above a tie contain the whole tie.
            idx = sorted(range(L), key=lambda i:(fn(seq[i]),coins[i]))
            banned.update(idx[:cutoff]+idx[-cutoff:])
    assert L-1 in banned and len(banned) <= n
    keep = [i for i in range(L) if i not in banned][:n]
    P = [[arr[i] for i in keep] for arr in lists]
    for fn in tables:
        for theta in (-1,0,1,10,10**9):
            S = sum((fn(y)-theta)**2 for y in U)
            assert (fn(t)-theta)**2 <= S
            assert sum((fn(y)-theta)**2 for arr in P for y in arr) <= 12*S
            tests['simultaneous quartic bounds'] += 1
    assert set(P[1]+P[3]) <= hits
    tests['deleted index pairs'] += len(banned)
    return n,N,t,U,P,tables


def execute():
    n,N,t,U,P,tables = choose_lists()
    L = len(U)
    b,e = divmod(N-2*n-1,L)
    J = 12
    B = b//(2*J)
    m = [b+(i<e) for i in range(L)]
    faces = []
    for _ in range(J):
        eps = [1,-1]*(L//2)
        R.shuffle(eps)
        z = R.randint(0,B)
        faces.append(eps)
        m = [y+x*z for x,y in zip(eps,m)]
    assert sum(m) == N-2*n-1 and all(b <= 2*x <= 4*b for x in m)
    A = 7
    for step in range(5):
        x = [R.randrange(2) for _ in range(n)]
        y = [(1-u)*R.randrange(2) for u in x]
        if step % 2:
            x[0] = y[0] = 1
        pi = list(range(n))
        R.shuffle(pi)
        current = [P[x[i]][j] for j,i in enumerate(pi)]+[P[2+y[i]][j] for j,i in enumerate(pi)]
        live = set(current+U+[t])
        assert any((-t-z) % N**4 in live for z in live) == bool(step%2)
        candidates = [t,U[0],U[1],P[0][-1],P[1][2],P[3][3]]
        for q,fn,theta in product(candidates,tables,(-1,0,1,5,10,11,10**10)):
            def g(z):
                # Weight in [1, A], so normalized contributions are g/A.
                return (A if q == t else 1+((q^z)%A))*(fn(z)-theta)
            S2 = sum((fn(z)-theta)**2 for z in U)
            gu = [g(z) for z in U]
            top = sum(gu)
            dev2 = sum(v*v for v in gu)-F(top**2,L)
            P0 = g(t)+sum(F((n-u)*sum(map(g,P[j]))+u*sum(map(g,P[j+1])),n)
                          for j,u in ((0,sum(x)),(2,sum(y))))
            actual = g(t)+sum(map(g,current))
            base = sum(v*copies for v,copies in zip(gu,m))
            assert P0**2 <= 100*n*S2*A*A
            radius2 = 100**2*((2*N).bit_length())*S2*A*A
            assert (actual-P0)**2 <= radius2
            if S2 == 0:
                assert P0 == actual == base == 0
                tests['exact zero ties'] += 1
            elif 256*dev2 < S2:
                assert 4*base*base > b*b*L*S2
                assert (P0+base)**2 > radius2
                tests['nearly constant directions'] += 1
            else:
                for eps in faces:
                    slope = sum(x*y for x,y in zip(eps,gu))
                    if 4*slope*slope >= dev2:
                        assert 32**2*slope*slope >= S2
                        tests['working directions'] += 1
                        break
                else:
                    tests['missed directions'] += 1
            if (P0+base)**2 > radius2:
                assert (P0+base > 0) == (actual+base > 0)
                tests['signs fixed'] += 1
            else:
                assert (base+actual > 0) == (base+g(t)+sum(map(g,current[:n])) > -sum(map(g,current[n:])))
                tests['exact comparisons'] += 1


def near_cut():
    # A threshold exactly between the predicted and actual signs needs
    # repair even in the absence of any tie in the predicted value.
    for L in (8,16,64):
        g = [-1,1]*(L//2)
        for k in range(1,L//2):
            m = [10000]*(L-2)+[10000-k,10000+k]
            effect = sum(x*y for x,y in zip(g,m))
            assert effect == 2*k
            # L private slots. Half have a change of -2, half have
            # a change of 0. Each side uses L/2 ones. All endpoints
            # lie in [-1,1], hence the second-moment bound holds.
            data = [-2*j for j in range(L//2+1)]
            pred = -L//2
            assert abs(pred+effect)**2 <= 100**2*20*sum(t*t for t in g)
            got = [effect+x > 0 for x in data]
            assert not all(got) and any(got)
            tests['necessary repairs'] += 1


def permutation():
    for n in range(1,10):
        for w in range(n+1):
            p = F(w,n)
            assert (n+1)*comb(n,w)*p**w*(1-p)**(n-w)>=1
            coeff = [R.choice([-3,1,1,4,100]) for _ in range(n)]
            actual = [sum(coeff[j] for j in z) for z in combinations(range(n),w)]
            assert F(sum(actual),len(actual)) == p*sum(coeff)
            tests['fixed-weight predictions'] += 1


if __name__ == '__main__':
    moments()
    tails()
    permutation()
    near_cut()
    execute()
    for k in sorted(tests):
        print(k,tests[k])
    print("PASS")
