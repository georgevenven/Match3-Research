#!/usr/bin/env python3
"""Exact finite checks of approximate.md. All arithmetic is integral or rational."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

rng = Random(0x43BA)
def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

def det(a):
    a = [list(map(F,row)) for row in a]
    d = F(1)
    for k in range(len(a)):
        j = next((i for i in range(k,len(a)) if a[i][k]),None)
        if j is None:
            return F(0)
        if j != k:
            a[j],a[k] = a[k],a[j]
            d = -d
        d *= a[k][k]
        for i in range(k+1,len(a)):
            if a[i][k]:
                t = a[i][k]/a[k][k]
                for col in range(k+1,len(a)):
                    a[i][col] -= t*a[k][col]
    return d

def gram(rows):
    return [[dot(u,v) for v in rows] for u in rows]

def proj(cols, J):
    # Orthogonal projection by Cramer's rule, including ill-conditioned cases.
    selected = [cols[j] for j in J]
    G = gram(selected)
    d = det(G)
    if not d:
        return None
    D = []
    for x in cols:
        w = [dot(v,x) for v in selected]
        coeffs = [det([w if j==i else row for j,row in enumerate(G)])/d for i in range(len(J))]
        D.append([dot(coeffs,v) for v in zip(*selected)])
    return D

def dist_sq(v, w):
    return sum((x-y)**2 for x,y in zip(v,w))

def matrix_tests():
    counts = [0,0,0,0]
    for case in range(24):
        r = 1+(case % 8 == 0)
        s = 4*r
        m,n = s+(case%3),s+1
        q = 4
        order = 10**(25 if case%5==0 else 0)
        u = [[rng.randint(-4,4)*order for _ in range(r)] for _ in range(m)]
        v = [[rng.randint(-5,5) for _ in range(r)] for _ in range(n)]
        A = [[dot(ui,vj) for vj in v] for ui in u]
        B = [[dot(ui,vj) for vj in v for _ in range(q)] for ui in u]
        # The fit need not be clone-symmetric. Exceptions in different rows
        # sometimes concentrate on a single class or hit its different copies.
        if case%2==0:
            for i in range(m):
                B[i][0] += u[i][0]*10**18
        bad = [{0 if case%2==0 else i%q} for i in range(m)]
        if case%7:
            for i in range(m):
                for j in range(n):
                    A[i][j]+=F(rng.randrange(-5,6),10**(1+i%4))
        e = [sum(F((A[i][k//q]-B[i][k])**2,q)
                 for k in range(n*q) if k not in bad[i]) for i in range(m)]
        cols = list(zip(*A))
        vs = F(0)
        for T in combinations(range(m),s):
            g = det(gram([A[i] for i in T]))
            rhs = sum(e[j]*det(gram([A[i] for i in T if i!=j])) for j in T)
            assert 0<=s*g<=32*rhs
            vs += g
            counts[0] += 1
            counts[1] += (g==0)
        den = total = 0
        minerr = None
        for J in combinations(range(n),s-1):
            d = det(gram([cols[j] for j in J]))
            if not d:
                continue
            den += d
            err = sum(det(gram([cols[j] for j in J+(i,)])) for i in range(n) if i not in J)
            total += err
            minerr = min(err/d, minerr) if minerr is not None else err/d
            if counts[2]<40 and r==1:
                D = proj(cols,J)
                assert err == d*sum(dist_sq(x,y) for x,y in zip(cols,D))
                counts[2]+=1
        assert total == s*vs and total<=32*sum(e)*den
        if den:
            assert minerr<=32*sum(e)
        else:
            assert not vs
        counts[3] += 1
    # If exceptions may eat an entire class in each row, (1) need not hold.
    ident = [[int(i==j) for j in range(5)] for i in range(5)]
    assert det(ident)==1 and all(sum(row)==1 for row in ident)
    print("1. Weighted minors, singular minors, projection identities, matrices:",*counts)

def sample_tests():
    total = 0
    for n in range(3,7):
        for l in range(1,4):
            cols = [[rng.randint(-20,20) for i in range(5)] for j in range(n)]
            D = proj(cols,(0,1))
            r = [[F(x-y) for x,y in zip(c,d)] for c,d in zip(cols,D)]
            var = sum(dot(c,c) for c in r)
            bias = list(map(sum,zip(*r)))
            risk = 0
            for js in product(range(n),repeat=l):
                err = [F(n,l)*sum(r[j][i] for j in js)-bias[i] for i in range(5)]
                risk+=dot(err,err)
                total+=1
            assert risk == n**l*F(n*var-dot(bias,bias),l)
            assert risk <= n**l*F(n*var,l)
    print("2. Exact variance over all samples with replacement:",total)

def rank_mod(A,p):
    a = [list(r) for r in A]
    rr = 0
    for j in range(len(a[0])):
        idx = next((i for i in range(rr,len(a)) if a[i][j]%p),None)
        if idx is None:
            continue
        a[idx],a[rr] = a[rr],a[idx]
        t = pow(a[rr][j],-1,p)
        for i in range(rr+1,len(a)):
            e = (a[i][j]*t)%p
            a[i] = [(x-e*y)%p for x,y in zip(a[i],a[rr])]
        rr+=1
    return rr

def mod_tests():
    primes = [2,3,5,7,11,13]
    count = 0
    for n in range(1,9):
        for _ in range(45):
            A = [[rng.randint(-25,25) for _ in range(n)] for _ in range(n)]
            d = abs(det(A))
            if not d:
                continue
            fac = prod(p**(n-rank_mod(A,p)) for p in primes)
            assert d%fac==0 and fac**2 <= d**2 <= (n*25**2)**n
            count+=1
    for d in range(1,6):
        m = 1<<d
        A = [[(x&y).bit_count()&1 for y in range(m)] for x in range(m)]
        assert rank_mod(A,2)==d and rank_mod(A,101)==m-1
    print("3. Determinant divisibility and Walsh rank separation:",count,5)

def crt(v,ps):
    M = prod(ps)
    return sum((v%p)*(M//p)*pow(M//p,-1,p) for p in ps)%M

def recover(pred,res,M):
    return res+M*((pred-res+F(M,2))//M)

def tick_tests():
    cases = 0
    for q in [1,2,3,4,5,6,10,30]:
        for l in range(3,9):
            S = 2**l
            for _ in range(22):
                ps = [2,3,5]
                M = prod(ps)
                n = rng.randrange(1,10)
                E = [rng.randint(0,S) for _ in range(n)]
                pub = [rng.randint(0,S) for _ in range(2)]
                if _==0:
                    E,pub=[0]*n,[0,0]
                V = [F(rng.randint(-3*S,3*S),S) for _ in range(n)]
                def obtain(x):
                    # Strictly less than half a modulus of signed additive error.
                    bias = F(rng.randint(-M*50+1,M*50-1),100)
                    return recover(x+bias,crt(x,ps),M)
                D = q*obtain(sum(E))+sum(pub)
                assert D == sum(E*q+pub)
                P = [((S*e//D if D else 0)*v)//1 for e,v in zip(E,V)]
                recovered = q*obtain(sum(P))
                assert recovered == sum(((S*e//D if D else 0)*v)//1 for e,v in zip(E*q,V*q))
                cases+=1
    # One repeated sum loses its residue, an incorrect denominator changes P,
    # and half a modulus is too much error at a tie.
    assert crt(0,[2,3])==crt(6,[2,3]) and crt(1,[2,3])!=crt(0,[2,3])
    assert 16*3//8!=16*3//9 and recover(F(3),0,6)!=0
    print("4. Two-stage ticks, negative products, zero denominators and CRT:",cases)

def mean_tests():
    cases = 0
    for m in range(1,9):
        for n in range(-18,19):
            for e in [F(-1,4),F(-1,9),F(0),F(1,10),F(1,4)]:
                for delta in [F(-1,4),F(0),F(1,4)]:
                    # Grid step 1, actual tie at n or level n+1/2.
                    mu = n+F((m%2),2)
                    tau=F(1,6)
                    new=mu + tau*e/(1+delta)
                    assert (new+tau)//1==mu//1
                    cases += 1
    assert (F(1)-F(1,10**28))//1==0
    assert (F(1)-F(1,10**28)+F(1,6))//1==1
    print("5. Shifted grid means, exact ties, unsafe near-upper cuts:",cases)

if __name__=="__main__":
    matrix_tests()
    sample_tests()
    mod_tests()
    tick_tests()
    mean_tests()
    print("PASS")

