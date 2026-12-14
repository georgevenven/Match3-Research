#!/usr/bin/env python3
"""Exact finite checks for products.md, over prime fields including F_2."""
from itertools import product,combinations
from random import Random
from fractions import Fraction as Q

rnd=Random(634713)

def basis(vectors,p):
    rows={}
    for vec in vectors:
        x=list(vec)
        for i in range(len(x)):
            x[i]=v=x[i]%p
            if not v:
                continue
            if i in rows:
                x=[(a-v*b)%p for a,b in zip(x,rows[i])]
            else:
                inv=pow(v,-1,p)
                rows[i]=tuple((a*inv)%p for a in x)
                break
    return list(rows.values())

def rank(vectors,p):
    return len(basis(vectors,p))

def mult(A,B,p):
    return basis((tuple(a*b%p for a,b in zip(x,y)) for x in A for y in B),p)

def restrict(A,I,p):
    return basis((tuple(r[j] for j in I) for r in A),p)

def subspaces(W,p):
    # All nonzero subspaces for dim W <= 3. Row-reduced coordinate bases.
    m=len(W)
    for k in range(1,m+1):
        for pivots in combinations(range(m),k):
            free=[(r,c) for r,i in enumerate(pivots) for c in range(i+1,m) if c not in pivots]
            for vals in product(range(p),repeat=len(free)):
                rows=[[int(i==j) for j in range(m)] for i in pivots]
                for (r,c),v in zip(free,vals):
                    rows[r][c]=v
                yield [tuple(sum(c*z for c,z in zip(coeff,col))%p for col in zip(*W)) for coeff in rows]

def find_small(A,B,W,p,alpha,beta):
    def growth(X):
        return Q(alpha*len(mult(A,X,p))+beta*len(mult(B,X,p)),len(X))
    X=min(subspaces(W,p),key=growth)
    return X,growth(X)

def test_petridis():
    trials=0
    for p in [2,3,5]:
        for n in [4,6,9]:
            def sample(k):
                return basis([tuple(rnd.randrange(p) if rnd.randrange(4) else 0
                                    for _ in range(n)) for i in range(k)],p)
            for it in range(18):
                W=sample(3)
                if not W: continue
                A,B=sample(2),sample(3)
                a,b=rnd.randrange(1,8),rnd.randrange(1,8)
                X,rho=find_small(A,B,W,p,a,b)
                E=[j for j in range(n) if any(x[j] for x in X)]
                AB=mult(A,B,p)
                assert len(restrict(AB,E,p))<=len(mult(AB,X,p))
                assert len(mult(AB,X,p))*a*b<=rho*rho*len(X)
                for C in [A,B,X,W,sample(4),[(1,)*n],[]]:
                    CX=mult(C,X,p)
                    assert a*len(mult(A,CX,p))+b*len(mult(B,CX,p))<=rho*len(CX)
                    trials+=1
    # Over F_2 the union of supports need not be attained by one element.
    X=[(1,1,0),(1,0,1)]
    assert all(sum((i*a+j*b)%2 for a,b in zip(*X))<3 for i,j in product(range(2),repeat=2))
    assert len(mult(X,X,2))==3
    print(f"1. Minimal growth with zero divisors, weighted inequality and support: {trials} checks")

def test_peel():
    tests=0
    for p,g in [(2,3),(3,3),(5,2)]:
        T=list(product(range(g),repeat=2))
        W=[tuple(int(j==a) for a,b in T) for j in range(g)]
        for _ in range(18):
            A=[tuple(rnd.randrange(p) for t in T) for _ in range(g)]
            B=[tuple(rnd.randrange(p) for t in T) for _ in range(g)]
            d1=max(1,len(mult(A,W,p)))
            d2=max(1,len(mult(B,W,p)))
            left=list(range(g*g))
            total=0
            while 4*len(left)>=g*g:
                a,b,w=(restrict(V,left,p) for V in [A,B,W])
                assert len(w)*g>=len(left)
                X,rho=find_small(a,b,w,p,d2,d1)
                E=[j for j in range(len(left)) if any(x[j] for x in X)]
                assert E and rho<=Q(2*d1*d2,len(w))
                assert len(restrict(mult(a,b,p),E,p))*len(w)**2<=4*d1*d2*len(X)
                total+=len(X)
                left=[v for j,v in enumerate(left) if j not in E]
                assert len(restrict(W,left,p))<=len(w)-len(X)
                tests+=1
            used=[i for i in range(g*g) if i not in left]
            assert total<=g and len(restrict(mult(A,B,p),used,p))*g<=64*d1*d2
    print(f"2. Peeling, including restriction-rank losses: {tests} steps")

def test_tags():
    cases=0
    for g in [2,3,4]:
        N,H=6*g+1,3*g*g
        M=N**4
        A=[2*H+3*x+i for x in range(g) for i in range(3)]
        B=[8*H+3*g*y+2-j for y in range(g) for j in range(3)]
        for a,b in product(range(g),repeat=2):
            t=(-10*H-3*a-3*g*b-2)%M
            for x,y in product([None]+list(range(3*g)),repeat=2):
                rows=[t,30*H]
                if x is not None: rows.append(A[x])
                if y is not None: rows.append(B[y])
                yes=(x is not None and y is not None and x//3==a and y//3==b and x%3==y%3)
                hits=[(v,w) for v in rows for w in rows if (v+w+t)%M==0]
                assert bool(hits)==yes and all(len({t,v,w})==3 for v,w in hits)
                cases+=1
    print(f"3. Singletons and empty-set differences under both index rules: {cases} cases")

def test_structure():
    checks=0
    for p in [2,3,17]:
        for g in [2,3,4]:
            cells=list(product(range(g),repeat=2))
            delta=lambda i: tuple(int(i==j) for j in range(g))
            # Two indices with permuted outer coordinates.
            corr=[]
            for a,b in cells:
                u=delta(a)+delta(b)
                v=delta(b)+delta(a)
                ep=[int((i==a and j==b) or (i==g+b and j==g+a))
                    for i,j in product(range(2*g),repeat=2)]
                vec=[(z-v[j]*u[i])%p for z,(i,j) in zip(ep,product(range(2*g),repeat=2))]
                corr.append(vec)
            assert rank(corr,p)==2*g-1
            # Every diagonal has joint full evaluation rank after deleting <=3D points.
            # Three rank-one factors give a zero shared space if allowed *per point*.
            for t,(a,b) in enumerate(cells):
                assert rank([tuple(int(x==a and y==b and i==j) for y,j in product(range(g),range(3)))
                             for x,i in product(range(g),range(3))],p)==3
            for _ in range(8):
                D=1
                Z=[tuple(rnd.randrange(p) for t in cells) for i in range(D)]
                common=set(range(g*g))
                for j in range(3):
                    w=[tuple((int(i==t)*rnd.randrange(1,p)-Z[0][t]*v)%p for t in range(g*g))
                       for i,v in enumerate([rnd.randrange(p) for t in cells])]
                    chosen=[]
                    for i,row in enumerate(zip(*w)):
                        if rank(chosen+[row],p)>len(chosen): chosen.append(row)
                        else: common.discard(i)
                    assert len(chosen)>=g*g-D
                assert len(common)>=g*g-3*D
                checks+=1
    print(f"4. Three diagonal evaluations and the two-index construction: {checks} examples")

if __name__=="__main__":
    test_petridis()
    test_peel()
    test_tags()
    test_structure()
    print("PASS")

