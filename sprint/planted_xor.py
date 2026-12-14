"""Finite exact tests of planted_xor.md, standard Python only.
The moment inequalities in the proof hold analytically with unspecified
constants. These tests check the identities, sections and exceptional cases.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

rng = Random(6132804)
check = Counter()


def subs(s):
    t = s
    while True:
        yield t
        if t == 0:
            break
        t = (t-1) & s


def component(f, s, fixed=0):
    return sum((-1)**((s^u).bit_count()) * f[u|fixed] for u in subs(s))


def projections(xs, n, m, k, z):
    """Return all posterior densities at z for a uniform subset of lists."""
    acc = [0]*(1<<k)
    for x in xs:
        p = [m * x[a*n:(a+1)*n].count(y) for a,y in enumerate(z)]
        out = [1]
        for val in p:
            out += [v*val for v in out]
        for u,t in enumerate(out):
            acc[u] += t
    return [F(v,len(xs)*n**s.bit_count()) for s,v in enumerate(acc)]


def leaves(left,right,depth,speaker):
    # Public transcript with changing speakers. Split functions may depend
    # on the entire local list, including the other marked groups.
    if depth == 0:
        yield left,right
        return
    x = [left,right][speaker]
    cap = rng.randrange(1,len(x)+1)
    yes = set(rng.sample(x,cap))
    for b in [True,False]:
        sub = [v for v in x if (v in yes)==b]
        if not sub:
            continue
        y,z = (left,sub) if speaker else (sub,right)
        yield from leaves(y,z,depth-1,rng.randrange(2))


def direct(A,B,n,m,k):
    # No projections: sum the density of each left/right input pair for
    # every choice of planted groups, averaging over every marking.
    res = [0]*(1<<k)
    for a in A:
        for c in B:
            rho = [1]
            for j in range(k):
                ix = range(j*n,j*n+n)
                v = m*sum(a[i]==c[r] for i in ix for r in ix)
                rho += [w*v for w in rho]
            for u,val in enumerate(rho):
                res[u] += val
    return [F(x,len(A)*len(B)*n**(2*s.bit_count())) for s,x in enumerate(res)]


def protocols():
    for n,m,k in [(2,3,1),(1,3,3),(2,2,3),(2,3,2),(1,2,5),(1,4,3)]:
        space = list(product(range(m),repeat=n*k))
        s = (1<<k)-1
        for rep in range(4):
            totals = [F(0)]*(1<<k)
            pos = neg = 0
            for A,B in leaves(space,space,2+rep,rep%2):
                check['adaptive rectangles'] += 1
                probs = direct(A,B,n,m,k)
                agree = [F(0)]*(1<<k)
                prob = F(len(A)*len(B),len(space)**2)
                for z in product(range(m),repeat=k):
                    a,c = [projections(X,n,m,k,z) for X in [A,B]]
                    for u in range(1<<k):
                        agree[u] += component(a,u)*component(c,u)/m**k
                    # Independent verification of the expansion into
                    # sections with an arbitrary set of fixed marks.
                    for f in [a,c]:
                        J = rng.randrange(1<<k)
                        alt = sum((-1)**((J^I).bit_count())*component(f,s^J,I) for I in subs(J))
                        assert alt==component(f,s)
                        check['section expansions'] += 1
                for u,q in enumerate(agree):
                    assert q==component(probs,u)
                    totals[u] += q*prob
                    check['planted likelihood identities'] += 1
                if agree[s]>0:pos+=agree[s]*prob
                else:neg-=agree[s]*prob
            assert totals==[1]+[0]*s
            assert pos==neg
            check['zero-mean signed decompositions'] += 1


def dense_examples():
    # For large m, use concentrated posteriors with correlated spikes.
    # The projections below come from an actual empirical list ensemble.
    for k,m,n in [(2,127,2),(3,151,2),(4,251,1),(5,269,1)]:
        S=(1<<k)-1
        b=4*k
        for rep in range(31):
            x=[rng.randrange(m) for j in range(k)]
            y=[rng.randrange(m) for j in range(k)]
            records=[]
            for labels in [x,y]:
                z=[a if rng.randrange(3) else c for a,c in zip(x,labels)]
                data=[tuple(a for a in labels for _ in range(n))]
                if rep%3==0:
                    data.append(tuple(a for a in y for _ in range(n)))
                a=projections(data,n,m,k,z)
                def best(ss):
                    return max(ss,key=lambda t:(a[t]/b**t.bit_count(),t))
                U=best(subs(S))
                records.append(U)
                assert a[U]>=1 and component(a,U)*2>=a[U]
                for W in subs(U):
                    if W==U:continue
                    R=best(t for t in subs(U) if t|W!=U)
                    V=R|W
                    assert a[R]>=1 and best(subs(R))==R
                    assert (U^V).bit_count()+(R&~W).bit_count()==(U^W).bit_count()
                    assert all(a[V|j]<=b**k*a[R] for j in subs(U^V) if j!=U^V)
                    assert 2*component(a,U^V,V)>=a[U]>=a[R]
                    check['dominant projection descent']+=1
                if U==S:
                    check['simultaneous large coordinates']+=1
            if records[0]!=records[1]:
                check['different maximizing subsets']+=1
        # A negative high-order projection despite high marginal
        # densities. Failing to distinguish proper sets breaks the proof.
        f=[1]*(1<<k)
        for u in range(1<<k):
            f[u]=F(m**u.bit_count(),k)*sum((1<<i)&u==0 for i in range(k))
        assert f[S]==0 and component(f,S)<-1
        check['negative spikes from lower projections']+=1


def empirical():
    # Enumerate a full empirical product, compare every centered term
    # against the product-of-differences formula in the moment proof.
    for n,m,k in [(2,2,3),(2,3,2),(1,3,4)]:
        S=(1<<k)-1
        phi={z:rng.randrange(-5,6) for z in product(range(m),repeat=k)}
        samples=list(product(range(m),repeat=n*k))
        for rep in range(5):
            X=rng.sample(samples,rng.randrange(1,len(samples)+1))
            # Includes sections of non-unit mass.
            factor=F(rng.randint(1,13),7)
            lhs=F(0)
            for z,v in phi.items():
                f=projections(X,n,m,k,z)
                lhs+=factor*component(f,S)*v/m**k
            rhs=F(0)
            for x in X:
                for z,v in phi.items():
                    rhs+=factor*v*prod(F(x[i*n:(i+1)*n].count(t),n)-F(1,m)
                                      for i,t in enumerate(z))/len(X)
            assert lhs==rhs
            check['centered empirical averages']+=1


def tasks():
    for k in range(1,9):
        values=[int(s!=0) for s in range(1<<k)]
        counts=[s.bit_count() for s in range(1<<k)]
        coeff=[component(values,s) for s in range(1<<k)]
        assert abs(coeff[-1])==1
        if k>1:assert component(counts,(1<<k)-1)==0
        for j in range(k+1):
            val=sum(F(comb(j,u.bit_count()),comb(k,u.bit_count()))*coef
                    for u,coef in enumerate(coeff))
            assert val==int(j>0)
            check['symmetric interpolation']+=1
        for n in [1,2,5,16]:
            N=2*k*n+1
            M=N**4
            a=rng.randrange(1,M)
            while 3*a%M==0:a=rng.randrange(1,M)
            A=rng.choices(range(M),k=n*k)
            B=rng.choices(range(M),k=n*k)
            for s in range(1<<k):
                c=B.copy()
                for j in range(k):
                    if s>>j&1:
                        c[n*j+rng.randrange(n)]=A[n*j+rng.randrange(n)]
                raw=[a]+A+[(-a-y)%M for y in c]
                assert len(raw)==N
                if s:
                    assert any((a+x+y)%M==0 for x in raw[1:n*k+1] for y in raw[n*k+1:])
                check['quartic embeddings']+=1



def alternating_pool():
    # Enumerate individual small one-pool likelihoods for two input lists.
    # An ordered partition is represented by a permutation; leftovers are last.
    from itertools import permutations
    for m,k,j in [(3,2,0),(4,2,0),(4,2,1),(4,3,0),(4,3,1),(5,2,1),(5,4,1)]:
        n=(m-j)//k
        # The first j planted positions are held fixed on the two sides.
        rows=list(range(j,m))
        ords=list(permutations(rows))
        for _ in range(4):
            A,B=[[rng.randrange(5) for x in range(m)] for side in range(2)]
            B[:j]=A[:j]
            def likelihood(u):
                l=list(permutations(rows,u))
                return F(5**u*sum(all(A[x]==B[y] for x,y in zip(a,b))
                                  for a in l for b in l),len(l)**2)
            expected=sum((-1)**(k-u)*comb(k,u)*likelihood(u) for u in range(k+1))
            actual=sum(prod(5*sum(A[x]==B[y] for x in a[r*n:(r+1)*n]
                                      for y in b[r*n:(r+1)*n])-n*n
                                for r in range(k)) for a in ords for b in ords)
            assert F(actual,len(ords)**2*n**(2*k))==expected
            check['one-pool signed likelihoods']+=1
    for k in range(1,13):
        q=[rng.randrange(-30,31) for _ in range(4*k+3)]
        diffs=[q]
        for i in range(k):
            row=diffs[-1]
            diffs.append([b-a for a,b in zip(row,row[1:])])
        for j in range(len(q)):
            P=sum(comb(j,l)*diffs[l][0] for l in range(k))
            R=sum(comb(j-1-u,k-1)*diffs[k][u] for u in range(j-k+1))
            assert q[j]==P+R
            assert abs(R)<=comb(j,k)*max(map(abs,diffs[k]))
            check['discrete Taylor identities']+=1
        C=1<<k
        r=1000*C*k*k
        assert F(4*k*k*C,r-k*k)<1
        check['signed margin derivative bounds']+=1


def factorial_budget():
    from math import factorial as f
    # Directly expand the ratios in both induction steps, omitting the
    # common d-power. Compare to the closed form, without floating point.
    for k in [1,2,3,6,10,19,28]:
        b=4*k
        A=100
        C1=8*A
        F0=4*C1
        L=1000*max(F0,A)*b
        def budget(w,j,l):
            return L**w*f(w)*F0**(j+l)*f(j)*f(l)
        for j in range(1,k+1):
            for l in range(min(j,k-j)+1):
                for w in range(k-j-l+1):
                    x=sum(comb(w,a)*b**a*budget(w-a,0,l+a) for a in range(w+1))*C1**j*f(j)
                    y=F(C1,F0)**j*sum(comb(l+a,a)*F(b*F0,L)**a for a in range(w+1))
                    assert F(x,budget(w,j,l))==y<=1
                    check['unequal factorial recurrences']+=1
        for s in range(1,k+1):
            x=0
            for j in range(s+1):
                for l in range(s-j+1):
                    for z in range(s-j-l+1):
                        w=s-j-l-z
                        if w==s:continue
                        pairs=comb(s,w)*comb(s-w,j)*comb(s-w-j,l)
                        # 4 is a strict upper bound for twice exp(1/2).
                        term=4*A**z*b**(2*s-2*w-j-l-z)*budget(w,j,l)*pairs
                        assert F(term,budget(s,0,0))==4*F(F0*b,L)**(j+l)*F(A*b,L)**z/f(z)
                        x+=term
                        check['diagonal factorial cancellations']+=1
            assert 16*x<=budget(s,0,0)
            assert 2*((b+1)**s-b**s)<b**s
            check['weighted diagonal inductions']+=1


if __name__=='__main__':
    factorial_budget()
    alternating_pool()
    protocols()
    empirical()
    dense_examples()
    tasks()
    assert check['different maximizing subsets'] and check['simultaneous large coordinates']
    for key in sorted(check):print(key,check[key])
    print('PASS')
