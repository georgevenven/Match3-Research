"""Finite checks for scalar_depth.md. Only Python's standard library.

The pure exponential tests take integer node lists and use base 2 so that all
entries and inverse ratios are exact rational numbers. The cancellation and
encoder tests use independent reductions, including a rank-one filler trap.
These checks are evidence about the finite steps, not an asymptotic proof.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from random import Random

stats = Counter()
rng = Random(3812915)


def transpose(a):
    return list(zip(*a))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def mul(a,b):
    return [[dot(x,y) for y in transpose(b)] for x in a]


def inverse_and_det(m):
    n = len(m)
    a = [[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(m)]
    d = 1
    for j in range(n):
        if not a[j][j]:
            t = next((i for i in range(j+1,n) if a[i][j]),None)
            if t is None:
                return None, F(0)
            a[j],a[t]=a[t],a[j]
            d=-d
        diag=a[j][j]
        d*=diag
        a[j] = [v/diag for v in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                scale=a[i][j]
                a[i]=[x-scale*y for x,y in zip(a[i],a[j])]
    return [r[n:] for r in a],d


def kernel(x,y):
    return [[F(2)**(i*j) for j in y] for i in x]


def minor(m,i,j):
    return [[a for j1,a in enumerate(row) if j1!=j]
            for i1,row in enumerate(m) if i1!=i]


def positive2(m):
    n=len(m)
    return (all(z>0 for row in m for z in row)
            and all(m[i][j]*m[i+1][j+1]>m[i][j+1]*m[i+1][j]
                    for i in range(n-1) for j in range(n-1)))


def exponentials():
    for n in range(1,8):
        for trial in range(14):
            xx,yy=[sorted(rng.sample(range(-12,14),n)) for _ in range(2)]
            m=kernel(xx,yy)
            inv,d=inverse_and_det(m)
            assert inv and d>0 and positive2(m)
            abs_inv=[[abs(v) for v in row] for row in inv]
            mat=mul(abs_inv,m)
            assert positive2(abs_inv) and positive2(mat)
            diag=max(mat[i][i] for i in range(n))
            for i,j in product(range(n),repeat=2):
                co=inverse_and_det(minor(m,i,j))[1]
                assert co>0 and abs_inv[j][i]*d==co
                assert abs_inv[j][i]*m[i][j]<=diag
                stats['complementary minors']+=1
            # Near-total cancellation on n-1 rows by solving exactly.
            for t in range(n):
                c=[r[t] for r in inv]
                ratios=[abs(dot(row,c))/max(abs(a*b) for a,b in zip(row,c))
                        for row in m]
                assert sum(z!=0 for z in ratios)==1
                assert max(ratios)*diag*n>=1
                stats['interpolation cancellations']+=1
            for _ in range(8):
                c=[F(rng.randint(-9,9),rng.randint(1,9)) for j in range(n)]
                if not any(c):
                    continue
                ratios=[abs(dot(row,c))/max(abs(a*b) for a,b in zip(row,c))
                        for row in m]
                assert max(ratios)*diag*n>=1
                stats['relative bounds']+=1


def pick(rows,h):
    a=Counter(v for x,v in rows)
    if max(a.values())>=h:
        cut=max(a,key=a.get)
        return [e for e in rows if e[1]==cut][:h], []
    lo=min(range(len(rows)-h+1),key=lambda i:rows[i+h-1][0]-rows[i][0])
    group=rows[lo:lo+h]
    width=group[-1][0]-group[0][0]
    used={v for x,v in group}
    rest=[]
    for p in rows:
        if p[1] in used or (rest and p[0]-rest[-1][0]<=width):
            continue
        rest.append(p)
        if len(rest)==h:
            break
    assert len(rest)==h
    assert len({x+y for x,v in group for y,w in rest})==h*h
    assert not used.intersection(w for y,w in rest)
    return group,rest


def signed():
    for h in range(2,12):
        for trial in range(30):
            q=sorted(rng.sample(range(1,6*h*h+1),4*h*h+1))
            rng.shuffle(q)
            rows=sorted((x,i//(h-1) if trial%2 else i//h) for i,x in enumerate(q))
            a,b=pick(rows,h)
            assert len(a)==h
            assert bool(b)==bool(trial%2)
            stats['cut and spacing choices']+=1
    for h in [2,3]:
        q=list(range(1,h+1))
        u=[3*h+j*(h+1) for j in range(h)]
        x=list(range(h))
        y=list(range(-h,0))
        a=[1 if i%2==0 else -1 for i in range(h)]
        b=[(-1)**i*(i+2) for i in range(h)]
        for k in range(h*h):
            left=[v*F(2)**(s*k) for v,s in zip(a,q)]
            right=[v*F(2)**(s*k) for v,s in zip(b,u)]
            # A tuned v makes the first null relation exact at a key.
            v=dot(left,x)/sum(left) if sum(left) else F(13,7)
            diff=dot(left,[v-t for t in x])*sum(right)-dot(right,[v-t for t in y])*sum(left)
            rhs=sum(left[i]*right[j]*(y[j]-x[i]) for i,j in product(range(h),repeat=2))
            assert rhs==diff
            stats['eliminations']+=1


def filler():
    # A full independent set of h columns can lose one rank under fixed length.
    for h in range(2,6):
        b=5
        a=[[int(i==j) for j in range(h)] for i in range(h)]
        f=[F(1,h)]*h
        buckets=Counter()
        for c in product(range(1,b+1),repeat=h):
            pad=h*b+1-sum(c)
            buckets[tuple(dot(row,c)+pad*val for row,val in zip(a,f))]+=1
            stats['filler allocations']+=1
        assert max(buckets.values())==b
        assert max(buckets.values())*b**(h-1)==b**h


def labels(n,x,total):
    K=4*total**2
    return ([K*(1 if x>>j&1 else 7)+j for j in range(n)]
             +[3*K+n*j+n-1-j for j in range(n)]
             +[-4*K-n*j-n+1 for j in range(n)]+[16*K])


def targets():
    for n in range(1,9):
        N=100*n
        for x in range(2**n):
            a=[v%N**4 for v in labels(n,x,N)]
            assert len(a)==len(set(a))
            counts=[rng.randint(1,(N-1)//(3*n)) for i in range(3*n)]
            counts.append(N-sum(counts))
            assert min(counts)>0 and sum(counts)==N
            for i,t in enumerate(a[2*n:-1]):
                hits={(j,k) for j,z in enumerate(a) for k,w in enumerate(a)
                      if (t+z+w)%N**4==0}
                assert hits==({(i,n+i),(n+i,i)} if x>>i&1 else set())
                stats['public target bits']+=1


def moment_signs():
    for _ in range(250):
        n=12
        keys=[rng.choice(range(-6,7)) for j in range(n)]
        vals=[rng.choice(range(-3,4)) for j in range(n)]
        counts=[rng.choice(range(1,13)) for j in range(n)]
        q=rng.choice([-12,-4,-1,0,1,2,3,4,9])
        if q<0:
            q=-q
            keys=[-k for k in keys]
        for cut in range(-3,4):
            top=sorted(set(keys),reverse=True)[:4]
            if len(top)<4:
                continue
            nonzero=sorted({k for k,v in zip(keys,vals) if v!=cut},reverse=True)
            if len(set(top).intersection(nonzero))<2:
                if len(nonzero)<2:
                    continue
                base=nonzero[1]
                stats['alternate anchors']+=1
            else:
                base=top[-1]
            # Rational base-2 kernel, Taylor using a rational approximation of
            # ln 2, independently compared with the exact kernel.
            coeff=[c*(v-cut) for c,v in zip(counts,vals)]
            true=sum(c*F(2)**(q*(k-base)) for c,k in zip(coeff,keys))
            if q==0:
                assert true==sum(coeff)
                stats['uniform']+=1
                continue
            lo=1<<(q.bit_length()-1)
            high=sum(c*F(2)**(q*(k-base)) for c,k in zip(coeff,keys) if k>base)
            hist=Counter()
            for k,c in zip(keys,coeff):
                if k<=base and (base-k)*lo<=12:
                    hist[base-k]+=c
            # Fixed x = -q ln 2, shared at each degree.
            x=-q*F(6931471805599453094172321214581765680755,10**40)
            approx=high
            for d in range(90):
                moment=sum(c*t**d for t,c in hist.items())
                approx+=x**d*moment/factorial(d)
            assert abs(approx-true)<=F(sum(map(abs,coeff)),2**12)
            if (true>=0)!=(approx>=0):
                assert abs(true)<=F(sum(map(abs,coeff)),2**12)
            stats['shared moments']+=1


if __name__=='__main__':
    exponentials()
    signed()
    filler()
    targets()
    moment_signs()
    for s in sorted(stats):
        print(s,stats[s])
    print('PASS')
