"""Checks for opposite.md. Integer, rational and high-precision decimal tests."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from random import Random
from scalar_depth import inverse_and_det, mul, dot, transpose
from rational_depth import rank

rng=Random(577418)
checks=Counter()


def sgn(x):
    return (x>0)-(x<0)


def affine_cells():
    # All relative interiors on pairs of different points and triangles.
    pts=list(product(range(-2,3),repeat=2))
    forms=[(a,b,c) for a,b in product(range(-2,3),repeat=2)
           if (a,b)!=(0,0) for c in (-1,0,1)]
    for V in [rng.sample(pts,rng.randrange(1,4)) for _ in range(125)]:
        for a,b,c in forms:
            vals=[a*x+b*y+c for x,y in V]
            if min(vals)<0<max(vals):
                continue
            # A sampled comparison can vanish on a face of the closure.
            signs=set()
            for w in product((1,3),repeat=len(V)):
                signs.add(sgn(dot(vals,w)))
            assert len(signs)==1
            if 0 in vals and signs!={0}:
                checks["boundary equalities"]+=1
            checks["stable tests"]+=1


def records():
    # For any sorted list, only its first member and the first
    # different value can fail. Enumerate repeated values as well.
    for vals in product((0,1,3),repeat=7):
        bad=[]
        for i,x in enumerate(vals):
            higher=vals[:i]
            if x not in higher and len(set(higher))<2:
                bad.append(i)
                continue
            for theta in (F(-91), F(0), F(1,10**20), F(1), F(2), F(3), F(100)):
                assert abs(x-theta)<=7*max(abs(y-theta) for y in higher)
            checks["dominations"]+=1
        assert len(bad)<=2
    # Actual simultaneous comparisons in a 3D query class.
    S=[(7,0,0),(6,0,0),(6,0,0)]
    X=[(F(1),F(j,8),F(k,8)) for j,k in product((-1,0,1),repeat=2)]
    Y=[(3,1,-1),(4,0,0),(-100,2,8),(-150,1,1)]
    for x,y in product(X,Y):
        for a in S:
            tests=lambda q:(sgn(dot(q,a)-dot(q,y)),sgn(dot(q,a)-dot(q,y)-6))
            assert tests(x)==tests(X[0])
        checks["stable sender groups"]+=1


def tags():
    # Deliberately include repeated references, a missing central sum and
    # inactive alternatives whose true partners are never selected.
    for N,n in ((32,2),(48,3),(64,4),(96,5)):
        M=N**4
        L=M//100
        rA=[0,0,7]
        rB=[2,6,6]
        A=range(8,8+3*n)
        t=20+3*n
        assert not any(a+b==t for a,b in product(rA,rB))
        q=(-16*L-t)%M
        for bits in product((0,1),repeat=2*n):
            A1=[A[i if bits[i] else i+n] for i in range(n)]
            B1=[t-A[i if bits[i+n] else i+2*n] for i in range(n)]
            names=[4*L+x for x in A1+rA]+[12*L+x for x in B1+rB]+[q]
            counts=[1+rng.randrange(2) for _ in names]
            counts[-1]+=N-sum(counts)
            seq=[x for x,c in zip(names,counts) for _ in range(c)]
            assert len(seq)==N
            hit=any(not (x+y+q)%M for x,y in product(names,repeat=2))
            strict=any(not (x+y+q)%M for x,y in combinations(seq[:-1],2))
            assert hit==strict==bool(dot(bits[:n],bits[n:]))
            checks["tagged assignments"]+=1


def maximal_basis():
    # Exact feature bases, including poor coordinate scales.
    Y=[(a,b) for a,b in product((-1,0,1),repeat=2)]
    for trial in range(18):
        scale=F(10)**(50-trial*6)
        cols=[]
        for a,b in Y:
            v=(a-b)**2 if trial%2 else a
            u=[F(1),scale*a,scale*scale*b]
            cols.append(u+[x*v for x in u])
        n=rank(cols)
        # Choose a coordinate minor full rank on the joint span.
        J=next(J for J in combinations(range(len(cols[0])),n)
               if rank([[c[j] for j in J] for c in cols])==n)
        small=[[c[j] for j in J] for c in cols]
        I=max(combinations(range(len(cols)),n),
              key=lambda I:abs(inverse_and_det([small[i] for i in I])[1]))
        inv=inverse_and_det([small[i] for i in I])[0]
        U=mul(small,inv)
        assert max(abs(x) for row in U for x in row)<=1
        assert mul(U,[cols[i] for i in I])==cols
        m=[rng.randrange(1,5) for c in cols]
        p=mul([m],U)[0]
        assert max(map(abs,p))<=sum(m)
        err=F(1,2**18)
        rounded=[round(x/err)*err for x in p]
        for theta in (F(0),F(1),F(4),F(1,10**12)):
            z=[F(1),F(1,4)/scale,F(1,8)/(scale*scale)]
            form=[-x*theta for x in z]+z
            lhs=dot(m,[dot(form,c) for c in cols])
            vals=[dot(form,cols[i]) for i in I]
            approx=dot(rounded,vals)
            assert abs(lhs-approx)<=err*n*max(map(abs,vals))
            checks["basis error bounds"]+=1


def extreme_signals():
    with localcontext() as ctx:
        ctx.prec=180
        D=Decimal
        T=40
        p=230
        for z in (D(-40),D(-10),D(-1)/3,D(0)):
            # Horner form, absolute accuracy made relative on [-40,0].
            y=D(1)
            for j in range(p,0,-1):
                y=1+z*y/j
            assert abs(y-z.exp())<=z.exp()*D(10)**(-50)
        # Both references are far below the receiver's own top key. Their
        # absolute weights may be tiny, but all signs scale with R_theta.
        for s in (D(0),D(-100),D(-5000)):
            A=[(s,D(0)),(s-1,D(2))]
            Y=[(s-42,D(1)),(s-50,D(0)),(s-60,D(3))]
            for theta in (D(0),D(2),D('1e-80'),D(3),D(1000)):
                R=max(q.exp()*abs(v-theta) for q,v in A)
                assert all(q.exp()*abs(v-theta)<=7*D(-T).exp()*R for q,v in Y)
                checks["exponentially small tails"]+=1
        # A failure if only the first, equal-valued reference is considered.
        assert D(0)*D(1).exp()==0 and D(-5000).exp()>0
        checks["missing second reference controls"]+=1


def dual_partition():
    # A finite instance of the weighted extraction lemma on a line.
    # Construct both families without seeing any tape. Every possible
    # threshold is represented, including exact hits and duplicate points.
    def extract(labels,J):
        k=len(labels)//(2*J)
        points=sorted(labels)
        cuts=sorted({t for z in labels for t in (2*z,2*z+1)})
        w={t:1 for t in cuts}
        groups=[]
        for j in range(J):
            def crossed(g):
                return [t for t in cuts if sgn(2*g[0]-t)!=sgn(2*g[-1]-t)]
            candidates=[points[i:i+k] for i in range(0,len(points)-k+1,k)]
            fees=[sum(w[t] for t in crossed(g)) for g in candidates]
            pick=min(range(len(fees)),key=fees.__getitem__)
            old=sum(w.values())
            assert sum(fees)<=2*old
            g=candidates[pick]
            for t in crossed(g):
                w[t]*=2
            assert sum(w.values())==old+min(fees)
            groups.append(g)
            del points[k*pick:k*(pick+1)]
        worst=0
        for t in cuts:
            a=sum(len({sgn(2*x-t) for x in g})>1 for g in groups)
            worst=max(worst,a)
            assert w[t]==2**a
            checks["threshold patterns"]+=1
        return groups,worst

    J=23
    left,L=extract([i//3-81 for i in range(8*J)],J)
    right,R=extract([i//5-17 for i in range(8*J)],J)
    # Four possible key and bias tables; compare both orientations, pairing
    # draws inside the opposite groups (not in the full population).
    def instability(A,B,omega):
        u,v=omega
        lo,hi=min(A),max(A)
        ans=0
        for y,z in product(B,repeat=2):
            dk=(z*u-z*z)%71-(y*u-y*y)%71
            bias=(z*z+v*z)%83-(y*y+v*y)%83
            ans+=any(sgn(lo*dk+bias-cut)!=sgn(hi*dk+bias-cut) for cut in (0,9))
        return ans
    tapes=[(3,4),(5,-4),(7,13),(0,1)]
    joint=[]
    for a,b in product(left,right):
        joint.append(sum(instability(a,b,w)+instability(b,a,w) for w in tapes))
    assert sum(joint)<=J*len(tapes)*len(left[0])**2*2*(L+R)
    assert min(joint)*len(joint)<=sum(joint)
    assert max(joint)>min(joint)
    checks["two-way group pairs"]+=len(joint)


def shifted_references():
    # Use base-2 scores and dyadic quantities to evaluate the *exact* shift
    # identity. Secondary scores are checked by product comparisons, which
    # also handle equalities without logarithmic floating point error.
    def p2(t):
        return F(2)**t
    for n in (4,5,9):
        for trial in range(35):
            v=[rng.choice([F(0),p2(-1500),p2(-1501),F(-1),F(0)]) for _ in range(n)]
            q=[rng.randrange(-40,41) for _ in range(n)]
            # Each choice of the extra draw is equally likely.
            for z in range(n):
                eligible=[j for j in range(n) if q[j]<=q[z] and v[j]!=v[z]]
                mag=lambda j:p2(q[j])*abs(v[j]-v[z])
                lost=0
                for y in range(n):
                    if q[y]>q[z]:
                        continue
                    cand=[j for j in eligible if j!=y]
                    s=max(cand,key=mag) if cand else None
                    if y in eligible and (s is None or mag(y)>mag(s)):
                        lost+=1
                        continue
                    for theta in (v[z],v[y],F(1,3),F(0)):
                        base=p2(q[y])*(v[z]-theta)
                        second=p2(q[y])*(v[y]-v[z])
                        assert base+second==p2(q[y])*(v[y]-theta)
                        R=p2(q[z])*abs(v[z]-theta)
                        if s is not None:
                            R=max(R,p2(q[s])*abs(v[s]-theta))
                        assert abs(base)<=R and abs(second)<=2*R
                        if second:
                            ratio=p2(q[y]-q[s])*abs(v[y]-v[z])/abs(v[s]-v[z])
                            assert 0<ratio<=1 and sgn(second)*mag(s)*ratio==second
                            if ratio<=p2(-9):
                                assert abs(second)<=2*R*p2(-9)
                                checks["dropped shifted values"]+=1
                        checks["shifted decompositions"]+=1
                assert lost<=1
    # The smallest nonzero difference is well below any of the thresholds
    # tested by the original unshifted reduction.
    z,s,y=0,1,2
    v=[F(0),p2(-1500),F(1)]
    q=[0,-10,-1510]
    assert p2(q[y])*abs(v[y]-v[z])==p2(q[s])*abs(v[s]-v[z])
    assert p2(q[y]-q[s])==p2(-1500)
    checks["shifted equality at extreme ratio"]+=1


if __name__=="__main__":
    affine_cells()
    records()
    tags()
    maximal_basis()
    extreme_signals()
    dual_partition()
    shifted_references()
    for k,v in sorted(checks.items()):
        print(k,v)
    print("PASS")
