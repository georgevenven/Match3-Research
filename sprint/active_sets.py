"""Small exact checks of restrictions and identities in sparse_layers.md and gt-product.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod
from random import Random

rng = Random(111442)


def subsets(xs, b):
    return (s for j in range(min(len(xs), b) + 1) for s in combinations(xs, j))


def mobius(N, active, f, cap, order=None):
    """The graph of a query is not given to the estimator. It can test named edges."""
    ans = 0
    for S in subsets(range(N), cap):
        if all(active(i) for i in S):
            for T in subsets(S, len(S)):
                ans += (-1)**(len(S)-len(T))*f(T)
    return ans


def one_layer():
    count = empty = unknown = 0
    for n in range(1, 10):
        for cap in range(0, min(4, n) + 1):
            # No symmetry or linearity in the readout.
            f = {T:rng.randint(-171, 353) for T in subsets(range(n), cap)}
            for a in subsets(range(n), cap):
                assert mobius(n, a.__contains__, f.get, cap) == f[a]
                count += 1
                empty += not a
                if len(a) < cap:
                    unknown += 1
    assert mobius(4, lambda i: True, lambda s:int(not s), 2) != 0
    print("single update", count, "empty", empty, "under cap", unknown)


def layered():
    stats = Counter()
    for n in [3,4,5]:
        for seed in range(8):
            # For each pair of states the receiver considers at most two positions.
            # The actual identities, support sizes and visibility depend on the data.
            def subset(t, i, a, j, b):
                m = (a*23 + i*3 + 2*t + seed) % n
                return (j-m)%n < 2 and (b+t+3*j+seed)%4 != 0

            def update(t, i, a, rows):
                val = prod(1+v+(j+1)**2 for j,v in rows)
                return (val + 3*t + i*7 + a**2 + len(rows)**3 + seed)%11

            for bits in product(range(2), repeat=n):
                # Arbitrary first states depending on all bits.
                first = [sum((j+3)**(i+1)*bits[j] for j in range(n))%11 for i in range(n)]
                run = [first]
                for t in [1,2]:
                    prev = run[-1]
                    run.append([update(t, i, a, [(j,b) for j,b in enumerate(prev)
                               if subset(t, i, a, j, b)]) for i,a in enumerate(prev)])

                def expand(t, idx, joint):
                    if t == 0:
                        stats["bottom_terms"] += 1
                        assert len(idx) <= 9
                        return joint({i:first[i] for i in idx})
                    value = 0
                    for lists in product(tuple(subsets(range(n),2)), repeat=len(idx)):
                        needed = tuple(sorted(set(idx).union(*lists)))
                        # Evaluate all signs as one bounded finite sum at the next level.
                        def summand(previous):
                            for i, S in zip(idx, lists, strict=True):
                                if any(not subset(t,i,previous[i],j,previous[j]) for j in S):
                                    return 0
                            total = 0
                            for Ts in product(*(tuple(subsets(S,len(S))) for S in lists)):
                                coeff = (-1)**sum(len(S)-len(T) for S,T in zip(lists,Ts))
                                rows = {i:update(t,i,previous[i], [(j,previous[j]) for j in T])
                                        for i, T in zip(idx, Ts)}
                                total += coeff*joint(rows)
                            return total
                        value += expand(t-1, needed, summand)
                    return value
                target = (seed + sum(bits))%n
                if seed < 2 or (n==3 and seed%2==0):
                    assert expand(2, (target,), lambda v: (-1)**v[target]) == (-1)**run[2][target]
                    stats["two_layers"] += 1
                # Revealing only a valid sublist cannot guarantee completeness.
                active = tuple(j for j,b in enumerate(run[1])
                               if subset(2,target,run[1][target],j,b))
                choices = [s for s in subsets(range(n),len(active)) if len(s)==len(active)
                           and all(subset(2,target,run[1][target],j,run[1][j]) for j in s)]
                assert choices == [active]
                stats["known_count"] += 1
                stats["missed_without_count"] += bool(active and
                     update(2,target,run[1][target],[]) != run[2][target])
    assert stats["missed_without_count"] > 0
    print("joint updates", sorted(stats.items()))


def median():
    total = 0
    def rec(A,B, f,g):
        if len(A) < 2 or not B:
            return {(x,y) for x in A for y in B if f[x]>=g[y]}
        a = sorted(A,key=f.get)
        l, u = a[:len(a)//2], a[len(a)//2:]
        cut = f[l[-1]]
        d = [y for y in B if g[y]<=cut]
        e = [y for y in B if g[y]>cut]
        assert not any(f[x]>=g[y] for x in l for y in e)
        assert all(f[x]>=g[y] for x in u for y in d)
        assert len(l)*3 <= 2*len(a) and len(u)*3 <= 2*len(a)
        return rec(l,d,f,g) | rec(u,e,f,g) | set(product(u,d))
    for n in range(2, 50):
        for _ in range(20):
            f,g = ({j:rng.randrange(3) for j in range(n)} for _ in range(2))
            assert rec(list(f),list(g),f,g) == {(i,j) for i in f for j in g if f[i]>=g[j]}
            total += 1
    assert 2*100**12 < 3*98**12
    for z in map(lambda i:F(i,80),range(1000)):
        diff = 9*(3+z**3)**2 - 4*(2+z**2)**3 - 36
        assert diff == (z-1)**2*(5*z**4+10*z**3-9*z**2+26*z+13) >= 0
    print("median ties", total, "one-bit inequalities", 1000)


def incidence():
    checked = 0
    for n,k in [(4,1),(8,1),(8,2),(12,1),(12,2),(12,3)]:
        m = n//4
        # Count the normalization in the reduction from k-search absolutely.
        for j in (k, 2*k):
            pairs = comb(n+k,m+k)*comb(m+k,j)*comb(n-m,m+k-j)
            containing = comb(n,m)*comb(m,j-k)*comb(n-m,m-(j-k))
            assert F(containing,pairs) == F(comb(j,k),comb(n+k,k))
            checked += 1
    # A comparison matrix has the claimed prefix-equality decomposition.
    for n in range(1,9):
        width = 2**n
        for x,y in product(range(width),repeat=2):
            got = int(x==y)
            for j in range(n):
                got += (x>>(j+1) == y>>(j+1)) and (x>>j)&1 and not (y>>j)&1
            assert got == (x>=y)
            checked += 1
    print("search ratios and comparison entries", checked)


def gadget():
    labels = list(product(range(2), repeat=2))
    G = [[(-1)**(x[i]^w) for i,w in labels] for x in labels]
    assert all(sum(row)==0 for row in G) and all(sum(col)==0 for col in zip(*G))
    def mul(A,B):
        return [[sum(a*b for a,b in zip(x,y)) for y in zip(*B)] for x in A]
    T = mul(G,list(zip(*G)))
    assert mul(T,T) == [[8*a for a in row] for row in T] and T[0][0]==4
    count = 0
    for d in range(1,5):
        for xs in product(labels, repeat=d):
            X = [x[i]^w for x in xs for i,w in labels]
            for ys in product(labels, repeat=d):
                Y = [int(y==a) for y in ys for a in labels]
                assert any(a and b for a,b in zip(X,Y)) == any(x[i]^w for x,(i,w) in zip(xs,ys))
                count += 1
    print("OR submatrix entries", count, "tensor check GG^t eigenvalues 0 and 8")



def partition_law():
    from math import log
    # Count every label of each induced sample. Uniformity, not a test
    # of a numerical inequality at the asymptotic cutoff, is at issue here.
    steps=subjects=0
    for l,n in [(1,3),(1,5),(2,7),(2,8),(2,9),(3,11)]:
        G=frozenset(range(n))
        counts=[Counter(),Counter()]
        for i in G:
            for a0 in combinations(G-{i},2*l-1):
                a=frozenset(a0)
                a1=[tuple(sorted(s+(i,))) for s in combinations(a,l-1)]
                a0=list(combinations(sorted(a),l))
                for b0 in combinations(G-a-{i},2*l-1):
                    b=frozenset(b0)
                    b1=[tuple(sorted(s+(i,))) for s in combinations(b,l-1)]
                    b0=list(combinations(sorted(b),l))
                    counts[0].update(product(a0,b0))
                    counts[1].update(product(a1,b1))
        for j,C in enumerate(counts):
            assert len(C)==comb(n,l)*comb(l,j)*comb(n-l,l-j)
            assert len(set(C.values()))==1
            assert all(len(set(a)&set(b))==j for a,b in C)
            steps+=sum(C.values())
    for l in range(1,8):
        U=list(combinations(range(2*l),l))
        for _ in range(100):
            A=rng.sample(U,rng.randint(1,len(U)))
            p=[sum(i in x for x in A)/len(A) for i in range(2*l)]
            bad=sum(x<9/20 for x in p)
            cost=log(2*l+1)+log(len(U)/len(A))
            assert bad<=200*cost+1e-10
            assert 2*sum((x-0.5)**2 for x in p)<=cost+1e-10
            assert all(11*x>=9*(1-x)-1e-10 for x in p if x>=9/20)
            subjects+=1
    # The two conditional distributions used for each replacement step.
    for n,l in [(8,2),(10,2),(12,3)]:
        G=set(range(n))
        for j in range(l):
            for extra in [0,1]:
                c=Counter()
                for S in combinations(G,j):
                    d=l-j
                    for x,y in product(combinations(G-set(S),d),repeat=2):
                        if len(set(x)&set(y))==extra:
                            c[(frozenset(S+x),frozenset(S+y))]+=1
                assert len(c)==comb(n,l)*comb(l,j+extra)*comb(n-l,l-j-extra)
                assert set(c.values())=={comb(j+extra,j)}
    assert (9/11)**2*(23/25)>1/2 and 4*(9/11)**2<3
    print("partition outcomes",steps,"restricted families",subjects)



def tiers():
    ck = Counter()
    n = 6
    for cap in (1,2,3):
        for xs in product(range(4), repeat=n):  # 0 is outside all tiers
            A = [tuple(i for i in range(n) if xs[i] == j) for j in range(1,4)]
            first = next((j for j, a in enumerate(A) if a), None)
            default = -251
            def f(a, l):
                return sum((i+3)**(l+1) for i in a)**2+105*l+4 if a else 0
            pre = 1
            y = 0
            for j, a in enumerate(A):
                y += pre*mobius(n, a.__contains__, lambda t: f(t, j), cap)
                pre *= sum((-1)**len(s) for s in subsets(a, cap))
            y += pre*default
            if first is None:
                assert y == default
                ck['empty'] += 1
            elif len(A[first]) <= cap:
                assert y == f(A[first], first)
                ck['first occupied'] += 1
                if any(len(a)>cap for a in A[first+1:]):
                    ck['overflow below winner'] += 1
            elif y != f(A[first], first):
                ck['control violations'] += 1
    assert min(ck.values())>0
    print("tier checks",sorted(ck.items()))


if __name__ == "__main__":
    one_layer()
    layered()
    median()
    incidence()
    gadget()
    partition_law()
    tiers()
    print("PASS")
