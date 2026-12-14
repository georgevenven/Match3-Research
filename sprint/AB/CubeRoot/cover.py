"""Independent finite checks of the covered-triple construction.

This is a compressed simulator of the integer messages. It separately
encloses all possible output-grid ticks of the primitive from the proof.
It does not instantiate the PosFree matrices or enumerate all activations.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from random import Random


def ceiling_cube_root(n):
    lo, hi = 0, n
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**3 >= n:
            hi = m
        else:
            lo = m
    return hi


def nearest(a, b):
    assert a >= 0 and b > 0
    return (2*a+b)//(2*b)


def check_ticks():
    count = 0
    for n in [2, 3, 4, 7, 8, 15, 16, 64, 257, 729, 1000, 4096, 65537, 1 << 24]:
        S = 1 << (192 * (2*n-1).bit_length())
        D = 16*S
        V = n**5
        for h in sorted({1, 2, max(1,n//3), n-1, n}):
            def ticks(payload, leakage):
                # Entries with nonzero mass carry between 0 and V inclusive.
                # h designated logits are 0. Every other weight is < 1/D.
                return (S*D*payload//(h*D+n-h),
                        S*(D*payload+(n-h)*leakage)//(h*D))
            for c in sorted({1, max(1,h//2), h}):
                guard_min, guard_max = ticks(c, 0)
                for P in {0, h-c, (h-c)*V, (h-c)*V//2}:
                    data_min, data_max = ticks(P, V)
                    assert nearest(c*data_min, guard_max) == P
                    assert nearest(c*data_max, guard_min) == P
                    # All off-bucket exp ticks vanish under internal rounding.
                    assert nearest(c*(S//h)*P, c*(S//h)) == P
                    count += 1
            for v in {0, 1, V//2, V}:
                assert all(nearest(t, S)==v for t in ticks(h*v,V))
                assert nearest(h*(S//h)*v,S) == v
            if h == n:
                for P in {0,1,V,n*V-1,n*V}:
                    assert nearest(n*((S//n)*P),S) == P
                    assert nearest(n*(S*P//n),S) == P
    print("PASS", count, "anchored tick enclosures plus self-copy and uniform sums")


def ranks(U, groups, B, mult, n):
    scale = 4*n
    rank = [dict.fromkeys(G,0) for G in groups]
    for depth in reversed(range(12)):
        base = B**depth
        counts = defaultdict(int)
        for x in U:
            for j,G in enumerate(groups):
                if x in G:
                    counts[x//(B*base),j,(x//base)%B] += mult[x]*(scale//mult[x])
        for j,G in enumerate(groups):
            for x in G:
                rank[j][x] += sum(nearest(counts[x//(B*base),j,k],scale)
                                  for k in range((x//base)%B))
    for j,G in enumerate(groups):
        assert rank[j] == {x:i for i,x in enumerate(sorted(G))}
    return rank


def covered(xs, select, strict, coverage):
    n = len(xs)
    M = n**4
    assert n >= 2 and all(0 <= x < M for x in xs)
    B = ceiling_cube_root(n)
    b = 8*B
    U = set(xs)
    d = len(U)
    mult = Counter(xs)
    A, Y = (set(x for x in U if rule(x,mult[x])) for rule in select)
    if max(len(A),len(Y)) > B*B:
        coverage["cap"] += 1
        return [False]*n
    if not A or not Y:
        coverage["empty"] += 1
        return [False]*n
    if d == 1:
        coverage["singleton"] += 1
        return [3*xs[0]%M == 0 and (not strict or n>=3)]*n
    G = [A,Y,U]
    ids = ranks(U,G,B,mult,n)
    def place(j,x):
        r = ids[j][x]
        return divmod(r,b)
    blocks = [defaultdict(dict) for _ in G]
    for j,g in enumerate(G):
        for x in g:
            i,off = place(j,x)
            # Each occupied offset has just one symbol, possibly many copies.
            assert off not in blocks[j][i]
            blocks[j][i][off] = (x,mult[x])
    q,r,s = (len(t) for t in blocks)
    assert q <= B and r <= B and s <= B*B
    def endpoints(j,k):
        D = blocks[j][k]
        return D[0][0], D[len(D)-1][0]
    A_end = [endpoints(0,k) for k in range(q)]
    Y_end = [endpoints(1,k) for k in range(r)]
    def candidates(C_end):
        for i,(x0,x1) in enumerate(A_end):
            for j,(y0,y1) in enumerate(Y_end):
                lo,hi = x0+y0+C_end[0], x1+y1+C_end[1]
                if any(lo<=v<=hi for v in (0,M,2*M)):
                    yield i,j
    scale=4*n
    raw_totals = [0]*B
    full = []
    for a in range(s):
        c0,c1 = endpoints(2,a)
        these = [(a,i,j) for i,j in candidates((c0,c1))]
        raw_totals[a//B] += mult[c0] * (scale*len(these)//mult[c0])
        full.extend(these)
    totals = [nearest(x,scale) for x in raw_totals]
    assert sum(totals)==len(full)
    L = q*r*s-(q-1)*(r-1)*(s-1)
    assert len(full) <= 3*L and len(full) <= d
    coverage["multiple A/B blocks"] += max(q,r)>1
    coverage["multiple groups"] += s>B
    coverage["multiple active groups"] += sum(x>0 for x in totals)>1
    coverage["overlap"] += bool(A & Y)
    coverage["duplicates"] += d<n
    coverage["tasks"] += len(full)
    returns = Counter()
    for worker,rank in ids[2].items():
        if rank>=sum(totals):
            continue
        k=rank
        g=0
        while k>=totals[g]:
            k-=totals[g]
            g+=1
        # Reconstruct from the endpoint records of this group alone.
        local=[(a,i,j) for a in range(g*B,min(s,(g+1)*B))
               for i,j in candidates(endpoints(2,a))]
        assert len(local)==totals[g]
        a,i,j=local[k]
        assert full[rank]==(a,i,j)
        hits=set()
        for (x,cx),(y,cy),(z,cz) in product(blocks[0][i].values(),
                                            blocks[1][j].values(), blocks[2][a].values()):
            if (x+y+z)%M:
                continue
            if strict and (cx < 1+(x==y)+(x==z) or
                           cy < 1+(y==x)+(y==z) or cz < 1+(z==x)+(z==y)):
                continue
            hits.update(((0,x),(1,y),(2,z)))
        for h,x in hits:
            returns[h,place(h,x)] += mult[worker]
    return [any(x in g and returns[h,place(h,x)]>0 for h,g in enumerate(G)) for x in xs]


def oracle(xs, select, strict):
    n=len(xs)
    M=n**4
    count=Counter(xs)
    A,Y=({x for x in count if f(x,count[x])} for f in select)
    if max(len(A),len(Y))>ceiling_cube_root(n)**2:
        return [False]*n
    marked=set()
    for x,y in product(A,Y):
        z=-(x+y)%M
        if z in count and (not strict or not (Counter((x,y,z))-count)):
            marked.update((x,y,z))
    return [x in marked for x in xs]


def check_cover():
    rng=Random(2701)
    coverage=Counter()
    cases=0
    def check(xs,select):
        nonlocal cases
        for strict in (False,True):
            result=covered(xs,select,strict,coverage)
            assert result==oracle(xs,select,strict), (xs[:10],strict,select)
            cases+=1
    yes=lambda x,c:True
    heavy=lambda x,c:c>1
    for n in range(2,8):
        M=n**4
        alphabet=sorted({0,1,2,M//2,M-1,M-2})
        for xs in combinations_with_replacement(alphabet,n):
            check(xs,(yes,yes))
            check(xs,(heavy,heavy))
            check(xs,(lambda x,c:x%2==0,lambda x,c:x>M//3))
    for n in (65,125,216,729,1000,1331):
        M=n**4
        B=ceiling_cube_root(n)
        k=B*B
        A=set(rng.sample(range(M),k))
        Y=set(rng.sample(range(M),k))
        Y.add(0)
        Y.remove(max(Y))
        C={-(x+y)%M for x,y in zip(sorted(A),sorted(Y))}
        xs=list(A|Y|C)
        while len(xs)<n:
            xs.append(rng.randrange(M) if len(xs)<n-2 else xs[0])
        rng.shuffle(xs)
        check(xs,(lambda x,c:x in A,lambda x,c:x in Y))
        check(xs,(lambda x,c:x in A,lambda x,c:x in A))
    assert all(coverage[k] for k in ("multiple active groups","multiple A/B blocks",
               "duplicates","overlap","cap","empty","singleton"))
    print("PASS",cases,"covered solves versus the complement oracle")
    print("Coverage",dict(sorted(coverage.items())))


def check_routing():
    # Local influence calculation, including a change between two distinct nonempty messages.
    tests=0
    for m0,m1 in product((None,0,1),repeat=2):
        p3=2*(m0 is not None)+(m1 is not None)
        assert 2*(m0!=m1)<=2*p3
        tests+=1
    # Every possible private symbol of either bit, including the disabled forms.
    for N in range(16,95):
        M=N**4
        n=N//3
        s0=15*M//64+5*n
        high=set()
        for shift in range(1,n+1):
            s=s0+shift
            choices=[(i,x,i+(1-x)*2*n) for i in range(1,n+1) for x in (0,1)]
            other=[(j,y,s-j-4*n*(1-y)) for j in range(1,n+1) for y in (0,1)]
            vals={v for i,x,v in choices+other}|{4*n,M-s}
            allowed={frozenset((i,s-i)) for i in range(1,n+1)}
            assert {frozenset((v,(s-v)%M)) for v in vals if (s-v)%M in vals}==allowed
            high.update(v for j,y,v in other)
            tests+=1
        cover={s0+shift-j-4*n*(1-y) for shift in (1,n) for j in range(1,n+1) for y in (0,1)}
        assert high==cover
    print("PASS",tests,"routing and shifted-tag checks")


if __name__=="__main__":
    check_ticks()
    check_cover()
    check_routing()
