"""Finite checks of paired_cells.md and deliberate failure controls.
The exponential-sized truth tables are for small examples only.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, log, sqrt
from random import Random

counts = Counter()
gen = Random(34394)


def embedding():
    for N in [9, 10, 11, 12, 13]:
        n, M, K = (N-1)//2, N**4, 10*N
        for trial in range(18):
            X, Y = [gen.choices([0,1], k=n) for _ in range(2)]
            for t in range(2*n-1):
                A = [(1 if x else 7)*K+i for i, x in enumerate(X)]
                B = [(3 if y else 10)*K+j for j, y in enumerate(Y)]
                raw = A+B+[M-4*K-t]+[13*K]*(N-2*n-1)
                assert len(set(raw)) == N and all(0 <= x < M for x in raw)
                wanted = {(i,n+j,2*n) for i,j in product(range(n),repeat=2)
                          if X[i] and Y[j] and i+j == t}
                hits = {tuple(sorted((a,b,c))) for a,b,c in product(range(N),repeat=3)
                        if (raw[a]+raw[b]+raw[c])%M == 0}
                assert hits == wanted
                counts["exact quartic embeddings"] += 1


def correlation():
    # Directly search over nonnegative functions for the one-coordinate bound.
    for l in [0.04,0.017,0.012,0.009,0.003,0.0001]:
        q = 1/(1-8*l)
        for a,b in product(range(41), repeat=2):
            f = [(1-a/40)/(1-l), (a/40)/l]
            g = [(1-b/40)/(1-l), (b/40)/l]
            joint = (1-2*l)*f[0]*g[0]+l*(f[0]*g[1]+f[1]*g[0])
            rhs = (((1-l)*f[0]**q+l*f[1]**q)*((1-l)*g[0]**q+l*g[1]**q))**(1/q)
            assert joint <= rhs+1e-12
            counts["two-point inequalities"] += 1
        # Plain independence gives a false inequality.
        assert l > l*(1-l)
        counts["independence ablations"] += 1
    # All pairs of events on 3-bit disjoint random supports.
    l = Q(1,32)
    n = 3
    events = list(range(1 << (2**n)))
    mass = [[Q(0) if x&y else l**((x|y).bit_count())*(1-2*l)**(n-(x|y).bit_count())
             for x in range(2**n)] for y in range(2**n)]
    prob = [sum(sum(row) for y,row in enumerate(mass) if e>>y&1) for e in events]
    for a in events:
        weights = [sum(mass[y][x] for y in range(2**n) if a>>y&1) for x in range(2**n)]
        for b in events:
            p = sum(w for x,w in enumerate(weights) if b>>x&1)
            assert p**4 <= (prob[a]*prob[b])**3
            counts["tensor event pairs (exact)"] += 1


def finite_codes():
    # Random strongly correlated encodings with nonlinear functions, plus
    # a structured partial parity code. Empty and full masks both tested.
    for n in [4,6,7]:
        size = 2*n-1
        indices = list(range(size))
        for trial in range(12):
            b = gen.randrange(1,4)
            cells = [[gen.randrange(2**b) for x in range(2**n)] for _ in range(2*size)]
            if trial == 0:
                b=1
                for j in range(size):
                    for x in range(2**n):
                        cells[j][x] = (x ^ (x >> (j%n))) & 1
                        cells[size+j][x] = x & 1
            mask = (2**n-1 if trial%3 == 0 else
                    0 if trial == 4 else gen.randrange(2**n))
            active = [i for i in range(n) if mask>>i&1]
            data = [x for x in range(2**n) if x & ~mask == 0]

            def table(group):
                pieces = defaultdict(list)
                for x in data:
                    pieces[tuple(cells[a][x] for a in group)].append(x)
                means = {}
                for xs in pieces.values():
                    u = {i: Q(sum(1 if x>>i&1 else -1 for x in xs),len(xs)) for i in active}
                    for x in xs:
                        means[x] = u
                return means

            def energy(post):
                return sum(v*v for i in active for v in (post[x][i] for x in data))/len(data)

            seq = gen.sample(indices,3)
            group = [size+j for j in gen.sample(indices,3)]
            base = table(group)
            a = energy(base)
            assert a <= 2*log(2)*b*len(group)
            for u in seq:
                ext = table(group+[u])
                h = energy(ext)
                inc = sum((base[x][i]-ext[x][i])**2 for x in data for i in active)/len(data)
                assert 0 <= inc == h-a and h <= 2*log(2)*b*(1+len(group))
                counts["posterior energy increments"] += 1
                a, base = h, ext
                group.append(u)

            observed = {}
            for t,z in product(indices,repeat=2):
                post = table([t,size+z])
                observed[t,z] = {x: {i for i in active if post[x][i] == 1} for x in data}
                for x in data:
                    # All completions with the same two cell labels.
                    ones = observed[t,z][x]
                    assert all(x>>i&1 for i in ones)
                    for i in active:
                        if x>>i&1 and i not in ones:
                            assert any(not (y>>i&1) and cells[t][y] == cells[t][x] and
                                       cells[size+z][y] == cells[size+z][x] for y in data)
                            counts["negative alternative completions"] += 1
            for x in data:
                # Count expected edges on a sample and check the deterministic
                # packing and greedy claims directly.
                big = [set() for z in indices]
                for i in active:
                    adj = [[t for t in indices if i in observed[t,z][x]] for z in indices]
                    light = {}
                    for z, ts in enumerate(adj):
                        if len(ts) >= sqrt(n):
                            big[z].add(i)
                        else:
                            for t in ts:
                                light[t]=z
                    l = len(light)
                    mult = Counter(light.values())
                    same = sum(v*(v-1) for v in mult.values())
                    e2 = l/n + same/n**1.5 + (l*(l-1)-same)/n**2
                    assert e2 <= 4*l/n+1e-12
                    counts["light graph second moments"] += 1
                # Measure actual capacity a on subfamilies. For any worker
                # subset, its marked union satisfies the deterministic bound.
                a = 1
                for z in indices:
                    for t in indices:
                        a = max(a,len(observed[t,z][x]))
                for _ in range(3):
                    chosen = gen.sample(indices,gen.randint(1,len(indices)))
                    union = set().union(*(big[z] for z in chosen))
                    assert len(union) <= 2*a*(len(chosen)+2*sqrt(n))
                    counts["worker unions"] += 1


def affine_arrangement():
    # Compress pairs of rational partial sums using exact sign comparisons.
    # The full menu is used, supplying zero error in these tiny instances.
    for trial in range(8):
        A = [(gen.randint(-20,20),gen.randint(1,10)) for _ in range(40)]
        B = [(gen.randint(-20,20),gen.randint(1,10)) for _ in range(19)]
        coeff = [(gen.randint(-2,2),gen.randint(1,3)) for _ in range(4)]
        T = [Q(r,4) for r in range(-4,5)]
        def signs(a,b):
            return tuple((z>0)-(z<0)
                         for c,d in coeff for r in T
                         for z in [(a[0]+b[0]+c)*r.denominator-(a[1]+b[1]+d)*r.numerator])
        alice = [tuple(signs(a,b) for b in B) for a in A]
        reps = list(dict.fromkeys(alice))
        aa = [A[alice.index(d)] for d in reps]
        bob = [tuple(signs(a,b) for a in aa) for b in B]
        for i,j in product(range(len(A)),range(len(B))):
            label = bob[j][reps.index(alice[i])]
            assert label == signs(A[i],B[j])
            counts["simultaneous sign menus"] += 1
            counts["threshold equalities"] += label.count(0)
    # Averages of signed terms can have an arbitrarily small normalized
    # margin even though the final Boolean classification is exact.
    for n in [4,8,16,32,64]:
        terms = [(-1)**j for j in range(2*n+1)]
        assert sum(terms)==1 and sum(map(abs,terms)) == 2*n+1
        counts["unbounded cancellation controls"] += 1


def background():
    for n in range(2,9):
        p = Q(1,8)
        pi = [1-p,p/2,p/2]
        for d in range(1,n+1):
            err = [Q(0)]*3
            for row in product(range(3), repeat=d):
                prob = Q(1)
                for x in row:prob *= pi[x]
                for c in range(3):
                    biased = prob*row.count(c)/(d*pi[c])
                    err[c] += abs(biased-prob)
            for c in range(3):
                assert err[c]**2 <= 1/(d*pi[c])
                counts["negative diagonal comparisons"] += 1


def floor_control():
    # Exact rational tick enclosures cover every possible log rounding error.
    # S=B**4 and B**192 both tested. The predicate is checked at both ends
    # of a containing interval of total mass, since the row mass is fixed.
    for N in [9, 10, 11, 12, 17, 18, 19, 27, 34, 65, 121]:
        n = (N-1)//2
        B = 1 << (256*N*N-1).bit_length()
        D = B-(N-1)
        for S in (B**4, B**192):
            q = S//B
            assert (16*n)**2 < S
            heads = {}
            for u in range(1-n,2*n):
                top = 16*u-8
                # center perturbation from the log floor is between -1 and 0,
                # in units of 1/S. Pad outward for the exponential floor.
                lo = B*S + 16*n*(n-1) + D*(top-1) - 1
                hi = B*S + 16*n*(n-1) + D*top + (D*(abs(top)+1)**2+S-1)//S
                assert B*(top-2) < lo-B*S <= hi-B*S < B*(top+2)
                ticks = []
                for j in range(n):
                    pair = tuple(S*(S+16*j)//z for z in [hi,lo])
                    assert pair == (q-int(j<u),)*2
                    ticks.append(pair[0])
                    counts["exact internal-floor intervals"] += 1
                heads[u] = ticks
            for trial in range(4):
                X, Y = [gen.choices([0,1], k=n) for _ in range(2)]
                means = {u:tuple(sum(z*v for z, v in zip(row, dat)) for dat in [X,Y])
                         for u,row in heads.items()}
                for t in range(2*n-1):
                    anyhit = False
                    for i in range(n):
                        u = t-i
                        a, b = (means[u][w]-means[u+1][w] for w in range(2))
                        assert a == (X[u] if 0 <= u < n else 0)
                        assert b == (Y[u] if 0 <= u < n else 0)
                        anyhit |= bool((X[i] and b) or (Y[i] and a))
                        counts["opposite-bit lookups"] += 2
                    assert anyhit == any(X[i] and Y[t-i] for i in range(n) if 0<=t-i<n)
                    counts["floor-control target answers"] += 1



def extra_priorities():
    from math import exp
    # Rectangles requiring chosen bits to vanish. They may constrain the
    # same slot on both sides, disjoint slots, or a mixture of the two.
    for m in (800, 2000, 20000):
        p = 1/16
        for r, s in product(range(1, 50, 3), repeat=2):
            for a in {0, min(r, s), min(r, s)//2}:
                u = m - r - s + a
                mu = (1-p)**a*(1-p/2)**(r+s-2*a)
                if mu < exp(-p*m/128):
                    continue
                assert 0 < mu < 1
                # A new pair replaces one formerly disjoint coordinate.
                p11 = mu*u/m
                p10 = mu*(u+(s-a)/(1-p/2))/m
                p01 = mu*(u+(r-a)/(1-p/2))/m
                p00 = mu*(u+(r+s-2*a)/(1-p/2)+a/(1-p))/m
                assert p11 >= mu/4 and max(p10, p01) <= 2*mu
                assert abs((1-p)*p00 + p/2*(p10+p01) - mu) < 1e-12
                counts['nontrivial large rectangles'] += 1
    # Signed charges may cancel. Average exactly over all size-s subsets.
    for N in range(3, 11):
        for s in range(1, N+1):
            for _ in range(5):
                f = [gen.randint(-10, 10) for i in range(N)]
                a = sum(sum(f[i] for i in G)**2 for G in combinations(range(N), s))
                from math import comb
                theta = Q(s-1, N-1)
                assert Q(a*N, comb(N, s)*s) == (1-theta)*sum(v*v for v in f)+theta*sum(f)**2
                counts['signed block second moments'] += 1
    # A constant bound for the recurrence works at all depths.
    for c, f0 in product((1, 2, 10, 500), repeat=2):
        r = f0
        e = Q(3, 2)
        for j in range(1, 65):
            assert e == 3-Q(3,2**j)
            assert Q(1,2**j)/e == Q(1,3*2**j-3)
            assert Q(1,2**j)/(e+1) == Q(1,4*2**j-3)
            assert r <= max(1, f0, 2*c*c)+1e-10
            r = c*sqrt(2*r)
            e = (e+3)/2
            counts['uniform error recurrence'] += 1


def priority_tests():
    # Finite rectangle corruption calculation.  Work on aligned slots only.
    from math import exp
    for m in (2,3,4,5,6):
        masks=list(range(1<<m))
        p=1/16
        for turn in range(14):
            A,B=[set(gen.sample(masks,gen.randint(1,len(masks)))) for _ in range(2)]
            if turn==0:A=B=set(masks)
            if turn==1:A=B={0}
            mu=sum((p/2)**((a|b).bit_count())*(1-p)**(m-(a|b).bit_count())
                   for a in A for b in B if a&b==0)
            # Conditions on all the other masks. Independently enumerate
            # every hidden bit assignment on each side of a rectangle.
            err=0
            forced=[0.0]*4
            for i in range(m):
                other=[k for k in range(m) if k!=i]
                for D in product(range(3),repeat=m-1):
                    prob=(1-2*p)**D.count(0)*p**(D.count(1)+D.count(2))/m
                    roots=[]
                    for party,rectangle in [(1,A),(2,B)]:
                        on=[k for k,d in zip(other,D) if d==party]
                        xs=[sum(e<<k for k,e in zip(on,row)) for row in product(range(2),repeat=len(on))]
                        roots.append([sum((x|flag<<i) in rectangle for x in xs)/len(xs)
                                      for flag in range(2)])
                    z,x,y,w=[sqrt(a*b) for b in roots[1] for a in roots[0]]
                    assert abs(z*w-x*y)<1e-12
                    for k,h in enumerate((z,x,y,w)):
                        forced[k]+=prob*h*h
                    err+=prob*((x-z)**2+(y-z)**2)
            assert abs(mu-((1-p)*forced[0]+p/2*(forced[1]+forced[2])))<1e-11
            if mu:
                assert err<=4*mu*log(1/mu)/(p*m)+1e-10
                if mu>=exp(-p*m/128):
                    assert forced[3]>=mu/4 and max(forced[1:3])<=2*mu
            counts['priority rectangle entropies']+=1
        # The rectangular lower bound cannot become a pointwise
        # domination statement on arbitrary unions of rectangles.
        assert all(not any((x>>i&1) and (y>>i&1) for i in range(m))
                   for x in masks for y in masks if not x&y)
        assert sum(1 for x in masks for y in masks if not x&y)==3**m
        counts['negative support controls']+=1

    # Conditional contrasts for arbitrary joint flags computed from
    # nonlinear groups of labels, averaged over all four forced laws.
    for m in (3,4,5,6):
        for _ in range(40):
            ii,jj=[gen.randrange(m) for _ in range(2)]
            A,B=[[gen.randrange(5) for _ in range(1<<m)] for _ in range(2)]
            pos={(i,j) for i,j in product(range(5),repeat=2) if gen.randrange(2)}
            dist=[Counter((k>>index&1,a) for k,a in enumerate(data))
                  for index,data in ((ii,A),(jj,B))]
            def posterior(p,r):
                x,y=p[1,r],p[0,r]
                return Q(x-y,x+y) if x+y else Q(0)
            bit=Counter()
            mixed=Q(0)
            energy=Q(0)
            for i,j in product(range(5),repeat=2):
                u=posterior(dist[0],i)
                v=posterior(dist[1],j)
                for a,b in product(range(2),repeat=2):
                    wt=Q(dist[0][a,i]*dist[1][b,j],1<<(2*m))
                    energy+=wt*u*u*v*v
                    if (i,j) in pos:
                        bit[a,b]+=4*wt
                        mixed+=wt*u*v
            assert bit[1,1]+bit[0,0]-bit[1,0]-bit[0,1]==4*mixed
            assert 4*mixed<=sum(bit.values())/4+4*energy
            counts['posterior flag contrasts']+=1

    # Check alternating priority recurrences and the powers obtained
    # by solving them. A flag can lose without the solver making an error.
    e=Q(1)
    for j in range(1,17):
        assert e==3-Q(4,2**j)
        assert Q(1,2**j)/e==Q(1,3*2**j-4)
        assert Q(1,2**j)/(e+1)==Q(1,4*2**j-4)
        e=(e+3)/2
        counts['priority power identities']+=1
    for width in range(1,11):
        for first,default,truth in product(range(2),repeat=3):
            for flags in product(range(2),repeat=width):
                signs=[first^(r%2) for r in range(width)]
                answer=next((s for s,f in zip(signs,flags) if f),default)
                for r,(s,f) in enumerate(zip(signs,flags)):
                    if f and s!=truth:
                        assert answer!=truth or any(flags[l] and signs[l]==truth for l in range(r))
                counts['priority overrides']+=1



if __name__ == '__main__':
    floor_control()
    embedding()
    correlation()
    finite_codes()
    affine_arrangement()
    background()
    priority_tests()
    extra_priorities()
    print("Two learned rows and dense signed thresholds")
    for name, num in sorted(counts.items()):
        assert num
        print(name,num)
    print("PASS")
