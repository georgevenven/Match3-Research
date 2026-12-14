"""Exact finite checks for one_hit.md.
The P-law assigns uniform mass to each triple of lists and independent marks.
We keep integer counts throughout the transcript and stopping-time identities.
Logarithms only enter a separate numerical cross-check of the entropy argument.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod, log
from random import Random


def blackboard(m, sizes, depth, seed):
    rng = Random(seed)
    blocks = [list(product(range(m), repeat=k)) for k in sizes]
    volume = prod(len(a)*k for a,k in zip(blocks,sizes))
    stats = Counter()
    root = [set(),set(),set()]
    w = [dict(),dict(),dict()]
    def visit(bag, sets, times, old_owners, r, path):
        raw = [Counter(z for row in group for z in row) for group in bag]
        masses = [len(group)*k for group,k in zip(bag,sizes)]
        over = [{x for x, y in counts.items() if 2*m*y>3*mass}
                for counts,mass in zip(raw,masses)]
        owners = [who | hi for who,hi in zip(sets,over)]
        weights = [t.copy() for t in times]
        for i in range(3):
            for a in owners[i]-sets[i]:
                weights[i][a] = len(owners[i])
        if r:
            assert sum(a!=b for a,b in zip(owners,sets))<=1
        if r and any(a!=b for a,b in zip(owners,sets)):
            # Joint density times integer multiplicity for every first stop.
            p = q = p2 = 0
            for z in product(*raw):
                old, new = (sum(t in a for t,a in zip(z,S)) for S in (sets,owners))
                count = prod(t[u] for t,u in zip(raw,z))
                p2 += count*(new*(new-1)-old*(old-1))//2
                if old<2<=new:
                    p += count
                    q += m*count*(sum(z)%m == 0)
            assert 2*q <= 3*p2
            stats["invalid_restrictions"] += (2*q > 3*p)
            stats["P_pair"] += p2
            stats["P_stop"] += p
            stats["Q_stop"] += q
        available = [i for i,g in enumerate(bag) if len(g)>1]
        if r < depth and available:
            # Speakers and bit functions depend on the public transcript.
            i = rng.choice(available)
            q = bag[i].copy()
            if path%3 == 0:
                rng.shuffle(q)
            elif path%3 == 1:
                goal = rng.randrange(m)
                q.sort(key=lambda a:(-a.count(goal), a))
            else:
                j = rng.randrange(sizes[i])
                q.sort(key=lambda a:a[j])
            cut = rng.randint(1,len(q)-1)
            for j,d in enumerate((q[:cut], q[cut:])):
                nxt = bag.copy()
                nxt[i] = d
                visit(nxt, owners, weights, sets, r+1, path*2+j)
            return
        stats["leaves"] += 1
        p_all = prod(masses)
        stats["P_mass"] += p_all
        best = q_rest = 0
        for z in product(*raw):
            c = prod(t[u] for t,u in zip(raw,z))
            dz = m*c if not sum(z)%m else 0
            stats["Q_mass"] += dz
            crossed = sum(u in a for u,a in zip(z,owners))
            at_end = sum(u in a for u,a in zip(z,over))
            stats["P_pairs_end"] += c*crossed*(crossed-1)//2
            if crossed>=2:
                stats["P_end"] += c
                stats["Q_end"] += dz
                if at_end<2:
                    stats["P_lost"] += c
            else:
                q_rest += dz
                best = max(best,dz)
        assert q_rest<=3*p_all and 4*m*best<=9*p_all
        for i,(u,t,v,s) in enumerate(zip(owners,weights,raw,masses)):
            z = len(u)
            # EW_T versus E[posterior W_T], with the two denominators m,s cleared.
            assert 2*sum(t.values())>=z*z
            stats["w_post"] += p_all//s * sum(t[a]*v[a] for a in t)
            stats["w_base"] += p_all*sum(t.values())
            klcap = log(volume/p_all)/min(sizes)
            kl = sum(c/s*log(m*c/s) for c in v.values() if c)
            assert kl<=klcap+1e-12
            a = sum(v[u0] for u0 in u)/s
            assert a<=1.25*z/m+4*klcap+1e-12
            stats["squares"] += p_all*a*a
            stats["d2"] += p_all*klcap*klcap
    visit(blocks, root, w, root, 0, 1)
    assert stats["P_mass"]==stats["Q_mass"]==volume
    assert stats["P_stop"]==stats["P_end"] and stats["Q_stop"]==stats["Q_end"]
    assert stats["P_pair"] == stats["P_pairs_end"]
    assert 2*stats["Q_stop"]<=3*stats["P_pair"]
    assert 2*m*stats["w_post"]>=3*stats["w_base"]
    assert stats["squares"]<=44**2*stats["d2"]+1e-8
    assert stats["P_end"]<=stats["squares"]+1e-5
    return stats


def sign(vals):
    # In this exact check residue equality has a perfect fingerprint.
    lo,hi = 0, max(abs(x).bit_length() for x in vals)+2
    def f(i):return sum(a>>i for a in vals)
    if f(hi) not in (-1,-2):
        return f(hi) >= 0
    if f(0) in (-1,-2):
        return False
    while hi-lo>1:
        mid = (lo+hi)//2
        if f(mid) in (-1,-2):
            hi = mid
        else:
            lo = mid
    assert f(lo) in (-4,-3,0,1)
    return f(lo)>=0


def exact_signs():
    count = 0
    for x in product(range(-18,19), repeat=3):
        assert sign(x)==(sum(x)>=0)
        count += 1
    rng = Random(141)
    for bits in [20,97,800,5207]:
        for _ in range(90):
            x = rng.randrange(-1<<bits,1<<bits)
            y = rng.randrange(-1<<bits,1<<bits)
            for z in [-2,-1,0,1,2,rng.randrange(-1<<bits,1<<bits)]:
                assert sign((x,y,z-x-y))==(z>=0)
                count += 1
    print("signed integer comparisons", count)


# Target-oriented law. Enumerate both entire posterior laws on one slice.
def hidden_pair(m,na,nb,depth,seed):
    rng=Random(seed)
    a=list(product(range(m),repeat=na))
    b=list(product(range(m),repeat=nb))
    base=len(a)*len(b)*na*nb*m
    cut=Counter()
    t=rng.randrange(m)
    def go(l,r,n):
        if n and (len(l)>1 or len(r)>1):
            j=rng.randrange(2)
            if len([l,r][j])==1:j=1-j
            g=[l,r][j].copy()
            if rng.randrange(2):rng.shuffle(g)
            else:g.sort(key=lambda x:sum(i*y for i,y in enumerate(x)))
            h=rng.randrange(1,len(g))
            for side in (g[:h],g[h:]):
                go(l,side,n-1) if j else go(side,r,n-1)
            return
        mass=len(l)*len(r)
        for j in range(na):
            p=Counter(x[j] for x in l)
            for k in range(nb):
                q=Counter(x[k] for x in r)
                for y in range(m):
                    z=(-t-y)%m
                    planted=m*m*p[y]*q[z]
                    cut["deficit"]+=max(mass-planted,0)
                    cut["absdiff"]+=abs(mass-planted)
                    cut["base"]+=mass
                    cut["plant"]+=planted
                    cut["slices"]+=1
                    assert max(mass-planted,0)<=max(len(l)-p[y]*m,0)*len(r)+max(len(r)-q[z]*m,0)*len(l)
    go(a,b,depth)
    assert cut["base"]==cut["plant"]==base
    assert cut["absdiff"]==2*cut["deficit"]
    assert min(na,nb)*(cut["deficit"]/base)**2<=depth*log(2)
    return cut["slices"]


def gaps():
    # For every output guess, compute all three coordinate slices directly.
    # Even modulus makes a fixed target admit two preimages of one gap.
    total=doubled=0
    for m in range(2,38):
        for d in range(m):
            for e in range(min(4,m//2)+1):
                R=[(x,y,(-x-y)%m) for x in range(m) for y in range(m)
                   if min((y-x-d)%m,(x-y+d)%m)<=e]
                ends=[max(Counter(z[j] for z in R).values()) for j in range(3)]
                assert max(ends[:2])<=2*e+1 and ends[2]<=(1+(m%2==0))*(2*e+1)
                if m%2==0 and e==0 and ends[2]==2:doubled+=1
                total+=1
    assert doubled>0
    # Walsh code on a tiny square power of two. A list of donors, signed
    # mixtures and adversarial product floors, independent of the score rule.
    m=16
    codes=[[1-2*((x&y).bit_count()%2) for y in range(m)] for x in range(m)]
    dot=lambda x,y:sum(a*b for a,b in zip(x,y))
    assert all(dot(c,d)==0 for c in codes for d in codes if c!=d)
    rng=Random(991)
    hits=0
    for trial in range(200):
        V=[rng.choice(codes) for _ in range(7)]+[[rng.choice((-1,1)) for _ in range(m)] for _ in range(12)]
        for h in V:
            assert dot(h,h)==m
            assert sum(dot(h,c)>=m//4 for c in codes)<=32
        a=[rng.randrange(-2,3) for _ in V]
        a[0]=rng.choice((-26,26))
        den=sum(map(abs,a))
        v=[sum(a[j]*x for j,x in enumerate(z)) for z in zip(*V)]
        for c in codes:
            if dot(v,c)>=den*m//2:
                assert any(2*abs(dot(h,c))>=m for h in V)
                hits+=1
        # Product-floor readout using nonnegative grid probabilities.
        grid=1024
        q=[abs(x)*grid//den for x in a]
        assert sum(q)<=grid
        y=[sum(q[j]*x for j,x in enumerate(z)) for z in zip(*V)]
        assert all(abs(t*den-sum(abs(z)*r for z,r in zip(a,w))*grid)<=len(V)*den
                   for t,w in zip(y,zip(*V)))
    assert hits
    # An arbitrary nonlinear reader can recover the code from a small
    # scalar in the all-ones direction. All other correlations vanish.
    assert all(dot([1]*m,codes[i])==0 for i in range(1,m))
    print('difference slices',total,'even-modulus ties',doubled,'correlated mixtures',hits)



def main():
    total = Counter()
    for m,ns in [(2,(2,3,3)),(3,(3,3,3)),(4,(2,2,3)),(7,(2,2,2)),(13,(2,2,2))]:
        sums = Counter()
        for j in range(12):
            s = blackboard(m,ns,5+j%4,2201*m+j)
            sums.update(s)
            total.update(s)
        print("M", m, "sizes", ns, "leaves", sums["leaves"],
              "P_stop", F(sums["P_stop"],sums["P_mass"]),
              "Q_stop", F(sums["Q_stop"],sums["Q_mass"]))
    assert total["P_lost"]>0 and total["invalid_restrictions"]>0
    print("negative control, overrestricting third party failed at",total["invalid_restrictions"],"prefixes")
    print("crossed then fell below", total["P_lost"], "marked outcomes over the runs")
    print("exact stopping mass identities and posterior weights", total["leaves"],"leaves")
    tall=sum(hidden_pair(m,na,nb,d,9000+m+200*d)
             for m,na,nb in [(2,6,6),(3,4,5),(5,3,4),(7,2,2),(16,1,2)]
             for d in range(10))
    print("target-oriented transcripts, hidden positions and values",tall)
    gaps()
    exact_signs()
    print("PASS")


if __name__ == "__main__":
    main()
