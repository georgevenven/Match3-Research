"""Exact tests for conditional normalization and the comparison-to-wire reduction.

Only finite algebra is tested. The external spectral assumption is not tested.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod
from random import Random
from zeros import energy, cross, same

counts = Counter()
rng = Random(58120)


def split_terms(z, prefix):
    n, d = len(z), len(prefix)
    return tuple((F(v * u**d) - sum(comb(d, j)*prefix[j]*u**(d-j)
                                for j in range(d))) / n for u, v in z)


def derivatives(z, depth):
    cs = []
    n = len(z)
    V = max(1, max(abs(v) for _, v in z))
    U = max(1, max(abs(u) for u, _ in z))
    for l in range(depth+1):
        terms = split_terms(z, cs)
        assert max(abs(t)*n for t in terms) <= V*(2*U)**l*factorial(l)
        c = sum(terms)
        assert (c*n**(l+1)).denominator == 1
        cs.append(c)
    return cs


def branch_table(answers, transforms, n):
    # A path is a list of additive factors. Its length bounds the
    # number of source positions needed in any term of its expansion.
    def rec(sel, factors):
        if len(sel) == 1:
            yield sel[0], factors
            return
        for l in range(n*n):
            classes = {}
            for i in sel:
                classes.setdefault(transforms[i][l], []).append(i)
            if len(classes) > 1:
                break
        else:
            raise AssertionError("Vanishing beyond the Vandermonde bound")
        prefix = transforms[sel[0]][:l]
        for v, part in classes.items():
            extra = [(prefix, w, v) for w in classes if w != v]
            yield from rec(part, factors+extra)
    paths = list(rec(list(range(len(answers))), []))
    assert all(len(fs) < len(answers) for _, fs in paths)
    return paths


def table_check():
    options = list(product(range(-2,3),range(-2,3)))
    for rep in range(35):
        n = rng.randrange(2,6)
        answers = []
        corpus = []
        for s in range(6):
            z = [rng.choice(options) for _ in range(n)]
            if any(same(z, old) for old in answers):
                continue
            shift = s+1
            z2 = [(u+shift,v) for u,v in z[::-1]]
            assert same(z,z2) and sorted(u for u,v in z)!=sorted(u for u,v in z2)
            corpus.extend([(z,len(answers)), (z2,len(answers))])
            answers.append(z)
        transforms = [derivatives(z, n*n-1) for z in answers]
        paths = branch_table(answers, transforms, n)
        for z, good in corpus:
            assert derivatives(z,n*n-1) == transforms[good]
            counts['equal-answer histories including shifted logits'] += 1
            for leaf, terms in paths:
                # Off the true branch the prefix may be entirely wrong.
                truth = F(1)
                factors = []
                for prefix, w, v in terms:
                    src = [(x-w/n)/(v-w) for x in split_terms(z,prefix)]
                    factors.append(src)
                    truth *= sum(src)
                assert truth == int(leaf == good)
                if n<=3 and rep%4==0:
                    # Expand each product of sums directly.
                    assert sum(prod(t) for t in product(*factors)) == truth
                    counts['expanded source products'] += 1
                counts['Lagrange branch tests'] += 1
        # Branch indicators via products of energies have the right
        # support but their amplitude can depend on the representation.
        if n<=4:
            for z, good in corpus:
                powers = [energy(cross(z, alt)) for alt in answers]
                for i in range(len(powers)):
                    w = prod(a for j,a in enumerate(powers) if i!=j)
                    assert (w>0) == (i==good)
                    counts['unnormalized exact paths'] += 1


def delayed():
    for d in range(1,11):
        thue = [(j,(-1)**j.bit_count()) for j in range(1<<d)]
        cs = derivatives(thue,d)
        assert all(x==0 for x in cs[:d]) and cs[d]!=0
        assert cs[d] == F((-1)**d*factorial(d)*2**(d*(d-1)//2), 1<<d)
        counts['delayed splits'] += 1
    # A large alphabet of exact means fits one rounded output.
    ticks = 2**12
    states = [[(0,0),(-100-j,1)] for j in range(32)]
    assert all(not same(u,v) for i,u in enumerate(states) for v in states[i+1:])
    assert ticks < 2**100 # exp(100)>2^100
    counts['different means inside one floor cell'] = len(states)
    # Allowing arbitrary real logits can destroy the derivative argument.
    # With weights (2,1) and values (1,-2) the mean at unit scale
    # equals the zero mean. At zero scale it is -1/2.
    assert 2*1-2==0 and (1-2)!=0


def comparison(a,b,weak):
    # Compare a(x) to b(y) using one blocky relation per differing bit.
    levels = {u:i for i,u in enumerate(sorted(set(a+b)))}
    L = (len(a)+len(b)-1).bit_length()
    A = [levels[x] for x in a]
    B = [levels[x] for x in b]
    ans = []
    for k in reversed(range(L)):
        ans.append(([x>>(k+1) if (x>>k)&1 else -1 for x in A],
                    [x>>(k+1) if not ((x>>k)&1) else -2 for x in B]))
    if weak:
        ans.append((A,B))
    for x,y in product(range(len(a)),range(len(b))):
        assert sum(u[x]==v[y] for u,v in ans)==int(
            (a[x]>=b[y]) if weak else (a[x]>b[y]))
        counts['comparison entries with ties'] += 1
    return ans


def circuit():
    for n in range(1,6):
        T = 1<<n
        for case in range(4):
            # Adversarial equalities, exact fractions, tiny gaps.
            def coeff():
                return F(rng.randrange(-3,4), 2**(500 if case%2 else 0))
            A,B = [[coeff() for _ in range(T)] for _ in range(2)]
            C,D = [[rng.randrange(1,5) for _ in range(T)] for _ in range(2)]
            lo,hi = sorted([coeff(),coeff()])
            if lo==hi:
                hi += 1
            low = comparison([a-lo*c for a,c in zip(A,C)],
                             [lo*d-b for d,b in zip(D,B)], True)
            high = comparison([hi*c-a for a,c in zip(A,C)],
                              [b-hi*d for b,d in zip(B,D)],False)
            target = [[int(lo <= (a+b)/(c+d) < hi) for b,d in zip(B,D)]
                      for a,c in zip(A,C)]
            for char in (0,2,3,7):
                v = [rng.randrange(-9,10) for _ in range(T)]
                y = [0]*T
                for (x1,z1),(x2,z2) in product(low,high):
                    gates = Counter()
                    for u,w,val in zip(z1,z2,v):
                        gates[u,w] += val
                    for x,lab in enumerate(zip(x1,x2)):
                        y[x] += gates[lab]
                ideal = [sum(t*u for t,u in zip(r,v)) for r in target]
                assert all((s-t)%char==0 if char else s==t for s,t in zip(y,ideal))
                counts['depth-two circuit vectors'] += 1


def many_units():
    def add(x, y):
        return tuple(a+b for a,b in zip(x,y))

    def indices(b, d):
        if b == 0:
            yield ()
            return
        for i in range(d+1):
            for z in indices(b-1,d-i):
                yield (i,)+z

    def coeffs(points, orders):
        n = len(points)
        bound = max(1,max(abs(x) for m,v in points for x in m))
        V = max(1,max(abs(v) for _,v in points))
        cs = {}
        for alpha in orders:
            l = sum(alpha)
            smaller = [beta for beta in cs if all(b <= a for b,a in zip(beta,alpha))]
            def term(m,v):
                top = v*prod(t**a for t,a in zip(m,alpha))
                correction = sum(c*prod(comb(a,b)*t**(a-b) for a,b,t in zip(alpha,beta,m))
                                 for beta in smaller for c in [cs[beta]])
                return (F(top)-correction)/n
            terms = [term(m,v) for m,v in points]
            cs[alpha] = sum(terms)
            assert (cs[alpha]*n**(l+1)).denominator == 1
            assert all(abs(val)*n <= V*(2*bound)**l*factorial(l) for val in terms)
            counts['mixed partial bounds'] += 1
        return cs

    def equal(P,Q):
        coeff = Counter()
        for m,v in P:
            for w,y in Q:
                coeff[add(m,w)] += v-y
        return not any(coeff.values())

    for b,d in ((1,3),(2,2),(3,2),(6,1)):
        mons = list(indices(b,d))
        orders = sorted(indices(b,2*d),key=sum)
        for _ in range(12):
            n = rng.randint(2,6)
            def generate():
                return [(rng.choice(mons),rng.randrange(-3,4)) for j in range(n)]
            P,Q = generate(),generate()
            shift = tuple(rng.randint(-3,3) for j in range(b))
            R = [(add(m,shift),v) for m,v in reversed(P)]
            Cp,Cq,Cr = (coeffs(z,orders) for z in (P,Q,R))
            assert (Cp == Cq) == equal(P,Q)
            assert Cp == Cr and equal(P,R)
            counts['formal degree and shift pairs'] += 2
    # Three Sidon score levels and shifted value sums. The zeroth and
    # first partials agree, yet different masses expose a second-order split.
    E = [(1,0,0),(0,1,0),(0,0,1)]
    P = [(E[0],1),(E[1],-1),(E[0],0)]
    Q = [(E[0],1),(E[1],-1),(E[2],0)]
    orders = sorted(indices(3,2),key=sum)
    a,b = coeffs(P,orders),coeffs(Q,orders)
    assert min(sum(k) for k in a if a[k] != b[k]) == 2 and not equal(P,Q)
    counts['sharp Sidon order'] += 1
    # Pair-sum consistency is essential. Transforming 0,1,2 into
    # independent units destroys a formal equality of rational functions.
    U,V = [(0,0),(1,1),(1,0),(2,1)],[(0,0),(0,0),(1,1),(1,1)]
    assert equal([((m,),v) for m,v in U],[((m,),v) for m,v in V])
    assert not equal([(E[m],v) for m,v in U],[(E[m],v) for m,v in V])
    counts['broken pair-sum controls'] += 1


if __name__ == '__main__':
    table_check()
    delayed()
    circuit()
    rng.seed(58120)
    many_units()
    for name in sorted(counts):
        print(name,counts[name])
    print('PASS')
