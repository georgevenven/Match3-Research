"""Exact dyadic mirror for the five-pass, support-adaptive counter.

Use Python 3.12 and python-flint 0.9.0. The dense branch uses Arb to
certify every exponential, root of unity and interpolation floor. Decode
both index conventions. The block branch reuses check_block_counts and
switches its radix and its column count locally. Padding with zeros and
identity projections is elided, as are identical output rows.
"""
from __future__ import annotations
from collections import Counter
from functools import cache
import itertools
import random
from unittest.mock import patch

from flint import arb, ctx, fmpq, fmpz
import check_block_counts as blocks
import check_means as means
from check_matchk import _certify_weights, binary_phase_sum, certified_floor, verify_grid

stats = Counter()


def oracle(x, m):
    rows = [[], []]
    for i,a in enumerate(x):
        for strict, row in enumerate(rows):
            row.append(sum((a+b+c) % m == 0 and
                           (not strict or (i!=j and i!=k and j!=k))
                           for j,b in enumerate(x) for k,c in enumerate(x)))
    return tuple(rows)


@cache
def constants(L):
    verify_grid(L)
    return tuple((fmpz(r), fmpz(i)) for r,i in _certify_weights(L, False)[0])


@cache
def root(L, m, a):
    assert 0 <= a < m
    with ctx.workprec(400*L + 160):
        s,c = arb.sin_cos_pi_fmpq(fmpq(2*a, m))
        scale = arb(2)**(192*L)
        return (fmpz(certified_floor(c*scale,"root cosine")),
                fmpz(certified_floor(s*scale,"root sine")))


@cache
def exp_grid(L, tick):
    stats["exponential_floors"] += 1
    assert tick <= 0
    if tick == 0:
        return fmpz(1) << (192*L)
    with ctx.workprec(256*L + 128):
        scale = arb(2)**(192*L)
        return fmpz(certified_floor((arb(tick)/scale).exp()*scale, "exp"))


def times(a,b):
    x,y = a
    u,v = b
    return x*u-y*v, x*v+y*u


def bank(L, m, q, src, marker, signals):
    """Signals are a list of length-N columns of integer complex pairs."""
    f = 192*L
    S = fmpz(1) << f
    bp = [binary_phase_sum(L, m, q, t) for t in src]
    assert all(z == 0 for z,a in zip(bp,marker) if a)
    acc = [[0,0] for _ in signals]
    for h,w in enumerate(constants(L)):
        slope = (-h*S)//(4*L*m)
        e = [exp_grid(L, slope*t) for t in bp]
        Z = sum(e)
        assert Z >= S
        p = [(u << f)//Z for u in e]
        def head(col):
            return sum((v*a) >> f for v,a in zip(p,col,strict=True))
        z = head(marker)
        assert z > 0 and z.bit_length() <= f+1
        for c,s in enumerate(signals):
            v = tuple((head(a[k] for a in s) << f)//z for k in (0,1))
            r,i = times(w,v)
            acc[c][0] += r
            acc[c][1] += i
        stats["head_rows"] += 1
    return tuple((r >> f,i >> f) for r,i in acc)


def count_dense(x,m,B,L,rank,D,multiplicities,ablate=""):
    n = len(x)
    f = 192*L
    S = fmpz(1) << f
    # Broadcast rank zero by an exact equality gather. Metadata is constant on ties.
    smallest = [v for v,r in zip(x,rank) if r == 0]
    base = int((sum(smallest)*(S//len(smallest)) + S//2)//S)
    assert all(z == base for z in smallest)
    if len(smallest) > 1:
        stats["repeated_anchor"] += 1
    marker = [S//t if a==base else fmpz(0) for t,a in zip(multiplicities,x)]
    assert m <= B*D and D == len(set(x))
    if B*D>m:
        stats["padding"] += 1
    result = []
    transform = {}
    for l in range(3):
        src = tuple(((2 if l==2 else 1)*(xj-base)) % m for xj in x)
        ask = tuple(((2*xi+base) if l==1 else (xi+2*base)) % m for xi in x)
        if src not in transform:
            sv = [[root(L,m,(off*D*z)%m) for z in src] for off in range(B)]
            transform[src] = {r: bank(L,m,r,src,marker,sv) for r in set(rank)}
        spectra = transform[src]
        def payload(j,c):
            r = rank[j]
            if r+c*D >= m:
                return 0,0
            y = spectra[r][c]
            den = 1 if ablate == "copy" else multiplicities[j]
            if l == 0:
                y = times(y,y)
                den *= S
            return y[0]//den, y[1]//den
        v = [[payload(j,c) for j in range(n)] for c in range(B)]
        out = {}
        for u in set(ask):
            values = bank(L,m,u,rank,marker,v)
            a = [times(root(L,m,0 if ablate=="phase" else (c*D*u)%m),z)
                 for c,z in enumerate(values)]
            re,im = tuple(sum(z[k] for z in a)//(S*m) for k in (0,1))
            y = int((re + S//2)//S)
            if not ablate:
                err = abs(re - S*y) + abs(im)
                assert err*2 < S
                stats["slack_bits"] = min(stats.get("slack_bits",10**9),
                                          f-int(err.bit_length()))
            out[u] = y
        result.append([out[u] for u in ask])
    c,a,b = result
    strict = [max(0,u + 2*int((3*v)%m==0) - 2*s - t)
              for u,v,s,t in zip(c,x,a,b)]
    return c,strict


def check(x,m,B,forced=False):
    n = len(x)
    L = blocks.compute_L_counts(n,m)
    y = oracle(x,m)
    mr = means.run_mean_rank_two_layers(list(x),L,2,L)
    D = mr.layer2_D[0]
    assert all(d==D for d in mr.layer2_D)
    assert (D<=B**2 or m<=B*D) and (forced or m<=B**3)
    if D<=B**2:
        # TrimWire agrees on all slots below the cutoff. Constant suffix
        # columns after the cutoff share their last live representative.
        with patch.object(means,"radix_A",lambda _:2), \
             patch.object(blocks,"slot_limit",lambda _:min(blocks.math.isqrt(n)+2,B+3)):
            r = blocks.run_five_layer_counts(x,m,H_override=L)
        assert r.w<=B+2 and r.G<=B
        got = r.out_reuse,r.out_strict
        stats["small"] += 1
    else:
        got = count_dense(x,m,B,L,mr.layer2_rank,D,mr.layer1_copies)
        stats["dense"] += 1
    assert got==y,(x,m,B,got,y)
    stats["inputs"] += 1
    stats["rows"] += n
    stats["strict_positives"] += sum(t>0 for t in y[1])
    stats["policy_differences"] += sum(a!=b for a,b in zip(*y))


def main():
    rng=random.Random(20261214)
    # Small-support path and the switch at D = B^2.
    for m in range(1,9):
        B=1 if m==1 else 2
        for x in itertools.combinations_with_replacement(range(m),3):
            check(x,m,B)
    for n in (8,17,32,64):
        for a in (3,4):
            for D in (1,3,4):
                x=[rng.randrange(D) for _ in range(n)]
                x[:D]=range(D)
                x=[(n**a-v)%n**a for v in x]
                rng.shuffle(x)
                check(x,n**a,2,True)
    for x,m in [([0,1,1,2,3],6), ([1,1,1,2,3,4],6),
                ([2,2,2,3,4,5,5],7), ([0,1,1,2,3,0,0],8)]:
        check(x,m,2)
    print("Small branch",dict(stats),flush=True)
    # Exact limiting sizes, repeated anchors, centered and noncentered roots,
    # a non-power-of-two mean, last-channel padding and a nonsquare alphabet.
    for x,m,B in [([0,1],2,1),([2,2,0,1],3,1),([0,1,2,3,4],5,2),
                  ([1,2,3,4,5],6,2),([1,1,2,3,4,5],6,2),
                  ([1,1,1,2,3,4,5],6,2),([0,1,2,3,4,5,5],6,2),
                  ([2,2,3,4,5,6],7,2),([7,6,4,1,1,2],8,2),
                  ([0,1,2,3,4,5,6,7],8,2)]:
        check(x,m,B,B==1)
        print("Dense",x,"mod",m,"width parameter",B,"passed",flush=True)
    z=[7,6,4,1,1,2]
    for tag in ("copy","phase"):
        got=count_dense(z,8,2,18,[4,3,2,0,0,1],5,[1,1,1,2,2,1],tag)
        assert got!=oracle(z,8)
        print("Negative control",tag,"triggered")
    print("PASS",dict(stats))


if __name__=="__main__":
    main()
