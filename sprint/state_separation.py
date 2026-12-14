"""Stress the disjoint input distribution and first-state separation argument.
No learned parameters or approximation. Every test uses exactly N entries modulo N^4.
"""
from itertools import product, combinations
from math import isqrt, log2
from random import Random

def make(n,d,probes,mask,a,b):
    g=isqrt(n-1)+1
    B=4*g*g
    U=B*(d+1)
    M=n**4
    assert M>400*U and 0<probes<=n-2*g*d and probes<=g*g
    assert all(len(to)==g for pair in mask for to in pair)
    out=[M-16*U-q for q in range(probes)]
    for l, (I,J) in enumerate(mask):
        out.extend(4*U+B*l+i+32*U*(1-int(I[i] and a[l])) for i in range(g))
        out.extend(12*U-B*l+g*j+32*U*(1-int(J[j] and b[l])) for j in range(g))
    out.extend(96*U+h for h in range(n-len(out)))
    assert len(out)==n==len(set(out)) and min(out)>0 and max(out)<M
    return out

def mask_bits(mask,q,g):
    return frozenset(l for l,(I,J) in enumerate(mask) if I[q%g] and J[q//g])

def test(n,mask,p,a,b,full=True):
    d=len(mask)
    x=make(n,d,p,mask,a,b)
    g=isqrt(n-1)+1
    M=n**4
    F={l for l in range(d) if a[l] and b[l]}
    actual=set()
    inv={v:i for i,v in enumerate(x)}
    if full:
        for i,y in enumerate(x):
            for j in range(i,n):
                k=inv.get((-y-x[j])%M)
                if k is not None and j<=k:
                    actual.add((i,j,k))
    else:
        for q in range(p):
            for j,y in enumerate(x):
                k=inv.get((-x[q]-y)%M)
                if k is not None and j<=k:
                    assert q<=j
                    actual.add((q,j,k))
    claimed=set()
    for q in range(p):
        for l in F & mask_bits(mask,q,g):
            claimed.add((q,p+2*g*l+q%g,p+2*g*l+g+q//g))
    assert actual==claimed, (n,p,d,a,b,actual^claimed)
    return {i for t in actual for i in t},len(actual)

def short_masks(g,d,rng):
    # A binary code of length d built via sampled parity coordinates.
    # Each of two copies is paired with the full opposite coordinate.
    assert d>=1
    k=(g-1).bit_length()
    for attempt in range(2000):
        P=[rng.randrange(1<<k) for _ in range(d)]
        if min(sum((x&z).bit_count()%2 for z in P) for x in range(1,1<<k))*4>=d:
            break
    else: raise ArithmeticError
    all_ones=[1]*g
    H=[[(x&z).bit_count()%2 for x in range(g)] for z in P]
    return [(h,all_ones) for h in H]+[(all_ones,h) for h in H]

def main():
    rng=Random(782449)
    cases=zero=triples=0
    # Include absent bits, edges and inactive masks. Test all unordered triples,
    # including the diagonal cases i=j, j=k, i=k and all padding mixtures.
    for n,d in [(19,1),(39,2),(57,3),(88,4),(144,5)]:
        g=isqrt(n-1)+1
        for rep in range(3):
            masks=[([rng.randrange(2) for _ in range(g)],[rng.randrange(2) for _ in range(g)]) for _ in range(d)]
            p=rng.randint(1,n-2*g*d)
            for bits in product((0,1),repeat=2*d):
                a,b=bits[:d],bits[d:]
                hits,t=test(n,masks,p,a,b)
                cases+=1
                triples+=t
                if not any(u*v for u,v in zip(a,b)):
                    assert not hits
                    zero+=1
    print('exhaustive pairs of bit vectors',cases,'including disjoint',zero,'total witnesses',triples)
    # Small explicit simultaneous separating example from a complete binary code.
    n=1296
    g=isqrt(n-1)+1
    H=[[(i>>j)&1 for i in range(g)] for j in range((g-1).bit_length())]
    mask=[(h,[1]*g) for h in H]+[([1]*g,h) for h in H]
    d=len(mask)
    p=n-2*g*d
    signatures=[mask_bits(mask,q,g) for q in range(p)]
    assert p==len(set(signatures))
    for l in range(d):
        u=[int(j==l) for j in range(d)]
        hits,t=test(n,mask,p,u,u)
        assert {q for q in hits if q<p}=={q for q in range(p) if l in signatures[q]}
    print('one-bit separation using actual hits',n,'rows',p,'probes',d,'bit positions',p*(p-1)//2,'probe pairs')
    # Larger code lengths and padding without materializing all quadratic pairs.
    for n in [400000,1000003,2000033]:
        g=isqrt(n-1)+1
        h=12*(g-1).bit_length()+10
        mask=short_masks(g,h,rng)
        p=n-4*g*h
        assert p>0
        for _ in range(10000):
            v,w=rng.sample(range(p),2)
            A=mask_bits(mask,v,g);B=mask_bits(mask,w,g)
            assert 8*max(len(A-B),len(B-A))>=h
        print('mask distances certified with parity codes',n,'rows',p,'probes',2*h,'bit positions')
    assert log2(100)<7 and log2(19683/16384)/9>1/35
    assert (2/(3**0.75))**6<.5
    # Choose h >= 2048*(communication+log N) per coordinate, 2h variables.
    # Corrected by 8x directional distance, giving 2^(7*C-h/280) per target pair.
    assert 2048/280>7
    print('PASS')
if __name__=='__main__': main()
