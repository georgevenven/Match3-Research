"""Small exhaustive checks for two restricted strategies on actual quartic inputs.
The output is Boolean with index reuse. This never assumes that an arbitrary
attention network must expose the per-edge predicates being tested.
"""
from itertools import product
from math import isqrt

def quartic_edge_table(n):
    # n bits persist across all probes. About 2*sqrt(n) fixed probes.
    s = isqrt(n-1)+1
    t = (n+s-1)//s
    N = s+t+n
    M = N**4
    left = [4*n+i for i in range(s)]
    right = [12*n+s*j for j in range(t)]
    cells = tuple((q % s,s+q//s) for q in range(n))
    diagrams=set()
    final_vectors=set()
    for f in product((0,1),repeat=n):
        table = [M-(16*n+q) if f[q] else M-(27*n+q) for q in range(n)]
        x=left+right+table
        assert len(x)==len(set(x))==N and all(0<=a<M for a in x)
        pairs=tuple(int((-x[i]-x[j])%M in x) for i,j in cells)
        assert pairs==f
        diagrams.add(pairs)
        # Crucial distinction. Final outputs on the small probe set involve
        # only their row/column ORs, and do NOT encode the full n-bit table.
        v=tuple(int(any((-a-b)%M in x for b in x)) for a in left+right)
        assert all(v[i]==int(any(f[q] for q,(u,z) in enumerate(cells) if i in (u,z)))
                   for i in range(s+t))
        final_vectors.add(v)
    assert len(diagrams)==2**n
    if n>=4: assert len(final_vectors)<len(diagrams)
    return N,s+t,len(diagrams),len(final_vectors)

def lift(n):
    # Dense all-solution family.
    a=[n**3*j for j in range(n)]
    assert sum((u+v+w)%(n**4)==0 for u,v,w in product(a,repeat=3))==n*n
    answers=[int(any((u+v+w)%(n**4)==0 for v,w in product(a,repeat=2))) for u in a]
    assert answers==[1]*n

if __name__=='__main__':
    print('independent bits, N, probe rows, different edge arrays, different outputs on probes')
    for n in range(1,15):
        print(n,*quartic_edge_table(n))
    for n in range(2,50): lift(n)
    print('PASS')

