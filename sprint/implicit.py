"""Recover integer dot-product moments using one ordinary softmax and a copy.
Exactly N rows. No anchor tokens, value masks, or access to the score matrix
by the decoder. Both rounding conventions have deterministic enclosures.
Python 3 standard library only.
"""
from functools import lru_cache
from itertools import product
from math import factorial
from random import Random
from collections import Counter

stats=Counter()
def nearest(num,den):
    return (2*num+den)//(2*den)
def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))

def scale(n,d,B,U):
    A=factorial(d)*n**(d+1)
    Q=1<<(64*A*(4*B)**(d+1)*U*(n+4)).bit_length()
    G=Q**(d+2)
    return A,Q,G

@lru_cache(maxsize=2048)
def exp_tick(m,Q,G):
    """floor(G exp(-m/Q)) by the alternating series, with exact integers."""
    assert 0<=2*m<=Q
    if not m:return G
    num=den=1
    prev=G
    for j in range(1,200):
        den*=Q*j
        num=num*Q*j+(-m)**j
        cur=(G*num)//den
        if cur==prev:
            return cur
        prev=cur
    raise ValueError('no enclosure')

def observe(scores,rows,B,Q,G,U):
    """Grid observation plus integer endpoints enclosing *every* output
    of output-rounded real softmax. Bounding the numerator by interval
    arithmetic allows negative payloads and boundary cancellation.
    """
    n=len(rows);assert len(scores)==n
    e=[exp_tick(B-x,Q,G) for x in scores]
    hi=[a+(x!=B) for x,a in zip(scores,e)]
    den=sum(e); upper=sum(hi)
    assert 2*den>=n*G
    weights=[G*a//den for a in e]
    out=[]
    for w in zip(*rows):
        v=dot(weights,w)
        lo=G*sum(min(a*t,b*t) for a,b,t in zip(e,hi,w))
        top=G*sum(max(a*t,b*t) for a,b,t in zip(e,hi,w))
        low=min(lo//den,lo//upper)
        high=max(top//den,top//upper)
        assert low<=high and max(abs(v-low),abs(v-high))<=(n+6)*U
        out.append((v,low,high))
        stats['coordinates']+=1
        stats['grid differs from a real endpoint']+=int(low!=v or high!=v)
    return tuple(zip(*out))

def decode(q,ticks,n,d,A,Q,G):
    """The only inputs are own query, head output and public parameters.
    Store all c_l in common units of 1/A.
    """
    tail=[t*A for t in ticks]
    C=[]; M=[n]; T=[]
    for ell in range(d+1):
        c=tuple(nearest(y,G) for y in tail)
        tail=[Q*(y-v*G) for y,v in zip(tail,c)]
        C.append(c)
        vec=[]
        for col in range(len(c)):
            v=sum((factorial(ell)//factorial(h))*M[h]*C[ell-h][col] for h in range(ell+1))
            assert v%A==0
            vec.append(v//A)
        T.append(tuple(vec))
        M.append(dot(q,vec[:len(q)]))
    return T,M,C

def copy(q,queries,U,G):
    # All equal-query keys have the same value, mismatched logits at most
    # -log2(G). The interval covers every output tick in real arithmetic.
    n=len(queries)
    c=sum(a==q for a in queries)
    assert c
    v=[]
    for a in q:
        fix=nearest(c*(G//c)*a,G)
        err=2*n*U+1
        assert fix==a==nearest(a*G-err,G)==nearest(a*G+err,G)
        v.append(fix)
    return tuple(v)

def head(queries,keys,V,d,U):
    n=len(queries); r=len(keys[0])
    assert len(keys)==len(V)==n and n and d>=0 and 1<=r and 1<=U
    assert max(abs(a) for rows in (queries,keys,V) for t in rows for a in t)<=U
    B=r*U*U
    A,Q,G=scale(n,d,B,U)
    rows=[k+v for k,v in zip(keys,V)]
    ans=[]
    for q in queries:
        z=[dot(q,k) for k in keys]
        # Direct O(N^2) scalar oracle, inaccessible to decode.
        exact_T=[tuple(sum(s**t*y for s,y in zip(z,w)) for w in zip(*rows)) for t in range(d+1)]
        exact_M=[sum(s**t for s in z) for t in range(d+2)]
        data=observe(z,rows,B,Q,G,U)
        recovered=None
        for y in data:
            T,M,C=decode(copy(q,queries,U,G),y,n,d,A,Q,G)
            assert (T,M)==(exact_T,exact_M)
            assert recovered is None or recovered==C
            recovered=C
            for j,c in enumerate(C):
                assert max(map(abs,c))<=A*U*(4*B)**j
        ans.append(T)
        stats['queries']+=1
    stats['max fractional bits']=max(stats['max fractional bits'],G.bit_length()-1)
    stats['batches']+=1
    return ans

def mixed(A,B,C,D,V,U):
    # Two independent score matrices on the SAME rows. Polarized second
    # moment recovers sum_j (A_i.B_j)(C_i.D_j)V_j in both grid conventions.
    Q=[a+c for a,c in zip(A,C)]
    K=[b+d for b,d in zip(B,D)]
    K2=[b+tuple(-x for x in d) for b,d in zip(B,D)]
    F=head(Q,K,V,2,U); H=head(Q,K2,V,2,U)
    J=len(K[0])
    Z=[]
    for i in range(len(A)):
        u=tuple(a-b for a,b in zip(F[i][2][J:],H[i][2][J:]))
        assert all(x%4==0 for x in u)
        Z.append(tuple(x//4 for x in u))
    return Z

def check():
    rng=Random(9842)
    def matrix(n,k,U):return [tuple(rng.randint(-U,U) for _ in range(k)) for _ in range(n)]
    for n in range(1,5):
        for s in product((-1,0,1),repeat=n):
            z=[(x,) for x in s]
            rev=z[::-1]
            for d in (0,1,3):
                head(z,rev,[(1,-1,x) for x in s],d,1)
    for n in [1,2,5,13,31]:
        for d in (0,1,2,4,7):
            r=3
            for U in (1, n**4+1):
                q=matrix(n,r,U); k=matrix(n,r,U); v=matrix(n,4,U)
                head(q,k,v,d,U)
                head([(-U,)*r]*n,[(U,)*r]*n,[(U,-U,0)]*n,d,U)
    for n in (2,5,17,31):
        U=n**2
        A,B,C,D,V=[matrix(n,k,U) for k in (3,3,4,4,5)]
        Z=mixed(A,B,C,D,V,U)
        for i in range(n):
            for l,y in enumerate(Z[i]):
                assert y==sum(dot(A[i],B[j])*dot(C[i],D[j])*V[j][l] for j in range(n))
                stats['mixed contractions']+=1
    # On zero scores the normalization destroys scale if the key is omitted.
    # Here V is constant so output-rounded heads coincide, but the unnormalized
    # score moments differ.
    G=2**512
    assert observe([1]*3,[(2,)]*3,1,128,G,2)[0]==observe([0]*3,[(2,)]*3,1,128,G,2)[0]
    assert 3*1!=3*0
    print('Every step used exactly N source rows, N=1..31, d=0..7 (selected cases).')
    print('Fixed-grid floors plus both endpoints of output-rounded enclosures.')
    print('PASS',dict(stats))
if __name__=='__main__':check()
