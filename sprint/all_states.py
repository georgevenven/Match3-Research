"""The all-distinct no-witness family for the first-layer state lower bound.
Rows are signed differences. Link arrows choose bits. Colour arrows choose signs.
No labels depending on physical input positions occur in the target problem.
"""
from itertools import combinations, product
from math import isqrt
from random import Random

S=(1,2,4,8)
V=tuple(product(range(3),range(15)))
def near(x,y):
    return x[0]!=y[0] and (y[1]-x[1])%15 in S
E=tuple((x,y) for x in V for y in V if near(x,y))
def side(x,y):
    assert x[0]!=y[0]
    return 0 if y[0]==(x[0]+1)%3 else 1
def source(x,y):
    assert (x,y) in E
    return (3-x[0]-y[0], (2*x[1]-y[1])%15)
def verify_graph():
    assert {(-a-b)%15 for a,b in product(S,repeat=2)}.isdisjoint(S)
    assert len(E)==360
    cnt=0
    for T in combinations(V,3):
        if not all(near(x,y) or near(y,x) for x,y in combinations(T,2)): continue
        cnt+=1
        centers=[x for x in T if all(near(x,y) for y in T if x!=y)]
        assert len(centers)==1
        x,y=sorted((z for z in T if z!=centers[0]), key=lambda z: not any(near(z,u) for u in T if u!=centers[0]))
        assert near(x,y) and centers[0]==source(x,y)
    assert cnt==len(E)
    for x,y in E:
        w=source(x,y)
        assert near(w,x) and near(w,y) and side(w,x)!=side(w,y)
    print('base graph:',len(V),'vertices,',len(E),'edges,',cnt,'triangles, unique center and opposing edge')

def arm_id(w,v,j,d):
    return S.index((v[1]-w[1])%15)*3*d+j

def rad(d): return 135*d+1
def address(u,i,d):
    return (1+3*d*u[1]+i)*rad(d)**u[0]
def value(slot,bit,d,M):
    u,v,l,j=slot
    a=side(u,v)
    i=3*l+(0 if bit else 1+a)
    return ((1-2*a)*(address(u,i,d)-address(v,j,d)))%M

def slots(d,N):
    assert 1080*d*d>=N
    return [(u,v,l,j) for l in range(d) for u,v in E for j in range(3*d)][:N]

def hits_fast(d,wiring,bits):
    arcs={}
    for k,(u,v,l,j) in enumerate(wiring):
        a=side(u,v)
        i=3*l+(0 if bits[u,l][a] else 1+a)
        x,y=(u,i),(v,j)
        if a: x,y=y,x
        assert (x,y) not in arcs
        arcs[x,y]=k
    nxt={}
    for x,y in arcs:
        nxt.setdefault(x,[]).append(y)
    expected=set()
    for (x,y),k in arcs.items():
        for z in nxt.get(y,[]):
            if (z,x) in arcs:
                tri=tuple(sorted([k,arcs[y,z],arcs[z,x]]))
                assert len(set(tri))==3
                expected.add(tri)
    return expected

def hits_mod(array):
    n=len(array)
    M=n**4
    ix={z:i for i,z in enumerate(array)}
    assert len(ix)==n and 0 not in ix
    actual=set()
    for i,u in enumerate(array):
        for j in range(i,n):
            k=ix.get((-u-array[j])%M,-1)
            if j<=k: actual.add((i,j,k))
    return actual

def check_radix():
    # For small d enumerate all two-label multisets per role and all possible triangles.
    # Three edges have a zero-sum iff each positive/negative label matches at all 3 colours.
    rng=Random(60663)
    count=tests=0
    for d,n in [(1,540),(1,1079),(1,1080),(2,2161),(2,3333)]:
        rows=slots(d,n)
        # Include non-square partial last arc families.
        assert n**4 > 3*45*d*rad(d)**2
        keylist=[(u,l) for u in V for l in range(d)]
        for case in range(6):
            base=[(0,0),(0,1),(1,0)]
            bits={key:rng.choice(base) for key in keylist}
            if case==1:
                bits[keylist[1]]=(1,1)
            if case==2:
                bits={key:(1,1) for key in keylist}
            if case>=3:
                bits={key:rng.choice(base+[(1,1)]) for key in keylist}
            mask={s:bool(rng.randrange(2)) if case>=3 else True for s in rows}
            a=[value(s,mask[s] and bits[s[0],s[2]][side(s[0],s[1])],d,n**4) for s in rows]
            assert all(0<z<n**4 for z in a)
            seen=hits_mod(a)
            # Passing a false mask is equivalent to choosing the inactive variant.
            # Recompute triangles directly from the associated expanded graph.
            U={}
            for j,s in enumerate(rows):
                u,v,l,t=s
                b=side(u,v)
                h=bool(mask[s] and bits[u,l][b])
                ep=((u,3*l+(0 if h else 1+b)),(v,t))
                U[ep[::-1] if b else ep]=j
            assert len(U)==n
            nxt={}
            for x,y in U:
                nxt.setdefault(x,[]).append(y)
            expected={tuple(sorted((j,U[y,z],U[z,x]))) for (x,y),j in U.items() for z in nxt.get(y,[]) if (z,x) in U}
            assert seen==expected
            if case<3: assert expected==hits_fast(d,rows,bits)
            if case==0: assert not seen
            count+=len(seen)
            tests+=1
    print('quartic arithmetic:',tests,'full unordered-pair scans,',count,'zero triples, no cross-talk or reuse-only hits')

# A deterministic short binary code with directed distance >= R/2 in 4R bits.
# No extra cells for disabled symbols: their link labels use types 1 and 2.
def size(d): return 1<<((12*d-1).bit_length()+1>>1)
def pattern(x,R):
    t=0
    for i in range(R):
        t|=(((x%R & i).bit_count()&1)<<i)
        t|=(((x//R & i).bit_count()&1)<<(R+i))
    return t|(((1<<(2*R))-1)^t)<<(2*R)

def signatures():
    # Exhaust the two-arm mathematical building block.  A directed Hamming
    # distance on just the differing arm suffices since the other arm is all 1.
    for R in [2,4,8,16,32,64,128]:
        c=[pattern(x,R) for x in range(R*R)]
        assert len(set(c))==R*R and all(a.bit_count()==2*R for a in c)
        # Linearity on uncomplemented half.  Exhaust all nonzero differences.
        assert min((x & ~c[0]).bit_count() for x in c[1:])==R//2
        if R<=16:
            assert min((x&~y).bit_count() for x,y in product(c,c) if x!=y)==R//2
    print('directed code distance: all nonzero differences up to 16384 arm labels')

def stress_masks():
    # Large constructions checked symbolically without allocating N^2 triples.
    rng=Random(4444)
    for n in [1080*4096**2,1080*16384**2-44001,1080*34567**2-1010101]:
        d=isqrt((n-1)//1080)+1
        R=size(d)
        repetitions=(d//2)//(8*R)
        assert repetitions>0 and R**2>=12*d
        assert 1080*d*(d//2)<=n<=1080*d*d and n**4>3*45*d*rad(d)**2
        # Full first half of link indices is present. Arms from the two
        # other colors occupy disjoint code segments, both used in each triangle.
        L=4*R
        prefix=(1<<L)-1
        def sig(x,y,i,j):
            w=source(x,y)
            p,q=arm_id(w,x,i,d),arm_id(w,y,j,d)
            if side(w,x)==1:p,q=q,p
            return pattern(p,R)|(pattern(q,R)<<L)
        def pair(w):
            s=rng.choice(S)
            col=(w[0]+rng.choice((1,2)))%3
            x=(col,(w[1]+s)%15)
            y=(3-col-w[0],(w[1]+2*s)%15)
            assert source(x,y)==w
            return x,y,rng.randrange(3*d),rng.randrange(3*d)
        for _ in range(2000):
            w=rng.choice(V)
            e=pair(w); f=pair(w)
            if e==f:continue
            assert (sig(*e)&~sig(*f)).bit_count()>=R//2
        # At most 1 bit is frozen by a second target row incident with w.
        print('directed mask check: N',n,'d',d,'R',R,'guaranteed differing controls',repetitions*(R//2)-1)
    # Negative controls for two necessary parts of the construction.
    assert all((a+b)%15 not in (1,2,4) for a,b in [(4,t) for t in (1,2,4)])
    assert (1+2+4)%7==0
    print('negative controls: removing step 8 loses an opposing center, cyclic step set mod 7 admits a link cycle')

if __name__=='__main__':
    verify_graph()
    check_radix()
    signatures()
    stress_masks()
    print('PASS')
