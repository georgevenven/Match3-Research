"""Four deterministic attention passes, no token positions.
Ordered counts with reuse and with three distinct indices. The terms sent
to the last pass are discounted *after* multiplying by the count. Both
grids use the integer / rigorous softmax interval checks in sliding.py.

Proof. Let B=ceil(sqrt(N)), T=N+1, M=N^4. For each distinct value v
of multiplicity s_v let r_v be its number of strictly smaller physical
tokens. No actual sorting is used. In pass 1 the eight base-B prefix
equality heads return next-digit means, so starting from the known
population N every row can successively multiply by the parent count
and round to recover its next prefix count and the count to its left.
The result is r_v, s_v and its ancestral counts. B^8 >= M.

Pass 2. Group starts r_v by floor(r_v/B). Each such preblock contains
at most B distinct values. Exactly its last value satisfies
r_v+s_v >= min(N, (floor(r_v/B)+1)*B). A single uniform head therefore
sends all preblock populations, distinct counts, and final values. For
nonnegative integer weights f_v use floor(T*f_v/s_v) per copy. Summing
the physical payloads loses at most sum(s_v-1)<T ticks against T*sum f_v,
so ceiling after division by T recovers the desired sum exactly. This
also gives the distinct rank in parallel using the same prefix queries
with f=1. The second copy head includes seven parent counts. The root
population is the public N. The distinct count distinguishes empty preblocks even at v=0.

Greedily merge adjacent nonempty preblocks until adding the next would
exceed 2B distinct values. Every closed group has at least B+1 values.
If d=number of distinct values and G=number of merged groups, then
d >= (G-1)(B+1)+1 and G <= B. Hence d-G^2 >= (G-1)(B-G) >= 0.
Thus each pair of offsets in [G]^2 has a distinct worker rank. The
entire list of population sizes, distinct sizes and maxima is common
after pass 2. Each row knows its own group and offset by distinct rank.

Pass 3. An ordered group triple has a unique minimum coordinate after
ties are broken by first index. Subtract that minimum, leaving the
chosen zero face and two offsets. Along this diagonal all three group
indices advance together. For each wrap w=0,1,2 only the first triple
whose maxima sum to at least wM can match, since each later minimum
exceeds the previous maximum in its own coordinate. Each rank thus
fetches three groups for each of nine jobs. A uniform head counts
physical worker destinations for every job. All group requests and
destinations are determined before this pass. Slot indicators and
their products by token values give multiplicities and exact values.
For each target x in the first group locally count b,c in the two
partner groups with x+b+c=wM. For reuse each contributes s_b*s_c.
For distinct indices the factor is (s_b-[x=b]) times the positive
part of s_c-[x=c]-[b=c]. This accounts for all index coincidences.

Pass 4. Send the two local counts in each target slot. Apply the same
T-discount to actual worker copies before summing. Known route sizes
recover exact sums, ceiling removes the discount, and adding all lanes
counts each ordered pair exactly once. For missing routes, query the
worker's own route and ignore the response. Inactive jobs contribute
zero and use group 0. All equality heads have a nonempty selected set.

In work/PosFree.lean the conservative bounds are 9,10,29,10 heads,
width m=512B including disjoint output channels and pass-local copies,
p=768L bits, depth 4, L=bit_length(4N(M+1)). Each selected head uses
three Q/K coordinates for -C(a-b)^2, C=192L on S=2^(192L), or 4L on
the smaller test grid. Integer payloads are <R=2^L. Any selected mean
has grid or boundary error <= (N R+1)/S, so multiplying by population
<=N and rounding is exact. Equality-copy heads preserve all needed
local variables. Even storing the raw fixed-point product before the
last floor needs at most R*S^2 ticks; projections select or zero
coordinates, and the largest logit has magnitude <=C R^2. Padding
does not increase these maxima. The full product is at most
4*29*512B*768L = O(sqrt(N) log N). Local maps are unrestricted.
After a linear number of local dictionary lookups in B per target a
worker has the counts; direct nested loops over sorted lists also work.
This is a mathematical construction with independent tests. It has no
Lean end-to-end network certificate.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from random import Random
from math import isqrt
from sliding import Layer, telemetry, divup

def run(x,direct=False,wide=False):
    n=len(x)
    M=n**4
    B=isqrt(n-1)+1
    T=n+1
    assert n>=2 and min(x)>=0 and max(x)<M
    net=Layer(n,M,direct,wide)
    z=[0]*n
    def copy(rows):
        packet=net.gather(x,x,[{0:1,**{i+1:v for i,v in enumerate(row)}} for row in rows],1+len(rows[0]))
        for a,row in zip(x,rows):
            assert net.fetch(packet[a],0,len(row)+1)==tuple(row)
    # Pass 1. Physical rank and multiplicity. All prefixes queried together.
    physical=z[:]
    mass=[n]*n
    inputs=[]
    for l in reversed(range(8)):
        pre=[a//B**(l+1) for a in x]
        dig=[a//B**l%B for a in x]
        inputs.append((pre,dig,mass[:]))
        y=net.gather(pre,pre,[{j:1} for j in dig],B)
        for i,(a,j) in enumerate(zip(pre,dig)):
            physical[i]+=sum(net.total(y[a],h,mass[i]) for h in range(j))
            mass[i]=net.total(y[a],j,mass[i])
    copy([(a,) for a in x])
    g=[p//B for p in physical]
    assert net.packet_count==9
    # Pass 2. Endpoint, diversity and population of every physical block,
    # and distinct rank. All payloads depend on pass 1 only.
    raw=net.gather(z,z,[{3*u:1,3*u+1:T//s,3*u+2:T*a//s if p+s>=min(n,B*(u+1)) else 0}
                            for a,p,s,u in zip(x,physical,mass,g)],3*B)[0]
    rank=z[:]
    for pre,dig,parent in inputs:
        y=net.gather(pre,pre,[{j:T//s} for j,s in zip(dig,mass)],B)
        for i,(a,j) in enumerate(zip(pre,dig)):
            rank[i]+=sum(divup(net.total(y[a],h,parent[i]),T) for h in range(j))
    # Each of the seven non-public parent populations is needed to rescale
    # a distinct-prefix mean in act2. Carry them on the same equality head.
    copy([(x[i],mass[i],g[i],*(parent[i] for _,_,parent in inputs[1:]))
          for i in range(n)])
    # Greedy merging is the same calculation on the same uniform output at every row.
    remap={}
    sizes=[]; pop=[]; top=[]
    for u in range(B):
        P=net.total(raw,3*u,n)
        c,e=[divup(net.total(raw,3*u+j,n),T) for j in (1,2)]
        assert 0<=c<=B
        if not c: assert not P; continue
        if not sizes or sizes[-1]+c>2*B:
            sizes.append(0);pop.append(0);top.append(0)
        remap[u]=len(sizes)-1
        sizes[-1]+=c;pop[-1]+=P;top[-1]=e
    d=sum(sizes); G=len(sizes)
    group=[remap[u] for u in g]
    off=[r-sum(sizes[:u]) for r,u in zip(rank,group)]
    assert G*G<=d and net.packet_count==19
    assert all(0<=j<sizes[u] for j,u in zip(off,group))
    # One rank per face coordinate. Copy workers have identical requests.
    def req(r,f,w):
        if r>=G*G:return None
        a=list(divmod(r,G));a.insert(f,0)
        if 0 in a[:f]:return None
        for t in range(G-max(a)):
            I=tuple(u+t for u in a)
            if sum(top[u] for u in I)>=w*M:return I
    lanes=list(product(range(3),repeat=2))
    # Pass 3. Uniform route populations + value and multiplicity at each offset.
    jobs=[[req(r,f,w) for f,w in lanes] for r in rank]
    dest=[[I[0] if I else 0 for I in row] for row in jobs]
    rc=net.gather(z,z,[{l*B+u:1 for l,u in enumerate(row)} for row in dest],9*B)[0]
    routes=[[net.total(rc,l*B+u,n) for u in range(B)] for l in range(9)]
    pay=[{2*j:1,2*j+1:a} for a,j in zip(x,off)]
    events=[[{} for _ in lanes] for _ in x]
    for l,(f,w) in enumerate(lanes):
        banks=[]
        for o in range(3):
            asks=[I[o] if I else 0 for I in (row[l] for row in jobs)]
            out=net.gather(asks,group,pay,4*B)
            bank={}
            for u,row in out.items():
                items=[]
                for h in range(sizes[u]):
                    s=net.total(row,2*h,pop[u])
                    v=net.total(row,2*h+1,pop[u])
                    assert s>0 and v%s==0
                    items.append((v//s,s))
                assert items[-1][0]==top[u]
                bank[u]=items
            banks.append(bank)
        # Identical physical copies are simulated once, then all send.
        packets={}
        for i,r in enumerate(rank):
            I=jobs[i][l]
            if I is None:continue
            if r not in packets:
                A,L,R=(bank[u] for bank,u in zip(banks,I))
                right=dict(R)
                V=Counter()
                for h,(a,_) in enumerate(A):
                    for b,s in L:
                        c=w*M-a-b
                        if c in right:
                            t=right[c]
                            V[2*h]+=s*t
                            V[2*h+1]+=(s-(a==b))*max(0,t-(a==c)-(b==c))
                packets[r]={j:v*T//mass[i] for j,v in V.items() if v}
            events[i][l]=packets[r]
    # The worker also needs its outgoing groups, job validity and the
    # sizes of the fetched blocks after pass 3. These data were known
    # before the pass from the common summary and local rank.
    copy([(x[i],group[i],off[i],mass[i],*dest[i],
           *(int(I is not None) for I in jobs[i]),
           *(z for I in jobs[i] for u in (I or (0,0,0)) for z in (sizes[u],pop[u])))
          for i in range(n)])
    assert net.packet_count==48
    # Pass 4. Read ordered counts in each lane. Empty routes query a known active key.
    answers=[[0,0] for _ in x]
    for l in range(9):
        asks=[u if routes[l][u] else dest[i][l] for i,u in enumerate(group)]
        out=net.gather(asks,[row[l] for row in dest],[row[l] for row in events],4*B)
        for i,(u,j) in enumerate(zip(group,off)):
            P=routes[l][u]
            if not P:continue
            for policy in [0,1]:
                answers[i][policy]+=divup(net.total(out[u],2*j+policy,P),T)
    copy([(x[i],off[i],*(routes[l][u] for l in range(9))) for i,u in enumerate(group)])
    assert net.packet_count==58
    return answers,G

def independent(x):
    n=len(x); M=n**4
    # Explicit pair sums on indices, then remove the three diagonals.
    sums=Counter((a+b)%M for a in x for b in x)
    doubles=Counter(2*a%M for a in x)
    m=Counter(x)
    def answer(a):
        reuse=sums[-a%M]
        return [reuse,reuse-2*m[-2*a%M]-doubles[-a%M]+2*(3*a%M==0)]
    return [answer(a) for a in x]

def main():
    rng=Random(775112)
    cases=Counter()
    def check(x,direct=False,wide=False):
        a,G=run(x,direct,wide)
        assert a==independent(x)
        cases['instances']+=1;cases['rows']+=len(x);cases['direct']+=int(direct)
        cases['depth four']+=1;cases['wide']+=int(wide)
        cases['strict positive']+=sum(j>0 for _,j in a)
        cases['max groups']=max(cases['max groups'],G)
    for n in range(2,10):
        M=n**4
        for x in combinations_with_replacement((0,1,M//3,M//2,M-2,M-1),n):
            check(x,n<=3,n<=4)
    print('Exhaustive six-value multisets',cases['instances'],flush=True)
    for n in (10,15,16,17,24,25,27,32,36,49,64,81,100,127,144,216,256):
        M=n**4
        seq=list(range(n))
        inputs=[[0]*n,[1]*(n//2)+[M-2]*(n-n//2),[i*n**3 for i in seq],
                [(i*i+i)%M for i in seq], [rng.randrange(M) for i in seq],
                [i if i<n//3 else M-n+i for i in seq],
                [max(0,i-2*n//3) for i in seq],
                [rng.randrange(1+isqrt(n))*(n**3) for i in seq]]
        for i,x in enumerate(inputs):
            rng.shuffle(x)
            if i==4:x[-1]=(-x[0]-x[1])%M
            check(x,direct=(n<=25),wide=(i in (2,4)))
    print(dict(cases));print(dict(telemetry));print('PASS')
if __name__=='__main__':main()
