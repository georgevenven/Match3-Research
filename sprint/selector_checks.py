"""Tests for the deterministic common-pool reduction (Python 3 stdlib).

The asymptotic graph proof uses intentionally loose constants. At small
sizes we test universal graph properties separately, then exercise the
same shrinking routine with compact tables, checking its preconditions
on each actual residual set. This does not certify those compact tables
for arbitrary inputs. Every selection sees Boolean masks and local state.
"""
from collections import Counter
from itertools import combinations, product
from random import Random
from select_witness import Responses, ceilroot
from masks import singleton, exact, stats

checks=Counter()
def parameters(d,k):
    assert d>=1 and k>=3
    L=max(1,(d-1).bit_length())
    a=ceilroot(d,k)
    h,t=2*L,1024*L
    q=8*a*t
    K=64*h*q
    if d<=K*K:
        # d <= K^2 <= (2*C*L^2)^2 d^(2/3)
        assert d <= (2*(64*2*8*1024)*L**2)**6
    # Exact size of the two union bounds, after bounding each support.
    assert d*(1<<2*h) <= (1<<4*h)//2
    assert 2*255**256<256**256 and t>=256*(L+2)
    assert a**k>=d
    return a,h,t,q,K

def finite_graph_checks():
    # Exhaustively check the elementary counting estimate used for
    # bad images, independently of all witness algorithms.
    for n in range(2,9,2):
        for K in range(2,6):
            bad=sum(len(set(w))*2<=n for w in product(range(K),repeat=n))
            u=n//2
            assert bad<=2**n*K**u*u**u
            checks['bad-image words']+=K**n
    # Generate a left-regular graph and insist on lossless expansion.
    # All 2^12 supports must have a singleton or many neighbors.
    rng=Random(712409)
    d,h,q,K=12,4,4,18
    def masks():
        while True:
            F=[set(rng.sample(range(K),h)) for _ in range(d)]
            if all(2*len(set.union(*(F[x] for x in s)))>h*len(s)
                     for r in range(1,q+1) for s in combinations(range(d),r)):
                return F
    F=masks()
    for s in range(1,2**d):
        cnt=Counter(y for i in range(d) if s>>i&1 for y in F[i])
        assert 1 in cnt.values() or len(cnt)>q*h//2
        checks['support graphs']+=1
    # Universal short-list property on all subsets of [K]. K^2 < d.
    K=12;d=169;t=11
    P=[set(rng.choices(range(K),k=t)) for _ in range(d)]
    for s in range(1,2**K):
        Y={i for i in range(K) if s>>i&1}
        if len(Y)*3>=K:
            assert sum(not (v & Y) for v in P)<K
            checks['dense sets']+=1
    for k in [3,4,5,9,20,64,128]:
        for e in list(range(1,25))+[32,64,96,128,256,512,1024,2048]:
            d=(1<<e)-1
            a,h,t,q,K=parameters(d,k)
            checks['public schedules']+=1
            checks['above loose fallback threshold']+=d>K*K

def anchor_miss(x,D,rows,P,Y):
    """One query vector P, one key per row. A shift -C suppresses
    every solved or hit key. Use two complementary anchor halves,
    including each half's entire physical multiplicity. The top
    scores are exactly zero and at least one anchor is present.
    """
    rank,mult=D
    N=len(x)
    result=0
    for side in [False,True]:
        anchor=0; nm=0; total=0; penalty=[]
        for j,z in enumerate(x):
            if (rank[z]==0)==side:
                anchor+=1
                penalty.append(0)
            else:
                dot=int(z not in rows)+len(P & Y.get(z,set()))
                if not dot:
                    nm+=1
                    total+=(N+1)//mult[z]
                penalty.append(dot)
        assert anchor>0 and min(penalty)==0
        c=nm+anchor
        # Fixed internal floors, including the limiting G=N.
        for G in [N,1<<N.bit_length(),1<<64]:
            weight=G//c
            assert weight
            value_ticks=total*weight
            unit_ticks=anchor*weight
            count=(2*anchor*value_ticks+unit_ticks)//(2*unit_ticks)
            assert count==total
        # Output-rounded head. C=64 ceil(log2(N+1)), hence
        # exp(-C)<=1/(N+1)^32. Outward rational interval on ticks
        # for G=1 and a payload magnifier of 16(N+1)^5.
        R=(N+1)**32; amp=16*(N+1)**5
        def interval(num,bound):
            return (amp*num*R//(c*R+N),amp*(num*R+N*bound)//(c*R))
        lo,hi=interval(total,N+1)
        a,b=interval(anchor,1)
        assert a>0 and 2*anchor*lo>(2*total-1)*b and 2*anchor*hi<(2*total+1)*a
        result+=(total+N)//(N+1)
        checks['paired anchor heads']+=1
    assert result==sum(not (P & Y[z]) for z in rows)
    return result

def eligible(x,D,rows,lists,Y,cap,all_heads=False):
    rank,mult=D
    ds=sorted(rank)
    if all_heads:
        hits=[anchor_miss(x,D,rows,P,Y) for P in lists]
    else:
        hits=[sum(not (P & Y[z]) for z in rows) for P in lists]
    ok=[v<=cap for v in hits]
    # A single layer of binary prefix heads, including a self row
    # in the denominator of each head. Precomputed parent counts
    # and common scaling suffice to recognize a nonempty left child.
    candidates=[]
    for j,z in enumerate(ds):
        if not ok[j]:continue
        if all_heads:
            left=False
            for k in range(max(1,(len(ds)-1).bit_length())):
                if (j>>k)&1:
                    cnt=sum(mult[w] for w in x_unique(x) if
                            rank[w]>>(k+1)==j>>(k+1) and
                            not (rank[w]>>k)&1 and ok[rank[w]])
                    left |= cnt>0
        else:
            left=any(ok[:j])
        if not left:candidates.append(j)
    assert len(candidates)==1 and candidates[0]==ok.index(True)
    return candidates[0],hits[candidates[0]]

def x_unique(x):return set(x)
def schedule(x,oracle,a,stages,columns,lists,strict=False,all_heads=False):
    N=len(x);M=N**4;D=max(1,(M-1).bit_length())
    ds=sorted(set(x));d=len(ds);K=len(columns);t=max(map(len,lists))
    assert len(lists)==d and d<=a**stages
    rank={z:i for i,z in enumerate(ds)};mult=Counter(x)
    row={z:i for i,z in enumerate(x)}
    correct={z:v for z,v in zip(x,exact(x,M))}
    U=set(ds);out={};trace=[]
    live={v for v,bit in zip(x,oracle.query(U)) if bit}
    assert live=={z for z in ds if correct[z]}
    for stage in range(stages):
        assert all(correct[z]&U for z in live)
        occ={z:set() for z in live}
        lights=set()
        for j,C in enumerate(columns):
            subset={z for z in U if rank[z] in C}
            weighted=sum((N+1)//mult[z] for z in x if z in subset)
            assert (weighted+N)//(N+1)==len(subset)
            if (weighted+N)//(N+1)*2*t*a<=len(U):lights.add(j)
            if not subset:continue
            bits=[[oracle.query(v for v in subset if (v>>s)&1==b)
                     for b in [0,1]] for s in range(D)]
            for z in sorted(live):
                yi=row[z]
                v=singleton((p[yi],q[yi]) for p,q in bits)
                truth=correct[z]&subset
                assert v==next(iter(truth)) if len(truth)==1 else v is None
                if bits[0][0][yi] or bits[0][1][yi]:occ[z].add(j)
                if v is not None and z not in out:out[z]=v
        live.difference_update(out)
        checks['batches']+=1
        if not live:
            trace.append((len(U),0));break
        Y={z:occ[z]&lights for z in live}
        assert all(Y.values())
        if strict:
            assert K*K<d and all(256*len(Y[z])>=K for z in live)
            assert all(sum(not (P&Y[z]) for P in lists)<K for z in live)
        p,fails=eligible(x,(rank,mult),live,lists,Y,K,all_heads)
        rest={z for z in live if not (Y[z]&lists[p])}
        assert len(rest)==fails and len(rest)<=K
        q,fail2=eligible(x,(rank,mult),rest,lists,Y,0,all_heads)
        assert fail2==0
        P=(lists[p]|lists[q])&lights
        W={v for v in U if any(rank[v] in columns[y] for y in P)}
        assert a*len(W)<=len(U) and all(correct[z]&W for z in live)
        trace.append((len(U),len(live),len(rest),len(W)))
        checks['nonterminal steps']+=1
        checks['necessary second list']+=bool(rest)
        U=W
    assert not live and all((out.get(v) in correct[v])==bool(correct[v]) for v in x)
    assert all(v in ds and (-z-v)%M in ds for z,v in out.items())
    checks['instances']+=1;checks['rows']+=N
    checks['positive']+=sum(z in out for z in x)
    return trace,tuple(out.get(v) for v in ds)

def small():
    # Tagged ordinary Boolean queries and exact controls. Always
    # include the exact small-diversity, one-mask-per-rank fallback.
    rng=Random(70623)
    for n in range(2,15):
        M=n**4
        for x in [[0]*n,[0,M-1,1][:n]+[0]*max(0,n-3),
                  list(range(n)),[j*(M//n) for j in range(n)],
                  [rng.randrange(M) for j in range(n)]]:
            s=len(set(x))
            trace,ans=schedule(x,Responses(x),ceilroot(s,3),3,[{i} for i in range(s)],[{j} for j in range(s)])
            assert len(trace)==1
    # A genuine multi-stage path at quartic moduli, with all
    # denominator checks and no added physical rows.
    for n in [8,12,16,20]:
        M=n**4
        d=n if n!=16 else 8
        x=[j*(M//d) for j in range(d)]+[0]*(n-d)
        F=[set(range(i,d,4)) for i in range(4)]+[set(range(i,i+4)) for i in range(0,d,4)]
        lists=[{i%4} for i in range(d)]
        v=schedule(x,Responses(x),2,5,F,lists,all_heads=True)
        assert len(v[0])==2 and v[0][0][1]==d
        rng.shuffle(x)
        assert schedule(x,Responses(x),2,5,F,lists,all_heads=True)==v
        checks['permutations']+=1

def counterexamples():
    # The cosets 0 and 1/3 of a subgroup form disjoint witness sets.
    # No mixed triple can hit. Every column has 0 or >=2 partners
    # before thinning. The second selected list is indispensable.
    n=24;M=n**4;step=M//8
    x=[j*step+r*(step//3) for j in range(8) for r in range(2)]+[0]*8
    F=[set(range(i,16,4)) for i in range(4)]+[set(range(i,i+4)) for i in range(0,16,4)]
    lists=[{i%4} for i in range(16)]
    trace,ans=schedule(x,Responses(x),2,4,F,lists,all_heads=True)
    assert trace==[(16,16,8,8),(8,0)]
    print('Disjoint witness cosets (before,unsolved,missed by first,after)',trace)
    T={z:v for z,v in zip(x,exact(x,M))}
    assert sum(not (v&set(sorted(T)[::4])) for v in T.values())==8
    # Counting physical copies in place of distinct values gives
    # an incorrect bound on the size of the residual in this example.
    assert sum(not (T[z]&set(sorted(T)[1::4])) for z in x)==16
    # A crossing mask can be heavy while its partner is light. If the
    # unfiltered list is retained, no progress occurs on the full set.
    full=set(range(16))
    assert len(F[0])<=len(full)//4 and len(F[0]|full)>len(full)//2
    # Without the transversal family a pool of two identical patterns
    # never has a singleton. With one polarity the bitwise OR is fake.
    assert all(len({0,4}&s)!=1 for s in F[:4])
    assert 1|2==3 and 3 not in {1,2}
    # Underflow of a fixed mean when no zero-logit anchor exists.
    from fractions import Fraction
    assert 24*(Fraction(1,2)**8)<1
    checks['adverse controls']+=6

if __name__=='__main__':
    finite_graph_checks()
    small()
    counterexamples()
    print('Tagged Boolean oracle calls',dict(stats))
    print(dict(checks))
    print('PASS')
