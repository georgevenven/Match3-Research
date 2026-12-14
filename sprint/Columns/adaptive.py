#!/usr/bin/env python3
"""Exact probes of the adaptive prefix argument and its combinatorics."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb
from random import Random

def subsets(U,k):
    return [frozenset(s) for l in range(k+1) for s in combinations(sorted(U),l)]

def cover(families,k,L,U):
    q=2*k+1
    H=set()
    D={i:set() for i in families}
    C={i:set() for i in families}
    current=dict(families)
    removed=set()
    for step in range(q):
        chosen={}
        for i,lst in current.items():
            T,W=set(),set()
            for t,S in lst:
                assert len(S)<=q-1-step and not S&H
                if t not in T and not W&S:
                    W.update(S)
                    T.add(t)
            if len(T)>=L:
                removed.add(i)
                C[i].clear()
                D[i].clear()
            else:
                chosen[i]=W
                D[i].update(T)
        occ=Counter(z for S in chosen.values() for z in S)
        J={z for z,v in occ.items() if v>U}
        assert len(J)*U<=len(families)*q*L
        H.update(J)
        nex={}
        for i,W in chosen.items():
            C[i].update(W-J)
            out=[]
            for t,S in current[i]:
                if t not in D[i] and not S&C[i]:
                    assert S&J
                    out.append((t,S-J))
            if out:
                nex[i]=out
        current=nex
    assert not current
    for i,fam in families.items():
        if i not in removed:
            for t,S in fam:
                assert t in D[i] or S&C[i]
        assert max(len(C[i]),len(D[i]))<=q*q*L
    assert all(v<=q*U for v in Counter(z for C0 in C.values() for z in C0).values())
    return len(H),len(removed)

def test_cover():
    rng=Random(548)
    stats=Counter()
    for k in range(1,5):
        for _ in range(120):
            np=rng.randrange(4,38)
            nw=rng.randrange(4,28)
            F={i:[(rng.randrange(9),frozenset(rng.sample(range(nw),rng.randrange(min(nw,2*k)+1))))
                  for _ in range(rng.randrange(1,17))] for i in range(np)}
            h,r=cover(F,k,rng.randrange(2,12),rng.randrange(1,12))
            stats['cases']+=1
            stats['free']+=h
            stats['discard']+=r
        F={i:[(z,frozenset(range(z,2*k))) for z in range(2*k)] for i in range(5)}
        assert cover(F,k,4,1)[0]==2*k
    print("Multiple cover rounds",dict(stats))

def test_reservoir():
    rng=Random(195)
    count=0
    for n in [5,6,7]:
        for _ in range(18):
            cols=[tuple(rng.randint(-2,2) for _ in range(2)) for i in range(n)]
            def span(ids,weights):
                return {tuple(sum(e*c[j] for e,c in zip(coef,ids)) for j in range(2))
                        for coef in product(weights,repeat=len(ids))}
            for bits in product((0,1),repeat=n):
                active=[c for c,x in zip(cols,bits) if x]
                basis=[]
                for c in active:
                    if c not in span(basis,(-1,0,1)):
                        basis.append(c)
                assert len(span(basis,(0,1)))==1<<len(basis)
                assert set(active)<=span(basis,(-1,0,1))<=span(active,(-1,0,1))
                count+=1
    print("Exact reservoir tests, including empty and dependent masks",count)

def test_slots():
    # Six workers, one endpoint. Worker 5 sees the special sign.
    # The other five views collectively decode it but every four can be kept.
    # A target sum includes a balancing nuisance entry in coordinate 4.
    family=subsets(range(5),2)
    def fix(A,B):
        x=[0]*5
        if 4 in A|B:
            missing=set(range(4))-(A|B)
            assert missing
            x[min(missing)]=-1
        x[4]=-1-sum(x[:4])
        return x
    def read(x,b):
        return b+sum(x),tuple(x[:4]+[b+sum(x[:4]),b])
    rng=Random(9)
    r={s:s for s in family}
    cap=len(r)
    slot=None
    x=[-sum(fix(s,t)[i] for s,t in r.items()) for i in range(5)]
    for _ in range(20000):
        S=rng.choice(family)
        old,o=read(x,int(slot is not None))
        if slot is None:
            x=[a+b for a,b in zip(x,fix(S,r[S]))]
            slot=S
        else:
            x=[a-b for a,b in zip(x,fix(slot,S))]
            r[slot]=S
            slot=None
        new,z=read(x,int(slot is not None))
        assert all(o[i]==z[i] for i in S) and new==old
        assert o[5]!=z[5] and all(abs(a)<=cap for a in x)
        assert any(o[i]!=z[i] for i in range(5))
    print("Overlapping, jointly decodable five-view system, two-at-a-time protection",20000)

def test_transcripts():
    rng=Random(8126)
    count=0
    for k in range(1,5):
        # Each marker has one or two local workers per side.
        # Everyone can read a background statistic shared with the target.
        pairs=k+1
        edges=range(pairs)
        patterns=list(product(range(4),repeat=pairs))
        def truth(x):
            return int(any(s in (0,3) for s in x))
        for case in range(120):
            worker=[(e,l) for e in edges for l in range(2) for _ in range(rng.randrange(1,3))]
            worker+= [(None,None)]
            def rec(w,x):
                e,l=worker[w]
                return 1 if e is None else (x[e]>>l)&1
            lookup={}
            def order(w,x,pref):
                state=rec(w,x)
                key=(w,state,pref)
                if key not in lookup:
                    lookup[key]=Q(rng.randrange(4),rng.randrange(1,4))
                return (lookup[key],w,state)
            def query(x,pref):
                return max(order(w,x,pref) for w in range(len(worker)))
            rows=patterns
            live=set(edges)
            pref=()
            for l in range(k):
                z=max(query(x,pref) for x in rows)
                w=z[1]
                # Only fix the record. Correctness of the argmax must follow.
                rows=[x for x in rows if rec(w,x)==z[2]]
                assert all(query(x,pref)==z for x in rows)
                e,_=worker[w]
                if e in live:
                    rows=[x for x in rows if x[e] in (1,2)]
                    assert rows
                    fixed=rows[0][e]
                    rows=[x for x in rows if x[e]==fixed]
                    live.remove(e)
                pref+=((w,z[2]),)
                assert rows and len(live)>=k-l
            both={truth(x):x for x in rows}
            assert set(both)=={0,1}
            for x in both.values():
                actual=()
                for l in range(k):
                    z=query(x,actual)
                    actual+=((z[1],z[2]),)
                assert actual==pref
            count+=1
    print("Adaptive argmax transcripts on full product inputs with ties",count)
    # With only k markers the transcript may determine the result.
    for x in product(range(4),repeat=2):
        votes=[int(val in (0,3)) for val in x]
        assert max(votes)==truth(x)
    # Negative control on overlapping covers: two queries suffice to read all left
    # and right signs if a single worker can see every marker on its side.
    for x in product(range(4),repeat=4):
        left=tuple(s//2 for s in x)
        right=tuple(s%2 for s in x)
        assert int(any(a==b for a,b in zip(left,right)))==truth(x)
    print("Control, two common workers reveal all four markers")

def test_budget():
    for k in range(1,7):
        q=2*k+1
        assert (k+1)*(2*q+1)==(k+1)*(4*k+3)
        assert (Q(1,(k+1)*(4*k+3))>Q(1,100))==(k<=4)
        for n in range(4,30):
            m=6*n+2
            P=sum(comb(m,j) for j in range(k+1))
            baseline=1+(k+1)*P
            N=4*n*baseline+2*(k+1)+2*n
            assert N<=10*(k+1)**2*7**k*n**(k+1)
    print("Physical budgets and logarithmic exponent comparisons")
if __name__=="__main__":
    test_cover()
    test_reservoir()
    test_slots()
    test_transcripts()
    test_budget()
    print("PASS")
