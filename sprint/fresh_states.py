"""Finite checks of the coupling, cancellation-aware marking and hit patterns.
The asymptotic theorem is proved in fresh_states.md.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement as cr, product
from random import Random
from math import comb, factorial
from fractions import Fraction as F


def uniform_test():
    for modulus in (3,4,5):
        for first,second in product(((0,0),(0,1),(1,0)),repeat=2):
            buckets=Counter()
            # One target, four other positions.
            for h,a,b,c,A,B,C in product(range(modulus),repeat=7):
                x,y=first
                u,v=second
                buckets[(h,(a,c)[x],(b,(-h-c)%modulus)[y],
                          (A,C)[u],(B,(-h-C)%modulus)[v])]+=1
            assert len(buckets)==modulus**5 and set(buckets.values())=={modulus**2}
    print("27 exact conditional uniform laws")


def mark(x, opts, centers, M):
    # options are (value, formal coefficient with respect to A^0,B^0,A^1).
    # Excluding target-free accidental equations by direct enumeration.
    marks=set()
    naive=set()
    t=len(x)
    choices=[((a,None,0),) for a in x]
    for q,((a,b,c),idx) in enumerate(zip(opts,centers,strict=True)):
        choices.append(((a,(q,0),1),(c,(q,2),1)))
        choices.append(((b,(q,1),1),((-x[idx]-c)%M,(q,2),-1)))
    def examine(index, signs):
        unique=tuple(dict.fromkeys(index))
        for values in product(*(choices[i] for i in unique)):
            row=dict(zip(unique, values))
            if sum(s*row[i][0] for i,s in zip(index,signs,strict=True))%M:
                continue
            co=Counter()
            for i,s in zip(index,signs):
                _,z,scale=row[i]
                if z is not None:
                    co[z]+=s*scale
            marks.update(q for (q,j),v in co.items() if v)
            if len(signs)==3:
                a,b,c=index
                if a<t<=b and c==b+1 and (b-t)%2==0:
                    q=(b-t)//2
                    if centers[q]==a and row[b][-1]==1 and row[b][1]==(q,2) and row[c][-1]==-1:
                        continue
            naive.update(q for (q,j) in co)
    for pair in combinations(range(len(choices)),2):
        examine(pair,(1,-1))
    for tri in cr(range(len(choices)),3):
        examine(tri,(1,1,1))
    return marks,naive


def checks():
    rng=Random(819002)
    total=changes=clean=naive_excess=invalid=0
    opts_all=((0,0),(0,1),(1,0),(1,1))
    for t,d,count in [(1,2,120),(1,4,150),(2,4,170),(3,6,36)]:
        n=t+2*d
        M=n**4
        centers=[j%t for j in range(d)]
        eq=list(cr(range(n),3))
        for step in range(count):
            x=rng.sample(range(M),t)
            opts=[tuple(rng.randrange(M) for _ in range(3)) for j in range(d)]
            if step%5==0:
                # Unused control symbol matching a different target.
                a,b,c=opts[-1]
                opts[-1]=(a,x[0],c)
            if step%5==1:
                # A repeated index hit in an unused choice.
                a,b,c=opts[0]
                opts[0]=(a,b,0)
            controls=[rng.choice(opts_all[:3]) for _ in range(d)]
            if step%5==0:
                controls[-1]=(0,1)
            def fill(control):
                row=x.copy()
                for q,((a,b,c),i) in enumerate(zip(opts,centers)):
                    l,r=control[q]
                    row.extend([(a,c)[l],(b,(-x[i]-c)%M)[r]])
                return row
            def hits(row):
                return {(i,j,k) for i,j,k in eq if (row[i]+row[j]+row[k])%M==0}
            base=fill(controls)
            if len(set(base))!=n or hits(base):
                invalid+=1
                continue
            marked,nm=mark(x,opts,centers,M)
            total+=1
            clean+=not marked
            naive_excess+=len(nm)>len(marked)
            free=[i for i in range(d) if i not in marked]
            for alt in product(opts_all,repeat=len(free)):
                c=controls.copy()
                for i,a in zip(free,alt):
                    c[i]=a
                row=fill(c)
                oracle={(centers[i],t+2*i,t+2*i+1) for i in range(d) if c[i]==(1,1)}
                assert len(set(row))==n and hits(row)==oracle
                changes+=1
    assert naive_excess and clean and changes>2000
    print("distinct negative bases",total,"unmarked",clean,"excluded",invalid)
    print("all legal alternate controls",changes,"extra naive marks on",naive_excess,"bases")


def balance():
    # Any coloring of the residual controls with the prescribed total counts
    # has the same probability in the two-step sampling rule.
    def possibilities(args):
        return factorial(sum(args))//prod(factorial(x) for x in args)
    from math import prod
    entries=0
    for r in range(8,129):
        v=4*(r//8)
        need=(v//4,v//4,v//2)
        for f in product(range(r//16+1),repeat=3):
            if sum(f)>r//16:continue
            residual=[k-l for k,l in zip((r//4,r//4,r-2*(r//4)),f)]
            rest=[k-l for k,l in zip(residual,need)]
            assert min(rest)>=0
            p=F(prod(comb(k,l) for k,l in zip(residual,need)),
                comb(sum(residual),v)*possibilities(need)*possibilities(rest))
            assert p*possibilities(residual)==1
            entries+=1
    print("frozen-count resamplings",entries)


if __name__=='__main__':
    uniform_test()
    checks()
    balance()
    print("PASS")
