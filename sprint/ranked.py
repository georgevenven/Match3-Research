"""Exact finite checks for ranked.md. Python 3 standard library only.
No statistical test is used as a proof of an asymptotic claim.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from math import comb
from random import Random

R=Random(131417)
checks=Counter()


def matching_faces():
    # Exact laws including the 5-position experiment in the communication proof.
    for m in [2,3,4,6,7,9]:
        vertices=[(t,x,(-t-x)%m,y,(-t-y)%m) for t,x,y in product(range(m),repeat=3)]
        for i,j in combinations(range(5),2):
            c=Counter((v[i],v[j]) for v in vertices)
            assert len(c)==m*m and set(c.values())=={m}
            checks['pairwise laws']+=1
        assert len(set(vertices))==m**3 and len(set(vertices))<m**5
        # A mate already present on the one-option can force a value to be
        # determined. The proof uses dummy options for the whole group.
        assert len({x for t,x,y,u,v in vertices if (t,y)==(0,0)})==1
        checks['correlated mate controls']+=1


def decision_term(x,rule):
    return all(x[i]==v for i,v in rule)


def decision_list():
    # Arbitrary priority order, repeated slots across heads allowed.
    # Test the lexicographic tuple encoding against direct selection.
    for n in range(3,8):
        for _ in range(24):
            nh=R.choice([1,2,3])
            # One receiver, each key uses a state computed by a depth-one tree.
            b=R.choice([1,2])
            vars_=[R.randrange(n) for j in range(n)]
            q=R.randrange(n)
            priorities=[[[[R.randrange(4) for s in range(2)] for j in range(n)]
                         for x in range(2)] for h in range(nh)]
            def priority(h,j,z,zj):
                return (priorities[h][z][j][zj],-j)
            # Generate conjunctions only for realized tuples on this tiny cube.
            # Those suffice, since the true winner tuple is always included.
            rules=set()
            wanted={}
            for bits in product([0,1],repeat=n):
                z=bits[vars_[q]]
                picks=[]
                order=[]
                reads={vars_[q]}
                for h in range(nh):
                    hp=sorted(range(n),key=lambda j:priority(h,j,z,bits[vars_[j]]),reverse=True)[:b]
                    for j in hp:
                        reads.add(vars_[j])
                        order.append(priority(h,j,z,bits[vars_[j]]))
                        picks.append((j,bits[vars_[j]]))
                val=(z,tuple(picks))
                wanted[bits]=val
                term=tuple(sorted((i,bits[i]) for i in reads))
                assert len(term)<=1+nh*b
                rules.add((tuple(order),term,val))
            rules=sorted(rules,reverse=True)
            for bits,val in wanted.items():
                assert next(v for o,c,v in rules if decision_term(bits,c))==val
                checks['priority tuple labels']+=1


def canonical(f,rho):
    # A longest canonical path, breaking ties by its fixed branch order.
    for clause in f:
        if any(rho[i]!=-1 and rho[i]!=t for i,t in clause):
            continue
        pos=tuple(u for u,(i,t) in enumerate(clause) if rho[i]==-1)
        if not pos:return (),0
        best=(),-1
        for b in product([0,1],repeat=len(pos)):
            y=list(rho)
            for v,x in zip(pos,b):y[clause[v][0]]=x
            path,k=canonical(f,y)
            if k+len(pos)>best[1]:best=(((clause,pos,b),)+path,k+len(pos))
        return best
    return (),0


def encode(rho,path,d):
    x=list(rho); msg=[]; a=0
    for clause,pos,b in path:
        msg.append((pos,b))
        for v in pos:
            i,t=clause[v]
            assert x[i]==-1
            x[i]=t
            a+=1
        if a>=d:break
    assert a>=d
    return tuple(x),tuple(msg)


def decode(f,code):
    x=list(code[0]); live=[]
    for pos,b in code[1]:
        clause=next(c for c in f if decision_term(x,c))
        for v,y in zip(pos,b):
            idx=clause[v][0]
            x[idx]=y
            live.append(idx)
    for i in live:x[i]=-1
    return tuple(x)


def switching():
    for n in range(2,8):
        for _ in range(7):
            w=R.randrange(1,min(n,4)+1)
            clauses=[tuple((j,R.randrange(2)) for j in R.sample(range(n),R.randint(1,w)))
                     for _ in range(8)]
            seen=[set() for _ in range(n)]
            probs=[0]*n
            div=256*w
            for rho in product((-1,0,1),repeat=n):
                path,k=canonical(clauses,rho)
                nr=rho.count(-1)
                pr=2**nr*(128*w-1)**(n-nr)
                assert k<=nr
                for d in range(1,k+1):
                    key=encode(rho,path,d)
                    assert key not in seen[d-1]
                    seen[d-1].add(key)
                    assert decode(clauses,key)==rho
                    probs[d-1]+=pr
                    checks['injective restriction codes']+=1
            for d,a in enumerate(probs):
                assert a*8**(d+1)<=2*div**n
                checks['exact switching tails']+=1


class Ranked:
    """A finite machine. Scores have many ties, local maps deliberately lose
    information, the proof records retain every selected historical detail."""
    def __init__(self,n,layers,mode):
        self.n=n
        self.layers=layers
        self.mode=mode
        self.seed=R.getrandbits(62)
        self.table={}
        self.intern={}
        self.actual={}
    def stamp(self,key,val):
        return self.intern.setdefault(key,len(self.intern))
    def rank(self,l,h,i,j,x,y):
        # Stable integer-only hashes. No process-dependent string hash.
        if self.mode==0:
            return (hash((l,h,i,x,self.seed,j))%4+(y==x),-j)
        if self.mode==1:
            return (int(i==j)*10+int(x==y),-j)
        if self.mode==2:
            return (10*(i==j or j==(i+1)%self.n)+hash((j,y,self.seed))%3,-j)
        return (hash((self.seed,l,h,i,j,x,y))%5,-j)
    def run(self,raw):
        xs=list(raw)
        old=[self.stamp((-1,i,x),x) for i,x in enumerate(xs)]
        history=[]
        for l,widths in enumerate(self.layers):
            out=[]; hist=[]
            for i in range(self.n):
                picks=[]
                for h,k in enumerate(widths):
                    ordered=sorted(range(self.n),key=lambda j:self.rank(l,h,i,j,xs[i],xs[j]),reverse=True)
                    picks.append(tuple(ordered[:k]))
                seq=tuple((j,old[j]) for p in picks for j in p)
                visible=tuple(xs[j] for p in picks for j in p)
                z=hash((l,i,self.seed,xs[i],visible))%3
                ident=self.stamp((l,i,old[i],seq,z),z)
                hist.append((ident,z,tuple(picks)))
                out.append(z)
            history.append(hist)
            old=[q[0] for q in hist]
            xs=out
        return history


def support(table,live):
    return {v for v in live if any(not u>>v&1 and z!=table[u^(1<<v)] for u,z in table.items())}


def local_pairs(rec,baseline,live):
    ans=set()
    v0=rec[baseline]
    for i,j in combinations(live,2):
        p=rec[baseline^(1<<i)]
        q=rec[baseline^(1<<j)]
        r=rec[baseline^(1<<i)^(1<<j)]
        if (v0!=p or q!=r) and (v0!=q or p!=r):
            ans.add((i,j))
    return ans


def experiment(k,n,m,mode,shape,kind):
    net=Ranked(n,shape,mode)
    locations=R.sample(range(n),k)
    base=R.choices(range(m),k=n)
    alt=R.choices(range(m),k=k)
    if kind=='plant':
        alt[2]=(-alt[0]-alt[1])%m
    elif kind=='pairs':
        target=next(i for i in range(n) if i not in locations)
        for b in range(1,k,2):alt[b]=(-base[target]-alt[b-1])%m
    cube={}
    for u in range(1<<k):
        raw=base.copy()
        for a,i in enumerate(locations):
            if u>>a&1:raw[i]=alt[a]
        cube[u]=net.run(raw)
    rows={(l,i):{u:z[l][i][0] for u,z in cube.items()} for l in range(len(shape)) for i in range(n)}
    univ=tuple(range(k))
    supp={z:support(t,univ) for z,t in rows.items()}
    for baseline in range(1<<k):
        conflicts=set()
        for z,t in rows.items():
            conflicts|=local_pairs(t,baseline,univ)
        if not conflicts:
            assert all(len(x)<=1 for x in supp.values())
            checks['univariate cubes']+=1
        checks['all base vertices']+=1
        # Only the target row is needed in the final round.
        if kind=='plant':
            last=len(shape)-1; who=locations[0]
            clean=all(not local_pairs(t,0,univ) for z,t in rows.items() if z[0]<last)
            f=rows[last,who]
            if clean and all(f[u]==f[u&1] for u in range(7)):
                assert f[7]==f[1]
                checks['planted proper-face tests']+=1
    # Simulate the adaptive protocol on the entire binary truth table.
    # The policy must be the same for every point with the same answers.
    def elim(domain,live,path):
        r={z:{u:t[u] for u in domain} for z,t in rows.items()}
        own={z:support(t,live) for z,t in r.items()}
        chosen=next((z for z in r if len(own[z])>=2),None)
        if chosen is None:
            assert all(len(s)<=1 for s in own.values())
            for basepoint in domain:
                charging=set()
                for picked,row in path:
                    avail={p for p in local_pairs(rows[row],basepoint,univ) if picked in p and p not in charging}
                    # Use the indicated later-free bits, as required by the proof.
                    before={w for w,_ in path[:len(charging)]}
                    pair=next(p for p in sorted(avail) if before.isdisjoint(p))
                    charging.add(pair)
                assert len(path)==len(charging)
                checks['replay assignments']+=1
            return
        l,i=chosen
        initial = {v for v in live if locations[v]==i and alt[v]!=base[i]}
        receiver = own[l-1,i] if l>0 else initial
        if receiver:
            picked=next(iter(receiver))
            checks['old receiver']+=1
        else:
            prev={j:{u:(cube[u][l-1][j][0] if l else (alt[locations.index(j)] if j in locations and u>>locations.index(j)&1 else base[j]))
                     for u in domain} for j in range(n)}
            old={j:support(t,live) for j,t in prev.items()}
            def state(u,j):
                return (cube[u][l-1][j][1] if l else prev[j][u])
            for h in range(len(shape[l])):
                def view(u):
                    return tuple((j,prev[j][u]) for j in cube[u][l][i][2][h])
                if len({view(u) for u in domain})<=1:continue
                best,j=max((net.rank(l,h,i,j,state(u,i),state(u,j)),j)
                           for j in range(n) if old[j] for u in domain)
                picked=next(iter(old[j]))
                checks['priority maximizer']+=1
                break
            else:raise AssertionError('selected instructions cannot be constant')
        assert all(r[chosen][u]!=r[chosen][u^(1<<picked)] for u in domain)
        for u in domain:
            assert any(picked in pair for pair in local_pairs(r[chosen],u,live))
        for b in (0,1):
            elim([u for u in domain if u>>picked&1==b],tuple(w for w in live if w!=picked),path+[(picked,chosen)])
    elim(list(cube),univ,[])


def controls():
    # If unselected rows are deleted, a losing intermediate row can
    # become the winner. The original final cone contains only 0.
    def output(present):
        chosen_first={i:(2 if i==1 and 2 in present else i) for i in present}
        flags={i:int(i==1 and chosen_first[i]==1) for i in present}
        w=max(present,key=lambda i:(flags[i],-i))
        return flags[w],{0,w,chosen_first[0],chosen_first[w]}
    y,cone=output([0,1,2])
    assert 2 not in cone and output([0,1])[0]!=y
    # An unrestricted final readout can AND the three switch bits,
    # keeping every proper corner unchanged.
    assert all(int(u==7)==0 for u in range(7)) and int(7==7)
    # In a winner-only model the *output* may discard its winning
    # history and mask a dependence seen in its enriched record.
    # One head prefers each zero to a dummy, whose payload is one.
    def vote(u):return min((j for j in range(3) if not u>>j&1),default=3)
    assert all(int(vote(u)==3)==0 for u in range(7)) and vote(7)==3
    assert local_pairs({i:vote(i) for i in range(8)},0,(0,1,2))
    checks['failed shortcuts']+=3



def quota_path(lists,rho):
    """Return the longest transcript (free coordinates, blocks) in the
    first-k satisfied-term algorithm. Include hits bypassed without queries."""
    def advance(r,h,off,used,skipped):
        while h<len(lists):
            k,clauses=lists[h]
            if used==k or off==len(clauses):
                h,off,used=h+1,0,0
                continue
            c=clauses[off]
            off+=1
            if any(r[i] not in (-1,t) for i,t in c):continue
            slots=tuple(j for j,(i,t) in enumerate(c) if r[i]==-1)
            if not slots:
                skipped+=1
                used+=1
                continue
            best=(-1,())
            for branch in product([0,1],repeat=len(slots)):
                y=list(r)
                for j,z in zip(slots,branch):
                    i,t=c[j];y[i]=z
                a,path=advance(y,h,off,used+int(decision_term(y,c)),0)
                if a+len(slots)>best[0]:
                    best=a+len(slots),((skipped,c,slots,branch),)+path
            return best
        return 0,()
    return advance(rho,0,0,0,0)


def quota_code(rho,path,s):
    enc=list(rho)
    msg=[]
    a=0
    for count,c,slots,branch in path:
        msg.append((count,slots,branch))
        for j in slots:
            i,t=c[j]
            assert enc[i]==-1
            enc[i]=t
            a+=1
        if a>=s:break
    assert a>=s
    return tuple(enc),tuple(msg)


def quota_decode(lists,pair):
    enc,msg=pair
    r=list(enc)
    h=off=used=0
    restore=[]
    for skip,slots,branch in msg:
        while True:
            k,terms=lists[h]
            if used==k or off==len(terms):
                h,off,used=h+1,0,0
                continue
            c=terms[off]
            off+=1
            if not decision_term(r,c):continue
            if skip==0:break
            skip-=1
            used+=1
        for j,z in zip(slots,branch):
            i,t=c[j]
            assert i not in restore and r[i]==t
            restore.append(i)
            r[i]=z
        if decision_term(r,c):used+=1
    for i in restore:r[i]=-1
    return tuple(r)


def quotas():
    gen=Random(21934)
    for n in range(2,8):
        for trial in range(6):
            u=gen.randint(1,2)
            lists=[]
            for h in range(gen.randint(2,5)):
                k=1 if h==0 else gen.randint(1,3)
                terms=[tuple((i,gen.randrange(2)) for i in
                       gen.sample(range(n),gen.randint(0 if trial%2 else 1,min(n,2*u))))
                       for _ in range(gen.randint(1,5))]
                lists.append((k,terms+[()]*k))
            B=sum(k for k,f in lists)
            observed=[set() for _ in range(n)]
            tails=[0]*n
            for rho in product([-1,0,1],repeat=n):
                a,path=quota_path(lists,rho)
                live=rho.count(-1)
                assert a<=live
                assert sum(k for k,*_ in path)<=B
                for s in range(1,a+1):
                    code=quota_code(rho,path,s)
                    assert code not in observed[s-1]
                    observed[s-1].add(code)
                    assert quota_decode(lists,code)==rho
                    if len(code[1])>1 and any(c[0] for c in code[1][1:]):
                        checks['between-block zero-query hits']+=1
                    tails[s-1]+=2**live*(256*u-1)**(n-live)
                    checks['quota codes decoded']+=1
            for s,mass in enumerate(tails,1):
                assert mass*4**s<=2**(B+1)*(512*u)**n
                checks['quota exact tails']+=1


def positional():
    """Brute force cross-check of a public block tree. Large records and
    arbitrary last priorities permitted, only selected places are charged."""
    from math import isqrt
    gen=Random(372)
    for n in [2,3,4,5,7,8,9,10,15,16,17,26,28,36,37,65]:
        M=n**4
        g=isqrt(n)
        s=(n+g-1)//g
        for D in range(2,7):
            v=next(v for v in range(1,s+1) if v**(D-1)>=s)
            for trial in range(5):
                x=gen.choices(range(M if trial!=1 else 3),k=n)
                if trial==2:
                    x[-1]=(-x[0]-x[1])%M
                if trial==3:x=[0]*n
                if trial==4:
                    x=[(n**3)*gen.randrange(n) for j in range(n)]
                group=[[(i,(i,)) for i in range(a*n//g,(a+1)*n//g)] for a in range(g)]
                for _ in range(D-2):
                    # Representatives are physical rows in their own subblocks.
                    group=[[(part[j][0],tuple(q for _,seq in part[j:j+v] for q in seq))
                            for j in range(0,len(part),v)] for part in group]
                    assert len(set(i for part in group for i,_ in part))==sum(map(len,group))<=n
                assert max(map(len,group))<=v
                workers=[]
                for left,right in product(group,repeat=2):
                    assert len(set(i for i,_ in left+right))<=2*v
                    workers.append([(a,b) for _,p in left for _,q in right for a in p for b in q])
                assert len(workers)<=n and sum(map(len,workers))==n*n
                for strict in [False,True]:
                    def ok(i,a,b):
                        return (not strict or len({i,a,b})==3) and (x[i]+x[a]+x[b])%M==0
                    for i in range(n):
                        got=next(((a,b) for pairs in workers for a,b in pairs if ok(i,a,b)),None)
                        assert (got is not None)==any(ok(i,a,b) for a in range(n) for b in range(n))
                        checks['positional workers and targets']+=1


def clocks():
    # Exact integration of the exponential race. Independently integrate
    # over all rank orders by sequential exponential minima.
    from itertools import permutations
    gen=Random(141)
    for n in range(1,7):
        for rep in range(15):
            w=[gen.randrange(0,9) for _ in range(n)] if rep else [0]*n
            den=sum(w)
            pos=[i for i in range(n) if w[i]]
            vals=[gen.randrange(-9,10) for _ in range(n)]
            if not den:
                assert not pos
                checks['zero-mass dummies']+=1
                continue
            p=[Fraction() for _ in range(n)]
            for order in permutations(pos):
                d=den;pr=Fraction(1)
                for i in order:
                    pr*=Fraction(w[i],d)
                    d-=w[i]
                p[order[0]]+=pr
            assert p==[Fraction(a,den) for a in w]
            mu=sum(a*b for a,b in zip(p,vals))
            for step in [11,2**18]:
                quantized=sum(((step*q).__floor__()*y) for q,y in zip(p,vals))
                assert abs(mu-Fraction(quantized,step))<=Fraction(n*(1+max(map(abs,vals))),step)
                checks['exponential-race and floor identities']+=1



def main():
    matching_faces()
    decision_list()
    switching()
    for k,n,m,kind in [(3,7,7,'plant'),(4,9,8,'pairs'),(5,10,11,'pairs'),(6,12,9,'pairs'),(6,12,12**4,'pairs')]:
        for rep in range(80):
            shape=R.choice([[(1,)],[(1,),(1,)],[(2,),(1,1)],[(1,),(2,),(1,)],[(1,2),(1,),(1,1)]])
            experiment(k,n,m,rep%4,shape,kind)
    controls()
    quotas()
    positional()
    clocks()
    print('Ranked prefixes, all checks use exact integer states and comparisons')
    for k,v in sorted(checks.items()):
        assert v
        print(k,v)
    print('PASS')


if __name__=='__main__':main()
