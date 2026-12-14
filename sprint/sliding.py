"""Sliding diagonal search. Exactly N physical rows, constant heads, width O(b).
Usage: python3 -B sprint/sliding.py. This is a proof-check simulator, not a fast
3SUM implementation. No sorting/ranking oracle is used by the simulated layer.
The direct option builds the quadratic score matrix for small instances.
"""
from collections import Counter, defaultdict
from itertools import product
from math import isqrt
from random import Random

def divup(n,b): return (n+b-1)//b
def root(n,k):
    a,b=1,n
    while a+1<b:
        c=(a+b)//2
        if c**k>=n:b=c
        else:a=c
    return b

telemetry=Counter()
def nearest(a,b): return (2*a+b)//(2*b)

class Layer:
    """One equality head evaluated on many queries. Coordinates are integers.
    Store exact grid ticks plus an interval enclosing all real-softmax ticks.
    For c selected rows, payload sum v, unselected total mass < N/S.
    Real weighted mean differs from v/c by at most N*R/S.
    """
    def __init__(self,n,M,direct,wide=False):
        self.n=n
        self.M=M
        self.L=(4*n*(M+1)).bit_length()
        self.R=1<<self.L
        self.C=(192 if wide else 4)*self.L
        self.S=1<<self.C
        assert 4*self.R*(n*self.R+1)<self.S
        self.direct=direct
        self.packet_count=0
    def gather(self,asks,keys,values,width,reference=None):
        """Sparse payload dictionaries. Reference rows always score zero."""
        n=len(keys)
        assert n==len(values)==self.n
        empty={}
        groups=defaultdict(Counter)
        counts=Counter()
        ref=reference or set()
        for j,(k,v) in enumerate(zip(keys,values)):
            assert 0<=k<self.R
            key=None if j in ref else k
            assert all(0<=o<width and 0<=t<self.R for o,t in v.items())
            counts[key]+=1; groups[key].update(v)
        telemetry['head batches']+=1
        self.packet_count+=1
        out={}
        for a in set(asks):
            assert 0<=a<self.R
            c=counts[a]+counts[None]
            assert c>0
            sums=groups.get(a,empty)
            if ref: sums=Counter(sums)+groups[None]
            if self.direct:
                tally=Counter(); m=0
                for j,k in enumerate(keys):
                    q=(-self.C*a*a,2*self.C*a,-self.C)
                    y=(0,0,0) if j in ref else (1,k,k*k)
                    score=sum(u*v for u,v in zip(q,y))
                    assert score==(0 if j in ref else -self.C*(a-k)**2)
                    if score==0: tally.update(values[j]);m+=1
                    else: assert score<=-self.C
                assert m==c and tally==sums
                telemetry['direct score entries']+=n
            out[a]=(c,sums)
        telemetry['nonempty queries']+=len(out)
        return out
    def ticks(self,P,col):
        """Four quantities: fixed-grid result, real lower/upper ticks and sum."""
        c,V=P
        t=V.get(col,0)
        fix=(self.S//c)*t
        y=(self.S*t)//c
        err=self.n*self.R
        low=max(y-err,0)
        high=y+err
        assert abs(fix*c-self.S*t)*4*self.R<self.S*c
        assert max(abs(z*c-self.S*t) for z in (low,high))*4*self.R<self.S*c
        telemetry['channels']+=1
        return fix,low,high,t
    def total(self,P,col,count):
        a,l,h,v=self.ticks(P,col)
        z=nearest(a*count,self.S)
        assert z==v==nearest(l*count,self.S)==nearest(h*count,self.S)
        return z
    def positive(self,P,col):
        a,l,h,v=self.ticks(P,col)
        ok=2*self.n*a>self.S
        assert ok==(v>0)==(2*self.n*l>self.S)==(2*self.n*h>self.S)
        return ok
    def fetch(self,P,index,cols):
        """Indicator at coordinate 0 in each bucket. Remaining values constant there."""
        u,L,H,v=self.ticks(P,index*cols)
        if not self.positive(P,index*cols):return None
        assert v>0 and L>0
        w=[]
        for j in range(1,cols):
            a,l,h,t=self.ticks(P,index*cols+j)
            x=nearest(a,u)
            assert t==v*x and nearest(l,H)==x==nearest(h,L)
            w.append(x)
        return tuple(w)

def rank(net,x,b,k):
    n=len(x); scale=n+1
    count=[n]*n
    mult=None
    distinct=[0]*n
    label=[0]*n
    for phase in range(2):
        count=[n]*n
        for u in reversed(range(4*k)):
            v=b**u
            pre=[a//(v*b) for a in x]
            nxt=[a//v%b for a in x]
            if phase==0: payload=[{j:1} for j in nxt]
            else: payload=[{j:1,b+j:scale//m} for j,m in zip(nxt,mult)]
            ans=net.gather(pre,pre,payload,b*(1+phase))
            for i,(q,y) in enumerate(zip(pre,nxt)):
                if phase:
                    H=[divup(net.total(ans[q],b+j,count[i]),scale) for j in range(b)]
                    if u==4*k-1:distinct[i]=sum(H)
                    label[i]+=sum(H[:y])
                count[i]=net.total(ans[q],y,count[i])
        if phase==0:mult=count
    assert all(d==distinct[0] for d in distinct) and mult==count
    # Check a full-state copy head once, using the raw input as query and key.
    C=net.gather(x,x,[{0:t,1:u,2:r,3:d} for t,u,r,d in zip(x,mult,label,distinct)],4)
    for t,u,r,d in zip(x,mult,label,distinct):
        for j,a in enumerate((t,u,r,d)):
            assert net.fetch((C[t][0],{0:C[t][0],1:C[t][1].get(j,0)}),0,2)==(a,)
    return distinct[0],label,mult

def max_batches(n,b):
    # Public compiler bound independent of the input. Unused iterations
    # copy the state and read zeros, never contributing to an OR.
    return divup(n,b*b)

def sliding(x,k,*,direct=False,wide=False,audit=False):
    n=len(x); assert n>=2 and k>=2
    M=n**4;assert min(x)>=0 and max(x)<M
    k=min(k,max(2,(n-1).bit_length()))
    b=root(n,k)
    net=Layer(n,M,direct,wide)
    d,r,m=rank(net,x,b,k)
    g=max(1,d//b); h=d//g; batch=divup(g,h); cap=divup(d,g)
    assert b>=2 and 1<=h<=cap<2*b and g<=b**(k-1) and batch<=divup(n,b*b)
    block=[((z+1)*g-1)//d for z in r]; off=[z-p*d//g for z,p in zip(r,block)]
    top=[z+1==(p+1)*d//g for z,p in zip(r,block)]
    if audit:
        vals=sorted(set(x)); cnt=Counter(x)
        assert d==len(vals) and all(vals[z]==v and cnt[v]==c for z,v,c in zip(r,x,m))
        ends=[vals[(i+1)*d//g-1] for i in range(g)]
        def exact(a,c,S):
            return next(t for t in range(g+1) if t+max(a,c)>=g or
                        ends[t]+ends[t+a]+ends[t+c]>=S)
    # A row seed is computed from its own rank alone. This array merely
    # executes identical replicas once. Every gather still uses N sources.
    work={z:(z//h,(z%h)*batch) for z in r if z<g*h and (z%h)*batch<g}
    active={z for z in work}
    assert active
    reply=[(False,False) for _ in x]
    seen=set()
    slots=[{3*u:1,3*u+1:v,3*u+2:c} for u,v,c in zip(off,x,m)]
    for wrap in range(3):
        S=wrap*M
        # Initialize all crossing searches in k-1 stages.
        low={z:0 for z in work}
        for stage in reversed(range(k-1)):
            step=b**stage
            span=step*b
            keys=[p//span for p in block]
            chan=[{2*(p//step%b):1,2*(p//step%b)+1:v} if t and p%step==0 else {}
                  for p,v,t in zip(block,x,top)]
            # At most 3 aligned segments per coordinate, hence at most 9 simultaneous heads.
            ask=set()
            for z,(a,c) in work.items():
                for u in (0,a,c):
                    start=(u+low[z])//span
                    ask.update(j for j in range(start,start+3) if j*span<g)
            # Querying identical keys with identical values shares the same exact result.
            P=net.gather(ask,keys,chan,2*b)
            def sample(u):
                v=net.fetch(P[u//span],(u//step)%b,2)
                assert v is not None
                return v[0]
            for z,(a,c) in work.items():
                lo=low[z]
                if audit: assert lo<=exact(a,c,S)<lo+2*b*step
                for q in range(2*b+1):
                    t=lo+q*step
                    if q==2*b or t+max(a,c)>=g or sample(t)+sample(t+a)+sample(t+c)>=S:break
                low[z]=max(lo,t-2*step+1) if step>1 else t
                if audit:
                    assert low[z]<=exact(a,c,S)<low[z]+2*step
                    if step==1:assert low[z]==exact(a,c,S)
        for it in range(batch):
            active={z for z,(a,c) in work.items() if c+it<g}
            if it:
                # One lookup per coordinate suffices for a step along the contour.
                prev=[{0:1,1:v} if t else {} for t,v in zip(top,x)]
                need=set()
                for z in active:
                    t=low[z]-1
                    a,c=work[z]
                    if t>=0 and max(t+a,t+c+it)<g:need.update((t,t+a,t+c+it))
                P=net.gather(need,block,prev,2)
                for z in active:
                    t=low[z]-1
                    a,c=work[z];c+=it
                    if t>=0 and (max(t+a,t+c)>=g or
                               sum(net.fetch(P[u],0,2)[0] for u in (t,t+a,t+c))>=S):
                        low[z]=t
                        telemetry['decrements']+=1
                    else:telemetry['stays']+=1
                    if audit: assert low[z]==exact(a,c,S)
            triple={z:(low[z],low[z]+work[z][0],low[z]+work[z][1]+it)
                         for z in active if low[z]+max(work[z][0],work[z][1]+it)<g}
            need={p for U in triple.values() for p in U}
            P=net.gather(need,block,slots,6*b)
            chunks={p:[net.fetch(P[p],j,3) for j in range(cap)] for p in need}
            chunks={p:[c for c in vals if c] for p,vals in chunks.items()}
            for face in range(3):
                packets={}
                for z,T in triple.items():
                    g0,g1,g2=T[face:]+T[:face]
                    flags={}
                    inv={u:(w,j) for j,(u,w) in enumerate(chunks[g2])}
                    for j,(u,mu) in enumerate(chunks[g0]):
                        for y,my in chunks[g1]:
                            v=S-u-y
                            if v not in inv:continue
                            mv,_=inv[v]
                            flags[2*j]=1
                            if my>int(y==u) and mv>int(v==u)+int(v==y):flags[2*j+1]=1
                            if audit:seen.add((u,y,v))
                    packets[z]=(g0,flags)
                if d==1:
                    # A single distinct value has identical known multiplicities on every row.
                    for i in range(n):
                        reply[i]=((3*x[i])%M==0,(3*x[i])%M==0 and n>=3)
                    continue
                for bit in (False,True):
                    ref={j for j,z in enumerate(r) if (z==0)==bit}
                    key=[]; val=[]
                    for j,z in enumerate(r):
                        u,f=packets.get(z,(g,{}))
                        key.append(u); val.append({} if j in ref else f)
                    A=net.gather(block,key,val,4*b,ref)
                    for j,(u,o) in enumerate(zip(block,off)):
                        old=reply[j]
                        reply[j]=tuple(old[t] or net.positive(A[u],2*o+t) for t in (0,1))
    if audit:
        assert seen=={(a,c,(-a-c)%M) for a,c in product(vals,repeat=2) if (-a-c)%M in cnt}
    B=max_batches(n,b)
    assert 1<=batch<=B==divup(n,b*b)
    telemetry['unused batch slots']+=B-batch
    depth=8*k+3*((k-1)+B*2+(B-1))
    telemetry['schedules']+=1
    telemetry['input rows']+=n
    return reply,(b,d,g,batch,B,depth)

def oracle(x):
    n=len(x);M=n**4
    c=Counter(x)
    def solve(u):
        q=c.copy();q[u]-=1
        reuse=strict=False
        for a in c:
            y=(-a-u)%M
            if c[y]: reuse=True
            if q[a] and q[y]>(a==y):strict=True
        return (reuse,strict)
    return list(map(solve,x))

def check():
    rng=Random(14815)
    tested=0
    def run(x,k,**kw):
        nonlocal tested
        z,e=sliding(x,k,**kw)
        assert z==oracle(x),(x,k,z,oracle(x))
        tested+=1
        return e
    for n in range(2,7):
        M=n**4
        alphabet=[0,1,M-1,M//2]
        for x in product(alphabet, repeat=n):
            if tuple(sorted(x))!=x:continue
            for k in [2,3,8]:
                run(x,k,audit=True,direct=(k==2),wide=(k==3))
    print('exhaustive four-symbol multisets N=2..6, k=2,3,8:',tested)
    for n in [7,8,9,10,13,16,21,24,35,37,63,64,65,81,125]:
        M=n**4
        u=[rng.randrange(M) for _ in range(n)]
        for j in range(n//4):u[3*j+2]=(-u[3*j]-u[3*j+1])%M
        for arr in [u,[n**3*a for a in range(n)],[0]*n,
                    [rng.randrange(max(1,n//3)) for _ in range(n)]]:
            rng.shuffle(arr)
            for k in [2,3,4,12]:run(arr,k,direct=n<=10 and k==3,audit=True)
    print('planted, full subgroup, all-equal and duplicate cases N=7..125:',tested)
    for n,k in [(256,3),(257,4),(512,3),(729,3),(1024,2),(256,8)]:
        arr=[n**3*j for j in range(n)]
        rng.shuffle(arr)
        print('dense N,k',n,k,'b,d,g,active batches,max batches,padded depth',run(arr,k,audit=True))
    print('PASS',tested,dict(telemetry))

if __name__=='__main__':check()
