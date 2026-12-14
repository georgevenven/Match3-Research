"""Exact algebraic reconstruction of the pair-sum histogram.

No nonstandard dependencies. The algorithm gets the distinct sorted values,
their multiplicities, the modulus and a memory cap. It never queries a true
pair. A separate validation harness checks every decoded table, including
its first overflow. This is a finite-field algorithm test without attention.
"""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt
from random import Random


stats = Counter()


@cache
def prime(lo):
    a = max(3,lo|1)
    while any(a%u==0 for u in range(3,isqrt(a)+1,2)):
        a += 2
    return a


def mul(a,b,p,k=None):
    """Truncated convolution. Pack integers into disjoint coefficient fields."""
    if k is None:
        k = len(a)+len(b)-1
    a,b = a[:k],b[:k]
    if not a or not b:
        return [0]*k
    r = min(k,len(a)+len(b)-1)
    if min(len(a),len(b)) < 5:
        v = [0]*k
        for i,x in enumerate(a):
            for j,y in enumerate(b[:k-i]):
                v[i+j] += x*y
        return [x%p for x in v]
    n = (min(len(a),len(b))*(p-1)**2).bit_length()
    w = (n+7)//8
    def pack(v):
        return int.from_bytes(b"".join(x.to_bytes(w,"little") for x in v),"little")
    y = (pack(a)*pack(b)).to_bytes(w*(len(a)+len(b)-1),"little")
    stats["packed_products"] += 1
    return [int.from_bytes(y[i*w:(i+1)*w],"little")%p for i in range(r)]+[0]*(k-r)


def rational(zw,p):
    if len(zw)==1:
        z,w = zw[0]
        return [w%p],[1,(-z)%p]
    c = len(zw)//2
    a,b = rational(zw[:c],p)
    g,h = rational(zw[c:],p)
    return [(x+y)%p for x,y in zip(mul(a,h,p),mul(b,g,p),strict=True)], mul(b,h,p)


def moments(zw,k,p,r):
    num,den = rational(zw,p)
    u = [1]
    while len(u)<k:
        t = min(k,r*len(u))
        # The error E starts at degree len(u).
        e = [(-v)%p for v in mul(den,u,p,t)]
        e[0] = (e[0]+1)%p
        assert not any(e[:len(u)])
        v = [1]
        for _ in range(r-1):
            v = mul(v,e,p,t)
            v[0] = (v[0]+1)%p
        u = mul(u,v,p,t)
    return mul(num,u,p,k)


def lift(f,p):
    assert len(f)<=p
    fac = [1]
    for i in range(1,len(f)):
        fac.append(fac[-1]*i%p)
    norm = [(x*pow(y,-1,p))%p for x,y in zip(f,fac)]
    return [z*y%p for z,y in zip(mul(norm,norm,p,len(f)),fac)]


def tree(keys,p):
    if len(keys)==1:
        return [(-keys[0])%p,1],keys[0],None,None
    k = len(keys)//2
    a,b = tree(keys[:k],p),tree(keys[k:],p)
    return mul(a[0],b[0],p),None,a,b


def solve(keys,f,p,r):
    """Cancel the path factors with an independent all-ones vector."""
    k = len(keys)
    base = moments([(z,1) for z in keys],k,p,r)
    out = {}
    def descend(t,v,w):
        poly,z,a,b = t
        assert len(v)==len(w)==len(poly)-1
        if z is not None:
            assert w[0]
            val = v[0]*pow(w[0],-1,p)%p
            if val:
                out[z]=val
            stats["cancellations"] += (val!=v[0])
            return
        def part(u,h):
            return mul(u,h[::-1],p,len(u))[len(h)-1:]
        descend(a,part(v,b[0]),part(w,b[0]))
        descend(b,part(v,a[0]),part(w,a[0]))
    descend(tree(keys,p),f,base)
    return out


def algorithm(freq,m,p,cap,r,log):
    keys = [0]
    for h in range(p.bit_length()-1,-1,-1):
        if h!=p.bit_length()-1:
            keys = sorted({2*j+t for j in out for t in range(3) if 2*j+t < p})
        assert 1<=len(keys)<=min(p,6*cap+1)
        zw = [(z>>h,w) for z,w in freq.items()]
        u = moments(zw,len(keys),p,r)
        out = solve(keys,lift(u,p),p,r)
        log.append((h,out,len(keys)))
        if len(out)>2*cap:
            return None
    if len(out)>cap:
        return None
    def answer(a):
        def q(table,u,v):
            return sum(table.get((j*m-u)//v,0) for j in range(3)
                       if j*m >= u and (j*m-u)%v==0)
        n = q(out,a,1)
        return n,n+2*((3*a)%m==0)-2*q(freq,2*a,1)-q(freq,a,2)
    return {a:answer(a) for a in freq}


def trial(x,m,cap,r):
    n=len(x)
    freq=Counter(x)
    p=prime(max(n*n+1,2*m))
    assert max(x)<m and p>n*n
    log=[]
    got=algorithm(freq,m,p,cap,r,log)
    ref=Counter(a+b for a in x for b in x)
    assert (got is None)==(len(ref)>cap)
    for h,v,k in log:
        expected=Counter((a>>h)+(b>>h) for a in x for b in x)
        assert v==expected and sum(v.values())==n*n
        assert len(v)<=2*len(ref)
        stats["tables"]+=1
        stats["candidates"]+=k
        stats["max_candidates"]=max(stats["max_candidates"],k)
        stats["over_full_cap"]+=int(len(v)>cap and len(ref)<=cap)
    if got is None:
        stats["early_failure" if len(log[-1][1])>2*cap else "final_failure"]+=1
    else:
        for i,a in enumerate(x):
            u=v=0
            for j,b in enumerate(x):
                for k,c in enumerate(x):
                    if (a+b+c)%m==0:
                        u+=1
                        v+=int(i!=j and i!=k and j!=k)
            assert got[a]==(u,v)
            stats["rows"]+=1
            stats["policy_differences"]+=int(u!=v)
        stats["success"]+=1
    stats["trials"]+=1


def main():
    rng=Random(20261214)
    for n in range(1,5):
        for m in range(1,7):
            for x in combinations_with_replacement(range(m),n):
                t=len({a+b for a in x for b in x})
                for b in sorted({t,t-1,len(set(x))}):
                    trial(x,m,b,2)
    for n in [5,7,10,16,21,32,44]:
        for m in [n**3,n**4]:
            for x in [[0]*n, [(m-2*n+3*i)%m for i in range(n)], [m//3+i-2 for i in range(n)],
                      [n*i*i+i for i in range(n)], [rng.randrange(m) for _ in range(n)]]:
                x[-1]=(-x[0]-x[1])%m
                t=len({a+b for a in x for b in x})
                for b in sorted({t,t-1,len(set(x))*2}):
                    trial(x,m,b,2+rng.randrange(3))
    # Dropping carry 2 loses a genuine pair when two ones first become visible.
    assert 2 not in {2*0+t for t in (0,1)}
    # With p=N^2 an entire collision bucket can vanish, as over Z/4 for two zeros.
    assert (2*2)%4==0
    assert stats["cancellations"] and stats["early_failure"] and stats["final_failure"]
    assert stats["policy_differences"] and stats["over_full_cap"]
    print("PASS",dict(sorted(stats.items())))


if __name__=="__main__":
    main()
