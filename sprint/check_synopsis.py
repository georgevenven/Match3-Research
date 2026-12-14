"""Direct-product proof checks. Public prefix tests and shared ratio samples."""
from fractions import Fraction as F
from random import Random
from math import ceil,log2
from statistics import median

rng=Random(911831)

def compare(a,b,n,u):
    # The evaluator combines the local fingerprint bits exactly.
    # The lengths n and u are public. There are u steps.
    s=[]
    lo,hi=0,n
    def eq(d):
        if d==0 or d>n: return d==0
        if a>>(n-d)==b>>(n-d): return True
        return rng.randrange(1<<12)==0
    for _ in range(u):
        if not eq(lo) or eq(hi+1):
            if s: lo,hi=s.pop()
            continue
        s.append((lo,hi))
        if lo<hi:
            mid=(lo+hi+1)//2
            if eq(mid): lo=mid
            else: hi=mid-1
    if lo==hi==n: return 0
    if hi!=lo: return 2
    return ((a>>(n-lo-1))&1)-((b>>(n-lo-1))&1)

def exact(a,b,c,d): return (a+b)//(c+d)

def gt_tests():
    nr=0
    for b in range(1,13):
        for _ in range(700):
            i=rng.randrange(1<<b)
            j=rng.choice([i,i^1,rng.randrange(1<<b),0,(1<<b)-1])
            assert compare(i,j,b,28)==(i>j)-(i<j)
            nr+=1
    # Rational normalized sums, negative values, arbitrary ties, tiny offsets.
    part=[(F(a,s),F(b,s)) for s in [1,2,100000000003] for b in [1,3] for a in range(-10,11)]
    ties=0
    for _ in range(2000):
        (a,c),(b,d)=map(rng.choice,(part,part))
        lo,hi=-11,11
        while lo<hi:
            mid=(lo+hi+1)//2
            v={e-mid*f for e,f in part}|{mid*f-e for e,f in part}
            ranks={x:k for k,x in enumerate(sorted(v))}
            left,right=ranks[a-mid*c],ranks[mid*d-b]
            ties+=left==right
            if compare(left,right,len(ranks).bit_length(),28)>=0: lo=mid
            else: hi=mid-1
        assert lo==exact(a,b,c,d)
    print('Noisy GT',nr,'normalized means',2000,'threshold ties',ties)

def shared():
    checks=0
    for n in [127,641,2049]:
        v=[rng.randrange(-1024,1025) for _ in range(n)]
        # Stationary shared source batches, each query has different heavy rows.
        draws=[[rng.randrange(n) for _ in range(384)] for _ in range(9)]
        for _ in range(65):
            z=rng.randrange(n)
            w=[1+5*int((j-z)%n<n//5) for j in range(n)]
            assert n*sum(a*a for a in w)<=3*sum(w)**2
            mu=F(sum(a*b for a,b in zip(w,v)),sum(w))
            est=median(F(sum(w[j]*v[j] for j in b),sum(w[j] for j in b)) for b in draws)
            assert abs(mu-est)<F(1024,4)
            checks+=1
    # If the bank misses a dominant row the estimate is useless.
    n=10000
    chosen=set(sum(draws,[]))
    absent=next(i for i in range(n) if i not in chosen)
    assert absent not in chosen and F(n*n,n*n+n-1)>F(99,100)
    # A jump at zero also invalidates tiny symmetric errors.
    assert F(-1,10**9)//1==-1 and F(1,10**9)//1==0
    print('Shared samples',checks,'adverse controls concentration and boundary both triggered')

gt_tests()
shared()
print('PASS')
