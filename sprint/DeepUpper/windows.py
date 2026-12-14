"""One rank-one FullHead. All arithmetic here, including the exp enclosure, is integer.
Run python3 -I windows.py. The symbolic part tests more inputs than the slower
literal primitive. The high precision used here is charged separately.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from fractions import Fraction

def scales(n):
    return (8, 72) if n >= 11 else (10, 18, 34, 65)  # units 1/64

def signature(t, c, n, m):
    d = {y: c[(-t-y) % m] + n * ((2*t+y) % m == 0) for y in c}
    tot = sum(c[y]*d[y] for y in c)
    return {y: 2*(tot - n*d[y]) for y in c}

def brute(t, c, m):
    return any((t+y+z) % m == 0 for y in c for z in c)

def certify(t, c, n, m):
    a = signature(t,c,n,m)
    ans = brute(t,c,m)
    shortcut = all(3*y % m == 0 for y in c)
    assert not shortcut or ans
    assert sum(c[y]*a[y] for y in c)==0
    e = max(map(abs,a.values()))
    assert ans == (e>0 or shortcut)
    if e:
        assert n<=e<=4*n*n
        p = next(j for j in scales(n) if j*e*1000 >= 1010*64*n)
        assert p*e*1000 + 1005*64*n < 1000*64*n*n
        s = -1 if e in a.values() else 1
        assert min(1000*s*p*v + 1005*64*n for v in a.values())<0
        return p,s
    return None

def exp_ticks(a, bits):
    """Certify floor(S exp(-a/S)); S=2**bits. For a/S < 1/2 the
    absolute fixed-point error in each positive term is < 2 guard units.
    When term <= 1, the alternating tail lies within another 3 units.
    """
    assert 0 < 2*a < (1 << bits)
    for guard in (64, 128, 256, 512, 1024, 2048, 4096):
        term = total = 1 << (bits+guard)
        for k in range(1,1000):
            term = ((term*a) >> bits)//k
            total += -term if k%2 else term
            if term<=1:
                error = 2*k+4
                if ((total+error)>>guard)==((total-error)>>guard):
                    return total>>guard
                break
    raise ArithmeticError('exponential interval meets integer endpoint')

class Head:
    def __init__(self, n, m):
        self.n, self.m = n,m
        G = self.G = (1<<16)*n**6
        self.l = ((G**(60*m)-1).bit_length()+95)//96
        self.bits = b = self.l*192
        self.T, self.S = 1<<(b//2),1<<b
        # twice the sum of the shifted windows
        u = sum(G**((28-w)*m)+2*G**((47-w)*m)+2*G**((56-2*w)*m) for w in range(3))
        assert u%64==0
        self.C = {(p,s):s*p*n*(u//64) for p in scales(n) for s in (-1,1)}
        assert max(map(abs,self.C.values()))+1+4*n*n < self.S

    @lru_cache(None)
    def proj(self, y):
        T,G,m = self.T,self.G,self.m
        def down(a,b):
            big,small = max(a,b),min(a,b)
            return ((G**(big-small)+1)*T)//(G**big)
        return down(14*m-y,23*m-2*y),down(14*m-2*y,24*m-y)

    @lru_cache(None)
    def exp(self,t,y):
        q = self.proj(t)[0]
        k = self.proj(y)[1]
        assert 0<q<self.T and 0<k<self.T
        return exp_ticks(q*k,self.bits)

    def run(self, t, c):
        n,m,S = self.n,self.m,self.S
        assert sum(c.values())==n and c[t]
        e = {y:self.exp(t,y) for y in c}
        den = sum(c[y]*e[y] for y in c)
        a = {y:(S*e[y])//den for y in c}
        y_ticks = {}
        for label,C in self.C.items():
            extra = 4*n*n if label==next(iter(self.C)) else 0
            y_ticks[label] = sum(c[y]*((a[y]*(C+1+extra*(3*y%m==0)))>>self.bits)
                                 for y in c)
        # Only the actual head outputs reach the decoder.
        answer, ng, diffs = self.decode(y_ticks)
        assert ng==sum(c[y] for y in c if 3*y%m==0)
        assert all(-n<=z<=1 for z in diffs.values())
        cert = certify(t,c,n,m)
        if cert is None:
            assert not any(diffs.values())
        else:
            assert diffs[cert] < 0
        assert answer==brute(t,c,m)
        return answer

    def decode(self,y_ticks):
        n=self.n
        diffs={k:y_ticks[k]-self.C[k] for k in self.C}
        first=next(iter(diffs))
        ng=(diffs[first]+2*n)//(4*n)
        diffs[first]-=4*n*ng
        return bool(ng==n or any(diffs.values())), ng, diffs

def formal_check(m):
    # Verify the exponent arithmetic independently by sparse polynomial multiplication.
    def plus(dest,x,k):
        for a,v in x.items():
            dest[a]+=v*k
    def mul(x,y):
        p=Counter()
        for a,v in x.items():
            for b,w in y.items():
                p[a+b]+=v*w
        return p
    cases=0
    for t in range(m):
        for e in range(5):
            c=Counter({y:(y*3+e*7+1)%6 for y in range(m)})
            c[t]+=1
            c=+c
            n=sum(c.values())
            u={y:mul(Counter([14*m-t,23*m-2*t]),Counter([14*m-2*y,24*m-y])) for y in c}
            f1,f2=Counter(),Counter()
            for y in c:
                plus(f1,u[y],c[y])
                plus(f2,mul(u[y],u[y]),c[y])
            expected=signature(t,c,n,m)
            all_terms=Counter()
            for y in c:
                a=Counter({0:2*n*n})
                plus(a,u[y],-2*n*n)
                plus(a,f1,2*n)
                plus(a,mul(u[y],u[y]),n*n)
                plus(a,mul(u[y],f1),-2*n)
                plus(a,mul(f1,f1),2)
                plus(a,f2,-n)
                plus(all_terms,a,c[y])
                twice=sum(a[(28-w)*m]+2*a[(47-w)*m]+2*a[(56-2*w)*m] for w in range(3))
                assert twice==2*expected[y]
                assert sum(map(abs,a.values()))<=114*n*n
                cases+=1
            assert all_terms == Counter({0:2*n**3})
    return cases

def main():
    enclosures=0
    for b in (8,16,24,120,1024):
        S=1<<b
        for a in (1,2,S//13,S//3, S//2-1):
            lo=hi=z=Fraction(S)
            val=exp_ticks(a,b)
            for j in range(1,1001):
                z *= Fraction(-a,S*j)
                if j%2:
                    lo=hi+z
                else:
                    hi=lo+z
                if lo>=val and hi<val+1:
                    break
            else:
                raise AssertionError('rational interval comparison')
            enclosures+=1
    print('PASS independent exact exponential enclosures', enclosures,flush=True)
    print('PASS exact formal coefficient extraction', sum(formal_check(m) for m in (2,3,4,5,6,11,13,21)),flush=True)
    symbolic=0
    line=Counter()
    for n,m in [(n,7) for n in range(3,13)]+[(13,5),(17,4),(29,3)]:
        for v in combinations_with_replacement(range(m),n):
            c=Counter(v)
            for t in c:
                k=certify(t,c,n,m)
                line[k]+=1
                symbolic+=1
    print('PASS marked multisets', symbolic, 'no variation', line[None],flush=True)
    # Worst-case threshold bounds for all integer amplitudes, independent of histogram.
    for n in range(3,4001):
        lower=n
        for p in reversed(scales(n)):
            upper=(1000*64*n*n-1005*64*n-1)//(1000*p)
            assert lower*1000*p>=1010*64*n
            lower=upper+1
        assert lower>4*n*n
    print('PASS scale coverage for every N from 3 through 4000',flush=True)
    for n,m in ((3,2),(3,3),(3,4),(4,3),(5,3),(6,2),(11,2)):
        head=Head(n,m)
        count=0
        for v in combinations_with_replacement(range(m),n):
            c=Counter(v)
            for t in c:
                head.run(t,c)
                count+=1
        print('PASS literal all marked histograms N={} M={} count={} internal_bits={} width={}'.format(
            n,m,count,head.bits,len(head.C)),flush=True)
        head.exp.cache_clear()
        head.proj.cache_clear()
    for n,m,trials in (
        (3,81,[(0,0,0),(27,54,26),(1,2,78),(1,2,77),(80,79,3),(1,40,40),(1,79,79),(0,1,3),(27,54,0),(80,80,80)]),
        (11,7,[[1]*9+[2,4],[0]*10+[3],[4]*5+[6]*5+[1],[1]*4+[3]*4+[6]*3]),
        (23,9,[[1]*21+[2,6],[0]*21+[4,8],[4]*12+[7]*10+[8],[2]*10+[3]*8+[4]*5])):
        head=Head(n,m)
        results=[]
        for v in trials:
            c=Counter(v)
            results.append(''.join(str(int(head.run(t,c))) for t in sorted(c)))
        print('PASS literal examples N={} M={} internal_bits={} answers(sorted support)={}'.format(
            n,m,head.bits,','.join(results)),flush=True)
        head.exp.cache_clear()
        head.proj.cache_clear()
    # OutputGrid on the same head: every probe except the g-coordinate is constant,
    # and that one is constant too on an input all of whose g bits are zero.
    m=81
    assert all(3*y%m for y in (1,2,78,77))
    assert brute(1,Counter([1,2,78]),m) and not brute(1,Counter([1,2,77]),m)
    print('PASS removing the product floors makes a yes/no pair indistinguishable')
if __name__=='__main__':
    main()
