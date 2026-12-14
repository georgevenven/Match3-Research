"""Finite checks for precision.md. No network, external packages, or float arithmetic.

The large run computes floors by a rational error certificate. The small run
also checks the exponential floor explicitly with outward decimal enclosures.
The whole construction is outside the logarithmic internal precision model.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import isqrt, lcm
from random import Random


def histograms(n, m):
    for c in combinations_with_replacement(range(m), n):
        counts = tuple(c.count(j) for j in range(m))
        for t in range(m):
            if counts[t]:
                yield t, counts


def prime_after(k):
    while True:
        k += 1
        if all(k % i for i in range(2, isqrt(k) + 1)):
            return k


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def build(n, m, target):
    allcases = list(histograms(n, m))
    g = [target(t, tuple(n*(i == t) for i in range(m))) for t in range(m)]
    def b(c):
        return int(dot(c, g) == n)
    active = [(t,c) for t,c in allcases if target(t,c) != b(c)]
    k = 16*m*m*n*n
    B = [k+j for j in range(m)]
    z = {(t,c): tuple(v * w**t for v,w in zip(c,B)) for t,c in allcases}
    primes, A, P = {}, [0]*m, 1
    rng = Random(314159265)
    p = max(256*n, len(z)+m)
    for label in active:
        while True:
            p = prime_after(p)
            if any(x % p == 0 for x in B):
                continue
            rays = set()
            for row in z.values():
                h = pow(next(x for x in row if x), -1, p)
                rays.add(tuple(x*h % p for x in row))
            if len(rays) == len(z):
                break
        t,c = label
        assert sum(x != 0 for x in c) >= 2
        h = pow(z[label][t], -1, p)
        for _ in range(10000):
            a = [rng.randrange(1,p) for _ in range(m)]
            a[t] = 0
            a[t] = -dot(z[label],a)*h % p
            if a[t] and all(dot(z[mu], a) % p for mu in z if mu != label):
                break
        else:
            raise ValueError("did not find a hyperplane point")
        assert dot(a,z[label]) % p == 0
        A = [x + P*((y-x)*pow(P,-1,p) % p) for x,y in zip(A,a)]
        P *= p
        primes[label] = p
    A = [a+2*P for a in A]
    denom = {i:dot(row,A) for i,row in z.items()}
    L = lcm(*denom.values())
    V = 1
    for label,p in primes.items():
        d = denom[label]
        assert d % p == 0 and (L//d) % p != 0
        assert all(denom[mu]%p for mu in z if mu != label)
        t,c = label
        for j in range(p):
            v = 1+j*(L//p)
            residues = [(v*a)%d for a in zrow(A,B,t)]
            if all(not count or d <= 128*n*r <= (128*n-1)*d
                   for r,count in zip(residues,c)) and dot(residues,c)>=2*d:
                V += v-1
                break
        else:
            raise ValueError("no good choice of j")
    epsilon = Q(1,128*n)
    # Use exactly S=2^(192L) and a common query/key mesh 1/sqrt(S).
    T = 1 << (96*((1+(8192*V*n).bit_length()+95)//96))
    S = T*T
    assert T >= 50 and V <= S and V*(Q(40,n*T)+Q(1,S)) < epsilon
    for label,d in denom.items():
        t,c = label
        pi = [Q(w,d) for w in zrow(A,B,t)]
        assert dot(c,pi) == 1
        assert all(Q(1,2) <= Q(w,4*P*k**t) <= Q(4,5) for w in zrow(A,B,t))
        for count,w in zip(c,pi):
            if count:
                assert epsilon <= (V*w % 1) <= 1-epsilon
        deficiency = V-dot(c,[V*w//1 for w in pi])
        assert 1<=deficiency<n and (deficiency!=1)==(label in primes)
        assert (b(c) ^ (deficiency != 1)) == target(t,c)
    return A,B,P,k,V,S,g,len(active)


def zrow(A,B,t):
    return [a*b**t for a,b in zip(A,B)]


def exp_ticks(a, S):
    # a is a nonzero logit in exact 1/S ticks. The input denominator and
    # scale are powers of two. Correctly rounded exp, widened by one ulp.
    if a == 0:
        return S
    with localcontext() as ctx:
        ctx.prec = 2*S.bit_length()+40
        u = D(a)/D(S)
        assert Q(u)==Q(a,S)
        z = u.exp()
        lo,hi = Q(z.next_minus())*S, Q(z.next_plus())*S
        assert lo//1==hi//1
        return lo//1


def log_mesh(num,den,mul,T):
    # For dyadic or rational log arguments, directed neighboring decimals
    # widen both the initial division and the logarithm.
    if num==den:
        return 0
    with localcontext() as ctx:
        ctx.prec=T.bit_length()+40
        u=D(num)/D(den)
        lo=Q(u.next_minus().ln().next_minus())*T*mul
        hi=Q(u.next_plus().ln().next_plus())*T*mul
        assert lo//1==hi//1
        return lo//1


def execute(n, m, target, case, S):
    A,B,P,k,V,requested,g,na = case
    assert S>=requested
    T=isqrt(S)
    assert S==T*T and (S.bit_length()-1)%192==0
    # Five-coordinate embeddings in ticks of 1/T.
    rows=[(T,T*t//m,log_mesh(A[t],4*P,1,T),log_mesh(B[t],k,m,T),g[t]*T)
          for t in range(m)]
    assert all(abs(x)<=T for u in rows for x in u)
    # Each head has one nonzero value slot. FullHead includes all three floors.
    logits = [[dot(q[:2],a[2:4]) for a in rows] for q in rows]
    assert all(-S<=x<=0 for row in logits for x in row)
    E = [[exp_ticks(x,S) for x in row] for row in logits]
    pairs=set()
    for t,c in histograms(n,m):
        Z=dot(c,E[t])
        W=[S*e//Z for e in E[t]]
        r=dot(c,[w*V//S for w in W])
        z=dot(c,[S//n*g[i] for i in range(m)])
        pairs.add((r,z))
        assert 0<=r<=S and 0<=z<=S
        assert int((r!=V-1) ^ (z==n*(S//n))) == target(t,c)
        ideal=zrow(A,B,t)
        assert r==dot(c,[V*w//dot(c,ideal) for w in ideal])
    assert len(pairs)<=(n-1)*(n+1)
    return len(pairs)


def main():
    print("Checking the alphabet-only construction.")
    n=m=3
    # Standard Match3 self-reuse at M=3 is trivial, so choose a different
    # modulus and include a table with nonconstant values on singletons.
    values=[0,1,80]
    def quartic(t,c):
        return int(any(c[j] and c[k] and (values[t]+values[j]+values[k])%81==0
                       for j in range(3) for k in range(3)))
    def copy(t,c):
        return t
    a=build(n,m,quartic)
    b=build(n,2,copy)
    S=max(a[5],b[5])
    x=execute(n,m,quartic,a,S)
    y=execute(n,2,copy,b,S)
    print("Exact floor enclosures and two layers on {0,1,80} mod 81:",
          n,m,"scale bits",S.bit_length()-1,"distinct readouts",x,y)
    # All Boolean maps on one small marked histogram family.
    domain=list(histograms(3,2))
    assert len(domain)==6
    for word in product(range(2),repeat=len(domain)):
        f=dict(zip(domain,word))
        case=build(3,2,lambda t,c:f[t,c])
    print("All 64 equivariant Boolean maps at N=3, M=2: rational certificates PASS")
    rng=Random(235711)
    for n,m in [(3,3),(4,3),(5,3),(4,4)]:
        f={i:rng.randrange(2) for i in histograms(n,m)}
        case=build(n,m,lambda t,c:f[t,c])
        print("Random table",n,m,"cases",len(f),"active",case[-1],
              "scale bits",case[5].bit_length()-1)
    print("PASS. Internal scale is not logarithmic.")


if __name__=="__main__":
    main()
