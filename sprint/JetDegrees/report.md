# Jet Non-Vanishing for Higher-Degree Exponential Polynomials

We investigate the vanishing order $R$ at $t=0$ of
$$
S(t) = \sum_{i=1}^M P_i(t)\exp\!\left(\sum_{j=m}^D a_{ij} t^j\right),
$$
with rational coefficients of common denominator $A \le e^H$, $\sum_i \|P_i\|_1 \le e^H$, $\max_{i,j}|a_{ij}| \le e^H$ ($H = \operatorname{polylog} N$), and $\sum_i P_i(t) \not\equiv 0$ of degree $\le d_0$. Write $v := \operatorname{ord}_{t=0}(\sum_i P_i(t)) \le d_0$ for the least degree with $[t^v]\sum_i P_i \neq 0$, and $m_* := \min(v, D)$.

All theorems, counterexamples, and tables below are verified by exact arithmetic in [`verify_all.py`](verify_all.py), [`table_padic.py`](table_padic.py), [`table_padic2.py`](table_padic2.py), [`test_sharpness_K.py`](test_sharpness_K.py), [`test_babai_D2.py`](test_babai_D2.py), and [`test_grid_scaling.py`](test_grid_scaling.py).

---

## 1. Correction of the Factorial-Valuation Congruence and Exact $v$-Truncation

### 1.1 Subtlety in the stated congruence ($v \ge m$)
Let $g_i(t) = \sum_{j=m+1}^D a_{ij} t^j$ and $S_i(t) = P_i(t)\exp(a_{im}t^m + g_i(t))$. The prompt states
$$
p^k[t^{kmp+v}]S \equiv \frac{(-1)^k}{k!}\sum_i a_{im}^k [t^v]\bigl(P_i\exp(g_i)\bigr) \pmod p \quad (p > k+v,\; p\nmid A).
$$
**Counterexample ($v \ge m$).** Take $S(t)=e^{at}$ ($P_1=1, g_1=0$), $m=1, k=1, v=1, p=5$. Then
$$
p[t^{p+1}]e^{at} = \frac{5 a^6}{720} = \frac{a^6}{144} \equiv -a^2 \pmod 5,
$$
whereas $\frac{(-1)^1}{1!} a^1 [t^1](1\cdot e^0) = 0$.

**Proof of the corrected identity.** In $[t^{kmp+v}]S_i(t)$, a term has $u + m n_m + \sum_{j>m} j n_j = kmp + v$ with denominator $\prod_{j\ge m} n_j!$. Since $v < p$ and $k+v < p$, we have $\sum_{j>m}(j-m)n_j \le v < p$, so $n_j < p$ for all $j>m$, and $n_m \le kp + \lfloor v/m\rfloor < (k+1)p \le p^2$. Thus $v_p(\prod_{j\ge m} n_j!) = \lfloor n_m/p\rfloor \le k$, with equality iff $n_m = kp + r$ for some $0 \le r \le \lfloor v/m\rfloor$ (and $u + mr + \sum_{j>m} j n_j = v$). By Wilson's theorem and Fermat's Little Theorem,
$$
\frac{p^k a_{im}^{kp+r}}{(kp+r)!} \equiv \frac{(-1)^k}{k!} a_{im}^k \frac{a_{im}^r}{r!} \pmod p.
$$
Summing over $r \ge 0$ retains the $e^{a_{im}t^m}$ factor inside $[t^v]$:
$$
p^k [t^{kmp+v}] S(t) \equiv \frac{(-1)^k}{k!}\sum_i a_{im}^k [t^v]\bigl(P_i(t)\exp(a_{im}t^m + g_i(t))\bigr) \pmod p. \tag{1}
$$

### 1.2 One-shot inversion (eliminating $a_{im}t^m$ without $k$-iteration)
Since $P_i e^{g_i} = e^{-a_{im}t^m} S_i$, summing (1) over $r = 0,\dots,\lfloor v/m\rfloor$ with $k=r$ and $v \mapsto v-mr$ (noting $r + (v-mr) \le v < p$) gives directly:
$$
\sum_{r=0}^{\lfloor v/m\rfloor} p^r [t^{v + rm(p-1)}] S(t) \equiv [t^v]\!\left(\sum_i P_i(t)\exp(g_i(t))\right) \pmod p \qquad (p > v,\; p\nmid A). \tag{2}
$$
The maximum jet degree used is $v + \lfloor v/m\rfloor m(p-1) \le vp$.

### 1.3 Exact $v$-truncation (all bounds depend only on $m_* = \min(v, D)$)
For $S_{m_*+1}(t) := \sum_i P_i(t)\exp(\sum_{j=m_*+1}^D a_{ij} t^j)$, every exponent term has degree $> v$, so $\exp(\sum_{j>v} a_{ij} t^j) = 1 + O(t^{v+1})$ and hence
$$
[t^v] S_{m_*+1}(t) = [t^v]\sum_i P_i(t) \neq 0.
$$
Consequently, **even in the multi-prime peeling recursion, one peels at most $m_* = \min(v, D)$ layers, never $D$**. For any constant $v = \operatorname{ord}(\sum P_i)$ and arbitrarily large $D$ (even $D = \operatorname{polylog} N$ or $D = \infty$), $R \le \operatorname{poly}(H) = \operatorname{polylog}(N)$.

---

## 2. Heat-PDE Duality and Closed-Form Single-Prime Operators

### Theorem 1 (Exact Heat-PDE Duality)
Any linear jet functional $\Lambda(S) = \sum_{r=0}^R \lambda_r [t^r]S(t)$ corresponds bijectively to the univariate polynomial $F(x) = \sum_{r=0}^R \lambda_r \frac{x^r}{r!} \in \mathbb{Q}[x]$ of degree $\le R$ via its **heat-hierarchy evolution**
$$
\Psi_F(a_1,\dots,a_D) := \exp\!\left(\sum_{j=2}^D a_j \partial_x^j\right) F(a_1) = \sum_{r=0}^R \lambda_r B_r(a_1,\dots,a_D),
$$
where $B_r(a) = [t^r]\exp(\sum_{j=1}^D a_j t^j)$ is the weighted complete Bell polynomial. Then $\partial_{a_j}\Psi_F = \partial_{a_1}^j \Psi_F$ for $2 \le j \le D$, and for every $u \ge 0$ and $a \in \mathbb{Q}^D$,
$$
\Lambda\!\left(t^u \exp\!\left(\sum_{j=1}^D a_j t^j\right)\right) = \partial_{a_1}^u \Psi_F(a_1,\dots,a_D). \tag{3}
$$

*Proof.* Differentiating $[t^0](H(t)\exp(\sum_{j=1}^D a_j t^j)) = \Psi_F(a)$ (with $H(t)=\sum_{r=0}^R \lambda_r t^{-r}$) $u$ times in $a_1$ pulls down $t^u$, giving $[t^0](H(t) t^u e^{g_a(t)}) = \Lambda(t^u e^{g_a(t)})$. $\square$

**Corollary ($p$-adic characterization).** A single-prime obstruction at prime $p \nmid A$ of order $\le R$ for $(D, v)$ (meaning $S(t)=O(t^{R+1}) \implies [t^v]\sum P_i \equiv 0 \pmod p$ for all $P_i \in \mathbb{Z}_{(p)}[t]$ of **arbitrary degree** and all $a_{ij} \in \mathbb{Z}_{(p)}$) exists iff there exists $\deg F \le R$ with
$$
\partial_{a_1}^u \Psi_F(a_1,\dots,a_D) \equiv \delta_{u,v} \pmod{p\mathbb{Z}_{(p)}} \qquad \forall a \in \mathbb{Z}_{(p)}^D,\; \forall u \ge 0. \tag{4}
$$
Denote the minimal such $R$ by $R_v(p, D)$.

### Theorem 2 (Closed-Form Single-Prime Bounds — Removing $p>v$, $\deg P_i$, and $\sqrt{R}$ Losses)
Let $Q_p(x) := x - x^p$ and $F_m(x) := Q_p(x)^m / m!$ (degree $mp$). Let $p$ be the least prime not dividing $A\cdot \operatorname{num}(A[t^v]\sum P_i)$, so $p = O(H)$.

1. **($D=1$, arbitrary $v \ge 1$, no $p>v$ or $\deg P_i$ assumption):** $F_v(x)$ satisfies (4) at $D=1$ for every prime $p \ge 2$ and every $v \ge 1$, giving **$R_v(p, 1) = vp$** (exact) and **$R < vp = O(vH)$**.
2. **($v=1$, arbitrary $D \ge 1$, even $D=\infty$):** $F_1(x) = x - x^p$ satisfies (4) for all $D \ge 1$ (giving $[t^1]S + p[t^p]S \equiv [t^1]\sum P_i \pmod p$), hence **$R_1(p, D) = p$** and **$R < p = O(H)$ completely independent of $D$**.
3. **($v=2$, arbitrary $D \ge 2$, even $D=\infty$):**
   $$
   F(x) := F_2(x) - p!\, F_{2p}(x) = \frac{(x-x^p)^2}{2!} - p!\,\frac{(x-x^p)^{2p}}{(2p)!}
   $$
   of degree $2p^2$ satisfies (4) for all $D \ge 2$ and all primes $p \ge 2$, hence **$R_2(p, D) \le 2p^2$** (exact for $p=2,3,5$) and **$R < 2p^2 = O(H^2)$ completely independent of $D$** (beating the $H^3$ peeling bound at $D=2$ and removing all $\sqrt{R}$ loss).

*Proof.*
For any $m \ge 1, N \ge 0, a_1 \in \mathbb{Z}_{(p)}$, Faà di Bruno's formula gives
$$
F_m^{(N)}(a_1) = \sum_{k=0}^{\min(m,N)} \frac{Q_p(a_1)^{m-k}}{(m-k)!} B_{N,k}\bigl(Q_p'(a_1), Q_p''(a_1), \dots, Q_p^{(p)}(a_1)\bigr).
$$
Since $Q_p(a_1) \in p\mathbb{Z}_{(p)}$, for $d = m-k \ge 1$ we have $v_p(Q_p(a_1)^d/d!) \ge d - v_p(d!) \ge d - \frac{d-1}{p-1} \ge 1$. Since $Q_p'(a_1) \equiv 1 \pmod p$ and $Q_p^{(r)}(a_1) \in p\mathbb{Z}_{(p)}$ for $2 \le r \le p$ (and $0$ for $r>p$), any partition $r_1+\dots+r_k = N$ ($1 \le r_i \le p$) in $B_{N,k}$ has at least $s \ge \frac{N-k}{p-1}$ parts $\ge 2$, yielding:
- $F_m^{(m)}(a_1) \equiv 1 \pmod p$;
- for $N < m$: $v_p(F_m^{(N)}(a_1)) \ge (m-N) - v_p((m-N)!) \ge 1$;
- for $N > m$: $v_p(F_m^{(N)}(a_1)) \ge \frac{N-m}{p-1}$ (for $d=0$) and $\ge d + \frac{N-m+1}{p-1}$ (for $d \ge 1$).

This proves (1). Exactness $R_v(p,1) \ge vp$ follows from the explicit $\mathbb{Z}_{(p)}$-witness $\bigl(t - \sum_{k=1}^{p-1}\frac{(-1)^{k-1}}{k}(e^t-1)^k\bigr)^v = O(t^{vp})$ with $\sum P_i = t^v$.

For (2), $\Psi_{F_1}(a) = F_1(a_1) + \sum_{\mathbf{n}\neq 0} \frac{\prod a_j^{n_j}}{\prod n_j!} F_1^{(N(\mathbf{n}))}(a_1)$ where $N(\mathbf{n}) = \sum_{j\ge 2} j n_j \ge 2$. Since $\deg F_1 = p$, only $2 \le N \le p$ contribute; then every $n_j \le N/2 < p$, so $v_p(\prod n_j!) = 0$, while $F_1^{(N)}(a_1) = -\frac{p!}{(p-N)!}a_1^{p-N} \in p\mathbb{Z}_{(p)}$. Differentiating in $a_1$ shifts $N \mapsto N+u$, giving $\partial_{a_1}^u \Psi_{F_1}(a) \equiv \delta_{u,1} \pmod p$.

For (3), write $M(\mathbf{n}) = \sum_{j\ge 2} n_j \le N(\mathbf{n})/2$. On $F_2$: for $N=0$, $F_2(a_1) \in p\mathbb{Z}_{(p)}$; for $N=2$ ($n_2=1$), $a_2 F_2''(a_1) \equiv a_2 \pmod p$; for $N \ge 3$, $v_p(F_2^{(N)}(a_1)/\prod n_j!) \ge \frac{N-2}{p-1} - \frac{M-1}{p-1} = \frac{N-M-1}{p-1} \ge \frac{1}{p-1} > 0$ (since $N-M = \sum_{j\ge 2}(j-1)n_j \ge 2$). Thus $\Psi_{F_2}(a) \equiv a_2 \pmod p$.
On $p! F_{2p}$: for $N < 2p$, $M < p$ so $v_p(\prod n_j!) = 0$ while $p! F_{2p}^{(N)} \in p^2\mathbb{Z}_{(p)}$. For $N = 2p$, $M \le p$ with $M=p$ iff $n_2=p, n_3=\dots=0$, which gives $\frac{a_2^p}{p!} p! F_{2p}^{(2p)}(a_1) \equiv a_2^p \pmod p$; all other $\mathbf{n}$ with $N=2p$ have $M<p$ and vanish mod $p$. For $N > 2p$, $v_p(p! F_{2p}^{(N)}(a_1)/\prod n_j!) \ge 1 + \frac{N-2p}{p-1} - \frac{M-1}{p-1} = \frac{N-M-p}{p-1} \ge \frac{N/2 - p}{p-1} > 0$. Thus $\Psi_{F}(a) \equiv a_2 - a_2^p \equiv 0 \pmod p$. Taking $\partial_{a_1}^u$ ($u \ge 1$) replaces $N$ by $N+u$: for $u=1$, $N+1$ is never $2$ with $M=1$ or $2p$ with $M=p$, and the same valuation inequalities hold strictly; for $u=2$, only $N=0$ on $F_2$ survives, giving $F_2''(a_1) \equiv 1 \pmod p$; for $u \ge 3$, all terms vanish mod $p$. $\square$

### Theorem 3 (Symmetric Beta-Frobenius Polynomial — Linear Degree in $p$-adic Precision)
For any prime $p \ge 2$ and integer $k \ge 0$, define
$$
J_{p,k}(x) := \int_0^x t^{p-1+kp(p-1)}\bigl(1 - t^{p(p-1)}\bigr)^k dt, \qquad P_{p,k}(x) := \frac{J_{p,k}(x)}{J_{p,k}(1)}.
$$
Then $\deg P_{p,k} = p + 2kp(p-1)$ (linear in $k$, beating $x^{p^{k+1}}$ exponentially in $k$), and for all $x \in \mathbb{Z}_{(p)}$:
1. $P_{p,k}(x) \equiv x \pmod{p\mathbb{Z}_{(p)}}$;
2. $P_{p,k}^{(r)}(x) \in p^{k+1}\mathbb{Z}_{(p)}$ for all $r \ge 1$.

*Proof.* Substituting $u = t^{p(p-1)}$ evaluates the Beta integral as $J_{p,k}(1) = \frac{k!(p-1)^k}{p\prod_{j=0}^k M_j}$ where $M_j = 1 + (k+j)(p-1)$. Since $\gcd(p-1, p^s)=1$, among $k+1$ consecutive terms of an arithmetic progression of step $p-1$ at least $\lfloor k/p^s\rfloor$ are divisible by $p^s$, so $v_p(\prod_{j=0}^k M_j) \ge v_p(k!)$, giving $v_p(1/J_{p,k}(1)) \ge 1$.
For (2), differentiate $P'_{p,k}(x) = J_{p,k}(1)^{-1} x^{p-1+kp(p-1)} g(x)^k$ ($g(x) = 1 - x^{p(p-1)}$) $r-1$ times. If $p\nmid x$, Euler's theorem gives $g(x) \in p^2\mathbb{Z}_{(p)}$, while $g^{(s)}(x) \in p\mathbb{Z}_{(p)}$ for all $s \ge 1$; if $t \le k$ factors of $g$ are differentiated, the valuation is $\ge 1 + 2(k-t) + t = 2k-t+1 \ge k+1$. If $p\mid x$, each monomial $x^N$ ($N \ge p-1+kp(p-1)$) gives $(r-1)!\binom{N}{r-1}x^{N-r+1}$ with valuation $\ge 1 + v_p(a!) + (N-a)$ ($a=r-1 \le N$): for $p\ge 3$ and $a > N-k$, $a \ge p + k(p^2-p-1) \ge (k+1)p$ so $v_p(a!) \ge k$; for $p=2$, $N=1+2k$ so $v_2(a!)+N-a = 1+2k-s_2(a) \ge k$ since $s_2(a) \le \lfloor\log_2(1+2k)\rfloor+1 \le k+1$.
For (1), every exponent in $J_{p,k}(x)$ is $p + (k+j)p(p-1)$, so at the Teichmüller root $\omega(y) \in \mathbb{Z}_p^\times$ ($\omega(y)^{p-1}=1, \omega(y)\equiv y \pmod p$) we have $P_{p,k}(\omega(y)) = \omega(y)$ **exactly** in $\mathbb{Z}_p$. Expanding $P_{p,k}(y)$ around $\omega(y)$ via Taylor's series and using (2) together with $v_p(p^r/r!) \ge 1$ gives $P_{p,k}(y) \equiv \omega(y) \equiv y \pmod{p\mathbb{Z}_p}$. $\square$

---

## 3. Genuinely New Directions: Wronskian Rank, Mod-$p$ Periodicity, and Three Sharp Barriers

### 3.1 Wronskian rank in characteristic $0$ and Barrier 1 (Chebyshev quadrature without $A$)
Over $\mathbb{C}(t)$, $\{e^{g_i(t)}\}$ for distinct $g_i \in t\mathbb{Q}[t]$ are linearly independent (Kolchin / Ax-Schanuel), so the Wronskian rank is $M$. Multiplicity bounds (Brownawell-Masser / Khovanskii / Nesterenko) give $R \le \operatorname{poly}(M, D, d)$, which is useless because $M$ can be $e^{2H}$ (or $2^D$ even with $A=1, a_{ij}\in\{0,1\}$).

**Barrier 1 (No proof ignoring $A$ can beat $R = e^{\Omega(H)}$ even at $D=1, v=1$).**
Let $D=1, v=1$, and $R$ be odd. By Bernstein's inequality and LP duality,
$$
\inf\left\{\sum |c_i| : \sum c_i a_i^r = \delta_{r,1}\;(0\le r\le R),\; a_i\in[-1,1]\right\} = \sup\left\{|P'(0)| : \deg P\le R,\; \|P\|_{[-1,1]}\le 1\right\} = R,
$$
achieved at the Chebyshev extrema $a_j = \cos(\pi j/R)$. Perturbing $a_j$ to rationals in $[-1,1]$ yields rational $S(t) = t - \sum_{j=0}^R c_j e^{a_j t} = O(t^{R+1})$ with $\sum P_i = t$, $|a_j|\le 1$, and $\sum |c_j| \le R + o(1)$ (verified in `verify_all.py` for $R=5,9,15$). Setting $R \approx e^{H/2}$ satisfies every hypothesis **except** the common denominator bound $A \le e^H$. Hence any purely analytic, complex-variable, $\ell_1$, or characteristic-$0$ Wronskian method **cannot** yield $R \ll e^H$.

### 3.2 Mod-$p$ Wronskian / Hankel rank and $p$-curvature (Theorem 4)
Let $y_n := S^{(n)}(0) \in \mathbb{Z}_{(p)}$ be the derivative sequence. On $P_i e^{g_i}$, $\partial$ acts as $L_i = \partial + g_i'(t)$. By Hochschild's $p$-curvature identity,
$$
L_i^p \equiv \partial^p + (g_i'(t))^p + (g_i')^{(p-1)}(t) \pmod p.
$$
Crucially, for **every** $D \ge 1$ (even $D \ge p$!), $(g_i')^{(p-1)}(t) = p!\sum_{j=p}^D \binom{j}{p} a_{ij} t^{j-p} \equiv 0 \pmod p$, while $\partial^p \equiv 0$ on $\mathbb{F}_p[t]$ and $\partial(t^p) \equiv 0$. Therefore $L_i^{kp+r}(P_i) \equiv (g_i'(t))^{kp} L_i^r(P_i) \pmod p$. Evaluating at $t=0$ collapses $g_i'(0)^p = a_{i1}^p \equiv a_{i1} \pmod p$, giving:
$$
S^{(n + p(p-1))}(0) \equiv S^{(n)}(0) \pmod p \qquad \forall n \ge p,\; \forall D \ge 1,\; \forall p\nmid A. \tag{5}
$$
Thus the mod-$p$ Hankel/Wronskian rank of $\{S^{(n)}(0) \bmod p\}$ is **at most $p^2$**, completely independent of $M, D, \deg P_i$. However, this simultaneously shows why mod-$p$ derivative sequences alone cannot separate $a_{i,2},\dots,a_{i,D}$: multiplying $[t^n]S$ by $n!$ erases all $p$-adic poles and sets $t^p|_{t=0}=0$, collapsing all higher exponent coefficients into higher $p$-adic valuations ($\bmod p^2, p^3,\dots$).

### 3.3 Barrier 2: Exact Local ($p$-adic) Obstruction Table — Exponential Barrier Against ALL Single-Prime Methods
Using exact $p$-adic saturation (computing the minimal $R = R_v(p, D)$ for which (4) has a solution, equivalently the minimal $R$ above which no $\mathbb{Z}_{(p)}$-vanishing example exists), we obtain:

| $p$ | $D$ | $v=1$ | $v=2$ | $v=3$ | $v=4$ | $v=5$ | $v=6$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $2$ | $1$ | $2$ | $4$ | $6$ | $8$ | $10$ | $12$ |
| $2$ | $2$ | $2$ | $8$ | $10$ | $16$ | $18$ | — |
| $2$ | $3$ | $2$ | $8$ | $20$ | $22$ | $32$ | $48$ |
| $2$ | $4$ | $2$ | $8$ | $20$ | $44$ | — | — |
| $3$ | $1$ | $3$ | $6$ | $9$ | $12$ | $15$ | — |
| $3$ | $2$ | $3$ | $18$ | $21$ | $36$ | $39$ | — |
| $3$ | $3$ | $3$ | $18$ | $63$ | — | — | — |
| $5$ | $1$ | $5$ | $10$ | $15$ | $20$ | $25$ | — |
| $5$ | $2$ | $5$ | $50$ | $55$ | — | — | — |

Key features revealed by this exact table:
1. $R_v(p, D) = R_v(p, \min(v, D))$ in every computed entry.
2. For $D=2$, $R_v(p, 2) = 2\lfloor v/2\rfloor p^2 + (v\bmod 2)p$ for $p=2,3,5$.
3. On the diagonal $v=D$, $R_D(2, D) = 2, 8, 20, 44$ ($D=1,2,3,4$) and $R_D(3, D) = 3, 18, 63$ ($D=1,2,3$), matching **$2p^D + p^{D-1} + \dots + p^2$** ($D \ge 2$).
4. **Consequence (Single-Prime Barrier):** Because explicit $\mathbb{Z}_{(p)}$-vanishing witnesses exist through $R_D(p, D) - 1$ (verified by duality, e.g. $R=43$ for $p=2,D=4$; $R=62$ for $p=3,D=3$; $R=49$ for $p=5,D=2$), **no single-prime $p$-adic method of any kind** (divided powers, Cartier, Artin-Hasse, differential operators) can prove $R = \operatorname{poly}(D, H)$ when $v = D$ grows. Even the optimal single-prime bound would scale as $\Omega(H^{\min(v,D)})$, which gives $N^{o(1)}$ up to $m_* = o(\log N/\log\log N)$ (already improving the prompt's double-exponential $H^{2^D}$ barrier $D < \log\log N$), but fails at $v = D = \operatorname{polylog} N$.

---

## 4. Global Sharpness, Integer Witnesses, and Exact Banaszczyk Duality

### 4.1 Explicit polynomial lower bound $R = \Omega(D\cdot H)$
With $T_D(t) = \sum_{j=1}^D \frac{(-1)^{j-1}}{j} t^j$, $A = \operatorname{lcm}(1,\dots,D) = e^{(1+o(1))D}$, the explicit function
$$
S(t) = \bigl((1+t)e^{-T_D(t)} - 1\bigr)^K = \sum_{i=0}^K (-1)^{K-i}\binom{K}{i}(1+t)^i e^{-i T_D(t)} = O(t^{K(D+1)})
$$
satisfies $\sum P_i(t) = t^K$, $\sum\|P_i\|_1 = 3^K$, $|a_{ij}| \le K$, and vanishes through $R = K(D+1) - 1$. Likewise $t^D - \sum_{k=1}^M \frac{(-1)^{k-1}}{k}(e^{t^D}-1)^k = O(t^{D(M+1)})$ achieves $R = D(M+1)-1 = \Omega(DH)$ with $\sum P_i = t^D$.

### 4.2 Global exact-integer ($A=1$) witnesses beating $D=1$
By the local-global principle for $\mathbb{Z}$-modules, the smallest positive integer $K$ admitting an exact integer ($A=1$) solution $S(t) = O(t^{R+1})$ with $\sum P_i = K t^v$ is the product of local $p$-adic denominators. Moreover, for $D=1, v=1$, Taylor's theorem $F(x+p)-F(x) = p F'(x) + \sum_{k\ge 2}\frac{p^k}{k!}F^{(k)}(x)$ proves $v_p(K) \le 1$ for **all** $R$ (a prime never divides $K$ to the second power).

Exact HNF + high-precision LLL/Babai computations (`test_sharpness_K.py`, `test_babai_D2.py`, `test_grid_scaling.py`) confirm:
- **$D=2, v=2$, $a\in\{0..4\}^2$:** Exact global $\min K = 1$ for $R \le 7$; **$\min K = 2$ for ALL $8 \le R \le 17$**; $\min K = 6$ at $R=18,19$ — tracking $R_2(p,2)=2p^2$ prime-for-prime!
- **$D=4, v=4$, $a\in\{0,1\}^4$ (only 16 exponents!):** Exact global **$\min K = 1$ all the way through $R = 40$** (jumping to $K=2$ at $R=43$).
- **Explicit small-$\ell_1$ integer ($A=1$) witnesses** (verified in `verify_all.py`):
  - $D=2, v=2, R=7, K=1$: $\ell_1 = 33$ (explicit even witness with $\ell_1 = 37$: $(4-2\cosh t+2t\sinh t)+(5-2\cosh t+6t\sinh t)e^{t^2}+(3+t^2-8\cosh t+4t\sinh t)e^{2t^2} = O(t^8)$).
  - $D=2, v=2, R=9, K=2$: $\ell_1 = 26$; $R=11, K=2$: $\ell_1 = 246$ (whereas $D=1, v=2, R=11$ forces $30\mid K$).
  - $D=3, v=3, R=8, K=1$: $\ell_1 = 9$, closed-form telescoping witness $t^3 + (1-t)e^t(1-e^{t^3}) + t^2 e^{t+t^3}(1-e^{t^2}) + t^3 e^{t^2+t^3}(e^t-1) = O(t^9)$.
  - $D=3, v=3, R=12, K=1$: $\ell_1 = 59$.

### 4.3 Exact global characterization via Banaszczyk transference (pinpointing the open gap)
Fix a grid $\mathcal{G} \subset \mathbb{Z}^D$ of size $N \le e^H$, and let $M_{\text{int}} y = K\cdot \text{rhs}$ be the integer linear system encoding $S(t)=O(t^{R+1})$ and $\sum P_i = K t^v$ ($A=1$). Assuming $K\cdot\text{rhs} \in M_{\text{int}}(\mathbb{Z}^N)$ (which holds whenever $R < \min_{p\nmid K} R_v(p, D)$) and noting that the minimum real $\ell_2$ solution has norm $O(1)$ (verified in `test_real_l2.py`: $\|y_{\text{real}}\|_2 < 0.25$ for $D=2, R=17$ and $D=3, R=19$), Banaszczyk's transference theorem (1993) gives
$$
\Delta^* \le \min_{\substack{y\in\mathbb{Z}^N\\ M_{\text{int}}y = K\cdot\text{rhs}}} \|y\|_2 \le O(N)\cdot \Delta^*, \qquad
\Delta^* := \sup_{\deg F \le R,\; \alpha} \frac{\operatorname{dist}(K\alpha_v, \mathbb{Z})}{\operatorname{dist}_2\bigl((\partial_{a_1}^u \Psi_F(a) - \alpha_u)_{a\in\mathcal{G}, u\le d_P},\, \mathbb{Z}^N\bigr)}. \tag{6}
$$
**Mahler rounding bound.** On $\mathcal{G} = \{0,\dots,R\}^D$, any $\Psi_F$ with $\operatorname{dist}(\partial_{a_1}^u\Psi_F(a)-\alpha_u, \mathbb{Z}) < e^{-CR\log R}$ rounds to an **exact** integer-valued polynomial in the Mahler basis $\prod_{j=1}^D \binom{a_j}{k_j}$ ($\sum j k_j \le R \implies \prod k_j! \mid R!$), which must satisfy the heat PDEs identically because any nonzero discrepancy has denominator dividing $R!$. Hence if no exact $p$-adic obstruction exists below $R$, then $\Delta^* \le e^{O(R\log R)}$, proving a global integer witness exists with $\log\ell_1 \le O(R\log R)$.

**Sharp open dichotomy for growing $D$ ($v=D=\operatorname{polylog} N$):** By (6), proving $R \le \operatorname{poly}(D, H)$ (or $N^{o(1)}$) for $v=D=\operatorname{polylog} N$ is **equivalent** to constructing an **approximately-integer-valued heat polynomial** $\Psi_F$ of degree $R \ll H^D$ satisfying $\operatorname{dist}(\partial_{a_1}^u\Psi_F(a)-\alpha_u, \mathbb{Z}) \le e^{-2H}$ on $\mathcal{G}$ with $\operatorname{dist}(K\alpha_v,\mathbb{Z}) \ge 1/3$ — in the regime $e^{-CR\log R} \ll e^{-2H}$ where no exact integer-valued heat polynomial exists. Conversely, disproving it requires bounding $\Delta^* \le e^{\operatorname{poly}(D)}$ (equivalently constructing small-$\ell_1$ integer witnesses with $\log\ell_1 \ll R$) for $R = \omega(\operatorname{poly}(D))$ below the local threshold $2^D$.
