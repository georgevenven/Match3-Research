# Sprint AB/HashTail: Almost-Additive Hash Tails, Obstructions, Derandomization, and Packed-Score Implications

**Scope:** Local research under `sprint/AB/HashTail`.  
**Verification suite:** [`verify_hashtail.py`](verify_hashtail.py) | **Transcript:** [`tests.txt`](tests.txt).

---

## Executive Summary

Fix $N \ge 4$ and $M = N^4$. We seek a distribution $\mathcal{H}$ over maps $h : \mathbb{Z}_M \to \mathbb{Z}_p$ ($p = N \operatorname{polylog} N$) with public shift lists $T_h \subseteq \mathbb{Z}_p$ ($|T_h| = \operatorname{polylog} N$) such that:
1. *(Completeness)* Every $t, y, z \in \mathbb{Z}_M$ with $t + y + z \equiv 0 \pmod M$ satisfies $h(t) + h(y) + h(z) \in T_h \pmod p$.
2. *(Uniform false-collision tail)* For any fixed $Z \subseteq \mathbb{Z}_M$ of size $|Z| \le N$, drawing $R = \operatorname{polylog} N$ i.i.d. tables $(h_1, \dots, h_R) \sim \mathcal{H}^{\otimes R}$ yields
   $$\Pr\left[\forall (t, y) \in Z^2, \quad \sum_{r=1}^R F_r(t, y) \le 0.01 R\right] > 0.99,$$
   where $F_r(t, y) := |\{z \in Z : t + y + z \not\equiv 0 \pmod M \text{ and } h_r(t) + h_r(y) + h_r(z) \in T_{h_r} \pmod p\}|$.

| Result | Regime / Family | Verdict | Quantitative Bound |
| :--- | :--- | :--- | :--- |
| **Thm 1** | Unclipped base-$B$ digit projection | **Exact $\log^{2/3} N$ barrier** | Invariant $\kappa\lambda(\pi+\lambda)\ge 4\ln 3\,(\ln N)^2 \implies \max(\ln\frac{p}{N},\ln|T|,\ln R) \ge (2\ln 3)^{1/3}(\ln N)^{2/3}$; matched by $B=\exp(\Theta(\log^{1/3} N))$ |
| **Thm 2A–C** | Linear mod $p$; mul-shift mod $M$; per-query union bound for prime-embedded mul-shift / random primes / digit proj. | **Proved obstructions** | Linear mod $p$: $100\%$ fail; unembedded mul-shift mod $M$: fail $>1-e^{-40}$ for **all** $p$; per-query tail $\Omega(\frac{N}{pR}), \Omega(\frac{R}{Q}), \Omega(\frac{R}{p}) \gg N^{-2}$ blocks $N^2$-union bound |
| **Thm 2D** | Unclipped $k$-digit projection, $2 \le k \le 7$ ($B > N^{1/2}$) | **Simultaneous failure** | Projective-grid adversary breaks **even the simultaneous bound** w.p. $\ge 1 - (0.95)^R$, giving $F_r(t,y) = \Omega((N\min(B,p))^{2/3}/p) = N^{\Omega(1)}$ |
| **Thm 2E** | Unclipped prime-embedded mul-shift & random primes | **Exact reduction to open conjectures** | Light part $F^{\le K}$ ($\le 0.005R$ for all $N^2$ pairs w.p. $1-N^{-2}$) holds unconditionally at $p=O(N), R=O(\log N)$; heavy part reduces cleanly to ADMP (1999)/Knudsen max-load and dim-4 CRT list-decoding below Johnson radius |
| **Thm 3** | **1-Bit Bucket-Clipped** prime-embedded mul-shift & random primes | **Subpower overhead REMOVED** | **$p = O(N)$** (mul-shift) / $P = O(N\log N)$ (primes), **$|T|\le 9$** (or $\le 3$), **$R = O(\log N)$**: $\ge 0.99 R$ true survival AND $\le 0.01 R$ false collisions for **all** $N^2$ queries w.p. $\ge 1 - N^{-2}$ |
| **Thm 4** | Derandomization / seed length (any complete family) | **Tight $\log_2 N \pm O(\log\log N)$** | Deterministic impossible ($F_1\ge N-2$); i.i.d. $|\operatorname{supp}(\mathcal{H})|\ge 9950 N$; correlated $|\operatorname{supp}(\mathcal{D})|=\Omega(N/R)$; Newman UB $= \log_2 N + \log_2\log N + O(1)$ bits |
| **Thm 5** | Packed score (`B10`) & sparse corrections (`hybrid.md`) | **Precision drop + exact accounting** | Drops `B10` precision $\tilde{O}(N^4)\to \tilde{O}(N)$; softmax $\beta=10\ln N$ gives $N^{8.8}$ margin; 1-layer sparse clipping vs dense single-table false pairs & `hybrid.md` $J=\tilde{\Omega}(\sqrt{N})$ wall |

---

## 1. Theorem 1: Unclipped Digit Projection & Exact $\log^{2/3} N$ Barrier

Write $x \in [0, M)$ in base $B \ge 2$ with $k = \lceil \log_B M \rceil = \lceil 4\ln N / \ln B \rceil$ digits: $x = \sum_{j=0}^{k-1} x_j B^j$, $x_j \in \{0, \dots, B-1\}$. For prime $p > 6B$ and uniform $a = (a_0, \dots, a_{k-1}) \in \mathbb{F}_p^k$, define
$$h_a(x) := \sum_{j=0}^{k-1} a_j x_j \bmod p.$$

**Completeness.** If $t + y + z = w M$ ($w \in \{0, 1, 2\}$), write $w M = \sum_{j=0}^{k-1} d_{w,j} B^j + c_{\mathrm{top}}(w) B^k$ ($0 \le d_{w,j} < B$, $c_{\mathrm{top}}(w) \in \{0, 1, 2\}$). Digit-wise addition satisfies $t_j + y_j + z_j + c_{j-1} = d_{w,j} + B c_j$ with $c_{-1} = 0$, $c_{k-1} = c_{\mathrm{top}}(w)$, and $c_0, \dots, c_{k-2} \in \{0, 1, 2\}$. Thus
$$h_a(t) + h_a(y) + h_a(z) \equiv \sum_{j=0}^{k-1} a_j \big(d_{w,j} + B c_j - c_{j-1}\big) \pmod p,$$
defining a public shift list $T_a \subseteq \mathbb{F}_p$ of size $|T_a| \le 3 \cdot 3^{k-1} = 3^k$. Moreover, for any $t + y + z \not\equiv 0 \pmod M$ and any carry vector $u_\tau = (d_{w,j} + B c_j - c_{j-1})_{j=0}^{k-1}$, the difference vector $v(z, \tau) = \mathrm{digits}(t) + \mathrm{digits}(y) + \mathrm{digits}(z) - u_\tau \in \mathbb{Z}^k$ has entries in $(-3B, 3B)$, so $p > 6B$ ensures $v(z, \tau) \not\equiv 0 \pmod p$ (else $v(z,\tau)=0$ over $\mathbb{Z}$ and $t+y+z=wM$). Hence $\Pr_a[a \cdot v(z,\tau) \equiv 0 \pmod p] = 1/p$, giving $\mathbb{E}_a[F_a(t, y)] \le |T_a| N / p \le 3^k N / p$.

**Light/Heavy Split + Rank-$r$ Moment Bound.**
Split $F_a(t, y) = F_a^{\le K}(t, y) + F_a^{> K}(t, y)$ at $K := \frac{0.005 R}{4 \ln N}$.
1. *(Light part)* Setting $Y_r := F_{a_r}^{\le K}(t, y) / K \in [0, 1]$, we have $\mu = \mathbb{E}[Y_r] \le \frac{3^k N}{K p}$. By the multiplicative Chernoff bound for $[0, 1]$-valued i.i.d. variables,
   $$\Pr\left[\sum_{r=1}^R F_{a_r}^{\le K}(t, y) > 0.005 R\right] \le \left(\frac{e \cdot 3^k N / p}{0.005}\right)^{0.005 R / K} = \left(\frac{200 e \cdot 3^k N}{p}\right)^{4 \ln N} \le N^{-4}$$
   whenever $p \ge 200 e^2 3^k N$. A union bound over all $N^2$ queries $(t, y) \in Z^2$ gives failure probability $\le N^{-2}$.
2. *(Heavy part)* If $\exists (t, y) \in Z^2$ with $F_a(t, y) > K$, then by pigeonhole over $\tau \in T_a$, there exists $c \in \mathbb{F}_p$ with $m_a(c) := |\{z \in Z : a \cdot \mathrm{digits}(z) \equiv c \pmod p\}| \ge L := \lceil K / 3^k \rceil$. For any integer $2 \le s \le L/2$, expanding the $s$-th falling moment by affine rank $r = \dim_{\mathbb{F}_p} \operatorname{span}\{z_2 - z_1, \dots, z_s - z_1\} \in \{1, \dots, s-1\}$ and noting that any $r$-dimensional affine subspace of $\mathbb{F}_p^k$ meets $[0, B)^k$ in at most $B^r$ points (projecting onto $r$ pivot coordinates, since $B < p$):
   $$\Pr_a\big[\max_{c \in \mathbb{F}_p} m_a(c) \ge L\big] \le \frac{1}{\binom{L}{s}} \sum_{r=1}^{s-1} \binom{N}{r+1} \binom{\min(N, B^r)}{s-r-1} p^{-r} \le \sum_{r=1}^{s-1} \binom{s}{r+1} N \left(\frac{N}{p}\right)^r \frac{B^{r(s-r-1)}}{(L/2)^s}. \tag{1.1}$$

**Theorem 1 (Exact $\log^{2/3} N$ Trade-Off & Algebraic Barrier).**
*Write $\beta := \ln B$, $\pi := \ln(p/N)$, $\lambda := \ln(L/2)$, and $\kappa := \frac{4\ln 3 \cdot \ln N}{\beta} \approx \ln(3^k)$.*
1. *(Upper bound)* Choosing $\beta = (4\ln 3)^{2/3}(\ln N)^{1/3}$, $\pi = \kappa = \lambda = (4\ln 3)^{1/3}(\ln N)^{2/3} + O(\log\log N)$, and $s = \lceil \frac{2\ln N}{\lambda} \rceil = \Theta(\log^{1/3} N)$ gives $\pi \ge s\beta$, so every term in (1.1) is bounded by $O(N^{-1}/R)$. Hence $p = N\exp(\Theta(\log^{2/3} N))$, $|T| = \exp(\Theta(\log^{2/3} N))$, and $R = \exp(\Theta(\log^{2/3} N))$ satisfy the unclipped hash lemma.
2. *(Exact algebraic barrier for the rank-$r$ moment bound)* Neglecting the $\binom{s}{r+1} \ge 1$ factor, requiring the leading exponent $g_s(r) := \ln N - r\pi + r(s-r-1)\beta - s\lambda$ in (1.1) to be $\le 0$ for all $r \in \{1, \dots, s-1\}$ implies
   $$\kappa \cdot \lambda \cdot (\pi + \lambda) \ge 4\ln 3 \cdot (\ln N)^2, \qquad \text{hence } \max(\pi, \kappa, \lambda) \ge (2\ln 3)^{1/3} (\ln N)^{2/3}.$$
   In particular, demanding $|T| = \operatorname{polylog} N$ ($\kappa = O(\log\log N)$) forces $\max(\ln(p/N), \ln R) = \Omega(\log N / \sqrt{\log\log N})$.

*Proof of (2).* The concave quadratic $f(r) = -r^2\beta + r((s-1)\beta - \pi)$ on $r \in [1, s-1]$ has two cases:
- If $\pi \ge (s-1)\beta$, the maximum is at $r = 1$, where $g_s(1) \le 0$ forces $s\lambda \ge \ln N - \pi + (s-2)\beta$; combined with $\pi \ge (s-1)\beta$, this gives $\pi\lambda \ge (\beta\ln N)(1 - o(1))$ (or $\pi + \lambda$ dominates when $s = O(1)$), so $\kappa\lambda(\pi+\lambda) \ge 4\ln 3\,(\ln N)^2$.
- If $\pi < (s-1)\beta$, setting $x = (s-1)\beta > \pi$, the unconstrained maximum of $f(r)$ at $r^* = \frac{x-\pi}{2\beta}$ gives $g_s(r^*) = \ln N + \frac{(x-\pi)^2}{4\beta} - (\frac{x}{\beta}+1)\lambda$. Minimizing over $x > \pi$ occurs at $x = \pi + 2\lambda$, yielding $\ln N - \lambda - \frac{\lambda(\pi+\lambda)}{\beta} \le 0$, i.e. $\lambda(\pi+\lambda) \ge \beta(\ln N - \lambda)$. Multiplying by $\kappa = \frac{4\ln 3\cdot \ln N}{\beta}$ gives $\kappa\lambda(\pi+\lambda) \ge 4\ln 3\,(\ln N)^2(1 - o(1))$, so $2 M^3 \ge 4\ln 3\,(\ln N)^2$ for $M = \max(\pi, \kappa, \lambda)$. $\square$

---

## 2. Theorem 2: Quantitative Obstructions for Natural Oblivious Families

### 2A. Structural Rigidity: Approximate-Homomorphism Doubling
**Proposition 2A.** *Any complete map $(h, T)$ on $\mathbb{Z}_M \to \mathbb{Z}_p$ satisfies $h(x+y) - h(x) - h(y) \in T' \pmod p$ for all $x, y \in \mathbb{Z}_M$, where $T' := (T - T + h(0)) \bmod p$ has $|T'| \le |T|^2$. Consequently, the graph $\Gamma_h = \{(x, h(x)) : x \in \mathbb{Z}_M\} \subset \mathbb{Z}_M \times \mathbb{Z}_p$ satisfies $|\Gamma_h + \Gamma_h| \le |T'|\,|\Gamma_h| \le |T|^2 |\Gamma_h|$.*

*Proof.* Completeness on $(x, y, -(x+y))$ gives $h(x)+h(y)+h(-(x+y)) \in T$, and completeness on $(x+y, -(x+y), 0)$ gives $h(x+y) + h(-(x+y)) + h(0) \in T$. Subtracting yields $h(x+y) - h(x) - h(y) \in T - T + h(0) \pmod p$. Hence every $(x+y, h(x)+h(y)) \in \Gamma_h + \Gamma_h$ lies in $\Gamma_h - (\{0\} \times T')$. $\square$

### 2B. Total Collapse of Linear Mod $p$ and Unembedded Multiply-Shift Mod $M$
**Proposition 2B.**
1. *(Linear mod fixed $p$)* For $h_a(x) = a x \bmod p$ with fixed $p \le M / N$, setting $Z = \{0, p, 2p, \dots, (N-1)p\} \subset [0, M)$ gives $h_a(z) = 0$ for all $z \in Z$ and all $a$. Since $0 \in T_a$, every query $(t, y) \in Z^2$ with $t+y \neq 0$ suffers $F_r(t, y) = N$ in **every** table $r$ with probability $1$.
2. *(Unembedded multiply-shift mod $M$)* For $h_a(x) = \lfloor p(a x \bmod M)/M \rfloor$ with $a \sim \operatorname{Unif}(\mathbb{Z}_M)$ and $T = \{0, -1, -2\} \bmod p$, suppose $M = N^4$ has a divisor $d \in [\lfloor 0.01 R \rfloor + 2, N]$ (e.g., whenever $N$ is even, pick $d = 2^\ell \in (0.01 R + 2, 0.02 R + 4]$ dividing $N^4$). Taking $Z \supseteq \{k(M/d) : 0 \le k < d\}$, whenever $d \mid a_r$ (probability $1/d$) we have $a_r z \equiv 0 \pmod M$ for all $d$ elements, so $F_r(0, 0) \ge d - 1 > 0.01 R$. Across $R$ tables,
   $$\Pr\left[\sum_{r=1}^R F_r(0, 0) > 0.01 R\right] \ge 1 - \left(1 - \frac{1}{d}\right)^R \ge 1 - e^{-R/d},$$
   which exceeds $1 - e^{-40}$ for $d \le 0.02 R + 4$, **independent of how large $p$ is**. $\square$

### 2C. Per-Query Union-Bound Impossibility (Embedded APs & Prime Multiples)
Even after embedding $[0, M)$ into a prime $M' \in (3M, 6M)$ (eliminating divisor collapse), **no per-query union bound over $N^2$ queries can succeed** at $p = N\operatorname{polylog} N, R = \operatorname{polylog} N$:

**Proposition 2C.**
1. *(Prime-embedded multiply-shift & linear mod $p$)* Let $h_a^{\mathrm{MS}}(x) = \lfloor p(a x \bmod M')/M' \rfloor$ ($T_a \supseteq \{0, -1, -2\}$) and $h_a^{\mathrm{lin}}(x) = (a x \bmod M') \bmod p$ ($T_a \supseteq \{0, M', 2M'\} \bmod p$), with $a \sim \operatorname{Unif}(\mathbb{F}_{M'}^\times)$. On the embedded arithmetic progression $Z = \{0, 1, \dots, N-1\}$ and fixed query $(t, y) = (0, 0)$, for every $L \in [1, N/2]$:
   $$\Pr_a[F_a(0, 0) \ge L] = \Omega\left(\frac{N}{p L^2}\right), \qquad \Pr\left[\sum_{r=1}^R F_{a_r}(0, 0) > 0.01 R\right] = \Omega\left(\frac{N}{p R}\right) \gg \frac{1}{N^2}.$$
   *Proof.* For each $1 \le v \le \lfloor N / (L+1) \rfloor$:
   - For $h_a^{\mathrm{MS}}$: if $\frac{a}{M'}$ lies in the major arc $|\frac{a}{M'} - \frac{u}{v}| \le \frac{1}{p(L+1)v}$ ($\gcd(u, v) = 1$, $\varphi(v)$ choices of $u$), then for all $1 \le m \le L$, $\|a(m v)/M'\|_{\mathbb{R}/\mathbb{Z}} \le \frac{m}{p(L+1)} < \frac{1}{p}$, forcing $h_a^{\mathrm{MS}}(m v) \in \{0, p-1\} \subset T_a$. For $v \le \sqrt{p}/2$ (or pairwise disjoint arcs), the arcs are disjoint and have total measure $\sum_{v \le N/(L+1)} \frac{2\varphi(v)}{p(L+1)v} = \Theta(\frac{N}{p L^2})$.
   - For $h_a^{\mathrm{lin}}$: as $a$ ranges over $\mathbb{F}_{M'}^\times$, $r = (v a \bmod M')$ is uniform; if $|r| < M'/(L+1)$ and $p \mid r$ (probability $\Theta(\frac{1}{p L})$), then $a(mv) \bmod M' = m r \equiv 0 \pmod p$ for all $1 \le m \le L$ (no wraparound mod $M'$). Summing over $v \le N/(L+1)$ (disjoint for $v$ prime in $(N/(2L), N/L]$) gives $\Omega(\frac{N}{p L^2})$.
   Setting $L = \lfloor 0.01 R \rfloor + 1$ and taking a single bad table among $R$ gives $\Pr[\exists r : F_{a_r}(0,0) \ge L] = \Omega(R \cdot \frac{N}{p R^2}) = \Omega(\frac{N}{p R})$. $\square$
2. *(Random prime modulus)* For $h_q(x) = x \bmod q$ with $q \sim \operatorname{Unif}(\mathcal{P})$, $\mathcal{P} = \text{primes in } [P/2, P]$, $Q = |\mathcal{P}|$: on $Z = \{0, q_*, 2q_*, \dots, (N-1)q_*\}$ for any $q_* \in \mathcal{P}$, $\Pr[\sum_{r=1}^R F_{q_r}(0, 0) > 0.01 R] \ge 1 - (1 - 1/Q)^R = \Omega(R / Q) \gg N^{-2}$.
3. *(Base-$B$ digit projection)* Whenever $B > 0.01 R + 1$, on $Z = \{0, 1, \dots, \min(N, B) - 1\}$, $a_0 \equiv 0 \pmod p$ gives $\Pr[\sum_{r=1}^R F_{a_r}(0, 0) > 0.01 R] \ge 1 - (1 - 1/p)^R = \Omega(R / p) \gg N^{-2}$.

### 2D. Simultaneous Failure Obstruction: Projective-Grid Counterexample for $2 \le k \le 7$
Even without a per-query union bound, base-$B$ digit projection **fails the simultaneous guarantee itself** with probability $1 - o(1)$ for every $k \in \{2, 3, 4, 5, 6, 7\}$ (all $B = \lceil N^{4/k} \rceil > N^{1/2}$):

**Theorem 2D (Projective-Grid Simultaneous Obstruction).**
*Fix $2 \le k \le 7$, $B = \lceil N^{4/k} \rceil$, and any prime $p = N \log^c N$ (with $N$ sufficiently large). Then for base-$B$ digit projection $h_a(x) = \sum_{j=0}^{k-1} a_j x_j \bmod p$, there exists a fixed set $Z \subset [0, N^4)$ of size $|Z| \le N$ such that, setting*
$$L := c_0 \frac{\big(N \cdot \min(B, p)\big)^{2/3}}{p} = \begin{cases} \Omega(N^{1/3}/\log^{c/3} N), & k \in \{2, 3\}, \\ \Omega(N^{\frac{8}{3k} - \frac{1}{3}} / \log^c N) = N^{\Omega(1)}, & k \in \{4, 5, 6, 7\}, \end{cases}$$
*each independent table $a_r \sim \operatorname{Unif}(\mathbb{F}_p^k)$ satisfies $\Pr_{a_r}[\exists (t, y) \in Z^2 : F_{a_r}(t, y) \ge L - 1] \ge 0.05$ (and $\ge 1/3$ for $k = 2, 3$). Hence for all $R = \operatorname{polylog} N$ (so $L - 1 > 0.01 R$),*
$$\Pr_{a_1, \dots, a_R}\left[\exists (t, y) \in Z^2, \quad \sum_{r=1}^R F_{a_r}(t, y) > 0.01 R\right] \ge 1 - (0.95)^R = 1 - o(1).$$

*Proof.* Set $B' := \min(B, p)$ and $m := \lfloor \sqrt{N/4} \cdot (p / B') \rfloor$. Since $B' \ge N^{4/7} > \sqrt{N/4}$ for $k \le 7$, we have $m \le p$.
1. *(Rich grid lines)* Set $L_{\mathrm{orig}} := 4 L (p / B')^2$ (for $k = 2, 3$, $B' = p$ so $L_{\mathrm{orig}} = 4 L$) and $U := \lfloor m / (4 L_{\mathrm{orig}}) \rfloor$. Checking $L_{\mathrm{orig}} \le m/8$: $4 L (p/B')^2 \le \frac{1}{8}\sqrt{N/4}(p/B') \iff L \le \frac{1}{64}\sqrt{N} B'/p$, which holds since $(N B')^{2/3}/p \le \sqrt{N} B'/p \iff B' \ge \sqrt{N}$. For every coprime pair $(u, v) \in [U/2, U]^2$ (at least $\frac{1}{10} U^2$ pairs), lines $u x + v y = w$ in $G = \{1, \dots, m\}^2$ with $< L_{\mathrm{orig}}$ points cover $< 2 U m L_{\mathrm{orig}} \le m^2 / 2$ points, and every line has $\le \frac{2m}{U}+1 \le 9 L_{\mathrm{orig}}$ points, leaving $\ge \frac{m^2}{18 L_{\mathrm{orig}}}$ lines with $\ge L_{\mathrm{orig}}$ points. Thus $G$ has a family $\mathcal{L}$ of
   $$|\mathcal{L}| \ge \frac{1}{180} \frac{U^2 m^2}{L_{\mathrm{orig}}} = \Omega\left(\frac{m^4}{L_{\mathrm{orig}}^3}\right) = \Omega\left(\frac{N^2 (B')^2}{L^3 p^2}\right) \ge p$$
   distinct non-horizontal lines in $\mathbb{F}_p^2$ (choosing $c_0$ small enough so $|\mathcal{L}| \ge p$; note $U^2 \le m^2 / L_{\mathrm{orig}}^2 < p$ prevents mod-$p$ slope collisions).
2. *(Projective slope spreading)* For random $(\alpha, \beta) \in \mathbb{F}_p^2$, define $\phi_{\alpha, \beta}(x, y) := ((x + \alpha y + \beta)^{-1}, y(x + \alpha y + \beta)^{-1}) \bmod p$ on $G \setminus H_{\alpha, \beta}$ where $H_{\alpha, \beta} = \{x + \alpha y + \beta \equiv 0 \pmod p\}$ (deleting at most $1$ point per line $\ell \in \mathcal{L}$). Every line $\ell = \{u x + v y = w\}$ maps to the line $(w + \beta u) X_0 + (\alpha u - v) X_1 \equiv u \pmod p$ of slope $s(\ell) = [w + \beta u : \alpha u - v] \in \mathbb{P}^1(\mathbb{F}_p)$. Two distinct lines $\ell_1 \neq \ell_2 \in \mathcal{L}$ share a slope $s(\ell_1) = s(\ell_2)$ iff $\ell_1 \cap \ell_2 \in H_{\alpha, \beta}$, which holds with probability **exactly $1/p$** over $(\alpha, \beta)$ (whether $\ell_1, \ell_2$ meet at a finite point or at infinity). Letting $n_s := |\{\ell \in \mathcal{L} : s(\ell) = s\}|$,
   $$\mathbb{E}_{\alpha, \beta}\left[\sum_{s \in \mathbb{P}^1(\mathbb{F}_p)} n_s^2\right] = |\mathcal{L}| + \frac{|\mathcal{L}|(|\mathcal{L}| - 1)}{p}.$$
3. *(Exact pairwise independence of shifted box intersections)* For $k = 2, 3$, $B' = p$, so $\phi_{\alpha, \beta}(G) \subseteq [0, B)^2$ directly and every line keeps $\ge L_{\mathrm{orig}} - 1 \ge L$ points; by Markov and Cauchy–Schwarz, some $(\alpha, \beta)$ yields $S \ge \frac{3}{8} p$ covered slopes. For $4 \le k \le 7$, pick a uniform random shift $s \in \mathbb{F}_p^2$ and set $B_{\mathrm{proj}} := (\phi_{\alpha, \beta}(G \setminus H_{\alpha, \beta}) + s) \cap [0, B)^2$. Then $\mathbb{E}[|B_{\mathrm{proj}}|] \le m^2 (B/p)^2 \le N/4$. For any non-horizontal line $\ell \in \mathcal{L}$ and any two distinct points $q_1 = (x_1, y_1), q_2 = (x_2, y_2) \in \ell$, we have $y_1 \neq y_2$, so:
   - $(d_1, d_2) := (x_1 + \alpha y_1 + \beta, x_2 + \alpha y_2 + \beta)$ has $\det\begin{pmatrix} y_1 & 1 \\ y_2 & 1 \end{pmatrix} = y_1 - y_2 \not\equiv 0 \pmod p$, hence $(d_1, d_2)$ is **exact uniform** on $\mathbb{F}_p^2$;
   - $(u_1, u_2) := (d_1^{-1}, d_2^{-1})$ is **exact uniform** on $(\mathbb{F}_p^\times)^2$;
   - $\phi_{\alpha, \beta}(q_1) - \phi_{\alpha, \beta}(q_2) = \begin{pmatrix} 1 & -1 \\ y_1 & -y_2 \end{pmatrix}\begin{pmatrix} u_1 \\ u_2 \end{pmatrix}$ has $\det = y_1 - y_2 \not\equiv 0 \pmod p$, so $\phi_{\alpha,\beta}(q_1) - \phi_{\alpha,\beta}(q_2)$ is **exact uniform** over $(p-1)^2$ differences!
   Thus $X_\ell := |(\phi_{\alpha,\beta}(\ell \setminus H_{\alpha,\beta}) + s) \cap [0, B)^2|$ has $\mathbb{E}[X_\ell] \ge 3.5 L$ and $\operatorname{Var}(X_\ell) \le \mathbb{E}[X_\ell] + O(\frac{1}{p})\mathbb{E}[X_\ell]^2$, so by Chebyshev $\Pr[X_\ell \ge L] \ge 0.99$. Union-bounding $|B_{\mathrm{proj}}| > N/2$ (prob $\le 1/2$), $|\mathcal{L}_{\mathrm{surv}}| < 0.8 |\mathcal{L}|$ (prob $\le 0.05$), and $\sum_s n_s^2 > 5(|\mathcal{L}| + |\mathcal{L}|^2/p)$ (prob $\le 0.2$) leaves probability $\ge 0.25 > 0$ of a triple $(\alpha, \beta, s)$ with $|B_{\mathrm{proj}}| \le N/2$ and
   $$S(\mathcal{L}_{\mathrm{surv}}) \ge \frac{(0.8|\mathcal{L}|)^2}{5(|\mathcal{L}| + |\mathcal{L}|^2/p)} \ge \frac{0.64}{10} p = 0.064 p.$$
4. *(Query realization)* Embed $(x_0, x_1) \in B_{\mathrm{proj}}$ into $[0, M)$ as $x_0 + B x_1$ (digits $x_2 = \dots = x_{k-1} = 0$, so $h_a(x) = a_0 x_0 + a_1 x_1 \bmod p$ depends only on $(a_0 : a_1) \in \mathbb{P}^1(\mathbb{F}_p)$!). Add a random set $A = A_1 \sqcup A_2 \subset [0, M)$ of size $N/2$. For any $a \in \mathbb{F}_p^k \setminus \{0\}$ and heavy bucket $b_a^*$ of $B_{\mathrm{proj}}$, $h_a(A_1)$ covers $\ge N/16$ buckets w.p. $1 - e^{-\Omega(N)}$, and $A_2$ hits $-b_a^* - h_a(A_1)$ w.p. $1 - (1 - \frac{N}{32 p})^{N/4} = 1 - e^{-\Omega(N/\log^c N)}$. By Fubini, a fixed $A$ exists such that for $\ge 0.05$ of all $a \in \mathbb{F}_p^k$ ($\ge 1/3$ for $k = 2, 3$), some $(t, y) \in A^2$ satisfies $h_a(t) + h_a(y) + b_a^* \equiv 0 \in T_a$, giving $F_a(t, y) \ge L - 1$. $\square$

### 2E. Exact Reduction of Unclipped Prime-Embedded Multiply-Shift & Random Primes, plus $k \ge 9$ Rigidity
For **both** prime-embedded multiply-shift $h_a(x) = \lfloor p(a x \bmod M')/M' \rfloor$ ($p \ge 5000 e^2 N$, $|T_a| \le 9$) and random prime modulus $h_q(x) = x \bmod q$ ($q \in \mathcal{P} \subset [P/2, P]$, $Q = |\mathcal{P}| \ge 1800 e^2 N$, $|T_q| \le 3$ in $\mathbb{Z}_q$), the light/heavy truncation split $F_r = F_r^{\le K} + F_r^{> K}$ at $K = \frac{0.005 R}{4\ln N}$ proves **unconditionally** (by Chernoff on $F_r^{\le K}/K \in [0,1]$ + $N^2$ union bound) that
$$\Pr\left[\exists (t, y) \in Z^2, \quad \sum_{r=1}^R F_r^{\le K}(t, y) > 0.005 R\right] \le N^{-2}.$$
Hence unclipped polylog soundness reduces **purely** to bounding the single-table maximum-bucket tail $\Pr[\max_b |h^{-1}(b) \cap Z| > L] \le 0.005 / R$ at $L = \Theta(R / \log N)$:
- For prime-embedded multiply-shift, this is the open Alon–Dietzfelbinger–Miltersen–Petrank–Tardos (1999) / Knudsen (2016) max-load conjecture (best known upper bound $\Pr[\max_b \ge L] \le O(N^2 / (p L^3))$ only yields $L \ge N^{1/3}/\operatorname{polylog} N$).
- For random prime modulus, $|\{q \in \mathcal{P} : \max_u m_q(u) \ge L\}| \le 0.005 Q / R$ is dual to bounding list sizes of dimension-4 Chinese Remainder codes ($M = N^4 < (P/2)^4$) at agreement $t = KL/N = \operatorname{polylog} N \ll \sqrt{K} \approx \sqrt{N}$ (far below the Guruswami–Sahai–Sudan Johnson radius).
- Finally, for $k$-digit projection with $k \ge 9$, $B = N^{4/k} \le N^{4/9} \implies 2B^2 < p$, so every $2 \times 2$ minor of differences in $(-B, B)^k$ vanishes mod $p$ iff it vanishes over $\mathbb{Z}$; thus mod-$p$ collinearity coincides with $\mathbb{R}^k$ collinearity, closing the 2D projective-grid attack (while per-query failure still holds by Prop. 2C(3)).

---

## 3. Theorem 3: Removing Subpower Overhead Completely via 1-Bit Bucket-Clipping

Allowing a **1-bit data-dependent bucket-uniqueness mask** per table (dropping buckets of load $\ge 2$) **completely eliminates the $N^{o(1)}$ subpower overhead**, achieving **linear $p = O(N)$**, **constant $|T| \le 9$** (or $\le 3$), and **logarithmic $R = O(\log N)$** with an airtight elementary proof!

**Theorem 3 (Bucket-Clipped Hash Lemma — Zero Subpower Overhead).**
*Fix $N \ge 4$, $M = N^4$, and any set $Z \subseteq \mathbb{Z}_M$ of size $|Z| \le N$. Consider either:*
- **(A) Prime-Embedded Multiply-Shift:** *Fix prime $M' \in (3M, 6M)$, modulus $p \ge 2100 e^2 N$ (linear $p = O(N)$), $R = \lceil 3600 \ln N \rceil$, and i.i.d. $a_1, \dots, a_R \sim \operatorname{Unif}(\mathbb{F}_{M'}^\times)$, with $h_r(x) = \lfloor p(a_r x \bmod M')/M' \rfloor \in \mathbb{Z}_p$ and $T_r = \{(h_r(wM) + c) \bmod p : w \in \{0, 1, 2\}, c \in \{-2, -1, 0\}\}$ ($|T_r| \le 9$).*
- **(B) Random Prime Modulus:** *Choose $P = O(N \log N)$ so that $\mathcal{P} = \{\text{primes in } [P/2, P]\}$ satisfies $P/2 > 3N$ and $Q = |\mathcal{P}| \ge 900 e^2 N$; set $R = \lceil 1200 \ln N \rceil$ and i.i.d. $q_1, \dots, q_R \sim \operatorname{Unif}(\mathcal{P})$, with $h_r(x) = x \bmod q_r \in \mathbb{Z}_{q_r}$ and $T_r = \{w M \bmod q_r : w \in \{0, 1, 2\}\}$ ($|T_r| \le 3$; or embed in fixed $\mathbb{Z}_{3P}$ with $|T_r| \le 9$).*

*In each table $r \in [R]$, let $U_r := \{b : |h_r^{-1}(b) \cap Z| = 1\}$ be the unique buckets of $Z$, and define the clipped false-collision count*
$$\widetilde{F}_r(t, y) := \big|\{z \in Z : t + y + z \not\equiv 0 \pmod M,\; h_r(z) \in U_r,\; h_r(t) + h_r(y) + h_r(z) \in T_r\}\big|.$$
*Then with probability at least $1 - 2 N^{-2}$ over the $R$ tables, **both** hold simultaneously:*
1. *(99% Completeness for all true triples)* For every $(t, y, z) \in Z^3$ with $t + y + z \equiv 0 \pmod M$,
   $$\#\big\{r \in [R] : h_r(z) \in U_r \text{ and } h_r(t) + h_r(y) + h_r(z) \in T_r\big\} \ge 0.99 R.$$
2. *(Uniform $\le 0.01 R$ false collisions across all $O(N^2)$ queries)* For every $(t, y) \in Z^2$,
   $$\sum_{r=1}^R \widetilde{F}_r(t, y) \le 0.01 R.$$

*Proof.*
**Completeness of $T_r$:**
- In (A), write $\frac{a_r x \bmod M'}{M'} = \frac{h_r(x) + \epsilon_x}{p}$ with $\epsilon_x \in [0, 1)$. If $t + y + z = w M$ ($w \in \{0, 1, 2\}$), then $h_r(t) + h_r(y) + h_r(z) - h_r(wM) \equiv \epsilon_{wM} - (\epsilon_t + \epsilon_y + \epsilon_z) \pmod p$. Since the RHS lies in $(-3, 1)$ and the LHS is an integer, the residue lies in $\{-2, -1, 0\} \pmod p$, so $h_r(t) + h_r(y) + h_r(z) \in T_r$.
- In (B), $t + y + z = w M \implies h_r(t) + h_r(y) + h_r(z) \equiv w M \pmod{q_r}$, so it lies in $T_r$.

**Step 1 (99% bucket-uniqueness survival for all $z \in Z$):**
Fix any $z \in Z$.
- In (A), for each $z' \in Z \setminus \{z\}$, $h_r(z') = h_r(z) \implies \|a_r(z - z') / M'\|_{\mathbb{R}/\mathbb{Z}} < 1/p$. Since $0 < |z - z'| < M < M'$ and $M'$ is prime, $\Pr[h_r(z') = h_r(z)] \le \frac{2 M'}{p(M'-1)} \le \frac{3}{p}$. By a union bound over $z' \neq z$, $\Pr[h_r(z) \notin U_r] \le \frac{3N}{p} \le \frac{3}{2100 e^2} < 0.0002$.
- In (B), $0 < |z - z'| < N^4 < (P/2)^4$, so at most $3$ primes in $\mathcal{P}$ divide $z - z'$, giving $\Pr[h_r(z) \notin U_r] \le \frac{3N}{Q} \le \frac{3}{900 e^2} < 0.0005$.

By Chernoff on the i.i.d. indicators $B_r(z) = \mathbf{1}[h_r(z) \notin U_r]$,
$$\Pr\left[\sum_{r=1}^R B_r(z) > 0.01 R\right] \le \left(\frac{e \cdot 0.0005}{0.01}\right)^{0.01 R} \le (0.14)^{12 \ln N} < N^{-20}.$$
A union bound over all $|Z| \le N$ elements gives $\Pr[\exists z \in Z : \sum_{r=1}^R B_r(z) > 0.01 R] \le N^{-19}$.

**Step 2 (Deterministic per-table cap + Chernoff over all $N^2$ queries):**
Fix any $(t, y) \in Z^2$. For each shift $\tau \in T_r$, the bucket $b_\tau = \tau - h_r(t) - h_r(y)$ belongs to $U_r$ only if $|h_r^{-1}(b_\tau) \cap Z| = 1$, contributing at most $1$ element $z \in Z$. Hence **deterministically**,
$$0 \le \widetilde{F}_r(t, y) \le |T_r| \le C_T \qquad (C_T = 9 \text{ in (A)},\; C_T = 3 \text{ in (B)}).$$
Next bound $\mathbb{E}[\widetilde{F}_r(t, y)] \le \mathbb{E}[F_r(t, y)]$:
- In (A), if $t + y + z \not\equiv 0 \pmod M$ and $h_r(t) + h_r(y) + h_r(z) \equiv h_r(wM) + c \pmod p$ ($c \in \{-2,-1,0\}$), then $\frac{a_r(t+y+z-wM)}{M'} \equiv \frac{c + \epsilon_t + \epsilon_y + \epsilon_z - \epsilon_{wM}}{p} \pmod 1$ with numerator in $(-3, 3)$, so $\|a_r D_w / M'\|_{\mathbb{R}/\mathbb{Z}} < 3/p$ where $D_w = t+y+z-wM \in (-2M, 3M)\setminus\{0\}$ is invertible mod $M'$. Thus $\Pr[\|a_r D_w / M'\| < 3/p] \le \frac{6M'}{p(M'-1)} \le \frac{7}{p}$, and summing over $w \in \{0,1,2\}$ and $z \in Z$ gives $\mathbb{E}[\widetilde{F}_r(t, y)] \le \frac{21 N}{p}$.
- In (B), each nonzero $D_w \in (-2M, 3M)$ has $|D_w| < 3 N^4 < (P/2)^4$, so at most $3$ primes in $\mathcal{P}$ divide $D_w$; summing over $w \in \{0,1,2\}$ and $z \in Z$ gives $\mathbb{E}[\widetilde{F}_r(t, y)] \le \frac{9 N}{Q}$.

Define $Y_r := \widetilde{F}_r(t, y) / C_T \in [0, 1]$ with $\mu = \mathbb{E}[Y_r]$. By the multiplicative Chernoff bound:
- In (A) ($C_T = 9$, $\mu \le \frac{21 N}{9 p}$, $p \ge 2100 e^2 N$, $R \ge 3600 \ln N$):
  $$\Pr\left[\sum_{r=1}^R \widetilde{F}_r(t, y) > 0.01 R\right] = \Pr\left[\sum_{r=1}^R Y_r > \frac{0.01 R}{9}\right] \le \left(\frac{e \cdot 21 N / (9 p)}{0.01 / 9}\right)^{R/900} = \left(\frac{2100 e N}{p}\right)^{R/900} \le e^{-4 \ln N} = N^{-4}.$$
- In (B) ($C_T = 3$, $\mu \le \frac{9 N}{3 Q}$, $Q \ge 900 e^2 N$, $R \ge 1200 \ln N$):
  $$\Pr\left[\sum_{r=1}^R \widetilde{F}_r(t, y) > 0.01 R\right] \le \left(\frac{900 e N}{Q}\right)^{R/300} \le e^{-4 \ln N} = N^{-4}.$$
Union-bounding over all $|Z|^2 \le N^2$ queries $(t, y) \in Z^2$ gives failure probability $\le N^{-2}$. Combining Steps 1 and 2 yields total failure probability $\le N^{-2} + N^{-19} \le 2 N^{-2}$. $\square$

---

## 4. Theorem 4: Exact Derandomization & Randomness Complexity

Can the hash lemma be derandomized? **Full derandomization is unconditionally impossible**, and the exact randomness complexity is pinned down to **$\log_2 N \pm O(\log \log N)$ bits** (without assuming any algebraic structure on $h$ beyond completeness!).

**Theorem 4 (Sharp Randomness Bounds for Any Complete Family).**
*Let $N \ge 4$, $M = N^4$, and $p \le \frac{M}{N + 1}$.*
1. *(Impossibility of full derandomization)* For **any** fixed deterministic $R$-tuple $(h_1, \dots, h_R)$ of complete maps $\mathbb{Z}_M \to \mathbb{Z}_p$ with arbitrary shift lists $T_1, \dots, T_R$, there exists $Z \subseteq \mathbb{Z}_M$ of size $N$ and $(t_0, y_0) \in Z^2$ such that $F_1(t_0, y_0) \ge N - 2$. Hence $\sum_{r=1}^R F_r(t_0, y_0) \le 0.01 R$ fails whenever $R < 100(N - 2)$.
2. *(Support & seed-length lower bounds)* Let $B := \lfloor 0.01 R \rfloor + 1$ and $J := \lfloor \frac{N}{B + 2} \rfloor$.
   - If $(h_1, \dots, h_R) \sim \mathcal{H}^{\otimes R}$ are drawn i.i.d. and succeed w.p. $> 0.99$ on every $|Z| \le N$, then
     $$|\operatorname{supp}(\mathcal{H})| \ge \frac{R}{\ln(1/0.99)} J \approx 99.5 R \left\lfloor \frac{N}{\lfloor 0.01 R \rfloor + 3} \right\rfloor = \Omega(N), \qquad H_\infty(\mathcal{H}) \ge \log_2(99 R).$$
   - Even if $(h_1, \dots, h_R) \sim \mathcal{D}$ is an **arbitrarily correlated** joint distribution over $R$-tuples,
     $$|\operatorname{supp}(\mathcal{D})| \ge 99.5 J = \Omega(N / R) \implies \text{seed length } \ge \log_2 N - \log_2 R + \Omega(1) \text{ bits}.$$
3. *(Matching non-uniform upper bound via Newman's Theorem)* Given any randomized distribution $\mathcal{D}$ over $R$-tuples succeeding w.p. $\ge 0.995$ on every fixed $Z \subseteq \mathbb{Z}_M$ ($|Z| \le N$) (such as Theorem 3 or Theorem 1), subsampling $S = \lceil \frac{4 N \ln N + \ln 2}{2 \cdot (0.005)^2} \rceil = O(N \log N)$ independent $R$-tuples yields a distribution of seed length **$\log_2 N + \log_2 \log N + O(1)$ bits** succeeding w.p. $> 0.99$ on **all** $\sum_{k \le N} \binom{M}{k} \le N^{4N}$ sets $Z$ simultaneously.

*Proof.*
- **(1)** By pigeonhole on $h_1 : \mathbb{Z}_M \to \mathbb{Z}_p$, some fiber $h_1^{-1}(b^*)$ has size $\ge \lceil M/p \rceil \ge N + 1$. Fix $z_0 \in h_1^{-1}(b^*)$, choose arbitrary $t_0 \in \mathbb{Z}_M$ and $y_0 = (-t_0 - z_0) \bmod M$, and choose $N - 2$ elements $S \subseteq h_1^{-1}(b^*) \setminus \{z_0, t_0, y_0\}$. Set $Z := \{t_0, y_0\} \cup S$ ($|Z| = N$). By completeness on $(t_0, y_0, z_0)$, $h_1(t_0) + h_1(y_0) + b^* \in T_1$; every $z \in S$ has $t_0 + y_0 + z \not\equiv 0 \pmod M$ (since $z \neq z_0$) yet $h_1(t_0)+h_1(y_0)+h_1(z) = h_1(t_0)+h_1(y_0)+b^* \in T_1$, giving $F_1(t_0, y_0) \ge N - 2$.
- **(2)** Let $h^{(1)}, \dots, h^{(J)}$ be the $J$ highest-probability maps in $\operatorname{supp}(\mathcal{H})$ (or the first coordinates of the $J$ heaviest $R$-tuples in $\operatorname{supp}(\mathcal{D})$). Iteratively for $j = 1, \dots, J$, pick a fiber $F_j$ of $h^{(j)}$ of size $\ge M/p > N + B + 3$; remove the $< N$ already-used elements to pick $z_{j,0} \in F_j$, a disjoint pair $(t_j, y_j)$ with $t_j + y_j + z_{j,0} \equiv 0 \pmod M$, and $B$ disjoint elements $S_j \subset F_j \setminus \{z_{j,0}, t_j, y_j\}$. Pack all $J$ blocks into $Z = \bigcup_{j=1}^J (\{t_j, y_j\} \cup S_j)$ ($|Z| \le J(B + 2) \le N$). Whenever any draw hits $h^{(j)}$, $F_r(t_j, y_j) \ge B > 0.01 R$. For i.i.d. $\mathcal{H}$, total mass $q_{\mathrm{top}} \ge \min(1, J/|\operatorname{supp}(\mathcal{H})|)$ must obey $1 - (1 - q_{\mathrm{top}})^R \le 0.01 \implies q_{\mathrm{top}} \le \frac{\ln(1/0.99)}{R}$, yielding $|\operatorname{supp}(\mathcal{H})| \ge \frac{R J}{\ln(1/0.99)}$. For correlated $\mathcal{D}$, total mass $\ge J/|\operatorname{supp}(\mathcal{D})|$ must be $\le 0.01$, yielding $|\operatorname{supp}(\mathcal{D})| \ge 100 J$ (and attacking $h^{(1)}$ with $B = N - 2$ gives $\max_h \Pr[h] \le \frac{1}{99 R}$, i.e., $H_\infty(\mathcal{H}) \ge \log_2(99 R)$).
- **(3)** Standard Hoeffding + union bound over $\le M^N = N^{4N}$ sets $Z$: for each fixed $Z$, the empirical failure rate over $S$ i.i.d. draws from $\mathcal{D}$ exceeds $0.005 + 0.005 = 0.01$ with probability $\le e^{-2(0.005)^2 S} < \frac{1}{2} N^{-4N}$. $\square$

---

## 5. Theorem 5: Implications for the Packed Score with Sparse Corrections

We connect our hash lemmas to the single-head packed score (`B10`) and the dense-plus-sparse lower bound (`sprint/Columns/hybrid.md`).

1. **Packed-Score Precision Drop ($\tilde{O}(N^4) \to \tilde{O}(N)$):**
   In [`sprint/AB/B10/REPORT.md`](../B10/REPORT.md), a 1-head, rank-1 packed score detects Match3 modulo $M$ at width $23$ and internal bit length $\sigma = O(M \log N) = O(N^4 \log N)$. Replacing $\mathbb{Z}_M$ by $R$ hashed tables $\mathbb{Z}_p$ drops each table's window depth from $D = O(M)$ to $D = O(p)$, cutting per-table precision by a factor of $\Theta(N^3)$ to:
   - $\sigma = O(N \log N)$ bits per table across $R = O(\log N)$ tables using **Theorem 3** (1-bit bucket-clipped multiply-shift, $p = O(N)$, $|T| \le 9$);
   - $\sigma = N^{1 + o(1)}$ bits across $R = N^{o(1)}$ tables using **Theorem 1** (unclipped digit projection).
   *(Crucial caveat)*: One cannot simply run `B10` independently per table and take an OR/majority over receivers $t$, because a NO-receiver $t$ has $N$ candidate senders $y \in Z$, producing $\mathbb{E}[\sum_y F_r(t, y)] = \Theta(|T| N^2 / p) = \Theta(N / \operatorname{polylog} N)$ false hits in **every** table $r$. Rather, majority aggregation must occur at the **pair level $(t, y)$**!

2. **Pair-Level Majority Separation via Softmax Temperature:**
   Let $\widetilde{C}_r(t, y) := |\{z \in Z : h_r(z) \in U_r,\; h_r(t) + h_r(y) + h_r(z) \in T_r\}|$ and $M_{t, y} := \frac{1}{R} \sum_{r=1}^R \widetilde{C}_r(t, y)$. Under Theorem 3 (w.p. $\ge 1 - 2N^{-2}$):
   - Every true witness pair $(t, y)$ ($\exists z \in Z : t + y + z \equiv 0 \pmod M$) has $M_{t, y} \ge 0.99$.
   - Every false pair $(t, y)$ has $M_{t, y} \le 0.01$.
   Putting $s_{t, y} = \beta M_{t, y}$ with $\beta = 10 \ln N$ yields $e^{s_{t, y}} \ge N^{9.9}$ on every true witness pair vs $\sum_{\text{false } y \in Z} e^{s_{t, y}} \le N \cdot N^{0.1} = N^{1.1}$ — a multiplicative margin of **$N^{8.8}$** separable in $O(\log N)$ final-layer precision.

3. **Exact Accounting Against `hybrid.md` (Dense Baseline + Sparse Corrections):**
   - **Single-table false collisions are NOT sparse:** As verified in Suite 5D, at $p = N \operatorname{polylog} N$ each NO-receiver $t$ has $\Theta(N / \operatorname{polylog} N)$ false pairs $(t, y)$ per table, far exceeding a sparse correction budget $k = \operatorname{polylog} N$.
   - **Bucket-clipping IS a sparse, 1-layer local correction:** The dropped set $Z \setminus h_r^{-1}(U_r)$ has expected size $\le 3N^2 / p$ (only $O(N / \log^c N)$ at $p = N \log^c N$, and $\le 0.0002 N$ at $p = 20000 N$), and each token's uniqueness bit $\mathbf{1}[|h_r^{-1}(h_r(x_i)) \cap Z| = 1]$ is computable in **1 equality-check attention layer** at width $O(1)$ per table and $O(\log N)$ bits.
   - **Why `hybrid.md` Eq. (1) still prevents $W = o(\sqrt{N})$ at $O(\log N)$ precision:** On unique-witness ($\Delta = 1$) inputs, the averaged weight matrix $\exp(\beta M_{t, y})$ has a rank-$1$ background $\approx \mathbf{1}\mathbf{1}^\top$ plus $1$-sparse true-witness spikes $e^{\beta M_{t, y}} \ge N^{9.9}$. However, evaluating $M_{t, y} = \frac{1}{R}\sum_{r=1}^R \sum_{\tau \in T_r} \mathbf{1}[(\tau - h_r(t) - h_r(y)) \in U_r]$ from Layer-1 records $(Z_t, Z_y)$ requires Layer-1 records to encode the $R$ bucket-membership histograms $U_r \subseteq \mathbb{Z}_p$ ($p = \Omega(N)$). By [`sprint/Columns/hybrid.md`](../../Columns/hybrid.md) Eq. (1) ($(R_{\mathrm{rank}} + 1) L (k + 1)^2 J^2 = \Omega(N)$), any Layer-1 summary feeding a low-rank + sparse Layer 2 must still pay $J = \Omega(\sqrt{N}/\operatorname{polylog} N)$ bits — confirming that the hash lemma cuts `B10`'s precision from $\tilde{O}(N^4)$ to $\tilde{O}(N)$ (and removes $N^{o(1)}$ overhead via 1-bit bucket clipping), rather than bypassing `hybrid.md`'s $\sqrt{N}$ communication barrier.
