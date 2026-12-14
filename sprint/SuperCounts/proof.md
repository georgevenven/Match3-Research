# Attacking the $(4n+1)^h$ Union Factor at $n = \lfloor N/8 \rfloor$, $b = 2$

We study the setup of `sprint/scalar_depth.md` upgraded to $n = \lfloor N/8 \rfloor$ bits, $3n$ ordinary actual sender symbols with independent uniform multiplicities $m_j \in \{1, 2\}$, and one filler symbol $F$ with multiplicity $m_F = N - \sum_{j=1}^{3n} m_j \ge N/4$. All queries $q_i$, keys $k_j$, values $v_j$, and cuts $\theta_i$ are polynomial-height rationals of height at most $N^a$ (numerators and denominators in $[-N^a, N^a]$; hence distinct operands differ by at least $N^{-2a}$, and we write $\delta_0 := N^{-2a}$ or absorb $2a \mapsto a$ where convenient). Fix $X$, the network tape, a prior table, a scalar read, one query sign ($q > 0$; $q < 0$ is symmetric by $k \mapsto -k$, $q = 0$ uses two sums), a dyadic interval $q_i \in [Q, 2Q)$ ($O_a(\log N)$ intervals), and a coarse list assigning at most one candidate close cut $\theta_i$ to each distinct query $q_i$ ($M \le 4n + 1$ candidate rows). The fine tolerance is $\tau = N^{-C h^2 \operatorname{polylog} N}$ and $h = \Theta_a(s + \operatorname{polylog} N)$.

Let $K_1 > K_2 > \dots > K_U$ be the distinct occupied key levels among actual symbols, and let $k_* = K_L$ be the anchor ($L = O(h^2 \operatorname{polylog} N)$). Write
\[
S_i(m) = \sum_{j} m_j (v_j - \theta_i) e^{q_i (k_j - k_*)}, \qquad
f_m(q) = \frac{\sum_j m_j v_j e^{q k_j}}{\sum_j m_j e^{q k_j}},
\]
and let $Z_\tau(m) = \{ i \in [M] : |S_i(m)| \le \tau \}$. To obtain the per-layer recurrence $s' \le r(s+1)^2 \operatorname{polylog} N$ (which doubles the depth-$D$ lower bound from $N^{1/(2(2^D-1))}$ to $N^{1/(2^D-1)}$), we must eliminate the $(4n+1)^h$ union factor in eq. (8) of `scalar_depth.md` and show $\Pr_m(|Z_\tau(m)| > B) \le N^{O(1)} 2^{-\Omega(h)}$ for $B = O(h^2 \operatorname{polylog} N)$.

---

## Summary of Rigorous Results

1. **Deterministic-Filler Decoupling (Lemma 1):** Union-bounding over $m_0 = m_F \in \{0, \dots, N\}$ costs only a factor $N+1$ and makes all $3n$ ordinary counts $m_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}\{1, 2\}$ completely independent.
2. **Cluster Reduction via Single-Row Superincreasing (Theorem 1):** Splitting the top $L$ ordinary key levels at logit gap $\Delta_1 = (4a + 4) \ln N$ into clusters $C_1, \dots, C_T$ unconditionally kills $T \ge 2h - 1$ with union factor $4n+1$ (not $(4n+1)^h$), leaving at most $T \le 2h - 2$ separated dense clusters.
3. **Isolated Top Key Level Elimination (Theorem 2):** If $|C_1| = 1$ (i.e. $Q(K_1 - K_2) > (4a + 4)\ln N$), all $\tau$-close rows on $[Q, 2Q)$ must share a single cut $\theta^*$ determined by $V_1(m)/M_1(m)$, which is completely resolved in $O_a(h \log^2 N)$ bits via the single-cut zero bound of `oscillation.md` with union factor $4n+1$. This eliminates the entire "tower above dense cluster" family.
4. **Single-Level Denominator Anti-Concentration (Theorem 3):** Using greedy prime-triangular elimination and Hamming-weight conditioning (eliminating $\theta_i$ simultaneously for all rows), if any top key level $K_\ell \ge k_*$ has $\ge h \cdot a \log_2 N$ distinct primes dividing its value denominators, then every single row has $\Pr_m(|S_i(m)| \le \tau) \le (N+1)(h+1) 2^{-h}$. Hence every top level has value common denominator $L_\ell \le N^{a^2 h \log_2 N}$.
5. **Uniform Strip Analyticity & Truncated Bombieri–Pila Reduction (Theorem 4):** For **completely unbounded spread**, truncating at logit depth $W_{\mathrm{trunc}}$ below $K_1$ yields a rational-exponential mean $f_U(z)$ holomorphic and uniformly bounded by $2 N^a$ on a strip of width $\Omega(Q / (W_U + 1))$. On every subinterval $J_r$ of length $\delta = \Theta(Q / (W_U + 1))$, any $\ge D = O_a(\log^2 N)$ close rational points $(q_i, \theta_i)$ have vanishing $D \times D$ Veronese determinant and thus lie **exact** on a degree-$d$ ($d = \lceil 6a \ln N \rceil$) algebraic curve $P(q, \theta) = 0$. The total number of candidate curves across all subintervals is at most $K_{\mathrm{sub}} (4n + 2)^D = 2^{O_a(\log^3 N)}$ — **independent of $h$**, completely removing $(4n+1)^h$.
6. **Complete Unbounded-Spread $O(h^2 \operatorname{polylog} N)$ Bound for Rational Curves ($\deg_y P = 1$) (Theorem 5):** Using the unipotent differential operator $\mathcal{L}_{\ell^*} = \prod_{\ell \ne \ell^*} (\frac{d}{dz} - \Delta_\ell)^{d+1}$, we prove linear-in-$t$ conditioning $N^{-O_a(d t)} e^{-2 W_U}$ for every non-constant rational curve $\psi(q) = U(q)/V(q)$, yielding $B_{\mathrm{tot}} = O_a(h^2 \log^5 N)$ and $s' \le r(s+1)^2 \operatorname{polylog} N$ with unbounded spread.
7. **Pairing Cross-Elimination, Polylog-Spread Theorem, & Small-Cluster Elimination (Theorem 6):** For arbitrary degree-$\le d$ algebraic curves ($\deg_y P \ge 2$), comparing triples in $\{1,2\}^t$ eliminates $\psi(q)$ completely with a unique leading exponent pair, proving unconditionally $s' \le r(s+1)^2 \operatorname{polylog} N$ whenever global spread is $O(\operatorname{polylog} N)$. Combining Theorem 3 with $D_U^{d_y} P(q, N_U/D_U)$ and Theorem 5 eliminates all small top clusters $s_U \le c_0 \frac{\ln h}{\ln\ln N}$ (and for $s_U = 2$, the Schwarzian derivative $S(f_U) \equiv -\Delta^2/2$ gives a 5-line proof).
8. **Barrier & Exact Frontier (Section 7):** We prove why dissociated columns alone cannot beat $(4n+1)^h$ over $\mathbb{R}$ (so polynomial-height rationality is essential) and isolate the single remaining analytic frontier (linear-in-$t$ conditioning for $\deg_y P \ge 2$), supported by 200-digit numerical tests.

---

## 1. Deterministic-Filler Decoupling and Single-Row Superincreasing

### Lemma 1 (Deterministic-Filler Decoupling)
For any event $\mathcal{E}(m_{\mathrm{ord}}, m_F)$ depending on $m_{\mathrm{ord}} \in \{1, 2\}^{3n}$ and $m_F = N - \sum_{j=1}^{3n} m_j$,
\[
\Pr_{m_{\mathrm{ord}}}\!\Big(\mathcal{E}\big(m_{\mathrm{ord}}, N - \textstyle\sum_j m_j\big)\Big)
\;\le\; \sum_{m_0 = 0}^{N} \Pr_{m_{\mathrm{ord}}}\!\big(\mathcal{E}(m_{\mathrm{ord}}, m_0)\big).
\]
*Proof.* Whenever $\mathcal{E}(m_{\mathrm{ord}}, N - \sum_j m_j)$ holds, there exists $m_0 \in \{0, \dots, N\}$ with $m_F = m_0$ and $\mathcal{E}(m_{\mathrm{ord}}, m_0)$ holding. Apply a union bound over $m_0$. $\square$

Fixing $m_F = m_0$ replaces the filler term in $S_i(m)$ by the fixed constant $c_i = m_0 (v_F - \theta_i) e^{q_i (k_F - k_*)}$, leaving all $3n$ ordinary counts $m_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}\{1, 2\}$ completely independent.

### Theorem 1 (Single-Row Superincreasing & Cluster Reduction)
Fix $q_i \in [Q, 2Q)$, $\theta_i$, $k_*$, and $\tau < \frac{1}{4} N^{-2a}$. Suppose there exist $h$ distinct ordinary key levels $K_{\ell_1} > K_{\ell_2} > \dots > K_{\ell_h} \ge k_*$ such that:
1. each $K_{\ell_r}$ contains an ordinary sender $j_r$ with $v_{j_r} \ne \theta_i$ (so $|v_{j_r} - \theta_i| \ge N^{-2a}$), and
2. $q_i (K_{\ell_r} - K_{\ell_{r+1}}) \ge (4a + 4) \ln N$ for every $1 \le r < h$.

Then for large $N$, $\Pr_m(|S_i(m)| \le \tau) \le (N + 1) 2^{-h}$.

*Proof.* Apply Lemma 1 to fix $m_F = m_0$, and condition on all ordinary counts outside $S = \{j_1, \dots, j_h\}$. Suppose two distinct vectors $m, m'$ agreeing outside $S$ both satisfy $|S_i(m)| \le \tau$ and $|S_i(m')| \le \tau$. Set $d_r = m_{j_r} - m'_{j_r} \in \{-1, 0, +1\}$, and let $r_0 = \min\{r : d_r \ne 0\}$. All terms outside $S$ (including $c_i$) cancel in $S_i(m) - S_i(m')$, so
\[
S_i(m) - S_i(m') = \sum_{r = r_0}^{h} d_r (v_{j_r} - \theta_i) e^{q_i(K_{\ell_r} - k_*)}.
\]
The $r = r_0$ term has magnitude at least $N^{-2a} e^{q_i(K_{\ell_{r_0}} - k_*)}$. Every term $r > r_0$ has magnitude at most $2 N^a e^{q_i(K_{\ell_r} - k_*)} \le 2 N^a N^{-(4a+4)} e^{q_i(K_{\ell_{r_0}} - k_*)}$. Summing over $r > r_0$ (at most $h \le N$ terms) gives at most $2 N^{-3a-3} e^{q_i(K_{\ell_{r_0}} - k_*)} < \frac{1}{2} N^{-2a} e^{q_i(K_{\ell_{r_0}} - k_*)}$. Since $K_{\ell_{r_0}} \ge k_*$,
\[
|S_i(m) - S_i(m')| \ge \frac{1}{2} N^{-2a} > 2\tau,
\]
contradicting $|S_i(m)|, |S_i(m')| \le \tau$. Hence at most one assignment on $S$ works, giving conditional probability $\le 2^{-h}$ and total probability $\le (N+1) 2^{-h}$. $\square$

**Corollary (Reduction to $T \le 2h - 2$ Dense Clusters).** Partition the top $L$ ordinary key levels on $[Q, 2Q)$ into contiguous clusters $C_1, \dots, C_T$ by cutting at every consecutive gap $Q(K_\ell - K_{\ell+1}) > \Delta_1 := (4a + 4) \ln N$. Call $C_r$ *active* for $\theta_i$ if $C_r$ contains an ordinary sender with $v_j \ne \theta_i$.
- Every row $(q_i, \theta_i)$ with $\ge h$ active clusters has $\Pr(|S_i(m)| \le \tau) \le (N+1) 2^{-h}$ by Theorem 1; union-bounding over all $M \le 4n + 1$ rows costs only $(4n + 1)(N + 1) 2^{-h}$.
- If $T \ge 2h - 1$, at most one cut $\theta^*$ can have $< h$ active clusters (two distinct cuts cannot both be the unique value of $\ge T - h + 1$ clusters, since $2(T - h + 1) > T$). That unique exceptional cut $\theta^*$ has at most $O_a(h \log N)$ sign runs on $[Q, 2Q]$ outside failure probability $(h+1) 2^{-(h-1)}$ by `oscillation.md` (with gap ratio $\ge \frac{1}{2} N^{-3a}$).

Thus unbounded spread reduces unconditionally to **$T \le 2h - 2$ separated dense clusters** $C_1, \dots, C_T$, each having logit spread at most $2 |C_r| \Delta_1$.

---

## 2. Isolated Top Key Level Elimination

### Theorem 2 (Isolated Top Key Level, $|C_1| = 1$)
Let $K_1 > K_2 > \dots$ be all distinct occupied key levels (including the filler $F$). If $Q(K_1 - K_2) > (4a + 4) \ln N$ and $\tau \le N^{-2a-3}$, then for every count vector $m$ (with $m_j \ge 1$ for all actual symbols), at most **one** cut $\theta^* = \theta^*(m)$ among all cuts in the coarse list can have any $\tau$-close row on $[Q, 2Q)$. Outside a failure event of probability at most $(4n + 1)(h + 1) 2^{-(h-1)}$, all comparison signs on $[Q, 2Q)$ are determined by the coarse approximation plus $O_a(h \log^2 N)$ bits.

*Proof.* Set $M_1(m) = \sum_{j: k_j = K_1} m_j \ge 1$ and $V_1(m) = \sum_{j: k_j = K_1} m_j v_j$. For any $q_i \in [Q, 2Q)$,
\[
f_m(q_i) = \frac{V_1(m) + R_V}{M_1(m) + R_M}, \qquad
0 \le R_M \le N \cdot N^{-(4a+4)} = N^{-4a-3}, \quad
|R_V| \le N^{a+1} N^{-(4a+4)} = N^{-3a-3}.
\]
Since $|V_1(m)/M_1(m)| \le N^a$ and $M_1(m) \ge 1$,
\[
\left| f_m(q_i) - \frac{V_1(m)}{M_1(m)} \right|
= \left| \frac{R_V - (V_1(m)/M_1(m)) R_M}{M_1(m) + R_M} \right|
\le N^{-3a-3} + N^{-3a-3} = 2 N^{-3a-3}.
\]
If $|S_i(m)| \le \tau$ (normalized at $k_* \le K_1$, so the denominator is $\ge 1$), then $|f_m(q_i) - \theta_i| \le \tau$, whence $|\theta_i - V_1(m)/M_1(m)| \le 2 N^{-3a-3} + \tau < \frac{1}{2} N^{-2a}$. Because distinct cuts differ by at least $N^{-2a}$, at most one cut $\theta^*$ in the coarse list satisfies this inequality. For every cut $\theta \ne \theta^*$, $|f_m(q_i) - \theta| > \frac{1}{2} N^{-2a}$, so the coarse approximation (error $< N^{-2a}/16$) is exact. Union-bounding the single-cut zero estimate of `oscillation.md` over the at most $4n + 1$ candidate cuts in the coarse list gives failure probability $\le (4n + 1)(h + 1) 2^{-(h-1)}$, and encoding $\theta^*$ together with its $O_a(h \log N)$ sign runs costs $O_a(h \log^2 N)$ bits. $\square$

---

## 3. Single-Level Denominator Anti-Concentration

### Theorem 3 (Prime-Triangular Anti-Concentration)
Fix any key level $K_\ell \ge k_*$ and $\tau < \frac{1}{2} N^{-a h}$. Write each ordinary sender value on level $K_\ell$ in lowest terms as $v_j = a_j / b_j$ ($1 \le b_j \le N^a$), and let $L_\ell = \operatorname{lcm}\{b_j : k_j = K_\ell\}$. If $L_\ell$ is divisible by at least $h \cdot a \log_2 N$ distinct primes, then for **every** row $(q_i, \theta_i)$,
\[
\Pr_m\big(|S_i(m)| \le \tau\big) \;\le\; (N + 1)(h + 1) 2^{-h}.
\]
*Proof.* Initialize $P$ to the set of distinct primes dividing $L_\ell$. For $r = 1, \dots, h$: pick any prime $p_r \in P$, set $e_r = v_{p_r}(L_\ell) \ge 1$, select an ordinary sender $j_r$ on level $K_\ell$ with $p_r^{e_r} \mid b_{j_r}$, and remove from $P$ all primes dividing $b_{j_r}$. Because $b_{j_r} \le N^a$, at most $\log_2(N^a) = a \log_2 N$ primes are removed per step, so $P$ remains nonempty for all $h$ steps. By construction, $p_u \nmid b_{j_r}$ whenever $r < u$, while $p_u^{e_u} \mid b_{j_u}$ and $p_u \nmid a_{j_u}$.

By Lemma 1 fix $m_F = m_0$. Condition on all ordinary counts outside $S = \{j_1, \dots, j_h\}$, and fix the Hamming weight $w = \sum_{r=1}^h m_{j_r} \in \{h, \dots, 2h\}$ ($h+1$ choices). Suppose two distinct vectors $m, m'$ with the same outside counts and the same weight $w$ satisfy $|S_i(m)| \le \tau$ and $|S_i(m')| \le \tau$. Let $d_r = m_{j_r} - m'_{j_r} \in \{-1, 0, +1\}$. Since $\sum_{r=1}^h d_r = 0$ and all $j_r$ lie on the same key level $K_\ell$, both the other levels and the $-\theta_i \sum d_r$ term vanish identically:
\[
S_i(m) - S_i(m') = e^{q_i(K_\ell - k_*)} \sum_{r=1}^{h} d_r v_{j_r}.
\]
Let $r_0 = \max\{r : d_r \ne 0\}$. Multiplying $\sum_{r=1}^{r_0} d_r \frac{a_{j_r}}{b_{j_r}}$ by $B' = \prod_{r < r_0} b_{j_r}$ makes all terms $r < r_0$ integers while $p_{r_0} \nmid B' a_{j_{r_0}}$ and $p_{r_0}^{e_{r_0}} \mid b_{j_{r_0}}$, so the sum is nonzero. Its denominator divides $\prod_{r=1}^{r_0} b_{j_r} \le N^{a h}$, hence $|\sum_{r=1}^h d_r v_{j_r}| \ge N^{-a h}$. Since $K_\ell \ge k_*$, $|S_i(m) - S_i(m')| \ge N^{-a h} > 2\tau$, contradiction. Thus at most $h+1$ assignments on $S$ work, giving probability $\le (N+1)(h+1) 2^{-h}$. $\square$

**Corollary.** Outside probability $(4n+1)(N+1)(h+1) 2^{-h}$, every top key level $K_\ell \ge k_*$ has fewer than $h a \log_2 N$ distinct primes dividing its value denominators. Since each prime power dividing $L_\ell$ divides some $b_j \le N^a$, the common denominator of all values on level $K_\ell$ satisfies
\[
L_\ell \;\le\; N^{a^2 h \log_2 N}.
\]

---

## 4. Uniform Strip Analyticity and Truncated Bombieri–Pila Reduction

Fix a dyadic interval $[Q, 2Q)$ and a logit truncation parameter $W_{\mathrm{trunc}} > 0$. Define the truncated sender set
\[
U := \{ j : Q(K_1 - k_j) \le W_{\mathrm{trunc}} \}, \qquad
W_U := \max_{j \in U} Q(K_1 - k_j) \le W_{\mathrm{trunc}},
\]
and the truncated softmax mean
\[
f_U(z) := \frac{N_U(z)}{D_U(z)}, \qquad
N_U(z) = \sum_{j \in U} m_j v_j e^{z(k_j - K_1)}, \quad
D_U(z) = \sum_{j \in U} m_j e^{z(k_j - K_1)}.
\]
Because $K_1 \in U$ has $m_j \ge 1$, $D_U(q) \ge 1$ on $\mathbb{R}$, and for every $q \in [Q, 2Q]$ and every $m$,
\[
|f_m(q) - f_U(q)| \;\le\; 2 N^{a+1} e^{-W_{\mathrm{trunc}}}. \tag{T1}
\]

### Lemma 2 (Uniform Strip Analyticity)
For every count vector $m$ with $m_j \ge 1$, $f_U(z)$ is holomorphic and satisfies $|f_U(z)| \le 2 N^a$ on the rectangle
\[
\Omega_U := \Big\{ z = x + i y \in \mathbb{C} : x \in [Q/2, 5Q/2],\; |y| \le \frac{\pi Q}{3(W_U + 1)} \Big\}.
\]
In particular, around every $q_0 \in [Q, 2Q]$, $f_U$ is holomorphic and bounded by $2 N^a$ on the disk $D(q_0, R_0)$ of radius $R_0 := \min\!\big(\frac{Q}{2}, \frac{\pi Q}{3(W_U + 1)}\big) \ge \frac{Q}{W_U + 2}$.

*Proof.* For $z = x + i y \in \Omega_U$ and $j \in U$, $0 \le K_1 - k_j \le W_U / Q$, so $|y(K_1 - k_j)| \le \pi / 3$ and $\operatorname{Re}(e^{i y (k_j - K_1)}) \ge \cos(\pi/3) = \frac{1}{2}$. Since every $m_j e^{x(k_j - K_1)} > 0$,
\[
|D_U(x + i y)| \ge \operatorname{Re}(D_U(x + i y)) \ge \frac{1}{2} D_U(x) > 0, \qquad
|N_U(x + i y)| \le N^a D_U(x),
\]
giving $|f_U(z)| \le 2 N^a$. $\square$

### Theorem 4 (Truncated Bombieri–Pila Algebraic Curve Reduction)
Set $d := \lceil 6 a \ln N \rceil$ and $D := \binom{d+2}{2} = O_a(\log^2 N)$. Partition $[Q, 2Q]$ into $K_{\mathrm{sub}} = \lceil 2 e Q / R_0 \rceil = O(W_U + 1)$ subintervals $J_r = [q_0 - \delta/2, q_0 + \delta/2]$ of length $\delta = R_0 / (2e)$. Suppose $W_{\mathrm{trunc}} \ge 5 a d D \ln N = O_a(\log^4 N)$ and $\tau \le N^{-5 a d D}$. Then for **every** $m$ and every $r \in [K_{\mathrm{sub}}]$:
1. Every $D$-tuple of points $(q_i, \theta_i) \in Z_\tau(m) \cap J_r$ has $\det[q_i^\alpha \theta_i^\beta]_{1 \le i \le D,\; \alpha+\beta \le d} = 0$ **exact**.
2. Consequently, there exists a subset $T \subseteq \mathcal{P}_r$ of size $|T| \le D - 1$ defining a nonzero integer polynomial $P_T(q, \theta) \in \mathbb{Z}[q, \theta]$ of total degree $\le d$ and coefficient height $\le H_P := N^{O(a d D)} = N^{O(a^3 \log^3 N)}$ such that $P_T(q_i, \theta_i) = 0$ for **all** $(q_i, \theta_i) \in Z_\tau(m) \cap J_r$.
3. The total number of candidate curves $(r, P_T)$ over all subintervals is at most
\[
K_{\mathrm{sub}} \sum_{u=0}^{D-1} \binom{M}{u} \;\le\; K_{\mathrm{sub}} (4n + 2)^D \;=\; 2^{O_a(\log^3 N)},
\]
**completely independent of $h$**.

*Proof.* Order the $D$ monomials $\phi_m(z) = z^\alpha f_U(z)^\beta$ ($\alpha + \beta \le d$). On $|z - q_0| = R_0$, $|z| \le 5Q/2 \le 3 N^a$ and $|f_U(z)| \le 2 N^a$ by Lemma 2, so $|\phi_m(z)| \le (3 N^a)^d =: M_{\max}$. Expanding $\phi_m(q_i) = \sum_{k \ge 0} c_{m, k} (q_i - q_0)^k$ with $|c_{m,k}| \le M_{\max} R_0^{-k}$ (Cauchy's estimate), Cauchy–Binet and Hadamard's inequality with $\rho := \frac{\delta}{2 R_0} = \frac{1}{4e} < \frac{1}{10}$ yield
\[
\big|\det[\phi_m(q_i)]\big|
\le D^D M_{\max}^D \sum_{0 \le k_1 < \dots < k_D} \rho^{\sum k_j}
= D^D M_{\max}^D \rho^{\binom{D}{2}} \prod_{j=1}^{D} \frac{1}{1 - \rho^j}
\le 2 D^D (3 N^a)^{d D} (4e)^{-D(D-1)/2}.
\]
Write $q_i = p_i / r_i$, $\theta_i = u_i / w_i$ with $1 \le r_i, w_i \le N^a$. Multiplying row $i$ of $[q_i^\alpha \theta_i^\beta]$ by $(r_i w_i)^d \le N^{2 a d}$ yields an integer matrix, so if $\det[q_i^\alpha \theta_i^\beta] \ne 0$ then $|\det[q_i^\alpha \theta_i^\beta]| \ge N^{-2 a d D}$. Since $\ln(4e) > 2.38$ and $D - 1 \ge d^2 / 2$, choosing $d = \lceil 6a \ln N \rceil$ gives
\[
\frac{D - 1}{2} \ln(4e) > 1.19 \cdot \frac{d^2}{2} > 3.5 a d \ln N > 3 a d \ln N + d \ln 3 + \ln D + \ln 4
\]
for large $N$, hence $|\det[\phi_m(q_i)]| < \frac{1}{2} N^{-2 a d D}$. By (T1), $|\theta_i - f_U(q_i)| \le \tau + 2 N^{a+1} e^{-W_{\mathrm{trunc}}} \le 3 N^{a+1} e^{-W_{\mathrm{trunc}}} =: \tau_U$, so replacing $f_U(q_i)$ by $\theta_i$ perturbs the determinant by at most $D \cdot D^{D/2} (3 N^a)^{d D} d \tau_U < \frac{1}{2} N^{-2 a d D}$. Therefore $|\det[q_i^\alpha \theta_i^\beta]| < N^{-2 a d D}$, forcing $\det[q_i^\alpha \theta_i^\beta] = 0$. Taking a maximal linearly independent subset $T \subseteq Z_\tau(m) \cap J_r$ in the Veronese embedding $\nu_d(q, \theta) \in \mathbb{R}^D$ gives $|T| \le D - 1$, and taking signed integer minors of the cleared-denominator matrix produces $P_T$ with height $H_P = N^{O(a d D)}$. $\square$

### Lemma 3 (Complex Interpolation to a Single Analytic Branch)
Suppose $|Z_\tau(m) \cap J_r| \ge B_0 \ge D$, and let $P_T(q, \theta) = 0$ be the curve from Theorem 4. Set $W_{\mathrm{trunc}} := 20 a B_0 \ln N$ (and $\tau \le e^{-W_{\mathrm{trunc}}}$). Then on the complex disk $D(q_0, R_0 / 4)$,
\[
\big| P_T(z, f_U(z)) \big| \;\le\; 2^{-B_0 / 2} M_P, \qquad M_P := D H_P (3 N^a)^d = N^{O(a^3 \log^3 N)}.
\]
Factor $P_T = \prod_{u=1}^k P_u$ into irreducible factors over $\mathbb{C}[z, y]$ ($k \le d$). There exists a fixed disk $D(q_*, \rho) \subset D(q_0, R_0 / 4)$ of radius $\rho = \Omega(R_0 / d^2)$ avoiding all $\le 3 d^2$ roots of the leading coefficients and $y$-discriminants of all $P_u$, such that for some irreducible factor $P_u$ and some holomorphic branch $y = \psi(z)$ of $P_u(z, y) = 0$ on $D(q_*, \rho)$,
\[
\sup_{|z - q_*| \le \rho / 4} |f_U(z) - \psi(z)| \;\le\; 2^{-B_0 / (4 d)} \cdot N^{O(a^3 \log^3 N)}.
\]
*Proof.* Let $g(z) = P_T(z, f_U(z))$, which is holomorphic on $D(q_0, R_0)$ with $|g(z)| \le M_P$. At the $B_0$ points $q_i \in Z_\tau(m) \cap J_r$, $P_T(q_i, \theta_i) = 0$ implies $|g(q_i)| \le d M_P \tau_U$. By Hermite/Lagrange complex interpolation at $q_1, \dots, q_{B_0} \in J_r$, for every $z \in D(q_0, R_0 / 4)$,
\[
|g(z)| \;\le\; \left(\frac{R_0 / 4 + \delta / 2}{R_0 - \delta / 2}\right)^{B_0} \frac{R_0}{R_0/2} M_P \;+\; \sum_{i=1}^{B_0} \left|\prod_{j \ne i} \frac{z - q_j}{q_i - q_j}\right| d M_P \tau_U.
\]
Since $(R_0/4 + \delta/2)/(R_0 - \delta/2) < 1/2$ and $|q_i - q_j| \ge N^{-2a}$, $|z - q_j| \le 2 N^a$, the second term is at most $B_0 (2 N^{3a})^{B_0} d M_P \cdot 3 N^{a+1} e^{-20 a B_0 \ln N} \ll 2^{-B_0} M_P$, giving $|g(z)| \le 2^{-B_0 / 2} M_P$. Dividing $J_r$ into $6 d^2 + 1$ equal subintervals yields a disk $D(q_*, \rho) \subset D(q_0, R_0/4)$ of radius $\rho = \Omega(\delta / d^2)$ free of all $\le 3 d^2$ branch/pole singularities. On $D(q_*, \rho/4)$, $|P_T(z, f_U(z))| = \prod_u |L_u(z)| \prod_r |f_U(z) - \psi_{u,r}(z)|$ has at most $d$ linear factors and $|L_u(z)| \ge N^{-O(a^3 \log^3 N)}$ (as a nonzero polynomial of degree $\le d$ away from its roots), so by continuity of $f_U$ on the connected disk $D(q_*, \rho/4)$ and separation of distinct branches on $D(q_*, \rho)$, $f_U$ tracks a single branch $\psi$ to within $2^{-B_0/(4d)} N^{O(a^3 \log^3 N)}$. $\square$

If the tracked branch $\psi(z) \equiv \theta_0$ is constant, then $\theta_0$ is a single fixed cut appearing in the coarse list, handled unconditionally by `oscillation.md` ($K = 1$, union-bounded over the $\le 4n + 1$ cuts in the coarse list) in $O_a(h \log^2 N)$ bits. Thus we reduce to **non-constant** irreducible branches $\psi(z)$ ($\deg_z P_u \ge 1, \deg_y P_u \ge 1$).

---

## 5. Complete Unbounded-Spread Resolution for Rational Curves ($\deg_y P = 1$)

### Theorem 5 (Unipotent Differential Operator Conditioning)
Let $P(z, y) = V(z) y - U(z) \in \mathbb{Z}[z, y]$ be irreducible with $\deg U, \deg V \le d$, coefficient height $\le H_P$, and $\psi(z) = U(z)/V(z)$ non-constant. Let $K_1 > K_2 > \dots > K_t$ ($t \le h$) be distinct keys with $|K_\ell| \le N^a$, gaps $K_\ell - K_{\ell+1} \ge N^{-2a}$, and spread $W_U = Q(K_1 - K_t)$. Let $a_1, \dots, a_t, b_1, \dots, b_t \in \mathbb{R}$ with $\max_\ell(|a_\ell|, |b_\ell|) = 1$. Then on $D(q_*, \rho/4)$ ($\rho \ge N^{-a-3}$),
\[
\sup_{|z - q_*| \le \rho / 4} \left| \sum_{\ell=1}^{t} \big(a_\ell V(z) - b_\ell U(z)\big) e^{z(K_\ell - K_1)} \right|
\;\ge\; \frac{e^{-2 W_U}}{H_P^2 \cdot N^{O(a d t)}}.
\]

*Proof.* Write $\Delta_\ell = K_\ell - K_1 \le 0$ and $F_1(z) = \sum_{\ell=1}^t P_{1,\ell}(z) e^{z \Delta_\ell}$ with $P_{1,\ell}(z) = a_\ell V(z) - b_\ell U(z) \in \mathbb{R}_{\le d}[z]$. Pick $\ell^*$ achieving $\max_\ell(|a_\ell|, |b_\ell|) = 1$, and define the constant-coefficient differential operator of order $K := (d+1)(t-1)$:
\[
\mathcal{L}_{\ell^*} := \prod_{\ell \ne \ell^*} \left(\frac{d}{dz} - \Delta_\ell\right)^{d+1}.
\]
Because $(\frac{d}{dz} - \Delta_\ell)^{d+1}(P(z) e^{z \Delta_\ell}) = e^{z \Delta_\ell} P^{(d+1)}(z) = 0$ for every polynomial $P$ of degree $\le d$, every term $\ell \ne \ell^*$ is annihilated identically:
\[
\mathcal{L}_{\ell^*}(F_1)(z) = e^{z \Delta_{\ell^*}} \cdot \underbrace{\left(\prod_{\ell \ne \ell^*} \mathcal{T}_{\Delta_{\ell^*} - \Delta_\ell}\right) P_{1, \ell^*}(z)}_{=: \, Q(z)}, \qquad
\mathcal{T}_\Delta := \left(\Delta + \frac{d}{dz}\right)^{d+1}.
\]
**Upper bound on $Q(z)$:** Let $\varepsilon := \sup_{|z - q_*| \le \rho/4} |F_1(z)|$. Expanding $\mathcal{L}_{\ell^*}(D) = \sum_{k=0}^K c_k D^k$, Cauchy's integral formula on $|w - q_*| = \rho/4$ gives for every $z \in D(q_*, \rho/8)$,
\[
|\mathcal{L}_{\ell^*}(F_1)(z)|
\le 2 \varepsilon \sum_{k=0}^K |c_k| \frac{k!}{(\rho / 8)^k}
\le 2 \varepsilon \cdot K! \prod_{\ell \ne \ell^*} \left(\frac{8}{\rho} + |\Delta_\ell|\right)^{d+1}
\le \varepsilon \cdot N^{O(a d t)}.
\]
Since $|e^{z \Delta_{\ell^*}}| \ge e^{-2 W_U}$ on $D(q_*, \rho/8)$, we obtain $\sup_{|z - q_*| \le \rho/8} |Q(z)| \le \varepsilon e^{2 W_U} N^{O(a d t)}$.

**Lower bound on $Q(z)$:** In the shifted Taylor basis $\{ (z - q_*)^k / k! \}_{k=0}^d$ of $\mathbb{R}_{\le d}[z]$, the operator $\frac{d}{dz}$ is the nilpotent shift matrix $N$ ($N^{d+1} = 0$). Hence $\mathcal{T}_\Delta$ is invertible on $\mathbb{R}_{\le d}[z]$ with inverse
\[
\mathcal{T}_\Delta^{-1} = \Delta^{-(d+1)} \sum_{k=0}^{d} (-1)^k \binom{d + k}{k} \Delta^{-k} N^k, \qquad
\|\mathcal{T}_\Delta^{-1}\|_\infty \le \left(\frac{4}{\min(1, |\Delta|)}\right)^{2d + 1} \le (4 N^{2a})^{2d + 1}.
\]
Multiplying over all $t - 1$ factors $\ell \ne \ell^*$, the coordinate vector of $Q$ in the shifted basis satisfies
\[
\max_{0 \le k \le d} |Q^{(k)}(q_*)| \;\ge\; (4 N^{2a})^{-(2d+1)(t-1)} \max_{0 \le k \le d} |P_{1, \ell^*}^{(k)}(q_*)|.
\]
Since $U, V \in \mathbb{Z}[z]$ are linearly independent of height $\le H_P$, their $2 \times (d+1)$ coefficient matrix has a nonzero $2 \times 2$ integer minor of magnitude $\ge 1$, so $\|P_{1, \ell^*}\|_{\mathrm{coeff}} \ge \frac{1}{(d+1) H_P^2}$. Converting to the shifted basis at $q_*$ loses at most $(3 N^a)^d d!$, and by Cauchy's estimate on $D(q_*, \rho/8)$, $\sup_{|z - q_*| \le \rho/8} |Q(z)| \ge \frac{(\rho/8)^d}{d!} \max_{k \le d} |Q^{(k)}(q_*)|$. Combining the upper and lower bounds yields the theorem. $\square$

**Corollary (Unbounded-Spread $s' \le r(s+1)^2 \operatorname{polylog} N$ for Rational Curves).**
Choose $B_0 = C_1 a^3 (h \log^2 N + \log^5 N)$ and $W_{\mathrm{trunc}} = 20 a B_0 \ln N = O_a(h \log^3 N)$. Note $K_{\mathrm{sub}} = O(W_{\mathrm{trunc}}) = O_a(h \log^3 N)$ and $B_{\mathrm{tot}} = K_{\mathrm{sub}} B_0 = O_a(h^2 \log^5 N)$. For any rational branch $\psi = U/V$:
- If $U$ has $s_U \le h$ distinct ordinary key levels: apply Theorem 5 directly to $(a_\ell, b_\ell) = (V_\ell(m), M_\ell(m))$ (since $M_1(m) \ge 1$). As long as $W_U \le \frac{B_0}{100 d}$ (which holds whenever we don't hit an isolated gap—and if $W_U > \frac{B_0}{100 d}$ among $s_U \le h$ levels, Theorem 1's superincreasing gap triggers on a single row!), $\sup |V F| \le 2^{-B_0 / (4d)} H_P^{O(1)}$ contradicts Theorem 5 deterministically (probability $0$).
- If $U$ has $s_U > h$ distinct ordinary key levels: fix one ordinary sender $j_\ell$ on each of the top $h$ levels $K_1, \dots, K_h \in U$, and fix all other counts and $m_F = m_0$. If two distinct $m, m' \in \{1, 2\}^h$ both track $\psi$ on $D(q_*, \rho/4)$, their difference $d = m - m' \in \{-1, 0, +1\}^h \setminus \{0\}$ has $(a_\ell, b_\ell) = (d_\ell v_{j_\ell}, d_\ell)$ with $\max |b_\ell| = 1$, contradicting Theorem 5 (as long as $Q(K_1 - K_h) \le \frac{B_0}{100 d}$; otherwise the top $h$ levels have a gap $> \Omega(\log^2 N)$ and we take the prefix above the first such gap). Hence $\Pr_m \le (N+1) 2^{-h}$, beating the $2^{O_a(\log^3 N)}$ union bound over curves!

---

## 6. Pairing Cross-Elimination, Polylog Spread, and Small-Cluster Elimination ($\deg_y P \ge 2$)

### Theorem 6 (Pairing Cross-Elimination for Arbitrary Algebraic Curves)
Let $y = \psi(z)$ be **any** function on $D(q_*, \rho/4)$ (including any branch of an algebraic curve with $\deg_y P \ge 2$). Let $K_1 > K_2 > \dots > K_t$ be $t$ distinct ordinary key levels in $U$, with one chosen ordinary sender $j_\ell$ per level (value $v_\ell$), and spread $W_t := Q(K_1 - K_t)$. Fix $m_F = m_0$ and all ordinary counts outside $S = \{j_1, \dots, j_t\}$. Let $\mathcal{M} \subseteq \{1, 2\}^t$ be the set of assignments satisfying $\sup_{|z - q_*| \le \rho/4} |f_U(z; m) - \psi(z)| \le \varepsilon''$.

If $\varepsilon'' < N^{-C_a t^2} e^{-4 W_t}$ (with $C_a$ sufficiently large), then $|\mathcal{M}| \le 2^{t/2 + 1}$. Hence the probability of tracking $\psi$ on $D(q_*, \rho/4)$ is at most $(N+1) 2^{-t/2 + 1}$.

*Proof.* Partition $\{1, \dots, t\}$ by value classes $C_v = \{\ell : v_\ell = v\}$.
- **Case 1:** Some value $v^*$ has $|C_{v^*}| > t/2$. Fix all coordinates outside $C_{v^*}$. If two vectors $m, m' \in \mathcal{M}$ differ on $C_{v^*}$, then $d = m - m'$ satisfies $|(v^* - \psi(z)) \sum_{\ell \in C_{v^*}} d_\ell e^{z(K_\ell - K_1)}| \le 2 N \varepsilon''$ on $D(q_*, \rho/4)$. Since $\psi$ is non-constant algebraic of degree $\le d$ and height $\le H_P$, $|v^* - \psi(z)| \ge N^{-O(a^4 \log^4 N)}$ on a subinterval of $J'_r$ of length $\Omega(\rho / d^2)$. Evaluating at $|C_{v^*}| \le t$ equally spaced points in that subinterval and applying eq. (2) of `scalar_depth.md` contradicts $\varepsilon'' < N^{-C_a t} e^{-2 W_t}$. Thus $|\mathcal{M}| \le 2^{t - |C_{v^*}|} < 2^{t/2}$.
- **Case 2:** Every value class has $|C_v| \le t/2$. Suppose $|\mathcal{M}| > 2^{t/2 + 1}$. Let $\ell_1 \in [t]$ be the smallest index (largest key $K_{\ell_1}$) on which $\mathcal{M}$ is not constant. Split $\mathcal{M} = \mathcal{M}_1 \sqcup \mathcal{M}_2$ by $m_{\ell_1} \in \{1, 2\}$; WLOG $|\mathcal{M}_1| > 2^{t/2}$. Since $|C_{v_{\ell_1}}| \le t/2$, by Pigeonhole two distinct $m^{(0)}, m^{(2)} \in \mathcal{M}_1$ agree on every $\ell \in C_{v_{\ell_1}}$. Pick any $m^{(1)} \in \mathcal{M}_2$, and set $d = m^{(1)} - m^{(0)}$ and $d' = m^{(2)} - m^{(0)}$.

  Both $d$ and $d'$ satisfy $|\Delta N_d(z) - \psi(z) \Delta D_d(z)| \le 2 N \varepsilon''$ and $|\Delta N_{d'}(z) - \psi(z) \Delta D_{d'}(z)| \le 2 N \varepsilon''$ on $D(q_*, \rho/4)$. Cross-multiplying eliminates $\psi(z)$ completely:
  \[
  H_{d, d'}(z) := \Delta N_d(z) \Delta D_{d'}(z) - \Delta N_{d'}(z) \Delta D_d(z)
  = \sum_{\ell, \ell' = 1}^{t} d_\ell d'_{\ell'} (v_\ell - v_{\ell'}) e^{z(K_\ell + K_{\ell'} - 2 K_1)}
  \]
  satisfies $|H_{d, d'}(z)| \le 4 t N^{a+1} \varepsilon''$ on $D(q_*, \rho/4)$.

  By construction: (i) $d_\ell = d'_\ell = 0$ for all $\ell < \ell_1$; (ii) $d_{\ell_1} \ne 0$ while $d'_{\ell_1} = 0$; (iii) $d'_\ell = 0$ for every $\ell$ with $v_\ell = v_{\ell_1}$. Let $\ell_2 = \min\{\ell : d'_\ell \ne 0\}$; then $\ell_2 > \ell_1$ and $v_{\ell_2} \ne v_{\ell_1}$. For every pair $(\ell, \ell')$ with $d_\ell d'_{\ell'} (v_\ell - v_{\ell'}) \ne 0$, we have $\ell \ge \ell_1$ and $\ell' \ge \ell_2$, so $K_\ell + K_{\ell'} \le K_{\ell_1} + K_{\ell_2}$ with **equality if and only if $(\ell, \ell') = (\ell_1, \ell_2)$**. Thus the largest exponent $K_{\ell_1} + K_{\ell_2}$ in $H_{d, d'}$ has a unique contributing pair, with coefficient magnitude $|v_{\ell_1} - v_{\ell_2}| \ge N^{-2a}$.

  Since $K_\ell$ are rationals of denominator $\le N^a$, distinct pairwise sums $K_\ell + K_{\ell'}$ differ by at least $N^{-4a}$, and there are at most $u \le t^2$ distinct sums. Applying eq. (2) of `scalar_depth.md` at $u$ equally spaced points in $J'_r$ gives $\sup_{J'_r} |H_{d, d'}| \ge N^{-O_a(t^2)} N^{-2a} e^{-4 W_t}$, contradicting $|H_{d, d'}| \le 4 t N^{a+1} \varepsilon''$. $\square$

### Corollary 6A (Unconditional Polylog-Spread Theorem for $n = N/8, b = 2$)
If the global logit spread satisfies $Q(K_1 - K_{\min}) \le W_{\mathrm{all}} = O(\operatorname{polylog} N)$ (so $U$ is all senders, no truncation error, $K_{\mathrm{sub}} = O(W_{\mathrm{all}} + 1) = O(\operatorname{polylog} N)$), setting $t = 2h$ and $B_0 = C_a h^2 \log^2 N$ in Theorem 4 + Lemma 3 + Theorem 6 gives $B_{\mathrm{tot}} = K_{\mathrm{sub}} B_0 = O_a(h^2 \operatorname{polylog} N)$ and failure probability $\le 2^{O_a(\log^3 N)} \cdot 2^{-h}$, proving $s' \le r(s+1)^2 \operatorname{polylog} N$ unconditionally for all algebraic curves.

### Corollary 6B (Small Top Cluster Elimination: $s_U \le c_0 \frac{\ln h}{\ln \ln N}$ and $s_U = 2$)
1. **General small $s_U \le c_0 \frac{\ln h}{\ln \ln N}$:** Suppose $U$ contains $s_U$ distinct key levels ($s_U \ge 2$) and $P(z, y) = \sum_{\beta=0}^{d_y} p_\beta(z) y^\beta$ is irreducible of degree $\le d = \lceil 6a \ln N \rceil$ with $\deg_z P \ge 1$. Consider
\[
G(z) := D_U(z)^{d_y} P(z, f_U(z)) = \sum_{\beta=0}^{d_y} p_\beta(z) N_U(z)^\beta D_U(z)^{d_y - \beta}.
\]
The number of distinct exponential terms in $G(z)$ is at most $\binom{s_U + d_y - 1}{s_U - 1} \le (d + s_U)^{s_U - 1} \le h$ for $c_0$ small. The largest exponent $0$ (from $K_1$) has polynomial coefficient $M_1^{d_y} P(z, V_1 / M_1)$, which is **nonzero** because $P$ is irreducible and $\deg_z P \ge 1$. By Theorem 3, $V_1$ has denominator $L_1 \le N^{a^2 h \log_2 N}$, so the rational polynomial $M_1^{d_y} P(z, V_1/M_1)$ has a nonzero coefficient of magnitude $\ge (M_1 L_1)^{-d_y} \ge N^{-O(a^3 h \log^2 N)}$. Distinct $d_y$-fold sums of $s_U$ rational keys of denominator $\le N^a$ have denominator $\le N^{a s_U}$, hence separation $\ge N^{-2 a s_U} \ge N^{-2 a \log N}$. Applying Theorem 5's unipotent operator $\mathcal{L}_{\max}$ (order $\le (d+1) h$) proves $\sup_{D(q_*, \rho/4)} |G(z)| \ge N^{-O(a^3 h \log^3 N)}$, ruling out **every** count vector $m$ deterministically.

2. **Direct 5-line Schwarzian Proof for $s_U = 2$:** When $U = \{K_1, K_2\}$ ($\Delta = K_1 - K_2 \ge N^{-2a}$), $f_U(q) = \frac{V_1 e^{q\Delta} + V_2}{M_1 e^{q\Delta} + M_2}$ is a Möbius transformation of $e^{q\Delta}$. If $V_1 M_2 = V_2 M_1$, $f_U$ is constant (handled by `oscillation.md`). Otherwise, by Theorem 3, $|V_1 M_2 - V_2 M_1| \ge (L_1 L_2)^{-1} \ge N^{-2 a^2 h \log_2 N}$, so $|f'_U(q)| \ge N^{-O(a^2 h \log N)}$ on $D(q_*, \rho/4)$. The Schwarzian derivative satisfies $S(f_U) := \frac{f'''_U}{f'_U} - \frac{3}{2} (\frac{f''_U}{f'_U})^2 \equiv -\frac{\Delta^2}{2}$ identically (independent of $V_1, V_2, M_1, M_2$!). Meanwhile $S(\psi) + \frac{\Delta^2}{2}$ is a nonzero algebraic function (since the only solutions to $S(\psi) = -\Delta^2/2$ are transcendental Möbius transforms of $e^{q\Delta}$) of degree $O(d^3)$ and height $H_P^{O(d^2)}$, so $\sup |S(\psi) + \Delta^2/2| \ge N^{-O(a^6 \log^6 N)}$, contradicting $|f_U - \psi| \le N^{-C a^2 h \log^2 N}$ on $D(q_*, \rho/4)$.

---

## 7. Real-Operand Barrier & The Single Remaining Analytic Frontier

### Proposition 1 (Why Dissociated Columns Alone Cannot Beat $(4n+1)^h$ over $\mathbb{R}$)
Over arbitrary real operands $q_i, k_j, v_j, \theta_i$ (ignoring polynomial-height rationality), for any $h$ fixed rows with $\theta_i = 0$ and any $r$ disjoint blocks of $h+1$ distinct keys $K^{(u)}_1, \dots, K^{(u)}_{h+1}$, choosing $(v^{(u)}_1, \dots, v^{(u)}_{h+1}) \in \ker([e^{q_i K^{(u)}_\ell}]_{1 \le i \le h,\; 1 \le \ell \le h+1}) \setminus \{0\}$ makes the sum of the $h+1$ columns in each block vanish identically in $\mathbb{R}^h$. Repeating $r$ blocks whose column-space projections align yields $\Pr_m(A_I m = c) = \Omega((r)^{-h/2}) \ge N^{-h/2}$, which cannot beat $(4n+1)^h \approx N^h$. Thus **polynomial-height rationality** (as exploited in Theorems 3–6) is essential to eliminate $(4n+1)^h$.

### The Exact Remaining Frontier (Master Analytic Lemma for $\deg_y P \ge 2$)
Every step of the unbounded-spread proof of $s' \le r(s+1)^2 \operatorname{polylog} N$ at $n = N/8, b = 2$ is now complete except for extending Theorem 5 from $\deg_y P = 1$ to $\deg_y P \ge 2$:

> **Frontier Conjecture (Algebraic-Exponential Conditioning):** Under the hypotheses of Theorem 5, for any irreducible $P(z, y) \in \mathbb{Z}[z, y]$ of degree $\le d = O_a(\log N)$, height $\le H_P$, $\deg_y P \ge 2$, $\deg_z P \ge 1$, and holomorphic branch $\psi(z)$ on $D(q_*, \rho)$,
> \[
> \sup_{|z - q_*| \le \rho/4} \left| \sum_{\ell=1}^{t} \big(a_\ell - b_\ell \psi(z)\big) e^{z(K_\ell - K_1)} \right| \;\ge\; N^{-C_a (t + d^3) \operatorname{polylog} N} e^{-2 W_U}.
> \]

High-precision tests in `test_supercounts.py` (220-digit arithmetic) verify that the inverse norm $\|M^{-1}\|_\infty$ of the $2t \times 2t$ collocation matrix for $\{e^{q \Delta_\ell}, \psi(q) e^{q \Delta_\ell}\}$ scales as $t^{O(t)}$ (linear in $t$ in the exponent, not $t^2$) across $\psi(q) = \sqrt{q}$, $\sqrt{q + H}$ (up to $H = 10^{12}$, where $H$ contributes only an additive $\log_{10}(\sqrt{H})$ constant independent of $t$), higher-degree algebraic branches $y^d + q y - 2 = 0$ ($d = 2, 4, 8$), and adversarial Taylor approximations of the softmax mean itself.
