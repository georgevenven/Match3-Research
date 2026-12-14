# Adversarial Audit & Sharp Repair: Exponential-Matrix Cofactor and Sum-of-Exponentials Lower Bound

## Executive Verdict

- **Claim 1** ($e^{x_i y_j}|\operatorname{cof}_{ij}(E)| \le N^{O_a(t)}\det E$): **TRUE**, and the integral proof strategy works, **with two gaps** to fix in the proposed writeup and a major quantitative sharpening:
  1. **Gap 1 (Negative coordinates in Schur monotonicity)**: Schur polynomials $s_\lambda(z)$ with nonnegative coefficients are *not* nondecreasing when $z_l < 0$ (e.g. $s_{(2,0)}(-3,-1)=13 > 7 = s_{(2,0)}(-2,-1)$). Fix: use translation equivariance $F(z+c\mathbf{1})/V(z+c\mathbf{1}) = e^{c\sum \tilde u_r} F(z)/V(z)$ with $c > \max_l(-z_l)$ plus finite-truncation Cauchy–Binet.
  2. **Gap 2 (Positivity on the full integration box)**: Dropping $\prod_{l=1}^{t-1}[y_l,y_{l+1}] \setminus B_j$ requires strict total positivity (STP) of $e^{(x_r-x_i)z_l}$, which should be established explicitly (by induction via the same integral identity).
  3. **Quantitative sharpening**: Choosing $\delta = \frac{1}{4}N^{-a}$ instead of $\delta = N^{-(2a+6)}$ improves the bound from $N^{(3a+6)(t-1)}$ to the **exponent-optimal** non-asymptotic bound
     $$\frac{e^{x_i y_j}|\operatorname{cof}_{ij}(E)|}{\det E} \le \frac{2}{\sqrt{e}}\,\frac{(4eN^{2a})^{t-1}(t-1)^{(t-1)\ln 2}}{(i-1)!(t-i)!} \le \frac{2}{\sqrt{e}}\,\frac{(8e^2 N^{2a})^{t-1}}{(t-1)^{(1-\ln 2)(t-1)}}.$$
     Uniform grids $x_i=iN^{-a}, y_j=jN^{-a}$ achieve $\Theta\big(\frac{4^{t-1}}{(t-1)!\sqrt{t}} N^{2a(t-1)}\big)$, confirming that $N^{2a(t-1)}$ is tight.

- **Claim 2** ($\exists j$ with $|g(y_j)| \ge N^{-O_a(t)}\max_i |c_i| e^{x_i y_j}$): **TRUE**, **but both proposed implication sketches fail if applied naively from Claim 1 alone**:
  1. **Route 1 (Assignment dual potentials $a_i + b_j \ge x_i y_j$ with equality on diagonal) FAILS from Claim 1**: Scaling $\widetilde E_{ij} = e^{x_i y_j - a_i - b_j}$ yields $|(\widetilde E^{-1})_{ji}| = e^{a_i + b_j - x_i y_j}\cdot (e^{x_i y_j}|(E^{-1})_{ji}|)$. For $i\ne j$, the slack $e^{a_i+b_j-x_i y_j}$ can be $\exp(\Omega(N^{2a}))$ (already for $t=2$, $x=y=(0,M)$ with midpoint duals, $e^{a_1+b_2-x_1 y_2}=e^{M^2/2}$). Thus Claim 1 cannot bound $\|\widetilde E^{-1}\|_\infty$ without a stronger off-diagonal bound $e^{a_i+b_j}|\operatorname{cof}_{ij}(E)| \le N^{O_a(t)}\det E$.
  2. **Route 2 (Naive permutation/cycle product on $Q = |E^{-1}|E$) FAILS from Claim 1 alone**: Plugging $|(E^{-1})_{j_r,i_r}| \le B/E_{i_r,j_r}$ into a cycle product leaves $\exp(\sum_r x_{i_r}(y_{j_{r+1}}-y_{j_r}))$, which blows up as $\exp(+\Omega(N^{2a}))$ (already at $t=2, k=2$: $E=\binom{1\ 1}{1\ L}$ and non-STP $M=\binom{1\ 1}{1\ L^{-1}}$ satisfy $M_{ji}E_{ij}\le 1$ yet $\rho(ME)\sim \sqrt{L}$).
  3. **Sharpest rigorous repair (no new off-diagonal cofactor proof needed!)**: Because $E$ is STP, Jacobi's complementary minor identity implies $P = |E^{-1}| = S E^{-1} S$ ($S = \operatorname{diag}((-1)^{r-1})$) is STP, and Cauchy–Binet implies $Q = |E^{-1}|E = PE$ is **STP**. Hence:
     - **Via $2\times 2$ minors + Bellman–Ford potentials (100% elementary, zero spectral theory)**: Every cycle of $Q$ satisfies $\prod_r Q_{j_r,j_{r+1}} \le \prod_r Q_{j_r,j_r}$, giving potentials $p_k$ with $e^{p_j-p_k}Q_{jk}\le Q_{jj}$, which yields immediately for every $c\ne 0$:
       $$\max_{1\le j\le t}\frac{|g(y_j)|}{\sum_{i=1}^t |c_i| e^{x_i y_j}} \ge \frac{1}{\operatorname{tr}(|E^{-1}|E)} = \left(\sum_{i,j=1}^t \frac{e^{x_i y_j}|\operatorname{cof}_{ij}(E)|}{\det E}\right)^{-1} \ge \frac{\sqrt{e}}{2t}\,\frac{(t-1)^{(1-\ln 2)(t-1)}}{(8e^2 N^{2a})^{t-1}}.$$
     - Equivalently, by Gantmacher–Krein, all eigenvalues of the STP matrix $Q$ are real and positive, so $\rho(Q) < \operatorname{tr}(Q)$.
     - Note that $\max_j \frac{|g(y_j)|}{\sum_i |c_i| e^{x_i y_j}} \ge \operatorname{tr}(|E^{-1}|E)^{-1}$ is tight to factor $1.000$ on $t=2$ uniform grids (verified in `verify_audit.py`).

---

## Detailed Audit of Gaps in the Proposed Proof

### 1. Schur-polynomial monotonicity fails for negative $z_l$
The hypotheses only bound $|x_i|, |y_j| \le N^a$; coordinates $y_l$ (and hence $z_l$) may be negative. For partition $\lambda = (2,0)$, $s_{(2,0)}(z_1, z_2) = z_1^2 + z_1 z_2 + z_2^2$ has $\partial_{z_1} s_{(2,0)} = 2z_1 + z_2 < 0$ when $z_1 < z_2 < 0$ (e.g. $s_{(2,0)}(-3,-1)=13 > 7=s_{(2,0)}(-2,-1)$). Thus invoking nonnegative coefficients of $s_\lambda$ directly on $z$ is invalid. Because $F(z+c\mathbf{1})/V(z+c\mathbf{1}) = e^{c\sum \tilde u_r} F(z)/V(z)$, shifting by $c > \max_l(-z_l)$ reduces to the positive orthant $(0,\infty)^m$, where each truncated finite Cauchy–Binet sum is termwise nondecreasing in every coordinate.

### 2. Why Route 1 fails from Claim 1
Let $a_i + b_j \ge x_i y_j$ with $a_i + b_i = x_i y_i$, and $\widetilde E = D_a E D_b$ where $D_a = \operatorname{diag}(e^{-a_i})$, $D_b = \operatorname{diag}(e^{-b_j})$. Then $\widetilde E_{ij} \in (0,1]$ and $\widetilde E_{ii} = 1$. Setting $\tilde c_i = c_i e^{a_i}$ and $\tilde g_j = g(y_j) e^{-b_j}$ gives $\tilde c^T = \tilde g^T \widetilde E^{-1}$. If one had $|(\widetilde E^{-1})_{ji}| \le B$ for all $i,j$, then choosing $j$ maximizing $|\tilde g_j|$ would yield
$$|g(y_j)| \ge \frac{1}{tB}\max_i |c_i| e^{a_i + b_j} \ge \frac{1}{tB}\max_i |c_i| e^{x_i y_j}.$$
However,
$$|(\widetilde E^{-1})_{ji}| = e^{a_i + b_j}|(E^{-1})_{ji}| = e^{a_i + b_j - x_i y_j}\cdot\frac{e^{x_i y_j}|\operatorname{cof}_{ij}(E)|}{\det E}.$$
On $t=2$ with $x=y=(0,M)$ ($M=N^a$) and midpoint dual potentials $a=b=(0,M^2/2)$, $e^{a_1+b_2-x_1 y_2} = e^{M^2/2} = \exp(N^{2a}/2)$, so substituting Claim 1 destroys the bound.

### 3. Why naive Route 2 fails from Claim 1 alone
Writing $|c^T|E \le |g^T|(|E^{-1}|E)$ reduces Claim 2 to upper-bounding $\rho(Q)$ for $Q = |E^{-1}|E$. Knowing only the entrywise bound $|(E^{-1})_{ji}| E_{ij} \le B$ (Claim 1) does **not** control $\rho(Q)$: for any nonnegative matrix $M$ with $M_{ji}E_{ij}\le B$, a 2-cycle term $M_{12}E_{22}\cdot M_{21}E_{11}$ can be as large as $B^2 \frac{E_{11}E_{22}}{E_{12}E_{21}} = B^2 e^{(x_2-x_1)(y_2-y_1)} \le B^2 e^{4N^{2a}}$. Concrete witness at $t=2$: $E=\begin{pmatrix}1&1\\1&L\end{pmatrix}$ ($L=e^{M^2}$), $M=\begin{pmatrix}1&1\\1&L^{-1}\end{pmatrix}$ satisfies $M_{ji}E_{ij}\le 1$ everywhere, yet $\rho(ME) = 2 + \sqrt{L + 2 + L^{-1}} \sim e^{M^2/2}$. The missing ingredient is **total positivity of $Q = |E^{-1}|E$**, which enforces $\prod_r Q_{j_r,j_{r+1}} \le \prod_r Q_{j_r,j_r}$ on every cycle!

---

## Complete, Self-Contained Rigorous Proof of the Repaired Lemma

**Setup.** Let $N \ge 1$, $a \in \mathbb{R}$, $1 \le t \le N$, and let $x_1 < \dots < x_t$ and $y_1 < \dots < y_t$ be real sequences with $|x_i|, |y_j| \le N^a$ and $x_{i+1}-x_i \ge N^{-a}$, $y_{j+1}-y_j \ge N^{-a}$. Define $E \in \mathbb{R}^{t \times t}$ by $E_{ij} = \exp(x_i y_j)$.

### Lemma 1 (Integral identity and strict total positivity of $E$)
For every $t \ge 2$ and every $i \in \{1,\dots,t\}$,
$$\det E = e^{x_i \sum_{k=1}^t y_k}\left(\prod_{r \ne i}|x_r - x_i|\right)\int_{\prod_{l=1}^{t-1}[y_l, y_{l+1}]} \det\big[e^{(x_r - x_i) z_l}\big]_{r \ne i,\, 1 \le l \le t-1}\,dz.$$
Moreover, every $k \times k$ minor of $E$ is strictly positive ($E$ is strictly totally positive).

*Proof.* Factor $e^{x_i y_k}$ from column $k$ ($1 \le k \le t$) to obtain $e^{x_i \sum_k y_k}\det[e^{(x_r-x_i)y_k}]$, whose $i$-th row is $(1,\dots,1)$. For $l = t-1, t-2, \dots, 1$, subtract column $l$ from column $l+1$; row $i$ becomes $(1,0,\dots,0)$. Expanding along row $i$ gives
$$(-1)^{i+1}\det\big[e^{(x_r-x_i)y_{l+1}} - e^{(x_r-x_i)y_l}\big]_{r\ne i,\, 1\le l\le t-1}.$$
By the fundamental theorem of calculus, $e^{(x_r-x_i)y_{l+1}} - e^{(x_r-x_i)y_l} = (x_r-x_i)\int_{y_l}^{y_{l+1}} e^{(x_r-x_i)z_l}\,dz_l$. Factoring $(x_r-x_i)$ from each row $r \ne i$ contributes $\prod_{r\ne i}(x_r-x_i) = (-1)^{i-1}\prod_{r\ne i}|x_r-x_i|$; since $(-1)^{i+1}(-1)^{i-1}=+1$, multilinearity of the determinant in its columns and Fubini's theorem yield the identity.

For strict total positivity, proceed by induction on $k \ge 1$ for any increasing $u_1<\dots<u_k$ and $v_1<\dots<v_k$. Base case $k=1$: $e^{u_1 v_1} > 0$. For $k \ge 2$, apply the integral identity with $i=1$: on the open box $\prod_{l=1}^{k-1}(y_l, y_{l+1})$, we have $z_1 < z_2 < \dots < z_{k-1}$ and $u_2-u_1 < \dots < u_k-u_1$, so the integrand is strictly positive everywhere by the induction hypothesis; hence $\det[e^{u_r v_s}] > 0$. $\square$

### Lemma 2 (Coordinatewise monotonicity of $\det[e^{\tilde u_r z_l}]/V(z)$ on all of $\mathbb{R}^m$)
Let $m \ge 1$ and $0 \le \tilde u_1 < \tilde u_2 < \dots < \tilde u_m$. Define $F(z) = \det[e^{\tilde u_r z_l}]_{1\le r,l\le m}$ and $V(z) = \prod_{1\le p < q \le m}(z_q - z_p)$ (with $V(z)=1$ for $m=1$). Then for any $z, z' \in \mathbb{R}^m$ with $z_1 < \dots < z_m$, $z'_1 < \dots < z'_m$, and $z_l \le z'_l$ for all $l$:
$$\frac{F(z)}{V(z)} \le \frac{F(z')}{V(z')}.$$

*Proof.* Choose $c \in \mathbb{R}$ such that $w_l := z_l + c > 0$ and $w'_l := z'_l + c > 0$ for all $l$. Since $F(z+c\mathbf{1}) = e^{c\sum_{r=1}^m \tilde u_r} F(z)$ and $V(z+c\mathbf{1}) = V(z)$, it suffices to prove $F(w)/V(w) \le F(w')/V(w')$ on $(0,\infty)^m$.

For each integer $K \ge m$, define the $m \times m$ truncated matrix $A^{(K)}_{rl}(w) = \sum_{k=0}^K \frac{\tilde u_r^k}{k!} w_l^k$ (with $0^0 := 1$). Factoring $A^{(K)}(w) = U^{(K)} W^{(K)}(w)$ and applying finite Cauchy–Binet gives
$$\frac{\det A^{(K)}(w)}{V(w)} = \sum_{0 \le k_1 < \dots < k_m \le K} \frac{\det[\tilde u_r^{k_s}]_{1\le r,s\le m}}{\prod_{s=1}^m k_s!}\, s_{\lambda(k)}(w_1,\dots,w_m),$$
where $\lambda_s = k_{m+1-s}-(m-s)$ and $s_\lambda(w) = \det[w_l^{k_s}]/V(w)$ is the Schur polynomial. Each coefficient $\det[\tilde u_r^{k_s}]$ is nonnegative: if $\tilde u_1 > 0$, it is a strictly positive generalized Vandermonde determinant (by Descartes' rule of signs / induction, or continuity from STP); if $\tilde u_1 = 0$, it vanishes for $k_1 \ge 1$ and equals $\det[\tilde u_r^{k_s}]_{r,s\ge 2} > 0$ for $k_1 = 0$. Every Schur polynomial $s_\lambda$ is a polynomial with nonnegative coefficients (the number of semistandard Young tableaux of shape $\lambda$ and given weight), so $0 < w_l \le w'_l$ implies $s_\lambda(w) \le s_\lambda(w')$ termwise. Hence $\det A^{(K)}(w)/V(w) \le \det A^{(K)}(w')/V(w')$ for all $K \ge m$. Letting $K \to \infty$ gives $A^{(K)} \to [e^{\tilde u_r w_l}]$ entrywise, hence $F(w)/V(w) \le F(w')/V(w')$. $\square$

### Theorem 1 (Sharp non-asymptotic cofactor bound)
For every $t \ge 2$ and every $i, j \in \{1,\dots,t\}$,
$$\frac{e^{x_i y_j}|\operatorname{cof}_{ij}(E)|}{\det E} \le \frac{2}{\sqrt{e}}\,\frac{(4e N^{2a})^{t-1}(t-1)^{(t-1)\ln 2}}{(i-1)!(t-i)!} \le \frac{2}{\sqrt{e}}\,\frac{(8e^2 N^{2a})^{t-1}}{(t-1)^{(1-\ln 2)(t-1)}} < 1.22\,(60 N^{2a})^{t-1}.$$
(For $t = 1$, the ratio equals $1$.)

*Proof.* Set $m = t - 1 \ge 1$, $\delta = \frac{1}{4} N^{-a}$, and let $u_1 < \dots < u_m$ be $(x_r - x_i)_{r\ne i}$ and $z^* = y_{-j} = (y_1,\dots,\widehat{y_j},\dots,y_t)$. Define the sub-box
$$B_j := \prod_{l < j} [y_l, y_l + \delta] \times \prod_{l \ge j} [y_{l+1}-\delta, y_{l+1}].$$
Since $y_{l+1} - y_l \ge N^{-a} = 4\delta > \delta$, we have $B_j \subset \prod_{l=1}^m [y_l, y_{l+1}]$. Moreover, for every $z \in B_j$ and $1 \le l \le m$, $|z_l - z^*_l| \le \delta$ and $z_l \ge z^*_l - \delta$. Since $z^*_{l+1}-z^*_l \ge N^{-a} = 4\delta > 2\delta$, both $z$ and $z^* - \delta\mathbf{1}$ are strictly increasing.

Let $D(z) := \det[e^{u_r z_l}]_{1\le r,l\le m} = e^{u_1 \sum_{l=1}^m z_l} F(z)$, where $\tilde u_r = u_r - u_1 \ge 0$ ($\tilde u_1 = 0$) and $F(z) = \det[e^{\tilde u_r z_l}]$. For every $z \in B_j$:
$$\frac{D(z)}{D(z^*)} = \exp\!\left(u_1\sum_{l=1}^m (z_l - z^*_l)\right)\cdot\frac{F(z)/V(z)}{F(z^*)/V(z^*)}\cdot\frac{V(z)}{V(z^*)}.$$
We bound the three factors individually:
1. Since $|u_1| \le 2N^a$ and $|z_l - z^*_l| \le \delta = \frac{1}{4}N^{-a}$, $u_1 \sum_{l=1}^m(z_l - z^*_l) \ge -2mN^a\delta = -\frac{m}{2}$.
2. By Lemma 2 applied to $z^* - \delta\mathbf{1} \le z$ and translation equivariance $F(z^*-\delta\mathbf{1})/V(z^*-\delta\mathbf{1}) = e^{-\delta\sum_{r=1}^m \tilde u_r} F(z^*)/V(z^*)$:
   $$\frac{F(z)/V(z)}{F(z^*)/V(z^*)} \ge \exp\!\left(-\delta\sum_{r=2}^m \tilde u_r\right) \ge \exp\!\big(-2(m-1)N^a\delta\big) = e^{-(m-1)/2}.$$
3. For $1 \le p < q \le m$, $z^*_q - z^*_p \ge (q-p)N^{-a}$ and $(z_q-z_p) \ge (z^*_q - z^*_p) - 2\delta$, so
   $$\frac{z_q - z_p}{z^*_q - z^*_p} \ge 1 - \frac{2\delta}{(q-p)N^{-a}} = 1 - \frac{1}{2(q-p)} \ge \frac{1}{2}.$$
   Using the concavity inequality $\ln(1-u) \ge -(2\ln 2)u$ on $[0, 1/2]$,
   $$\ln\frac{V(z)}{V(z^*)} \ge -(2\ln 2)\sum_{1\le p < q \le m}\frac{1}{2(q-p)} = -(\ln 2)\sum_{d=1}^{m-1}\frac{m-d}{d} = -(\ln 2)\big(m H_{m-1} - (m-1)\big),$$
   where $H_0 = 0$ and $H_{m-1} = \sum_{d=1}^{m-1}\frac{1}{d} \le 1 + \ln m$ for $m \ge 2$. Thus $m H_{m-1} - (m-1) \le m\ln m + 1$ for all $m \ge 1$, giving $V(z)/V(z^*) \ge \frac{1}{2} m^{-m\ln 2}$.

Combining (1)–(3) yields, for all $z \in B_j$,
$$D(z) \ge \frac{\sqrt{e}}{2} e^{-m} m^{-m\ln 2}\, D(y_{-j}).$$
By Lemma 1, $D(z) > 0$ on $\prod_{l=1}^m(y_l, y_{l+1})$. Restricting the integral in Lemma 1 to $B_j$ (of volume $\delta^m = (4N^a)^{-m}$), noting that $e^{x_i\sum_{k=1}^t y_k} D(y_{-j}) = e^{x_i y_j}\det(E_{-i,-j}) = e^{x_i y_j}|\operatorname{cof}_{ij}(E)|$ and $\prod_{r\ne i}|x_r-x_i| \ge (i-1)!(t-i)! N^{-am}$, we obtain
$$\det E \ge (i-1)!(t-i)! N^{-am}\,(4N^a)^{-m}\,\frac{\sqrt{e}}{2} e^{-m} m^{-m\ln 2}\, e^{x_i y_j}|\operatorname{cof}_{ij}(E)|.$$
Rearranging gives the first inequality. Using $(i-1)!(t-i)! = m!/\binom{m}{i-1} \ge m!/2^m$ and $m! \ge (m/e)^m$ yields the second and third inequalities (since $8e^2 < 60$ and $2/\sqrt{e} < 1.22$). $\square$

### Theorem 2 (Sharp repaired implication for $g(k) = \sum_{i=1}^t c_i e^{x_i k}$)
Let $Q := |E^{-1}| E \in \mathbb{R}^{t\times t}$ (entrywise absolute value on $E^{-1}$). Then:
1. $Q$ is strictly totally positive; in particular, $\rho(Q) \le \operatorname{tr}(Q) = \sum_{i,j=1}^t e^{x_i y_j}|\operatorname{cof}_{ij}(E)|/\det E$.
2. For every nonzero $c \in \mathbb{R}^t$ and $g(k) = \sum_{i=1}^t c_i e^{x_i k}$, there exists $j \in \{1,\dots,t\}$ such that
   $$|g(y_j)| \ge \frac{1}{\operatorname{tr}(Q)}\sum_{i=1}^t |c_i| e^{x_i y_j} \ge \frac{1}{\operatorname{tr}(Q)}\max_{1\le i\le t}|c_i| e^{x_i y_j}.$$
3. Consequently, for all $t \ge 2$,
   $$\operatorname{tr}(Q) \le \frac{2t}{\sqrt{e}}\,\frac{(8e^2 N^{2a})^{t-1}}{(t-1)^{(1-\ln 2)(t-1)}} < 1.22\, t\,(60 N^{2a})^{t-1},$$
   so some node $y_j$ satisfies $|g(y_j)| \ge \frac{1}{1.22\,t}\,(60 N^{2a})^{-(t-1)}\sum_{i=1}^t |c_i| e^{x_i y_j}$.

*Proof (completely elementary, no Gantmacher–Krein or Perron–Frobenius required).*
1. Let $S = \operatorname{diag}((-1)^{r-1})_{r=1}^t$ and $P := S E^{-1} S$. Since $E$ is STP (Lemma 1), $(E^{-1})_{ji} = (-1)^{i+j}\det(E_{-i,-j})/\det E$, so $P_{ji} = |(E^{-1})_{ji}| > 0$, i.e. $P = |E^{-1}|$. For any $A, B \subset [t]$ of size $k$, Jacobi's complementary minor identity gives
   $$\det P_{A,B} = (-1)^{\sum_{a\in A}(a-1) + \sum_{b\in B}(b-1)}\det(E^{-1})_{A,B} = (-1)^{2\sum A + 2\sum B - 2k}\frac{\det E_{B^c, A^c}}{\det E} = \frac{\det E_{B^c, A^c}}{\det E} > 0.$$
   Thus $P$ is STP. By Cauchy–Binet, for all $A, B$ of size $k$, $\det Q_{A,B} = \sum_{|K|=k}\det P_{A,K}\det E_{K,B} > 0$, so $Q = PE$ is STP. (In particular, all $2\times 2$ minors of $Q$ are strictly positive.)

2. **Cycle-product inequality.** We prove by induction on $|U|$ that for every nonempty $U \subseteq [t]$ and every bijection $\sigma: U \to U$,
   $$\prod_{j\in U} Q_{j,\sigma(j)} \le \prod_{j\in U} Q_{j,j}.$$
   Base $|U|=1$ is trivial. For $|U|\ge 2$, let $m = \max U$. If $\sigma(m)=m$, apply induction to $U\setminus\{m\}$. Otherwise set $u = \sigma^{-1}(m) < m$ and $v = \sigma(m) < m$. Since the $2\times 2$ minor of $Q$ on rows $\{u,m\}$ and columns $\{v,m\}$ is positive, $Q_{u,m}Q_{m,v} < Q_{u,v}Q_{m,m}$. Defining the bijection $\sigma': U\setminus\{m\} \to U\setminus\{m\}$ by $\sigma'(u)=v$ and $\sigma'(j)=\sigma(j)$ for $j \notin \{u,m\}$ gives
   $$\prod_{j\in U} Q_{j,\sigma(j)} = \left(\prod_{j\in U\setminus\{u,m\}} Q_{j,\sigma(j)}\right) Q_{u,m}Q_{m,v} < \left(\prod_{j\in U\setminus\{m\}} Q_{j,\sigma'(j)}\right) Q_{m,m} \le \prod_{j\in U} Q_{j,j}.$$

3. **Potential scaling and $g(y_j)$ bound.** Set $w_{jk} := \ln(Q_{jk}/Q_{jj})$. By Step 2, every simple directed cycle $(j_1,\dots,j_r)$ satisfies $\sum_{s=1}^r w_{j_s,j_{s+1}} \le 0$. Hence every directed walk has weight at most that of some simple path, so
   $$p_k := \max\Big\{\sum_{s=1}^L w_{v_{s-1},v_s} : L \ge 0,\; v_0,\dots,v_L \in [t],\; v_L = k\Big\} \in [0,\infty)$$
   is well-defined and finite, and satisfies $p_k \ge p_j + w_{jk}$, i.e. $e^{p_j - p_k} Q_{jk} \le Q_{jj}$ for all $j,k \in [t]$. (In particular, every column sum of $D Q D^{-1}$ with $D = \operatorname{diag}(e^{p_j})$ is $\le \sum_j Q_{jj} = \operatorname{tr}(Q)$, giving $\rho(Q) \le \|D Q D^{-1}\|_1 \le \operatorname{tr}(Q)$.)

   Now let $g_j = g(y_j) = (c^T E)_j$ and $w_k = \sum_{i=1}^t |c_i| E_{ik} > 0$. From $c^T = g^T E^{-1}$, $|c_i| \le \sum_{j=1}^t |g_j|\,|(E^{-1})_{ji}|$; multiplying by $E_{ik}$ and summing over $i$ gives $w_k \le \sum_{j=1}^t |g_j| Q_{jk}$. Thus
   $$e^{-p_k} w_k \le \sum_{j=1}^t (e^{-p_j}|g_j|)(e^{p_j-p_k}Q_{jk}) \le \sum_{j=1}^t \left(\frac{|g_j|}{w_j}\right)(e^{-p_j} w_j) Q_{jj}.$$
   Choosing $k^* \in \arg\max_k (e^{-p_k} w_k)$ (so $M^* := e^{-p_{k^*}} w_{k^*} > 0$) yields
   $$M^* \le \left(\max_{1\le j\le t}\frac{|g_j|}{w_j}\right) M^* \sum_{j=1}^t Q_{jj},$$
   and dividing by $M^* > 0$ gives $\max_j |g(y_j)| / w_j \ge 1/\operatorname{tr}(Q)$.

4. Summing Theorem 1 over $i,j \in [t]$ and using $\sum_{i=1}^t \frac{1}{(i-1)!(t-i)!} = \frac{2^{t-1}}{(t-1)!}$ gives the bound on $\operatorname{tr}(Q)$. $\square$

---

## Numerical Verification

See [`verify_audit.py`](verify_audit.py) and its full output in [`tests.txt`](tests.txt) (140-digit arbitrary-precision `Decimal` arithmetic). All assertions pass across negative/positive, clustered, asymmetric, uniform, and random log-spaced sequences:
- Explicit counterexample to unshifted Schur monotonicity on negative coordinates ($s_{(2,0)}(-3,-1)=13 > 7=s_{(2,0)}(-2,-1)$).
- Explicit exponential blowups for naive Route 1 ($\exp(200)$) and naive Route 2 ($\exp(400)$) at $t=2, M=20$.
- Strict positivity of all $2\times 2$ minors of $Q=|E^{-1}|E$, validity of Bellman–Ford potentials $e^{p_j-p_k}Q_{jk}\le Q_{jj}$, Theorem 1 cofactor bounds, Theorem 2 trace bounds, and tightness of $\max_j |g(y_j)|/w_j \ge 1/\operatorname{tr}(Q)$ down to factor $1.000$ on `unif_t2`, $1.007$ on `unif_t4`, and $1.053$ on `unif_t8`.
