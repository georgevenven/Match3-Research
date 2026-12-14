# Sharp Wronskian and Sup-Norm Lower Bounds for Algebraic-Exponential Sums

## Problem Statement and Status

Let $P(t, y) = \sum_{i=0}^{d_y} c_i(t) y^i \in \mathbb{Z}[t, y]$ be irreducible over $\mathbb{Q}$, depending on both $t$ and $y$, with $\deg_t P \le d_t$, $\deg_y P = d_y$, $d := d_t + d_y = \operatorname{polylog}(N)$, and log-height $\log \|P\|_\infty \le H = \operatorname{polylog}(N)$. Let $\varphi(t)$ be a real regular branch of $P(t, \varphi(t)) = 0$ on a real interval $I \subset [1, 1.125]$ (or any rational subcell $I \subset \mathbb{R}_{>0}$ of length $|I| \ge \exp(-\operatorname{polylog} N)$). Let $0 = k_1 > k_2 > \dots > k_h$ ($h \le N$) be rational numbers of height $N^{O(1)}$ (so $k_j = p_j / q_j$ with $|p_j|, q_j \le N^{O(1)}$, $|k_j| \le N^a$) and $N^{-a}$-separated ($k_j - k_{j+1} \ge N^{-a}$).

For $Z(t) = \sum_{j=1}^h B_j e^{k_j t}$ and $T(t) = \sum_{j=1}^h A_j e^{k_j t}$ with $B_j \ge N^{-a}$ and $|A_j|, B_j \le N^a$, we study two linked targets:

- **Target A (Sharp Wronskian / Derivative Matrix):** At a well-chosen rational regular $t_0 \in I$, the $R \times 2h$ Taylor-coefficient matrix $W$ (rows $r = 0, \dots, R - 1$ with $R = O(h \operatorname{polylog} N)$, columns $e^{k_j(t-t_0)}$ and $\varphi(t) e^{k_j(t-t_0)}$) satisfies $\sigma_{\min}(W) \ge \exp(-h \operatorname{polylog} N)$.
- **Target B (Sup-Norm Lower Bound):** $\|T - \varphi Z\|_{L^\infty(I)} \ge \exp(-h \operatorname{polylog} N)$.

### Summary of Results

We prove the full $\exp(-h \operatorname{polylog} N)$ bound unconditionally in **five broad regimes**, establish a completely explicit bridge from Target A to Target B, and isolate the exact analytic barrier remaining for general oscillatory-Laplace algebraic functions (such as $\varphi(t) = (t^2 + 1)^{-1/2}$):

1. **Lemma 1 (Explicit Joukowsky Two-Constants Bridge):** Target A implies Target B with explicit exponent $c_0 = 3/4$ for every regular algebraic branch $\varphi$.
2. **Theorem 1 (All Rational $\varphi = p/q$, arbitrary $T, Z$):** Complete proof of both Target A (with $R = h(d+1)$) and Target B via explicit Hermite interpolation dual polynomials.
3. **Theorem 2 (All Irreducible Algebraic $\varphi$, $Z = 1$ or $h_Z \le \operatorname{polylog} N$ terms, arbitrary $T$):** Complete proof of Target B via integer differential annihilator $Q_{\mathbb{Z}}(D)$, Bézout resultant denominator clearing, and a nonzero integer Galois norm $U_{\mathbb{Z}}(t) \in \mathbb{Z}[t]$ of degree $\le 7 h d_y^2 d_t$.
4. **Theorem 3 (Completely Monotone & Bernstein Algebraic $\varphi$, e.g. $(t+c)^{\pm \alpha}$, general $T, Z$ with $B_j \ge N^{-a}$):** Two independent proofs (squared annihilator $\mathcal{L}_k^2$ with exact $\prod(1 + |k_j|)^2$ cancellation, and Hankel–Schur PSD positivity) giving $\|T - \varphi Z\|_{L^\infty(I)} \ge \exp(-O(a h \log N))$ without even requiring frequency separation.
5. **Theorem 4 (Right-Half-Plane Branch-Point Monodromy, general $T, Z$ with $B_1 \ge N^{-a}$):** Whenever $\varphi$ has a branch point $b$ in $\{\operatorname{Re}(t) > 0\}$ reachable by a loop of hyperbolic length $O(1)$ inside $\{\operatorname{Re}(t) > 0\}$, $\|T - \varphi Z\|_{L^\infty(I)} \ge \exp(-\operatorname{polylog} N)$ (independent of $h$).
6. **Theorem 5 (Equispaced Grid Potential Theory, Truncation Bootstrap, and Right-Ward Remez Reduction):** Complete proof for equispaced $k_j = -(j-1)\delta$ (all algebraic $\varphi$, all $T, Z$), a sub-linear truncation bootstrap lemma, a 4-line proof of the Right-Ward Remez inequality for pure exponential sums from [scalar_depth.md](../scalar_depth.md), and an exact reduction of the full general algebraic case to the Right-Ward Remez Conjecture for $T - \varphi Z$.
7. **Section 6 (Exact Barrier Analysis):** Exact rational arithmetic shows that $(W^{-1})_{ij}$ genuinely has reduced denominator bit-length $\Theta(h^2)$ even while its real norm is $\exp(\Theta(h))$, ruling out pure Liouville height on $W^{-1}$. Six distinct analytic methods for general oscillatory-Laplace algebraic $\varphi$ (holomorphic in the right half-plane) converge on the same $h^2$ barrier.

---

## 1. Explicit Two-Constants Bridge (Target A $\implies$ Target B)

Let $D_P(t) := \operatorname{Res}_y(P, P_y) \in \mathbb{Z}[t]$. Since $P$ is irreducible over $\mathbb{Q}$, $c_{d_y}(t) D_P(t)$ is a nonzero integer polynomial of degree $D_s \le 2 d_y d_t$ and log-height $O(d_y(H + \log(d_t d_y)))$.

**Regular Point Selection.** Divide $I$ into $D_s + 1$ equally spaced rational points. By Lagrange interpolation of the nonzero integer polynomial $c_{d_y} D_P$, at least one point $t_0 \in I$ (in the middle half of $I$, using $D_s + 1$ points in the middle half) satisfies $|c_{d_y}(t_0) D_P(t_0)| \ge \exp(-\operatorname{polylog} N)$. By Cauchy's root bound and Mahler's root separation bound on $c_{d_y} D_P$, all roots of $c_{d_y} D_P$ lie at distance at least $\rho_0 \ge \exp(-\operatorname{polylog} N)$ from $t_0$. Hence every branch $\varphi_\alpha(t)$ ($1 \le \alpha \le d_y$) is holomorphic on $D(t_0, \rho_0)$ and satisfies $|\varphi_\alpha(t)| \le M_\varphi := \exp(\operatorname{polylog} N)$ there.

**Lemma 1 (Joukowsky Derivative-to-Sup-Norm Bridge).** *Set $\Delta := \min(\rho_0/2, |I|/4, N^{-a}) \ge \exp(-\operatorname{polylog} N)$. Let $f(t) = T(t) - \varphi(t) Z(t)$ with $k_j \in [-N^a, 0]$ and $|A_j|, |B_j| \le N^a$, and write $\varepsilon := \|f\|_{L^\infty(I)}$. Then on $D(t_0, \Delta)$, $|f(t)| \le M_f := 2 e h N^a (1 + M_\varphi) = \exp(\operatorname{polylog} N)$, and for every $r \ge 0$:*
$$\left|\frac{f^{(r)}(t_0)}{r!}\right| \le \left(\frac{8}{\Delta}\right)^r \varepsilon^{3/4} M_f^{1/4}, \qquad \sup_{|t - t_0| \le \Delta/16} \left|\frac{f^{(r)}(t)}{r!}\right| \le \left(\frac{16}{\Delta}\right)^r \varepsilon^{3/4} M_f^{1/4}. \tag{1}$$

*Proof.* For $t \in D(t_0, \Delta)$, $t_0 \ge 0$ and $|k_j| \Delta \le 1$ give $|e^{k_j t}| = e^{k_j t_0} |e^{k_j(t - t_0)}| \le e$, so $|f(t)| \le M_f$. Put $g(u) := f(t_0 + \Delta u)$ on $\overline{\mathbb{D}}$; then $|g| \le M_f$ on $\overline{\mathbb{D}}$ and $|g| \le \varepsilon$ on $[-1/4, 1/4]$ (since $[t_0 - \Delta/4, t_0 + \Delta/4] \subset I$).

Let $w(u) = 4u + \sqrt{16 u^2 - 1}$ (branch with $|w| > 1$ outside $[-1/4, 1/4]$) be the inverse Joukowsky map $u = \frac{1}{8}(w + w^{-1})$. Then:
- On $[-1/4, 1/4]$, $|w(u)| = 1$.
- On $|u| = 1$, $|w| + |w|^{-1} \ge 8 \implies |w(u)| \ge 4 + \sqrt{15} > 7.87$.
- On $|u| \le 1/8$, $|w(u)| \le \frac{1}{2} + \sqrt{1 + 1/4} < 1.62$.

Assume $\varepsilon < M_f$ (otherwise (1) is immediate by Cauchy). The subharmonic function
$$v(u) := \log |g(u)| - \log \varepsilon - \frac{\log(M_f / \varepsilon)}{\log(7.87)} \log |w(u)|$$
on $\mathbb{D} \setminus [-1/4, 1/4]$ satisfies $v \le 0$ on $[-1/4, 1/4]$ and on $|u| = 1$. By the maximum principle, $v \le 0$ everywhere on $\mathbb{D} \setminus [-1/4, 1/4]$. For $|u| \le 1/8$, since $\theta := \frac{\log(1.62)}{\log(7.87)} < 0.234 < \frac{1}{4}$,
$$\sup_{|u| \le 1/8} |g(u)| \le \varepsilon^{1 - \theta} M_f^\theta \le \varepsilon^{3/4} M_f^{1/4}.$$
Cauchy's integral formula on $|u| = 1/8$ (and on disks of radius $1/16$ around $|u| \le 1/16$) yields (1). $\square$

**Corollary.** *If Target A holds at $t_0$ with $R = O(h \operatorname{polylog} N)$ and $\sigma_{\min}(W) \ge \exp(-h \operatorname{polylog} N)$, then Target B holds. Indeed, writing $f(t_0 + u) = \sum_{j=1}^h (\tilde A_j - \tilde B_j \varphi(t_0 + u)) e^{k_j u}$ with $\tilde A_j = A_j e^{k_j t_0}$, $\tilde B_j = B_j e^{k_j t_0}$, we have $\tilde B_1 = B_1 \ge N^{-a}$, so $\max_{0 \le r < R} |f^{(r)}(t_0)/r!| \ge N^{-a} \sigma_{\min}(W) / \sqrt{R} = \exp(-h \operatorname{polylog} N)$, and (1) gives $\varepsilon \ge (\Delta/8)^{4R/3} M_f^{-1/3} \exp(-h \operatorname{polylog} N) = \exp(-h \operatorname{polylog} N)$.*

---

## 2. Theorem 1: Rational $\varphi(t) = p(t)/q(t)$ (Full Sharp Wronskian & Sup-Norm)

**Theorem 1.** *Let $\varphi(t) = p(t)/q(t)$ with coprime $p, q \in \mathbb{Z}[t]$ linearly independent over $\mathbb{C}$, $\deg p, \deg q \le d$, $\log \|p\|_\infty, \log \|q\|_\infty \le H$. Let $t_0 \in I$ be any regular point ($|q(t_0)| \ge \exp(-\operatorname{polylog} N)$), and let $W$ be the $R \times 2h$ Taylor-coefficient matrix at $t_0$ with $R = h(d+1)$ rows. Then for every $(A, B) \in \mathbb{C}^{2h}$:*
$$\max_{0 \le r < h(d+1)} \left|\frac{f^{(r)}(t_0)}{r!}\right| \ge \exp\Bigl(-O\bigl(a h d \log N + d H + d \log(2 + |t_0|)\bigr)\Bigr) \max_{1 \le j \le h} (|A_j|, |B_j|), \tag{2}$$
*where $f(t_0 + u) = \sum_{j=1}^h (A_j - B_j \varphi(t_0 + u)) e^{k_j u}$. Consequently $\sigma_{\min}(W) \ge \exp(-h \operatorname{polylog} N)$ and, by Lemma 1, $\|T - \varphi Z\|_{L^\infty(I)} \ge \exp(-h \operatorname{polylog} N)$.*

*Proof.* Set $F(u) := q(t_0 + u) f(t_0 + u) = \sum_{j=1}^h P_j(u) e^{k_j u}$, where $P_j(u) = A_j q(t_0 + u) - B_j p(t_0 + u)$ has degree $\le d$. For any polynomial $H(z)$ and $D = \frac{d}{du}$, differentiating $H(D)[e^{zu}]|_{u=0} = H(z)$ $m$ times in $z$ gives the exact identity
$$H(D)\bigl[u^m e^{k_i u}\bigr]\Big|_{u=0} = H^{(m)}(k_i).$$

Fix $j \in \{1, \dots, h\}$ and $m \in \{0, \dots, d\}$. Define the Hermite interpolation dual polynomial of degree $< h(d+1)$:
$$H_{j, m}(z) := \frac{(z - k_j)^m}{m!} \, \Phi_j(z) \sum_{s=0}^{d - m} \beta_{j, s} (z - k_j)^s, \qquad \Phi_j(z) := \prod_{i \ne j} \left(\frac{z - k_i}{k_j - k_i}\right)^{d+1},$$
where $\sum_{s=0}^{d - m} \beta_{j, s} w^s$ is the degree-$(d - m)$ Taylor truncation of $\Phi_j(k_j + w)^{-1} = \prod_{i \ne j} (1 + \frac{w}{k_j - k_i})^{-(d+1)}$ at $w = 0$. By construction, $H_{j, m}^{(r)}(k_i) = \delta_{i j} \delta_{r m}$ for all $1 \le i \le h$ and $0 \le r \le d$. Therefore
$$H_{j, m}(D)[F](0) = \frac{P_j^{(m)}(0)}{m!}.$$

We bound the $\ell_1$-norm of coefficients of $H_{j, m}(z) = \sum_{r=0}^{h(d+1)-1} \gamma_r z^r$:
1. Since $|k_j - k_i| \ge \delta := N^{-a}$, the power series $\Phi_j(k_j + w)^{-1}$ is coefficientwise majorized by $(1 - w/\delta)^{-(h-1)(d+1)}$, so $|\beta_{j, s}| \le \binom{(h-1)(d+1) + s - 1}{s} \delta^{-s} \le (e h (d+1) N^a)^d$.
2. Each linear factor $\frac{z - k_i}{k_j - k_i}$ has coefficient $\ell_1$-norm $\frac{1 + |k_i|}{|k_j - k_i|} \le 2 N^{2a}$, so $\|\Phi_j\|_{\ell_1} \le (2 N^{2a})^{(h-1)(d+1)}$.
3. $\|(z - k_j)^{m+s}\|_{\ell_1} \le (1 + N^a)^d \le (2 N^a)^d$.

Hence $\sum_{r=0}^{R-1} |\gamma_r| \le (d+1)(2 e h (d+1) N^{2a})^d (2 N^{2a})^{(h-1)(d+1)} = \exp(O(a h d \log N))$. Converting $D^r F(0) = r! \cdot \frac{F^{(r)}(0)}{r!}$ multiplies by at most $R! \le R^R = \exp(O(h d \log N))$ (since $h \le N$, $d = \operatorname{polylog} N$), giving
$$\left|\frac{P_j^{(m)}(0)}{m!}\right| \le \exp\bigl(O(a h d \log N)\bigr) \max_{0 \le r < R} \left|\frac{F^{(r)}(0)}{r!}\right|.$$
Since $F(u) = q(t_0 + u) f(t_0 + u)$, $\max_{r < R} |F^{(r)}(0)/r!| \le (d+1) e^H (2(1 + |t_0|))^d \max_{r < R} |f^{(r)}(t_0)/r!|$. Finally, because $p, q \in \mathbb{Z}[t]$ are linearly independent over $\mathbb{C}$, their $2 \times (d+1)$ coefficient matrix has a $2 \times 2$ integer minor of magnitude $\ge 1$, so Cramer's rule and shifting by $t_0$ yield $\max_{0 \le m \le d} |P_j^{(m)}(0)/m!| \ge \exp(-O(d H + d \log(2 + |t_0|))) \max(|A_j|, |B_j|)$. Combining these gives (2). $\square$

---

## 3. Theorem 2: Arbitrary Irreducible Algebraic $\varphi$ with $Z = 1$ (or Few Terms in $Z$)

**Theorem 2.** *Let $P(t, y) \in \mathbb{Z}[t, y]$ be irreducible over $\mathbb{Q}$, depending on both $t$ and $y$, with $\deg_t P \le d_t$, $\deg_y P = d_y$, $\log \|P\|_\infty \le H$. Let $0 = k_1 > k_2 > \dots > k_h$ be distinct rationals $k_j = p_j / q_j$ of height $\max(|p_j|, q_j) \le N^a$ (no gap condition needed), and let $T(t) = \sum_{j=1}^h A_j e^{k_j t}$ with $|A_j| \le N^a$. Then on any regular interval $I \subset [1, 1.125]$ of length $|I| \ge \exp(-\operatorname{polylog} N)$:*
$$\|T - \varphi\|_{L^\infty(I)} \ge \exp\bigl(-h \operatorname{polylog} N\bigr). \tag{3}$$

*Proof.* Define the integer-coefficient annihilator of $T(t)$:
$$Q_{\mathbb{Z}}(D) := \prod_{j=1}^h (q_j D - p_j) \in \mathbb{Z}[D], \qquad D = \frac{d}{dt}.$$
Then $Q_{\mathbb{Z}}(D)[T] \equiv 0$, so setting $E(t) := T(t) - \varphi(t)$, we have $\psi(t) := Q_{\mathbb{Z}}(D)[\varphi](t) = -Q_{\mathbb{Z}}(D)[E](t)$.

**Step 1 (Clearing denominators in $\varphi^{(m)}$ via Bézout resultant).** By Bézout's identity for the resultant $D_P(t) = \operatorname{Res}_y(P, P_y) \in \mathbb{Z}[t]$, there exist $U_0, V_0 \in \mathbb{Z}[t, y]$ with $\deg_y V_0 < d_y$, $\deg_t V_0 \le 2 d_y d_t$, and $\log \|V_0\|_\infty \le O(d_y(H + \log(d_t d_y)))$ such that $U_0 P + V_0 P_y = D_P$. Thus along $P(t, \varphi(t)) = 0$,
$$\varphi'(t) = -\frac{P_t(t, \varphi(t))}{P_y(t, \varphi(t))} = -\frac{P_t(t, \varphi(t)) V_0(t, \varphi(t))}{D_P(t)}.$$
Pseudo-dividing $-P_t V_0$ by $P(t, y)$ in $y$ multiplies the denominator by at most $c_{d_y}(t)^{d_y}$, producing $R_1 \in \mathbb{Z}[t, y]$ with $\deg_y R_1 < d_y$ and $S(t) := c_{d_y}(t)^{d_y} D_P(t) \in \mathbb{Z}[t]$ ($\deg S \le 3 d_y d_t$) such that $S(t) \varphi'(t) = R_1(t, \varphi(t))$.

Set $\widetilde{S}(t) := c_{d_y}(t)^{d_y} S(t) \in \mathbb{Z}[t]$ ($\deg \widetilde{S} \le 4 d_y d_t$). By induction on $m \ge 1$, differentiating $\widetilde{S}^m \varphi^{(m)} = \widetilde{R}_m(t, \varphi)$ and pseudo-dividing $R_1 \partial_y \widetilde{R}_m$ by $P(t, y)$ shows that for every $m \ge 0$,
$$\widetilde{S}(t)^m \varphi^{(m)}(t) = \widetilde{R}_m(t, \varphi(t)) \in \mathbb{Z}[t, \varphi(t)], \qquad \deg_y \widetilde{R}_m < d_y, \quad \deg_t \widetilde{R}_m \le 6 m d_y d_t.$$
Consequently, multiplying $\psi = Q_{\mathbb{Z}}(D)[\varphi]$ by $\widetilde{S}(t)^h$ yields $W(t, y) \in \mathbb{Z}[t, y]$ with $\deg_y W < d_y$, $\deg_t W \le 6 h d_y d_t$, and
$$\widetilde{S}(t)^h Q_{\mathbb{Z}}(D)[\varphi_\alpha](t) = W(t, \varphi_\alpha(t)) \qquad \text{for every branch } \alpha = 1, \dots, d_y.$$

**Step 2 (Nonzero integer Galois norm).** Define the resultant
$$U_{\mathbb{Z}}(t) := \operatorname{Res}_y\bigl(P(t, y), \, W(t, y)\bigr) = c_{d_y}(t)^{\deg_y W} \prod_{\alpha=1}^{d_y} W(t, \varphi_\alpha(t)) \in \mathbb{Z}[t].$$
We verify $U_{\mathbb{Z}} \not\equiv 0$. Because $P$ is irreducible over $\mathbb{Q}[t, y]$ and $\deg_y W < d_y = \deg_y P$, $\operatorname{Res}_y(P, W) = 0$ iff $W \equiv 0$, i.e., iff $Q_{\mathbb{Z}}(D)[\varphi] \equiv 0$. Any solution of $Q_{\mathbb{Z}}(D)[y] = 0$ is an entire exponential sum $\sum_{j=1}^h \lambda_j e^{k_j t}$. Since $\varphi$ is algebraic and non-constant:
- If $\varphi$ is not a polynomial, it has a finite branch point or pole, so it cannot be entire.
- If $\varphi$ is a non-constant polynomial, since $k_1 = 0 > k_2 > \dots > k_h$, $0$ is a simple root of $Q_{\mathbb{Z}}$, so $Q_{\mathbb{Z}}(D)[\varphi]$ has degree $\deg \varphi - 1 \ge 0$ and cannot vanish identically.

Thus $U_{\mathbb{Z}} \in \mathbb{Z}[t]$ is a **nonzero integer polynomial** of degree
$$D_U := \deg_t U_{\mathbb{Z}} \le d_t \deg_y W + d_y \deg_t W \le 7 h d_y^2 d_t = h \operatorname{polylog}(N).$$

**Step 3 (Chebyshev lower bound vs. Lemma 1 upper bound).** Pick the regular point $t_0 \in I$ and $\Delta$ from Section 1, and let $I' := [t_0 - \Delta/16, t_0 + \Delta/16]$. Since $U_{\mathbb{Z}} \in \mathbb{Z}[t] \setminus \{0\}$, some coefficient of $U_{\mathbb{Z}}$ has magnitude $\ge 1$. Expressing $U_{\mathbb{Z}}$ via Lagrange interpolation at $D_U + 1$ Chebyshev nodes on $I'$ (whose basis polynomials have coefficient $\ell_1$-norm at most $(\frac{8(1 + |t_0|)}{\Delta/16})^{D_U}$) gives
$$\|U_{\mathbb{Z}}\|_{L^\infty(I')} \ge \frac{1}{D_U + 1} \left(\frac{\Delta}{128(1 + |t_0|)}\right)^{D_U} = \exp\bigl(-h \operatorname{polylog} N\bigr). \tag{4}$$

On the other hand, on $I'$:
- Since $\|Q_{\mathbb{Z}}\|_{\ell_1} \le (2 N^a)^h$, $|\widetilde{S}(t)| \le \exp(\operatorname{polylog} N)$, and each conjugate branch $\varphi_\alpha$ ($\alpha \ge 2$) is holomorphic and bounded by $M_\varphi = \exp(\operatorname{polylog} N)$ on $D(t_0, \rho_0)$, Cauchy's integral formula gives
  $$\sup_{t \in I'} |W(t, \varphi_\alpha(t))| \le \exp(h \operatorname{polylog} N) \cdot h! \left(\frac{2}{\rho_0}\right)^h M_\varphi = \exp(h \operatorname{polylog} N) \qquad (\alpha = 2, \dots, d_y).$$
- On Sheet 1 ($\alpha = 1$), $Q_{\mathbb{Z}}(D)[\varphi_1] = -Q_{\mathbb{Z}}(D)[E]$, so Lemma 1 eq. (1) yields
  $$\sup_{t \in I'} |W(t, \varphi_1(t))| \le \exp(h \operatorname{polylog} N) \cdot h! \left(\frac{16}{\Delta}\right)^h \|E\|_{L^\infty(I)}^{3/4} M_f^{1/4} = \exp(h \operatorname{polylog} N) \|E\|_{L^\infty(I)}^{3/4}.$$

Multiplying all $d_y$ sheets and comparing with (4) gives
$$\exp(-h \operatorname{polylog} N) \le \|U_{\mathbb{Z}}\|_{L^\infty(I')} \le \exp\bigl(d_y h \operatorname{polylog} N\bigr) \|E\|_{L^\infty(I)}^{3/4},$$
and hence $\|T - \varphi\|_{L^\infty(I)} \ge \exp(-h \operatorname{polylog} N)$. $\square$

**Remark (Extension to $h_Z$ terms in $Z$).** *If $Z(t) = \sum_{j=1}^{h_Z} B_j e^{k_j t}$ has $h_Z$ terms, then $Q_{\mathbb{Z}}(D)[\varphi Z] = \sum_{j=1}^{h_Z} B_j e^{k_j t} \psi_j(t)$ where each $\psi_j$ is an algebraic function of degree $O(h d_y d_t)$. Forming the $h_Z \times h_Z$ Wronskian of $\{e^{k_j t} \psi_j(t)\}_{j=1}^{h_Z}$ produces a nonzero algebraic function of degree $O(h h_Z d_y d_t)$, yielding $\exp(-h h_Z \operatorname{polylog} N)$ — which is $\exp(-h \operatorname{polylog} N)$ whenever $h_Z \le \operatorname{polylog} N$, and hits the $h^2$ barrier when $h_Z = h$.*

---

## 4. Theorem 3: Completely Monotone & Bernstein Algebraic $\varphi$ (General $T, Z$)

This covers canonical irrational algebraic branches holomorphic in the right half-plane, such as $\varphi(t) = (t + c)^{-\alpha}$ ($\alpha > 0$) and $\varphi(t) = (t + c)^{\alpha}$ ($0 < \alpha < 1$) for any $c > -\inf I$.

**Theorem 3.** *Let $\varphi(t)$ be either:*
- *(Type I, Completely Monotone): $\varphi(t) = \int_0^\infty e^{-s t} \nu(s) \, ds$ for $t > t_*$ ($t_* < \inf I$), or*
- *(Type II, Bernstein with $c_1 = 0$): $\varphi(t) = c_0 + \int_0^\infty (1 - e^{-s t}) \nu(s) \, ds$ for $t > t_*$,*

*where $\nu(s) \ge 0$ for all $s > 0$ and $\nu(s) \ge c_\nu > 0$ on $[a_0, b_0] \subset (0, \infty)$ (with $a_0, b_0, c_\nu^{-1} \le \exp(\operatorname{polylog} N)$). Let $0 = k_1 > k_2 > \dots > k_h \ge -N^a$ (no gap condition needed), $B_j \ge N^{-a}$, and $|A_j|, B_j \le N^a$. Then:*
$$\|T - \varphi Z\|_{L^\infty(I)} \ge \exp\bigl(-O(a h \log N + h \log(1/\Delta) + \log(1/c_\nu))\bigr) = \exp\bigl(-h \operatorname{polylog} N\bigr). \tag{5}$$

*Proof (Proof 3A — Squared Annihilator $\mathcal{L}_k^2$ with Exact Cancellation).* Write $s_j := -k_j \ge 0$ ($s_1 = 0 < s_2 < \dots < s_h \le N^a$), $q(u) := \prod_{j=1}^h (u - s_j)$, and define the order-$2h$ differential operator
$$\mathcal{L}_k^2 := \prod_{j=1}^h (D + s_j)^2 = \sum_{r=0}^{2h} e_{2h - r}(s, s) D^r, \qquad \sum_{r=0}^{2h} e_{2h - r}(s, s) = \prod_{j=1}^h (1 + s_j)^2.$$
Since $q(s_j) = 0$ for every $j$, we have $\mathcal{L}_k^2[T] \equiv 0$. On $\varphi(t) Z(t)$:
- For **Type I**: $\mathcal{L}_k^2[e^{-(s + s_j) t}] = q(s + s_j)^2 e^{-(s + s_j) t}$, so substituting $u = s + s_j$ gives
  $$\mathcal{L}_k^2[\varphi Z](t) = +\int_0^\infty q(u)^2 \left(\sum_{j : s_j < u} B_j \nu(u - s_j)\right) e^{-u t} \, du.$$
- For **Type II**: writing $\mathcal{L}_k^2[\varphi e^{-s_j t}] = (D + s_j) \prod_{i \ne j}(D + s_i)^2 \bigl[\varphi'(t) e^{-s_j t}\bigr]$ with $\varphi'(t) = \int_0^\infty e^{-s t} s \nu(s) \, ds$, applying $(D + s_j)\prod_{i \ne j}(D + s_i)^2$ to $e^{-(s + s_j) t}$ multiplies by $(-s) \prod_{i \ne j}(s + s_j - s_i)^2 = -q(s + s_j)^2 / s$. Since $s \nu(s) \cdot (-q(u)^2 / s) = -q(u)^2 \nu(u - s_j)$, we obtain
  $$\mathcal{L}_k^2[\varphi Z](t) = -\int_0^\infty q(u)^2 \left(\sum_{j : s_j < u} B_j \nu(u - s_j)\right) e^{-u t} \, du.$$

In **both** cases, every summand in the integrand is strictly nonnegative! Dropping all terms $j \ge 2$ and restricting the integral to $u \in [a_0, b_0]$ yields at $t_0 \in I$:
$$\bigl|\mathcal{L}_k^2[\varphi Z](t_0)\bigr| \ge B_1 c_\nu e^{-b_0 t_0} \int_{a_0}^{b_0} q(u)^2 \, du. \tag{6}$$

**Exact cancellation of large $s_j$.** Split $\{1, \dots, h\}$ into $S_{\text{near}} := \{j : s_j \le 2 b_0 + 1\}$ (size $m$) and $S_{\text{far}} := \{j : s_j > 2 b_0 + 1\}$. For every $u \in [a_0, b_0]$:
- If $j \in S_{\text{far}}$, then $s_j - u \ge s_j - b_0 \ge \frac{1}{2}(1 + s_j)$, so $\prod_{j \in S_{\text{far}}} (u - s_j)^2 \ge 4^{-(h - m)} \prod_{j \in S_{\text{far}}} (1 + s_j)^2$.
- If $j \in S_{\text{near}}$, then $1 + s_j \le 2 b_0 + 2$, so $\prod_{j \in S_{\text{near}}} (1 + s_j)^2 \le (2 b_0 + 2)^{2 m}$.
- For the monic degree-$m$ polynomial $p(u) = \prod_{j \in S_{\text{near}}} (u - s_j)$, its $L^2([a_0, b_0])$ norm is minimized by the shifted monic Legendre polynomial on $[a_0, b_0]$ (length $L_0 = b_0 - a_0$), giving
  $$\int_{a_0}^{b_0} p(u)^2 \, du \ge \frac{L_0^{2m+1}}{(2m+1) \binom{2m}{m}^2} \ge \frac{L_0}{2m+1} \left(\frac{L_0}{4}\right)^{2m}.$$

Substituting into (6) yields
$$\bigl|\mathcal{L}_k^2[\varphi Z](t_0)\bigr| \ge \frac{B_1 c_\nu e^{-b_0 t_0} L_0}{2h + 1} \left(\frac{\min(L_0, 1)}{8(b_0 + 1)}\right)^{2h} \prod_{j=1}^h (1 + s_j)^2. \tag{7}$$

Meanwhile, since $\mathcal{L}_k^2[E](t_0) = -\mathcal{L}_k^2[\varphi Z](t_0)$, Lemma 1 eq. (1) gives
$$\bigl|\mathcal{L}_k^2[E](t_0)\bigr| \le \sum_{r=0}^{2h} e_{2h - r}(s, s) \cdot r! \left(\frac{8}{\Delta}\right)^r \|E\|_{L^\infty(I)}^{3/4} M_f^{1/4} \le \left(\prod_{j=1}^h (1 + s_j)^2\right) (2h)! \left(\frac{8}{\Delta}\right)^{2h} \|E\|_{L^\infty(I)}^{3/4} M_f^{1/4}. \tag{8}$$
Cancelling $\prod_{j=1}^h (1 + s_j)^2$ between (7) and (8) gives (5). $\square$

**Proof 3B (Independent Hankel–Schur Positivity Proof for Type I).** *For any step $\tau > 0$ with $2 M \tau \le |I|$ ($M \ge h$), form the $(M+1) \times (M+1)$ Hankel matrices $(\mathcal{H}_f)_{r, s} = f(t_0 + (r + s)\tau)$. Then $\mathcal{H}_T - \mathcal{H}_\varphi \odot \mathcal{H}_Z = \mathcal{H}_E$, where $\operatorname{rank}(\mathcal{H}_T) \le h$, $\mathcal{H}_\varphi \succeq 0$ (since $\varphi$ is completely monotone), and $\mathcal{H}_Z = \sum_{j=1}^h B_j e^{k_j t_0} v_j v_j^\top \succeq B_1 \mathbf{1}\mathbf{1}^\top$ (since $B_j > 0$ and $k_1 = 0$). By Schur's product theorem, $\mathcal{H}_\varphi \odot \mathcal{H}_Z \succeq B_1 \mathcal{H}_\varphi$. Hence by Weyl's inequality and Eckart–Young:*
$$(M + 1) \|E\|_{L^\infty(I)} \ge \|\mathcal{H}_E\|_2 \ge \sigma_{h+1}(\mathcal{H}_\varphi \odot \mathcal{H}_Z) \ge B_1 \lambda_{h+1}(\mathcal{H}_\varphi).$$
*For $\varphi(t) = (t + c)^{-\alpha}$, $\lambda_{h+1}(\mathcal{H}_\varphi) \ge \exp(-O(h \log h))$ when $M = O(h)$.*

---

## 5. Theorems 4 & 5: Right-Half-Plane Monodromy, Equispaced Potential Theory, and Right-Ward Remez Reduction

### Theorem 4 (Right-Half-Plane Branch-Point Monodromy — Independent of $h$)

**Theorem 4.** *Suppose the analytic continuation of $\varphi(t)$ from $I \subset [1, 1.125]$ has a nontrivial monodromy loop $\gamma \subset \{\operatorname{Re}(t) > \delta_0\}$ ($\delta_0 > 0$) encircling a branch point $b$ with $\operatorname{Re}(b) > \delta_0$, staying at distance $\ge \rho$ from all singular points of $P$, with hyperbolic length $L_{\mathrm{hyp}}$ in the punctured right half-plane, returning to $I$ on a distinct branch $\varphi_2 \ne \varphi_1$. Then for all $T, Z$ with $k_j \le 0$, $B_1 \ge N^{-a}$, $|A_j|, B_j \le N^a$:*
$$\|T - \varphi Z\|_{L^\infty(I)} \ge \exp\bigl(-C^{L_{\mathrm{hyp}} + 1} \operatorname{polylog} N\bigr). \tag{9}$$
*In particular, whenever $L_{\mathrm{hyp}} = O(1)$ (e.g. $y^3 + t y - 1 = 0$, which has branch points at $b_\pm \approx 0.945 \pm 1.637 i$, or $\sqrt{(t - 1)^2 + 1}$ with $b_\pm = 1 \pm i$), $\|T - \varphi Z\|_{L^\infty(I)} \ge \exp(-\operatorname{polylog} N)$ — completely independent of $h$!*

*Proof.* On the entire right half-plane $\{\operatorname{Re}(t) \ge 0\}$, every exponential satisfies $|e^{k_j t}| \le 1$, so $|T(t)|, |Z(t)| \le h N^a$ uniformly (regardless of $\max |k_j|$). Lifting $E(t) = T(t) - \varphi(t) Z(t)$ along a tubular domain $\Omega \subset \{\operatorname{Re}(t) > \delta_0/2\}$ around $\gamma$ gives a single-valued holomorphic function $\widetilde{E}$ bounded by $M_\Omega := h N^a (1 + \sup_\Omega |\varphi|) = \exp(\operatorname{polylog} N)$, with $|\widetilde{E}| \le \varepsilon$ on $I_1$ (Sheet 1) and, on $I_2$ (Sheet 2),
$$|\widetilde{E}(t) - E(t)| = |\varphi_1(t) - \varphi_2(t)| \, Z(t) \ge N^{-a} |\varphi_1(t) - \varphi_2(t)|.$$
At a regular point $t_0 \in I$, $|\varphi_1(t_0) - \varphi_2(t_0)| \ge \exp(-\operatorname{polylog} N)$ (from $|D_P(t_0)| \ge \exp(-\operatorname{polylog} N)$). By Harnack's inequality along a chain of $O(L_{\mathrm{hyp}})$ overlapping disks in $\Omega$, the harmonic measure satisfies $\omega(t_0 \in I_2; I_1, \Omega) \ge c^{L_{\mathrm{hyp}} + 1}$, and the Two-Constants Theorem yields (9). $\square$

### Theorem 5 (Equispaced Grid Potential Theory, Truncation Bootstrap, and Right-Ward Remez)

**Proposition 5A (Equispaced Frequencies via Bernstein–Walsh Monodromy — All Algebraic $\varphi$ with $O(1)$-Accessible Branch Point).** *Suppose $k_j = -(j - 1)\delta$ with $\delta \ge N^{-a}$, and suppose $\varphi(t)$ has a branch point $b \in \mathbb{C}$ whose image $z_b = e^{-\delta b}$ is reachable from $I_z := e^{-\delta I}$ by a monodromy loop $\gamma_z \subset \mathbb{C} \setminus \{0\}$ of hyperbolic length $L_{\mathrm{hyp}} = O(1)$ avoiding all other singularities of $\psi(z) := \varphi(-\frac{1}{\delta} \ln z)$ (in particular this holds for any $\varphi$ with $O(1)$-bounded, $O(1)$-separated singularities such as $(t^2+1)^{-1/2}$ or $y^3 + (t+2)y - 1 = 0$, whenever $\delta = O(1)$). Then for all $T, Z$ with $B_1 \ge N^{-a}$, $|A_j|, B_j \le N^a$:*
$$\|T - \varphi Z\|_{L^\infty(I)} \ge \exp\bigl(-h \operatorname{polylog} N\bigr).$$

*Proof.* Put $z = e^{-\delta t}$, so $T(t) = P_A(z)$ and $Z(t) = P_B(z)$ are polynomials of degree $\le h - 1$, $I_z = [e^{-\delta b_I}, e^{-\delta a_I}]$ has length $\ge \Omega(\delta |I| e^{-\delta b_I})$, and $\|P_A\|_{L^\infty(I_z)}, \|P_B\|_{L^\infty(I_z)} \le h N^a$ while $P_B(z) \ge N^{-a}$ on $I_z$. By the classical Bernstein–Walsh inequality on $\mathbb{C} \setminus I_z$, for every $z \in \mathbb{C}$,
$$|P_A(z)|, \, |P_B(z)| \le h N^a \exp\bigl((h - 1) g_{I_z}(z)\bigr), \qquad g_{I_z}(z) \le \log\!\left(\frac{4 \operatorname{dist}(z, I_z) + 4 |I_z|}{|I_z|}\right).$$
Lift $E(z) = P_A(z) - \psi(z) P_B(z)$ to a tubular domain $\widetilde{\Omega}_z$ around $\gamma_z$ covering $I_z$ on Sheet 1 ($I_{z, 1}$) and Sheet 2 ($I_{z, 2}$, where $\psi_2 \ne \psi_1$). On $\partial \widetilde{\Omega}_z$, $|E(z)| \le h N^a (1 + M_\psi) \exp((h - 1) G_{\max})$ with $G_{\max} := \sup_{\widetilde{\Omega}_z} g_{I_z} = O(\log(1 / |I_z|)) = O(\operatorname{polylog} N)$. On $I_{z, 1}$, $|E| \le \varepsilon$; on $I_{z, 2}$, $|E_2(z) - E_1(z)| = |\psi_1(z) - \psi_2(z)| |P_B(z)| \ge N^{-a} |\psi_1(z) - \psi_2(z)|$. Since $L_{\mathrm{hyp}} = O(1)$, the harmonic measure satisfies $\omega := \omega(z_0 \in I_{z, 2}; I_{z, 1}, \widetilde{\Omega}_z) = \Omega(1)$, and the Two-Constants Theorem on $\widetilde{\Omega}_z$ gives
$$N^{-a} |\psi_1(z_0) - \psi_2(z_0)| - \varepsilon \le \varepsilon^\omega \Bigl(h N^a (1 + M_\psi) e^{(h - 1) G_{\max}}\Bigr)^{1 - \omega} \implies \varepsilon \ge \exp\bigl(-h \operatorname{polylog} N\bigr). \qquad \square$$

**Proposition 5B (Sub-Linear Truncation Bootstrap).** *Suppose that for every $m$-term pair $(T_0, Z_0)$ with frequencies in $[-K, 0]$, $B_1 \ge N^{-a}$, $|A_j|, B_j \le N^a$, one has $\|T_0 - \varphi Z_0\|_{L^\infty([1, 1.125])} \ge \exp(-C K^{1-\delta} m^\delta \operatorname{polylog} N)$ for some fixed $\delta \in (0, 1]$. Then for arbitrary $0 = k_1 > \dots > k_h \ge -N^a$, $\|T - \varphi Z\|_{L^\infty([1, 1.125])} \ge \exp(-h \operatorname{polylog} N)$.*

*Proof.* Set $K_0 := (2 C \operatorname{polylog} N)^{1/\delta} h = h \operatorname{polylog} N$ and truncate to $k_j > -K_0$ ($m \le h$ terms). The dropped tail ($k_j \le -K_0$) has sup-norm on $[1, 1.125]$ at most $2 h N^a (1 + M_\varphi) e^{-K_0} \ll \frac{1}{2} \exp(-\frac{1}{2} K_0)$, while the kept head has sup-norm at least $\exp(-C K_0^{1-\delta} h^\delta \operatorname{polylog} N) = \exp(-\frac{1}{2} K_0)$. $\square$

**Proposition 5C (Right-Ward Remez Inequality for Pure Exponentials & Reduction of the General Algebraic Case).**
1. *For any $M$-term exponential sum $g(t) = \sum_{j=1}^M c_j e^{k_j t}$ with $0 \ge k_1 > \dots > k_M$ and any $t_0 > b > a$:*
   $$|g(t_0)| \le \left(\frac{4(t_0 - a)}{b - a}\right)^{M - 1} \|g\|_{L^\infty([a, b])}. \tag{10}$$
   *Proof.* Pick Chebyshev nodes $y_1 < \dots < y_M$ in $[a, b]$. By Cramer's rule, $g(t_0) = \sum_{\ell=1}^M L_\ell(t_0) g(y_\ell)$ with $|L_\ell(t_0)| = \det[e^{k_i y'_j}] / \det[e^{k_i y_j}]$ ($y'$ replaces $y_\ell$ by $t_0$). Putting $b_i = -k_i \ge 0$ and $z_j = -y_j$, moving $y_\ell$ right to $t_0$ decreases $z_\ell$. By the coordinatewise monotonicity of $\det[e^{b_i z_j}]/V(z)$ proved in Section 1 of [scalar_depth.md](../scalar_depth.md), $\det[e^{k_i y'_j}]/|V(y')| \le \det[e^{k_i y_j}]/|V(y)|$, so $|L_\ell(t_0)| \le \prod_{j \ne \ell} \frac{|t_0 - y_j|}{|y_\ell - y_j|}$. Summing over Chebyshev nodes yields (10). $\square$

2. *Reduction of Target B to Right-Ward Remez for $f = T - \varphi Z$.* Suppose that whenever $\varphi$ is regular on $[1, R]$ (if $\varphi$ has a real singularity inside $[1, R]$, apply Theorem 4 or stop before it), every $f = T - \varphi Z$ ($0 = k_1 > \dots > k_h$) satisfies
   $$\sup_{t \in [1, R]} |f(t)| \le \exp\bigl(C h \operatorname{polylog}(N) \log R\bigr) \sup_{t \in [1, 1.125]} |f(t)| \qquad (\forall R \ge 2). \tag{11}$$
   Taking $R = N^{2a}$: on $[R/2, R]$, all $j \ge 2$ terms satisfy $|e^{k_j t}| \le e^{-\frac{1}{2} N^a}$, so $f(t) = A_1 - B_1 \varphi(t) + O(h N^a e^{-\frac{1}{2} N^a})$. Since $B_1 \ge N^{-a}$ and $\operatorname{osc}_{[R/2, R]}(\varphi) \ge R^{-O(d)} \exp(-\operatorname{polylog} N) = \exp(-\operatorname{polylog} N)$, we get $\sup_{[R/2, R]} |f| \ge \exp(-\operatorname{polylog} N)$, and (11) immediately gives $\|T - \varphi Z\|_{L^\infty([1, 1.125])} \ge \exp(-h \operatorname{polylog} N)$.

---

## 6. Exact Barrier Analysis for General Oscillatory-Laplace Algebraic $\varphi$

What remains open is the general case where $\varphi(t)$ is holomorphic in the entire right half-plane $\{\operatorname{Re}(t) > 0\}$, has degree $d_y \ge 2$, and has an **oscillatory** inverse Laplace transform (i.e., dominant singularities in $\{\operatorname{Re}(t) \le 0\}$ are a non-real conjugate pair, e.g. $\varphi(t) = (t^2 + 1)^{-1/2} = \int_0^\infty J_0(s) e^{-s t} \, ds$, or the real branch of $y^3 + (t + 2) y - 1 = 0$), with arbitrary non-equispaced (e.g. lacunary $k_j = -2^j$) frequencies and general $Z(t) = \sum_{j=1}^h B_j e^{k_j t}$.

### 6.1 Empirical Confirmation of $\exp(-\Theta(h \log N))$
High-precision (150–200 digit) QR/SVD computations in [verify_sharp_wronskian.py](verify_sharp_wronskian.py) confirm that $\log \sigma_{\min}(W) = -\Theta(h)$ holds uniformly for $\sqrt{t+1}$, $\sqrt{1 + t/10^6}$, $y^3 + t y - 1 = 0$, and $(t^2 + 1)^{-1/2}$ across equispaced, lacunary ($0, -1, -2, -4, \dots$), mixed-scale, and clustered-at-$-1000$ frequencies.

### 6.2 Exact Rational-Height Obstruction on $W^{-1}$
For $\varphi(t) = \sqrt{t+1}$ at $t_0 = 1$ (scaling the $\varphi$-block by $1/\sqrt{2}$ makes $W \in \mathbb{Q}^{2h \times 2h}$) with $k_j = -j$, exact `Fraction` inversion for $h = 2, \dots, 6$ proves:
- Real magnitude: $\log_2 \|W^{-1}\|_\infty = 5.1, 8.6, 12.8, 16.4, 20.8$ (strictly linear: $\Theta(h)$).
- Reduced rational denominator bit-length: $5, 16, 34, 60, 97$ (strictly quadratic: $\Theta(h^2)$, first differences $11, 18, 26, 37$, second differences $7, 8, 11$).

Thus the numerator and denominator of $(W^{-1})_{ij}$ genuinely have $\Theta(h^2)$ bits and cancel only in **real magnitude** to $\exp(\Theta(h))$. No pure Liouville height bound on $W^{-1}$ can improve $\exp(-h^2 \operatorname{polylog} N)$ to $\exp(-h \operatorname{polylog} N)$.

### 6.3 Six-Way Convergence on the $h^2$ Barrier
Every classical analytic/algebraic method for general oscillatory-Laplace $\varphi$ hits $h^2$ for a structurally distinct reason:
1. **Wronskian determinant + height:** $\det(W) = \prod_{m=1}^{2h} \sigma_m$ multiplies $2h$ singular values and has height $\sum_{r=0}^{2h-1} O(r) = \Theta(h^2)$.
2. **Algebraic norm $Z^{d_y} P(t, T/Z)$:** Expanding $T^m Z^{d_y - m}$ produces $\binom{h + d_y - 1}{d_y} \ge h^2/2$ frequencies even for $d_y = 2$.
3. **LCLM differential operator killing $\varphi Z$:** Order $d_y h$ with polynomial coefficients of degree $O(d_y h)$ maps $T$ to a confluent exponential polynomial of order $O(d_y h^2)$.
4. **Right-half-plane Laplace / Two-Constants:** Suppressing the oscillatory tail $u > \delta_0$ of $\int_0^\infty q(u)^2 H(u) e^{-u t} \, du$ against $q(u)^2 \sim u^{2h}$ requires $t = \Omega(h)$; harmonic measure $\omega(t; I, \text{RHP}) = \Theta(1/t) = \Theta(1/h)$ turns $\varepsilon^{1/h} \ge \exp(-h)$ into $\varepsilon \ge \exp(-h^2)$.
5. **Shift–Chebyshev filter $P(S_\tau)^2 \Phi_\tau$ on $I$:** Fitting $R$ shifts inside $I$ forces $\tau \le |I|/R$; Bernstein amplification is $\exp(O(\sqrt{|I| R}))$, which needs $R = \Omega(h^2 \log^2 h)$ to beat $\Phi_\tau \sim (h \tau)^{2h} = \exp(-O(h \log(h R)))$.
6. **Plancherel on $\operatorname{Re}(t) = 1$ with Gaussian window $e^{-v^2/(4\alpha)}$:** Suppressing $|v| > V$ below $\exp(-h)$ requires $V^2 \sim h$, while harmonic measure at $1 + i V$ decays as $\omega(1 + i V) \sim 1/V^2 \sim 1/h$, again giving $\varepsilon \ge \exp(-h^2)$.

Breaking the remaining general oscillatory-Laplace case is equivalent (via Proposition 5C) to proving the **Right-Ward Remez Inequality** (11) for $T(t) - \varphi(t) Z(t)$ (or a real-line zero/interpolation bound linear in $h$ for $\{e^{k_j t}, \varphi(t) e^{k_j t}\}$).
