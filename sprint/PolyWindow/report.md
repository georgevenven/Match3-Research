# Varying Rational Cuts and Exponential-Polynomial Sums on Arbitrary Key Grids

**Verdict: PROVED (and sharpened).** The extension of [sprint/window.md](../window.md) to varying rational cuts $p(t)/q(t)$ with integer-polynomial numerator and denominator of polylogarithmic degree and logarithmic height—and more generally to unknown exponential-polynomial sums $\sum_i C_i(t) e^{-Q j_i t}$ on a dyadic scale $Q$—holds with the same $N^{6/7}$ exponent up to polylogarithmic factors. Moreover, decoupling the head-anchor rank $m$ from the jet order $h$ and balancing parameters sharpens the bound to polynomial degrees and logarithmic heights up to $N^{1/2-o(1)}$, with an absolute logarithmic exponent independent of both depth and the height constant $a$.

---

## Main Theorems

Use the Boolean Match3 problem at $M = N^4$ on distinct inputs, the numerical assumptions of [sprint/uniform_grid.md](../uniform_grid.md) with fixed height constant $a \ge 1$ ($U \le N^a$, rational queries of height $\le N^a$, weights $a_i > 0$ and $a_i v_i$ sharing a common denominator $\le N^a$ with numerators $\le N^a$ after common rescaling), and either version of the final layer (with one-target communication cost $C$, or $C = 0$ if all layers are included in the sum). Put $\ell := \ln(2N)$.

### Theorem 1 (Varying Rational Cuts)

Suppose that in each scalar read $\lambda$, for each query sign and each dyadic scale $Q = 2^e$ ($|q| = Q t$, $t \in [1, 2]$), there is a public list of at most $J_\lambda \ge 1$ varying rational cuts $p(t)/q(t)$, where $p, q \in \mathbb{Z}[t]$ have degree at most $d_\lambda \ge 0$ and integer coefficients of magnitude at most $e^{H_\lambda}$ ($H_\lambda \ge 0$), with the receiver free to use any of their ternary comparisons wherever $q(t) \ne 0$. Lists may vary by layer, head, coordinate, sign, dyadic scale, and public coins. Set
$$S_\lambda := 1 + d_\lambda + \frac{H_\lambda + \ell}{\ln \max(3, \ell)}.$$
Then success probability at least $2/3$ at one designated row on every distinct input requires
$$C + O_a(\ell^7) \sum_{\lambda} J_\lambda \, N^{6/7} S_\lambda^{2/7} \ \ge\ \Omega(N). \tag{1}$$
In particular:
1. If cuts are given globally in the raw query $q$ as $p_0(q)/q_0(q)$ with $\deg p_0, \deg q_0 \le d_\lambda$ and logarithmic height $\le H_{0,\lambda}$, then substituting $q = \pm Q t$ and clearing powers of $2$ produces $p(t)/q(t)$ of degree $\le d_\lambda$ and height $H_\lambda \le H_{0,\lambda} + (a+1) d_\lambda \ell$, giving $S_\lambda = O_a\!\big(1 + (d_\lambda \ell + H_{0,\lambda})/\ln\max(3,\ell)\big)$.
2. Whenever $d_\lambda, H_\lambda = \log^{O_a(1)}(2N)$, (1) reduces to
   $$C + N^{6/7} \log^{O_a(1)}(2N) \sum_\lambda J_\lambda \ \ge\ \Omega(N),$$
   matching [sprint/window.md](../window.md) with no dependence of constants on depth.
3. For a single read ($J_\lambda = 1$), the bound remains nontrivial ($o(N)$) even for **polynomial** degree and logarithmic height up to $d_\lambda, H_\lambda \le N^{1/2 - \epsilon}$.

### Theorem 2 (General Exponential-Polynomial Sign Protocol)

Let $0 \le j_1 < \cdots < j_{s_{\mathrm{tot}}} \le N^a$ ($s_{\mathrm{tot}} \le 2N$) be public distinct integers, $Q = 2^e$ a public power of two with $N^{-a_1} \le Q \le N^{a_1}$, and $t_1, \dots, t_p \in [1, 2]$ ($p \le 2N$) public distinct query nodes separated by at least $\delta = N^{-a_2}$. Suppose Alice and Bob hold inputs from public universes of size at most $2^N$ determining additive integer polynomials $C_{i,\mathrm{Alice}}(t), C_{i,\mathrm{Bob}}(t) \in \mathbb{Z}[t]$ of degree $\le d$ and coefficients of magnitude $\le e^{\Lambda}$ ($\Lambda \ge \ell$), with $C_i = C_{i,\mathrm{Alice}} + C_{i,\mathrm{Bob}}$ exchangeable at cost $\beta \ge \ell$ bits per index $i$ (so $\beta = O((d+1)(\Lambda+1))$ in full generality, and $\beta = O_a(\ell)$ for varying rational cuts $C_i = B_i q - A_i p$). Set
$$s := \left\lceil \frac{\Lambda + 2\ell}{\ln\max(3,\ell)} \right\rceil + 1, \qquad S := s + d + 1.$$
Then for any prescribed constant $C_{\mathrm{err}} \ge 1$, there is a public-coin two-party protocol computing the **exact ternary signs** of
$$F(t) = \sum_{i=1}^{s_{\mathrm{tot}}} C_i(t) e^{-Q j_i t}$$
at all $p$ nodes with error probability at most $N^{-C_{\mathrm{err}}}$ using at most
$$\min\!\left( O_a(N \ell^2),\; O_a\!\left(N^{6/7} S^{2/7} \beta^{3/7} \ell^2 (\ln\ell)^{-2/7}\right) \right) \tag{2}$$
bits whenever $S^2 \beta^3 \le N / \ell^{C_*}$ (for an absolute constant $C_* \le 25$), and at most $O_a\!\left(N^{6/7} S^{2/7} \beta^{3/7} \ell^6\right)$ bits unconditionally.

---

## Summary of Hidden Issues Identified and Resolved

Extending [sprint/window.md](../window.md) from constant coefficients $c_i \in \mathbb{Z}$ to polynomial coefficients $C_i(t) \in \mathbb{Z}[t]$ introduces eight concrete subtleties that break a naive adaptation:

1. **Polynomial near-roots under differential shift (head anchor elimination).** Applying only $\mathcal{L}_i = \prod_{j < H, j \ne i} (\partial_t - \alpha_j)^{d+1}$ to $D_i(t) e^{\alpha_i t}$ yields $\widetilde{D}_i(t) e^{\alpha_i t}$ where $\widetilde{D}_i(t)$ has degree $d_i = \deg D_i$. Even if $D_i$ has no roots in $[1, 2]$, the shift operator $(\alpha_i - \alpha_j + \partial_t)^{d+1}$ can move a root of $\widetilde{D}_i$ directly onto the Rolle point $\xi \in [1, 2]$ (constructed explicitly in `test_3_head_anchor_and_near_roots`).
   - *Primary resolution (exact degree annihilation):* Append $(\partial_t - \alpha_i)^{d_i}$ to form $\widetilde{\mathcal{L}}_i = (\partial_t - \alpha_i)^{d_i} \mathcal{L}_i$. Because constant-coefficient differential operators commute, $(\partial_t - \alpha_i)^{d_i}(D_i(t)e^{\alpha_i t}) = d_i!\, a_{d_i} e^{\alpha_i t}$, reducing the target to a **pure exponential** with nonzero constant prefactor everywhere on $\mathbb{R}$. This eliminates all near-root issues without splitting into subintervals and saves a factor of $d+1$ on $u$.
   - *Secondary resolution (robust $d+1$ separated subintervals):* Partitioning the $u$ sorted nodes into $2d+1$ contiguous blocks and applying Rolle's theorem to the $d+1$ odd blocks yields $d+1$ points $\xi_0 < \cdots < \xi_d$ separated by $\Delta_{\min} \ge N^{-O_a(1)}$, where Lagrange divided differences lower-bound $\max_s |\widetilde{D}_i(\xi_s)|$ from the leading coefficient of $\widetilde{D}_i$. Both methods are proved in Section 4 and verified in tests.
2. **Polynomial growth in the right half-plane (Schwarz's lemma).** Unlike $\sum d_i e^{-\mu_i z}$, $G(z) = \sum D_i(z) e^{-\mu_i z}$ grows like $|z|^d$ as $|z| \to \infty$ in $\Re z > 0$, so Schwarz's lemma fails directly. *Resolution:* Apply Blaschke interpolation and Schwarz's lemma to $H(z) := G(z)/(1+z)^d$, which is bounded by $4N(d+1)e^\Lambda$ on $\Re z > 0$ (since $|1+z| \ge \max(1,|z|)$), then restore $|1+z|^d \le 3^d$ on the strip $\gamma/2 \le \Re z \le 2\gamma$, $|\Im z| \le 2$.
3. **Non-constant powers $z^r$ ($r \ge 1$) in the vertical Gaussian integral.** Differentiating $D_i(z) e^{-\mu_i z}$ leaves polynomial prefactors $P_{i,l}(z) = \sum_{r=0}^d p_{i,l,r} z^r$. *Resolution:* For every $r \ge 1$, the factor $z^r / z = z^{r-1}$ **cancels the pole at $z = 0$**, so the mode integral $J_r(x)$ is an entire contour integral equal to $\frac{d^{r-1}}{dx^{r-1}} \frac{e^{-x^2/(4A_0)}}{\sqrt{4\pi A_0}}$. Shifting the vertical contour to the saddle point $\Re z = -x/(2A_0)$ yields $|J_r(x)| \le (4r)^r e^{-B^2/(8A_0)}$ for all $|x| \ge B$, so only the constant term $P_{i,l}(0)$ survives.
4. **Non-integrality of jets when $Q > 1$.** Because $P_{i,l}(0) = \sum_{m=0}^{\min(l,d)} (-1)^m \frac{l!}{(l-m)!} Q^{-m} d_{i,m} j_i^{l-m}$, dyadic scales $Q = 2^e > 1$ produce dyadic rationals rather than integers. *Resolution:* Multiply by $Q_+^d := \max(1, Q)^d \le N^{a_1 d}$, which clears all denominators simultaneously. In the residue step, every odd prime $p \ge 3$ satisfies $\gcd(Q_+^d, p) = 1$, so $Q_+^d$ cancels cleanly modulo $p^s$.
5. **Lower bound $p \ge s + d + 1$ on primes in the residue filter.** For $P_{p,r}(X) = (1 - (X-r)^{p-1})^{s+d}$ and $j_i \equiv r \pmod p$, the $k$-th derivative of $g(X) = 1 - (X-r)^{p-1}$ carries $p$-adic valuation at least $p - 1 - k \ge p - 1 - d$. If $p \le s + d$, higher derivatives $P_{p,r}^{(m)}(j_i)$ can fail to vanish mod $p^s$ (verified by explicit counterexample). Requiring $p \ge P_{\min} := \max(s + d + 1, \lceil\ell\rceil)$ simultaneously enforces $p \ge 3$, $p - 1 - d \ge s$, and $p^s > 4 N e^\Lambda$.
6. **Iterative division by $t$ and uniform jet budget.** After proving $D_i(0) = 0$ for all $i \in \mathcal{B}$, dividing $F_B(t) = \sum D_i(t) e^{-Q j_i t}$ by $t$ reduces the polynomial degree from $d$ to $d-1$ and the vanishing jet count from $h$ to $h-1$. At step $k \in \{0,\dots,d\}$, $P_{p,r}^{[k]}(X) = (1-(X-r)^{p-1})^{s+d-k}$ has degree $(p-1)(s+d-k) \le (p-1)(s+d) - k < h - k$ whenever $(p-1)(s+d) < h$. Thus **one single prime list and one single residue matrix $A$** suffice for all $d+1$ iterations.
7. **Sign-changing denominators $q(t)$ and poles.** We never divide by $q(t)$. Since $Z(e^{-Qt}) > 0$ everywhere and $q(t)$ is public, poles $q(t) = 0$ are publicly discarded and at every remaining node $\operatorname{sgn}(f(t) - p(t)/q(t)) = \operatorname{sgn}(q(t)) \cdot \operatorname{sgn}(F(t))$ where $F(t) = q(t) T(e^{-Qt}) - p(t) Z(e^{-Qt})$.
8. **Anchor-rank decoupling $m = \lceil h/(d+1)\rceil$ and exact phase transition at $S = N^{1/2}$.** Choosing the head anchor $H$ at rank $m = \lceil h/(d+1)\rceil$ rather than $h$ keeps the total differentiation order $M' \le (d+1)m \approx h$, preventing a factor of $d+1$ blowup in $B$ and yielding exact collision of all five asymptotic constraints at $S = N^{1/2}$ (for $\beta = O_a(\ell)$).

---

## 1. Reduction from Varying Rational Cuts to Exponential-Polynomial Sums

Fix a scalar read $\lambda$ and maintain the public candidate tables of [sprint/residue_span.md, Section 2](../residue_span.md) (each of the $N$ rows has at most two starting alternatives, giving at most $2N$ public candidate key indices and at most $2N$ public candidate queries $q$).

1. **Normalization and common integer scaling.** As in [sprint/uniform_grid.md, Section 5](../uniform_grid.md) and [sprint/window.md, Section 1](../window.md), exchange the key extrema and the reference factors to normalize by $\max_i a_i$, costing $O_a(\ell^2)$ bits. Each party announces a common denominator $D_A, D_B \le N^{2a}$ for its own active terms, and both multiply through by $D_A D_B \le N^{4a}$. Collect equal keys on the public list of at most $2N$ indices. Now Alice holds integers $(A_{i,\mathrm{Alice}}, B_{i,\mathrm{Alice}})$ and Bob holds integers $(A_{i,\mathrm{Bob}}, B_{i,\mathrm{Bob}})$, all of magnitude at most $N^A$ ($A = O(a)$), with $A_i = A_{i,\mathrm{Alice}} + A_{i,\mathrm{Bob}} \ge 0$ and $\sum A_i > 0$.
2. **Query $q = 0$.** Alice and Bob exchange $\sum_i A_{i,\mathrm{Alice}}, \sum_i B_{i,\mathrm{Alice}}$ and $\sum_i A_{i,\mathrm{Bob}}, \sum_i B_{i,\mathrm{Bob}}$ in $O_a(\ell)$ bits, determining $f(0) = (\sum B_i)/(\sum A_i)$ exactly for all cuts at $q = 0$.
3. **Sign and dyadic scale decomposition.** Every nonzero rational query of height $\le N^a$ satisfies $N^{-a} \le |q| \le N^a$. Split by sign of $q$ and dyadic scale $Q = 2^e$ with $2^{-1} N^{-a} \le Q \le N^a$ ($a_1 := a + 1$), writing $|q| = Q t$ with $t \in [1, 2]$. There are $O_a(\ell)$ such pairs. Distinct candidate nodes $t_k \in [1, 2]$ are rational of denominator $\le Q N^a \le N^{2a}$ (when $Q \ge 1$) or $N^a$ (when $Q < 1$), so distinct nodes differ by at least $\delta := N^{-a_2}$ ($a_2 := 2a + 1$). Reflect keys if $q < 0$ and subtract the extreme occupied key (publicly exchanged in $O_a(\ell)$ bits), giving distinct integer distances $0 = j_1 < j_2 < \cdots < j_{s_{\mathrm{tot}}} \le U \le N^a$, $s_{\mathrm{tot}} \le 2N$, and $\lambda_i := Q j_i$.
4. **Varying rational cut $p(t)/q(t)$.** If a cut is given as $p_0(q)/q_0(q)$ with $p_0, q_0 \in \mathbb{Z}[q]$ of degree $\le d$ and coefficients $\le e^{H_0}$, set $p(t) := p_0(\pm Q t)$ and $q(t) := q_0(\pm Q t)$ if $Q \ge 1$, or $p(t) := Q^{-d} p_0(\pm Q t)$ and $q(t) := Q^{-d} q_0(\pm Q t)$ if $Q < 1$. In both cases $p, q \in \mathbb{Z}[t]$ have degree $\le d$ and logarithmic height $\le H := H_0 + a_1 d \ell$. Publicly discard any candidate node $t_k$ with $q(t_k) = 0$. At all remaining nodes, since $Z(e^{-Qt}) = \sum_i A_i e^{-\lambda_i t} > 0$,
   $$\operatorname{sgn}\!\left(f(t) - \frac{p(t)}{q(t)}\right) = \operatorname{sgn}(q(t)) \cdot \operatorname{sgn}(F(t)), \tag{3}$$
   where
   $$F(t) := q(t) T(e^{-Qt}) - p(t) Z(e^{-Qt}) = \sum_{i=1}^{s_{\mathrm{tot}}} C_i(t) e^{-\lambda_i t}, \qquad C_i(t) := B_i q(t) - A_i p(t). \tag{4}$$
   Each $C_i(t) = C_{i,\mathrm{Alice}}(t) + C_{i,\mathrm{Bob}}(t) \in \mathbb{Z}[t]$ has degree $\le d$ and coefficients of magnitude at most $4 N^A e^H \le e^\Lambda$ with $\Lambda := H + (A + 2)\ell$. Crucially, because $p(t), q(t)$ are public, Alice and Bob can reveal $C_i(t)$ by exchanging just the two integers $(A_{i,\mathrm{Alice}}, B_{i,\mathrm{Alice}})$ and $(A_{i,\mathrm{Bob}}, B_{i,\mathrm{Bob}})$, costing $\beta = O_a(\ell)$ bits per index $i$.

---

## 2. Analytic Extraction of $h$ Vanishing Jets via the Vertical Gaussian Integral

Let $G(z) = \sum_{i=1}^n D_i(z) e^{-\mu_i z}$ ($n \le 2N$), where $\mu_i = Q(j_i - j_{\mathrm{ref}}) \ge 0$ with $j_i, j_{\mathrm{ref}} \in \mathbb{Z} \cap [0, N^a]$, $Q = 2^e \in [N^{-a_1}, N^{a_1}]$, and $D_i(z) = \sum_{r=0}^d d_{i,r} z^r \in \mathbb{Z}[z]$ with $|d_{i,r}| \le 2 e^\Lambda$. Put $Q_+ := \max(1, Q) \in \{1, 2, 4, \dots\}$, so $Q_+ \le N^{a_1}$.

### Lemma 2.1 (Blaschke–Schwarz Strip Bound)

Suppose $|G(t_k)| \le 2 e^{-L}$ at $u$ distinct nodes $t_1, \dots, t_u \in [1, 2]$ separated by at least $\delta = N^{-a_2}$. Put $C_0 := a_2 + 3$ and $M_H := 4 N (d+1) e^\Lambda$. Then for any $0 < \gamma \le 1/4$ and all $z \in \mathbb{C}$ with $\gamma/2 \le \Re z \le 2\gamma$ and $|\Im z| \le 2$,
$$|G(z)| \le 3^d \left( 2 e^{-L + C_0 u \ell} + M_H e^{-u \gamma / 11} \right). \tag{5}$$

*Proof.* Define $H(z) := G(z) / (1 + z)^d$, which is analytic on $\Re z > 0$. Because $|1 + z| \ge \max(1, |z|)$ on $\Re z > 0$, we have $|z^r / (1 + z)^d| \le 1$ for all $0 \le r \le d$ and $|e^{-\mu_i z}| \le 1$, whence $\|H\|_{H^\infty(\Re z > 0)} \le \sum_{i=1}^n \sum_{r=0}^d |d_{i,r}| \le M_H$. At each node $t_k \in [1, 2]$, $|1 + t_k| \ge 2$, so $|H(t_k)| \le 2^{-d} |G(t_k)| \le 2 e^{-L}$.

Let $b_k(z) := (z - t_k)/(z + t_k)$. On $\Re z > 0$, $|b_k(z)| < 1$; for $k \ne l$, $|b_l(t_k)| = |t_k - t_l|/(t_k + t_l) \ge \delta/4$. The Blaschke interpolant
$$I_H(z) := \sum_{k=1}^u H(t_k) \prod_{l \ne k} \frac{b_l(z)}{b_l(t_k)}$$
satisfies $\|I_H\|_{H^\infty(\Re z > 0)} \le 2 u e^{-L} (4/\delta)^{u-1} \le e^{-L + C_0 u \ell}$ for $N \ge 2$. Under the Cayley map $w = (z-1)/(z+1)$ onto the unit disk, each $b_k$ becomes a disk automorphism vanishing at $w_k$. Applying Schwarz's lemma successively to $(H - I_H)/\prod_{k=1}^u b_k$ gives
$$|H(z)| \le \|I_H\|_\infty + (M_H + \|I_H\|_\infty) \prod_{k=1}^u |b_k(z)| \qquad (\Re z > 0).$$
For $0 < \gamma \le 1/4$, $\gamma/2 \le \Re z \le 2\gamma$, $|\Im z| \le 2$, and $t_k \in [1, 2]$, we have $|z + t_k|^2 = (\Re z + t_k)^2 + (\Im z)^2 \le (5/2)^2 + 4 = 10.25 < 11$ and $4 t_k \Re z \ge 2\gamma$. Hence
$$|b_k(z)|^2 = 1 - \frac{4 t_k \Re z}{|z + t_k|^2} \le 1 - \frac{2\gamma}{11} \le e^{-2\gamma/11},$$
so $\prod_{k=1}^u |b_k(z)| \le e^{-u\gamma/11}$. Since $|1 + z| \le \sqrt{(3/2)^2 + 2^2} = 5/2 < 3$ on this region, multiplying by $|1+z|^d \le 3^d$ yields (5). $\square$

### Lemma 2.2 (Polynomial Mode Integrals)

For $A_0 \ge 1$, $\gamma > 0$, $x \in \mathbb{R}$, and integer $r \ge 0$, define
$$J_r(x) := \frac{1}{2\pi i} \int_{\gamma - i\infty}^{\gamma + i\infty} z^r e^{x z + A_0 z^2} \frac{dz}{z}.$$
Then:
1. $J_0(x) = \int_{-\infty}^x \frac{e^{-w^2/(4 A_0)}}{\sqrt{4\pi A_0}}\,dw$; in particular, $|J_0(x) - \mathbf{1}_{x > 0}| \le e^{-B^2/(4 A_0)}$ for all $|x| \ge B > 0$.
2. For every $r \ge 1$, $J_r(x) = \frac{d^{r-1}}{dx^{r-1}}\!\left(\frac{e^{-x^2/(4A_0)}}{\sqrt{4\pi A_0}}\right)$, and for all $|x| \ge B > 0$,
   $$|J_r(x)| \le (4 r)^r e^{-B^2/(8 A_0)}. \tag{6}$$

*Proof.* Part 1 is standard (differentiate in $x$ using the real Gaussian Fourier integral and let $x \to -\infty$ on $\Re z = \gamma$; for $x \ge B$, $1 - J_0(x) = \int_x^\infty \frac{e^{-w^2/(4A_0)}}{\sqrt{4\pi A_0}}\,dw \le e^{-B^2/(4A_0)} \int_0^\infty \frac{e^{-u^2/(4A_0)}}{\sqrt{4\pi A_0}}\,du = \frac{1}{2} e^{-B^2/(4A_0)}$, and symmetrically for $x \le -B$).

For $r \ge 1$, the factor $z^r / z = z^{r-1}$ cancels the pole at $z = 0$, so the integrand $z^{r-1} e^{x z + A_0 z^2}$ is **entire**. Since $e^{A_0(\sigma + i y)^2} = e^{A_0(\sigma^2 - y^2) + 2 i A_0 \sigma y}$ decays super-exponentially as $|y| \to \infty$ uniformly on compact $\sigma$-intervals, Cauchy's theorem permits shifting the contour from $\Re z = \gamma$ to the saddle point $\Re z = -x/(2 A_0)$. Substituting $z = -x/(2 A_0) + i y$ gives $x z + A_0 z^2 = -x^2/(4 A_0) - A_0 y^2$, hence
$$|J_r(x)| \le \frac{e^{-x^2/(4 A_0)}}{2\pi} \int_{-\infty}^{\infty} \left(\frac{|x|}{2 A_0} + |y|\right)^{r-1} e^{-A_0 y^2}\,dy.$$
Using $(u + v)^{r-1} \le 2^{r-1}(u^{r-1} + v^{r-1})$:
- For the first term, write $w = |x|/\sqrt{8 A_0}$ so $\big(\frac{|x|}{2A_0}\big)^{r-1} e^{-x^2/(8 A_0)} = \big(\frac{\sqrt{2}}{\sqrt{A_0}}\big)^{r-1} w^{r-1} e^{-w^2} \le 2^{(r-1)/2} r^{r/2}$ (since $A_0 \ge 1$ and $\sup_{w\ge0} w^{r-1} e^{-w^2} = ((r-1)/(2e))^{(r-1)/2} \le r^{r/2}$). Integrating $e^{-A_0 y^2}$ gives $\sqrt{\pi/A_0} \le \sqrt{\pi}$, so the first term is at most $2^{r-1} 2^{(r-1)/2} r^{r/2} e^{-B^2/(8A_0)}$.
- For the second term, $\int_{-\infty}^\infty |y|^{r-1} e^{-A_0 y^2}\,dy = A_0^{-r/2} \Gamma(r/2) \le r^{r/2}$, contributing at most $\frac{2^{r-1}}{2\pi} r^{r/2} e^{-B^2/(4A_0)}$.

Adding both terms gives $|J_r(x)| \le (4r)^r e^{-B^2/(8A_0)}$. $\square$

### Proposition 2.3 (Exact Vanishing of the First $h$ Jets)

Let $b \in [K, 3K]$, and suppose $D_i \equiv 0$ whenever $|b - \mu_i| < B$. Assume the parameters satisfy $h \ge 1$, $u = 200 K$, $A_0 \le 3 K$ (so $\gamma := A_0 / (12 K) \le 1/4$), $A_0 \ge 49(d+1)$, and for constants $C_1, C_3, C_5 = a + a_1 + 6$:
$$\begin{aligned}
\frac{200}{132} A_0 &> \frac{5}{16} A_0 + \Lambda + C_1 h \ell + (a_1 \ell + 3) d + 6 \ell, \\
\frac{1}{2} A_0 &> \Lambda + C_3 (h + d) \ell + d \ln(d+1) + a_1 d \ell + 10, \\
\frac{B^2}{8 A_0} &> \Lambda + C_5 (h + d) \ell + 3 d \ln(4d+4) + a_1 d \ell + 10, \\
L &> C_0 u \ell + \frac{5}{16} A_0 + C_1 h \ell + (a_1 \ell + 2) d + 10 \ell.
\end{aligned} \tag{7}$$
Then the block exponential-polynomial function $F_B(z) := \sum_{\mu_i < b} D_i(z) e^{-Q j_i z}$ satisfies
$$F_B^{(l)}(0) = 0 \qquad \text{for all } 0 \le l < h. \tag{8}$$

*Proof.* For $0 \le l < h$, set $G_l(z) := (j_{\mathrm{ref}} - Q^{-1} \partial_z)^l G(z)$. By the conjugation identity $(j_{\mathrm{ref}} - Q^{-1} \partial_z)(e^{Q j_{\mathrm{ref}} z} g(z)) = e^{Q j_{\mathrm{ref}} z}(-Q^{-1}\partial_z g(z))$, we have
$$G_l(z) = \sum_{i=1}^n P_{i,l}(z) e^{-\mu_i z}, \qquad P_{i,l}(z) := e^{Q j_i z}(-Q^{-1}\partial_z)^l\big(D_i(z) e^{-Q j_i z}\big) = \sum_{m=0}^{\min(l,d)} \binom{l}{m} (-Q^{-1})^m D_i^{(m)}(z) j_i^{l-m}. \tag{9}$$
Notice that $P_{i,l}(z) = \sum_{r=0}^d p_{i,l,r} z^r$ has constant term
$$p_{i,l,0} = P_{i,l}(0) = \left. (-Q^{-1}\partial_z)^l\big(D_i(z) e^{-Q j_i z}\big) \right|_{z=0} = \sum_{m=0}^{\min(l,d)} (-1)^m \frac{l!}{(l-m)!} Q^{-m} d_{i,m} j_i^{l-m}.$$
Because $Q_+ = \max(1, Q)$ is a positive power of $2$, $Q_+^d Q^{-m} \in \mathbb{Z}$ for all $0 \le m \le d$, so
$$Q_+^d \sum_{\mu_i < b} P_{i,l}(0) \in \mathbb{Z}.$$
Consider
$$I_l := \frac{1}{2\pi i} \int_{\gamma - i\infty}^{\gamma + i\infty} e^{b z + A_0 z^2} G_l(z)\,\frac{dz}{z}.$$
We bound $|Q_+^d I_l| < 1/4$ by splitting the line $z = \gamma + i y$ into $|y| \le 1$ and $|y| \ge 1$:
- **Central segment ($|y| \le 1$).** For each $z = \gamma + i y$ ($|y| \le 1$), the disk $\overline{D}(z, \gamma/2)$ lies in $\{\gamma/2 \le \Re w \le 2\gamma, |\Im w| \le 2\}$. Cauchy's derivative bound and Lemma 2.1 give, for $0 \le k \le l < h$,
  $$|\partial_z^k G(z)| \le \left(\frac{2 h}{\gamma}\right)^h 3^d \left(2 e^{-L + C_0 u \ell} + M_H e^{-u \gamma / 11}\right).$$
  Expanding $G_l = \sum_{k=0}^l \binom{l}{k} j_{\mathrm{ref}}^{l-k} (-Q^{-1})^k \partial_z^k G$ multiplies by at most $(N^a + N^{a_1})^h$. Since $\gamma = A_0/(12 K) \ge 1/(12 N)$ and $h \le N$, all prefactors combine into $e^{C_1 h \ell + 2d}$. On $|y| \le 1$, $|e^{bz + A_0 z^2}| \le e^{3 K \gamma + A_0 \gamma^2} \le e^{(1/4 + 1/16) A_0} = e^{\frac{5}{16} A_0}$ and $|dz/z| \le dy/\gamma \le 12 N\,dy$. Multiplying by $Q_+^d \le e^{a_1 d \ell}$, the first and fourth inequalities of (7) make the central segment contribution $< 1/8$.
- **Tails ($|y| \ge 1$).** By (9), since $|e^{-\mu_i z}| \le 1$ and $1 + |z| \le 3|y|$ for $|y| \ge 1$,
  $$|G_l(\gamma + i y)| \le 2N (d+1)^2 d^d (2 e^\Lambda) e^{(a + a_1 + 1)(h+d)\ell} (3|y|)^d \le e^{\Lambda + C_3(h+d)\ell + d\ln(d+1)} (3|y|)^d.$$
  On $|y| \ge 1$, $|e^{bz + A_0 z^2}| \le e^{\frac{5}{16} A_0 - A_0 y^2} \le e^{-0.5 A_0} e^{-0.18 A_0 y^2}$ and $|1/z| \le 1$. Substituting $w = \sqrt{0.18 A_0}\,y$, $\int_{-\infty}^\infty (3|y|)^d e^{-0.18 A_0 y^2}\,dy \le 3 (7\sqrt{d+1}/\sqrt{A_0})^d \le 3$ since $A_0 \ge 49(d+1)$. By the second inequality of (7), multiplying by $Q_+^d$ makes the tail contribution $< 1/8$.

Hence $|Q_+^d I_l| < 1/4$. On the other hand, expanding $G_l$ mode by mode (all surviving modes have $|b - \mu_i| \ge B$) gives
$$I_l = \sum_{|b - \mu_i| \ge B} \left( p_{i,l,0} J_0(b - \mu_i) + \sum_{r=1}^d p_{i,l,r} J_r(b - \mu_i) \right).$$
Each coefficient satisfies $|p_{i,l,r}| \le e^{\Lambda + C_3(h+d)\ell + d\ln(d+1)}$. By Lemma 2.2 and $\sum_{r=1}^d (4r)^r \le (d+1)(4(d+1))^d \le e^{2 d\ln(4d+4)}$, the third inequality of (7) yields
$$Q_+^d \left| I_l - \sum_{\mu_i < b} P_{i,l}(0) \right| < \frac{1}{4}.$$
By the triangle inequality, $\big|Q_+^d \sum_{\mu_i < b} P_{i,l}(0)\big| < 1/2$. Being an integer, this sum is identically $0$. Multiplying by $(-Q)^l Q_+^{-d}$ yields $F_B^{(l)}(0) = 0$ for all $0 \le l < h$. $\square$

---

## 3. $p$-Adic Residue Isolation and Iterative Division by $t$

Let $\mathcal{B}$ be a block of $s_b := |\mathcal{B}| \le 2N$ distinct indices $j_i \in \mathbb{Z} \cap [0, N^a]$, and suppose $F_B(t) = \sum_{i \in \mathcal{B}} D_i(t) e^{-Q j_i t}$ satisfies $F_B^{(l)}(0) = 0$ for all $0 \le l < h$, where $D_i(t) = \sum_{m=0}^d d_{i,m} t^m \in \mathbb{Z}[t]$ with $|d_{i,m}| \le 2 e^\Lambda$.

### Lemma 3.1 ($p$-Adic Residue Filter)

Let $p$ be a prime, $r \in \{0, \dots, p-1\}$, $s \ge 1$, and $d \ge 0$ with $p \ge s + d + 1$. Set
$$P_{p,r}(X) := \big(1 - (X - r)^{p-1}\big)^{s + d} \in \mathbb{Z}[X]. \tag{10}$$
Then $\deg P_{p,r} = (p - 1)(s + d)$, and for every integer $j \in \mathbb{Z}$ and every $0 \le m \le d$:
$$P_{p,r}^{(m)}(j) \equiv \begin{cases} 1 \pmod{p^s} & \text{if } m = 0 \text{ and } j \equiv r \pmod p, \\ 0 \pmod{p^s} & \text{otherwise.} \end{cases} \tag{11}$$

*Proof.* Put $g(X) := 1 - (X - r)^{p-1} \in \mathbb{Z}[X]$ and $N_0 := s + d$. By induction on $m \ge 1$, $\frac{d^m}{dX^m}(g(X)^{N_0})$ is an integer linear combination of products $g(X)^{N_0 - \tau} \prod_{b=1}^\tau g^{(k_b)}(X)$ with $1 \le \tau \le m$, $k_b \ge 1$, and $\sum_{b=1}^\tau k_b = m$.

- **Case 1 ($j \not\equiv r \pmod p$).** By Fermat's Little Theorem, $p \mid g(j)$. For $m = 0$, $p^{s+d} \mid g(j)^{s+d}$. For $1 \le m \le d$, every term has $N_0 - \tau \ge (s + d) - d = s$ and all $g^{(k_b)}(j) \in \mathbb{Z}$, so $p^s \mid P_{p,r}^{(m)}(j)$.
- **Case 2 ($j \equiv r \pmod p$).** Write $j - r = p k$. For $m = 0$, $g(j) = 1 - (pk)^{p-1} \equiv 1 \pmod{p^{p-1}}$; since $p - 1 \ge s + d \ge s$, we get $P_{p,r}(j) = g(j)^{s+d} \equiv 1 \pmod{p^s}$. For $1 \le m \le d$, every term in the derivative expansion contains at least one factor $g^{(k_1)}(j)$ with $1 \le k_1 \le m \le d < p - 1$. Since
  $$g^{(k_1)}(X) = -\frac{(p-1)!}{(p-1-k_1)!} (X - r)^{p - 1 - k_1},$$
  we have $v_p(g^{(k_1)}(j)) \ge p - 1 - k_1 \ge p - 1 - d \ge s$. All other factors are integers, so $p^s \mid P_{p,r}^{(m)}(j)$. $\square$

### Proposition 3.2 (Uniform Residue Matrix and Iterative Recovery)

Set
$$s := \left\lceil \frac{\Lambda + 2\ell}{\ln\max(3,\ell)} \right\rceil + 1, \qquad P_{\min} := \max(s + d + 1, \lceil\ell\rceil), \qquad P_{\max} := \left\lfloor \frac{h - 1}{s + d} \right\rfloor, \tag{12}$$
and assume $P_{\max} \ge 10 P_{\min} \ell$ (in particular $h > (s+d)(s+d+1)$). Let $\mathcal{P}$ be the set of primes in $[P_{\min}, P_{\max}]$, and let $A$ be the $0$-$1$ incidence matrix with rows indexed by $(p, r)$ ($p \in \mathcal{P}$, $0 \le r < p$), columns indexed by $i \in \mathcal{B}$, and $A_{(p,r), i} = \mathbf{1}_{j_i \equiv r \pmod p}$. Then:
1. $\dim \ker A = O_a\!\left(\dfrac{s_b^2 (s + d)^2 \ell^4}{h^2 (\ln \ell)^2}\right)$.
2. Let $\mathcal{I} \subset \mathcal{B}$ be any determining coordinate set for $\ker A$ ($|\mathcal{I}| = \dim \ker A$). If $F_B^{(l)}(0) = 0$ for all $0 \le l < h$ and $D_i(t) \equiv 0$ for all $i \in \mathcal{I}$, then $D_i(t) \equiv 0$ for **all** $i \in \mathcal{B}$.

*Proof.*
**Part 1 (Kernel dimension).** By Chebyshev's elementary prime-counting bounds, $\pi(x) \in [\frac{1}{2} x/\ln x, 2 x/\ln x]$ for large $x$. Since $P_{\max} \ge 10 P_{\min} \ell$ and $\ln P_{\max} \le \ell$, we have $t_p := |\mathcal{P}| = \pi(P_{\max}) - \pi(P_{\min}-1) \ge \frac{1}{4} P_{\max}/\ln P_{\max} = \Omega\big(h / ((s+d)\ell)\big)$. The Gram matrix $A^\top A$ has diagonal entries $t_p$, and for $i \ne i'$, $(A^\top A)_{i,i'}$ counts primes $p \ge P_{\min}$ dividing $0 < |j_i - j_{i'}| \le N^a$, which is at most $\frac{a \ln N}{\ln P_{\min}} \le \frac{a \ell}{\ln \ell}$. Completing an orthonormal basis of $\ker A$ gives
$$(\dim \ker A)\, t_p^2 \le \|A^\top A - t_p I\|_F^2 \le s_b (s_b - 1) \left(\frac{a \ell}{\ln \ell}\right)^2,$$
yielding Part 1.

**Part 2 (Iterative division by $t$).** We prove by induction on $k = 0, 1, \dots, d$ that $d_{i,k} = 0$ for all $i \in \mathcal{B}$. Assume $d_{i,0} = \cdots = d_{i,k-1} = 0$ for all $i \in \mathcal{B}$ (vacuously true for $k = 0$). Then $D_i(t) = t^k D_i^{[k]}(t)$ where $D_i^{[k]}(t) = \sum_{m=0}^{d-k} d_{i, k+m} t^m \in \mathbb{Z}[t]$ has degree $\le d_k := d - k$ and coefficients bounded by $2 e^\Lambda$. Consequently $F_B(t) = t^k F_B^{[k]}(t)$, where $F_B^{[k]}(t) = \sum_{i \in \mathcal{B}} D_i^{[k]}(t) e^{-Q j_i t}$. Because $t^h \mid F_B(t)$ as a formal power series, we have $t^{h-k} \mid F_B^{[k]}(t)$, i.e., $(F_B^{[k]})^{(l)}(0) = 0$ for all $0 \le l < h - k$.

For any $p \in \mathcal{P}$ and $0 \le r < p$, set $P_{p,r}^{[k]}(X) := (1 - (X-r)^{p-1})^{s + d_k}$. Its degree is
$$(p - 1)(s + d - k) = (p - 1)(s + d) - (p - 1) k \le (p - 1)(s + d) - k < h - k$$
since $p \ge 3$ and $p(s+d) \le h - 1$. Therefore $\left. P_{p,r}^{[k]}(-Q^{-1}\partial_t) F_B^{[k]}(t) \right|_{t=0} = 0$. Expanding by Taylor's formula around $j_i$ (using $(D_i^{[k]})^{(m)}(0) = m!\, d_{i, k+m}$, which cancels $1/m!$) yields
$$0 = \sum_{i \in \mathcal{B}} \sum_{m=0}^{d_k} (-Q^{-1})^m d_{i, k+m} \big(P_{p,r}^{[k]}\big)^{(m)}(j_i).$$
Multiply through by $Q_+^d$. Every coefficient $Q_+^d (-Q^{-1})^m$ is an integer (a signed power of $2$). Because $p \ge P_{\min} \ge s + d + 1 \ge s + d_k + 1$, Lemma 3.1 applies to $P_{p,r}^{[k]}$ (with $d_k$ in place of $d$), giving modulo $p^s$:
$$0 \equiv Q_+^d \sum_{\substack{i \in \mathcal{B} \\ j_i \equiv r \pmod p}} d_{i,k} \pmod{p^s}.$$
Since $p \ge 3$ is odd and $Q_+^d$ is a power of $2$, $\gcd(Q_+^d, p) = 1$, so we cancel $Q_+^d$ modulo $p^s$. Finally,
$$\left| \sum_{\substack{i \in \mathcal{B} \\ j_i \equiv r \pmod p}} d_{i,k} \right| \le 2N \cdot 2 e^\Lambda = 4 N e^\Lambda < \max(3, \ell)^s \le p^s.$$
Hence $\sum_{j_i \equiv r \pmod p} d_{i,k} = 0$ identically for all $(p, r)$, meaning the vector $v_k := (d_{i,k})_{i \in \mathcal{B}}$ lies in $\ker A$. Since $D_i \equiv 0$ on $\mathcal{I}$, $v_k$ vanishes on the determining set $\mathcal{I}$, so $v_k = 0$, i.e., $d_{i,k} = 0$ for all $i \in \mathcal{B}$. Induction finishes at $k = d$, proving $D_i \equiv 0$ for all $i \in \mathcal{B}$. $\square$

---

## 4. Head Anchor Elimination and Block Uniqueness

At a stage of the protocol, all $C_i(t)$ strictly before the current suffix are publicly known. Let $m \ge 1$ be the anchor rank; if the suffix has fewer than $m$ terms, the parties exchange them directly and finish. Otherwise let $H$ be the $m$-th smallest frequency in the suffix, so there are $m - 1$ suffix terms with $\lambda_j < H$.

Choose a deterministic rational cutoff $b' \in H + [K, 2K]$ so that the band $[b' - B, b' + B]$ contains at most
$$\frac{2B}{K} \cdot \#\{i \in \text{suffix} : \lambda_i \in H + [K - B, 2K + B]\} \tag{13}$$
suffix indices (existence follows by averaging $b'$ uniformly on $H + [K, 2K]$). Exchange Alice's and Bob's coefficients on the band, and let the block $\mathcal{B}$ consist of all suffix indices with $\lambda_i \le b' + B$ (including the band; $|\mathcal{B}| \ge m$). Build the public matrix $A$ of Proposition 3.2 on $\mathcal{B}$, select a fixed determining set $\mathcal{I} \subset \mathcal{B}$, and exchange Alice's and Bob's coefficients on $\mathcal{I}$.

### Lemma 4.1 (Head Anchor Elimination via Exact Degree Annihilation)

Let $S(t) = \sum_{i \in \text{suffix}} D_i(t) e^{\alpha_i t}$ with $\alpha_i := H - \lambda_i$, $\deg D_i \le d$, integer coefficients $|d_{i,r}| \le 2 e^\Lambda$, and $|S(t_k)| \le 2 e^{-L}$ at $u$ distinct nodes $t_1, \dots, t_u \in [1, 2]$ separated by at least $\delta = N^{-a_2}$. Put $M_{\max} := (d + 1) m$. Assume
$$u \ge M_{\max} + 1, \qquad L \ge (a_2 + 2) u \ell + (a + a_1 + 1) M_{\max} \ell + 1, \qquad B > \Lambda + (a + 2 a_1 + 2) M_{\max} \ell + d \ln(2d + 2) + 4\ell. \tag{14}$$
Then $D_i \equiv 0$ for every $i \in \text{suffix}$ with $H - \lambda_i > B$.

*Proof.* Suppose for contradiction that some $i \in \text{suffix}$ with $\alpha_i = H - \lambda_i > B$ has $D_i \not\equiv 0$. Let $d_i := \deg D_i \in \{0, \dots, d\}$ and let $a_{d_i} \in \mathbb{Z} \setminus \{0\}$ be its leading coefficient, so $|a_{d_i}| \ge 1$. Define the constant-coefficient linear differential operator
$$\widetilde{\mathcal{L}}_i := (\partial_t - \alpha_i)^{d_i} \prod_{\substack{j \in \text{suffix} \\ \lambda_j < H,\ j \ne i}} (\partial_t - \alpha_j)^{d+1},$$
of total order $M' := d_i + (d+1)(m - 2) < M_{\max}$.

1. **Interpolant bound.** Let $E(t) = \sum_{k=1}^u S(t_k) \prod_{l \ne k} \frac{t - t_l}{t_k - t_l}$ be the degree-$<u$ Lagrange interpolant at $t_1, \dots, t_u$. For any $0 \le q \le M'$ and $t \in [1, 2]$, differentiating $\prod_{l \ne k}(t - t_l)$ $q$ times yields at most $u^q$ products of factors bounded by $1$, so $|E^{(q)}(t)| \le 2 u e^{-L} \delta^{-(u-1)} u^q \le 2 e^{-L + (a_2 + 2) u \ell}$. Writing $\widetilde{\mathcal{L}}_i = \sum_{q=0}^{M'} \sigma_q \partial_t^q$, we have $\sum_{q=0}^{M'} |\sigma_q| \le \prod_{r=1}^{M'}(1 + \beta_r) \le (2 N^{a + a_1})^{M'}$, whence $|\widetilde{\mathcal{L}}_i E(t)| \le 1$ on $[1, 2]$ by (14).
2. **Rolle's theorem.** Since $S - E$ has at least $u \ge M' + 1$ distinct zeros in $[1, 2]$ and each factor $(\partial_t - \beta) g = e^{\beta t} \frac{d}{dt}(e^{-\beta t} g)$ reduces the number of distinct zeros in $[1, 2]$ by at most one, induction gives a point $\xi \in (1, 2)$ where $\widetilde{\mathcal{L}}_i S(\xi) = \widetilde{\mathcal{L}}_i E(\xi)$.
3. **Evaluation on $S(t)$.**
   - Every positive-exponent term $j \ne i$ ($\lambda_j < H$) is annihilated identically because $(\partial_t - \alpha_j)^{d+1}(D_j(t) e^{\alpha_j t}) = e^{\alpha_j t} D_j^{(d+1)}(t) = 0$.
   - For the $i$-th term, commutativity of constant-coefficient differential operators allows applying $(\partial_t - \alpha_i)^{d_i}$ first:
     $$(\partial_t - \alpha_i)^{d_i} \big(D_i(t) e^{\alpha_i t}\big) = e^{\alpha_i t} D_i^{(d_i)}(t) = (d_i!\, a_{d_i}) e^{\alpha_i t},$$
     and therefore
     $$\widetilde{\mathcal{L}}_i \big(D_i(t) e^{\alpha_i t}\big) = d_i!\, a_{d_i} \left(\prod_{\substack{j \in \text{suffix} \\ \lambda_j < H,\ j \ne i}} (\alpha_i - \alpha_j)^{d+1}\right) e^{\alpha_i t}. \tag{15}$$
     This has **no zeros anywhere on $\mathbb{R}$**. Since $|\alpha_i - \alpha_j| = Q|j_j - j_i| \ge Q \ge N^{-a_1}$, $|a_{d_i}| \ge 1$, $\xi > 1$, and $\alpha_i > B$,
     $$\left|\widetilde{\mathcal{L}}_i(D_i e^{\alpha_i t})(\xi)\right| \ge N^{-a_1 M'} e^B = e^{B - a_1 M' \ell}.$$
   - For each nonpositive-exponent term ($\lambda_k \ge H$, so $\alpha_k \le 0$ and $e^{\alpha_k \xi} \le 1$), $\widetilde{\mathcal{L}}_i(D_k(t) e^{\alpha_k t}) = e^{\alpha_k t} R_k(\partial_t) D_k(t)$ where $R_k(X) = (\alpha_k - \alpha_i + X)^{d_i} \prod_{j < H, j \ne i}(\alpha_k - \alpha_j + X)^{d+1}$. Since $|\alpha_k - \alpha_j| \le 2 N^{a+a_1}$, the sum of absolute coefficients of $R_k$ is at most $(3 N^{a+a_1})^{M'}$, and $|D_k^{(q)}(\xi)| \le (d+1)(2d)^d (2 e^\Lambda)$ for $0 \le q \le d$. Summing over at most $2N$ terms gives
     $$\sum_{k : \lambda_k \ge H} \left|\widetilde{\mathcal{L}}_i(D_k e^{\alpha_k t})(\xi)\right| \le e^{\Lambda + (a + a_1 + 2) M' \ell + d\ln(2d+2) + 3\ell}.$$

Combining $|\widetilde{\mathcal{L}}_i(D_i e^{\alpha_i t})(\xi)| \le |\widetilde{\mathcal{L}}_i E(\xi)| + \sum_{k : \lambda_k \ge H} |\widetilde{\mathcal{L}}_i(D_k e^{\alpha_k t})(\xi)|$ contradicts (14). $\square$

*Remark (Alternative proof via $d+1$ separated subintervals).* One can also omit $(\partial_t - \alpha_i)^{d_i}$, partition the $u$ sorted nodes into $2d+1$ contiguous blocks of size $r = \lfloor u/(2d+1) \rfloor \ge M_{\max} + 1$, and apply Rolle's theorem on the $d+1$ odd blocks to obtain $\xi_0 < \cdots < \xi_d$ separated by $\Delta_{\min} \ge (r+1)\delta \ge N^{-a_2}$. The Lagrange divided-difference identity $L_i = \sum_{s=0}^{d_i} \widetilde{D}_i(\xi_s)/\prod_{r\ne s}(\xi_s - \xi_r)$ bounds $\max_s |\widetilde{D}_i(\xi_s)| \ge |L_i| \Delta_{\min}^{d_i}/(d_i+1) \ge e^{-O_a((M_{\max}+d)\ell)}$, yielding the same contradiction at the cost of a $(2d+1)$ factor on $u$. Lemma 4.1 is strictly sharper.

### Corollary 4.2 (Block Uniqueness)

Suppose the conditions of Proposition 2.3, Proposition 3.2, and Lemma 4.1 hold with $B \le K$. Then any two integer-polynomial suffix completions consistent with the prefix and the announcements on the band $[b'-B, b'+B]$ and determining set $\mathcal{I}$ whose scaled sums satisfy $|e^{Ht} F(t)| \le e^{-L}$ at $u$ or more **common** query nodes must agree identically on the entire block $\mathcal{B}$.

*Proof.* Let $D_i = C_i^{(1)} - C_i^{(2)}$ on the suffix, so $S(t) = e^{Ht}(F^{(1)}(t) - F^{(2)}(t))$ satisfies $|S(t_k)| \le 2 e^{-L}$ at $u$ common nodes. By Lemma 4.1, $D_i \equiv 0$ for all $\lambda_i < H - B$. Let $\lambda_{\mathrm{ref}} = Q j_{\mathrm{ref}}$ be the smallest suffix frequency $\ge H - B$ (so $0 \le H - \lambda_{\mathrm{ref}} \le B$). Delete the proved-zero terms and set $G(z) := e^{-(H - \lambda_{\mathrm{ref}}) z} S(z) = \sum_{\lambda_i \ge \lambda_{\mathrm{ref}}} D_i(z) e^{-\mu_i z}$ with $\mu_i = \lambda_i - \lambda_{\mathrm{ref}} \ge 0$. Since $H - \lambda_{\mathrm{ref}} \ge 0$ and $t_k \ge 1$, $|G(t_k)| \le |S(t_k)| \le 2 e^{-L}$ at the $u$ common nodes. Put $b := b' - \lambda_{\mathrm{ref}} \in [K, 2K + B] \subset [K, 3K]$; since the band $[b'-B, b'+B]$ was announced, $D_i \equiv 0$ whenever $|b - \mu_i| < B$. By Proposition 2.3, the first $h$ jets at $0$ of $F_B(z) = \sum_{i \in \mathcal{B}} D_i(z) e^{-Q j_i z}$ vanish (restoring the proved-zero terms $\lambda_i < \lambda_{\mathrm{ref}}$ and band terms does not change $F_B$). Since $D_i \equiv 0$ on $\mathcal{I}$, Proposition 3.2 yields $D_i \equiv 0$ for all $i \in \mathcal{B}$. $\square$

---

## 5. Two-Party Protocol and Terminal Approximation

Given $p \le 2N$ distinct candidate nodes, set $v := \lceil 4 \sqrt{2 N u} \rceil$. If $v > p$, compute all $p$ exact ternary signs directly by rank comparison ($O_a(p \ell^2) = O_a(v \ell^2)$ bits) and halt. Otherwise proceed in stages:

1. **Candidate block list.** After exchanging the band and determining set $\mathcal{I}$ for the current suffix, both parties deterministically enumerate all integer-polynomial suffix completions within the coefficient bounds consistent with all announcements so far, keeping those with $|e^{Ht} F(t)| \le e^{-L}$ at $\ge v$ of the $p$ nodes, and form the public list of distinct block vectors $(C_i)_{i \in \mathcal{B}}$ appearing among kept completions. Let $s'$ be the list size. Taking one kept completion per listed block and a subset $S_r \subset [p]$ of $v$ of its near nodes gives $|S_r \cap S_{r'}| \le u - 1$ for $r \ne r'$ by Corollary 4.2. Cauchy–Schwarz yields
   $$\frac{(s' v)^2}{p} \le \sum_{j=1}^p \left(\sum_{r=1}^{s'} \mathbf{1}_{j \in S_r}\right)^2 \le s' v + s'(s'-1)u \implies s' \left(\frac{v^2}{p} - u\right) \le v.$$
   Since $v^2 / p \ge 16 u$, we obtain $s' \le 2 p / v \le 4 N / v$.
2. **Public equality fingerprints.** For each listed block candidate, test whether Alice's fixed-width binary encoding of $(C_{i,\mathrm{Alice}})_{i \in \mathcal{B}}$ equals that of the candidate minus Bob's partial block vector, using $O_a(\ell)$ fresh independent random $\mathbb{F}_2$ inner products per candidate (failure probability $\le N^{-C_{\mathrm{err}}}$, bit cost $O_a(\ell)$ per candidate regardless of $d$ and $\Lambda$). If a candidate matches, the block $\mathcal{B}$ becomes publicly known; remove $\mathcal{B}$ from the suffix, absorb it into the exact public prefix, and repeat.
3. **Terminal approximation and repair (at most once).** If no candidate matches, the true scaled sum satisfies $|e^{Ht} F(t)| \le e^{-L}$ at **fewer than $v$** of the $p$ nodes. Decompose
   $$e^{Ht} F(t) = e^{Ht} F_{\mathrm{prefix}}(t) + \sum_{\substack{i \in \text{suffix} \\ \lambda_i < H}} C_i(t) e^{(H - \lambda_i) t} + R(t), \qquad R(t) := \sum_{\substack{i \in \text{suffix} \\ \lambda_i \ge H}} C_i(t) e^{-\nu_i t}, \quad \nu_i := \lambda_i - H \ge 0.$$
   - $e^{Ht} F_{\mathrm{prefix}}(t)$ is completely public and evaluated exactly.
   - The $< m$ positive-exponent terms have $2(m-1)$ unknown additive integer statistics in the varying-cut case (or $(d+1)(m-1)$ in the general polynomial case).
   - For $R(t)$, note $|C_i(t)| \le (d+1) 2^d (2 e^\Lambda)$ on $[1, 2]$. Drop all terms with $\nu_i > \nu_{\max} := L + \Lambda + d + 2\ell + 10$ (total dropped mass $\le e^{-L}/16$), and replace each surviving $e^{-\nu_i t}$ by its Taylor polynomial of degree $D_T := \lceil 10 \nu_{\max} \rceil$ at $0$ (remainder per term $\le (2 e \nu_{\max}/(D_T+1))^{D_T+1} \le e^{-6\nu_{\max}}$, total error $\le e^{-L}/16$). The resulting polynomial $\widetilde{R}(t)$ has degree at most $D_T + d = O(L + \Lambda + d + \ell)$, and its coefficients split additively between Alice and Bob.
   - Use randomized point location ([Hopkins–Kane–Lovett–Mahajan, Theorem 1.5] combined with rank comparisons on the $\le 2^N$ possible partial sums as in [sprint/interactive_depth.md, Section 1](../interactive_depth.md)) on the $O((d+1)m + L + \Lambda)$ additive statistics to learn the signs of the approximate scaled sum shifted by $\pm e^{-L}/2$ at all $p \le 2N$ nodes. This costs $O_a\big(((d+1)m + L + \Lambda) \ell^4\big)$ bits. Every node where both shifts agree has its exact sign certified (since approximation error $\le e^{-L}/8 < e^{-L}/2$). Every remaining ambiguous node satisfies $|e^{Ht} F(t)| \le \frac{5}{8} e^{-L} < e^{-L}$, so fewer than $v$ nodes are ambiguous; resolve each by one exact ternary rank comparison ($O_a(\ell^2)$ bits each).

---

## 6. Parameter Balancing, Accounting, and Proof of Theorems 1–2

Fix explicit constants $C_0 = a_2 + 3$, $C_1 = C_3 = C_5 = a + a_1 + 6$, $C_A = a + 2 a_1 + 3$, $C_{A_0} = 8(C_1 + C_3 + a_1 + 10)$, $C_B = \lceil\sqrt{16 C_{A_0}(C_5 + a_1 + 10)} + C_A + 10\rceil$, and $C_L = \lceil 2(200 C_0 + C_{A_0}/3 + C_1 + a_1 + a + 20)\rceil$.

Let $S := s + d + 1$ with $s$ as in (12). Note $\Lambda \le S \ln\ell$ for large $N$.

**Case 1 (Main regime: $S^2 \beta^3 \le c_a N / \ell^{22}$ for a small $c_a > 0$ depending only on $a$).** Choose
$$h := \left\lceil N^{4/7} S^{6/7} \beta^{2/7} \ell (\ln\ell)^{-6/7} \right\rceil, \qquad K := \left\lceil \frac{h^3 (\ln\ell)^2}{N S^2 \ell^3} \right\rceil \asymp N^{5/7} S^{4/7} \beta^{6/7} (\ln\ell)^{-4/7},$$
and set
$$m := \left\lceil \frac{h}{d+1} \right\rceil, \quad A_0 := \lceil C_{A_0} h \ell \rceil, \quad B := \lceil C_B h \ell \rceil, \quad u := 200 K, \quad L := \lceil C_L K \ell \rceil, \quad v := \lceil 4\sqrt{2 N u} \rceil.$$
We verify all hypotheses of Sections 2–4:
- $h \ge 20 S^2 \ell$ (so $P_{\max} \ge 10 P_{\min} \ell$ in Proposition 3.2), because $h/(S^2 \ell) \asymp (N^4 \beta^2 / (S^8 (\ln\ell)^6))^{1/7} \gg 1$ since $S^2 \le N/\beta^3 \le N$.
- $K \ge \max(C_B, C_{A_0}/3) h \ell$ (so $B \le K$ and $\gamma = A_0/(12 K) \le 1/4$), because $K/(h\ell) \asymp N^{1/7} \beta^{4/7} (\ln\ell)^{2/7} / (S^{2/7} \ell^2) \ge (N \beta^4 / (S^2 \ell^{14}))^{1/7} \gg 1$.
- $M_{\max} = (d+1) m \le h + d + 1 \le 2h$, so $u = 200 K \ge M_{\max} + 1$, and all inequalities in (7) and (14) hold by the definitions of $C_{A_0}, C_B, C_L$.

Now account for all six communication costs in Theorem 2:
1. **Band exchanges.** At stage $r$, every suffix index remaining at stage $r+1$ exceeds $b'_r + B \ge H_r + K + B$, so $H_{r+2} > H_r + 2K + 2B$, hence the counting intervals $H_r + [K-B, 2K+B]$ and $H_{r+2} + [K-B, 2K+B]$ are strictly disjoint. Each index is counted at most twice in (13), so the total number of band indices is at most $8 N B / K$, costing
   $$O_a\!\left(\frac{N h \ell}{K} \beta\right) = O_a\!\left(N^{6/7} S^{2/7} \beta^{3/7} \ell^2 (\ln\ell)^{-2/7}\right) \text{ bits}.$$
2. **Kernel determining coordinates.** Blocks are pairwise disjoint, so $\sum s_b^2 \le (\sum s_b)^2 \le 4 N^2$. By Proposition 3.2, exchanging all determining sets costs
   $$O_a\!\left(\frac{N^2 S^2 \ell^4}{h^2 (\ln\ell)^2} \beta\right) = O_a\!\left(N^{6/7} S^{2/7} \beta^{3/7} \ell^2 (\ln\ell)^{-2/7}\right) \text{ bits}.$$
3. **List equality fingerprints.** Each recovered block contains at least $m$ indices, so there are at most $\lfloor 2N/m \rfloor + 1$ stages. At $O_a(\ell)$ bits per candidate and $\le 4N/v$ candidates per stage, this costs
   $$O_a\!\left(\frac{N^2 \ell}{m v}\right) = O_a\!\left(\frac{N^{3/2} (d+1) \ell}{h \sqrt{K}}\right) \ll N^{6/7} S^{2/7} \beta^{3/7} \ell^2 (\ln\ell)^{-2/7} \text{ bits}$$
   (since $h K \ell \gg N S$).
4. **Terminal point location.** Costs $O_a((h + L + \Lambda)\ell^4) = O_a(K \ell^5)$ bits. Under $S^2 \beta^3 \le c_a N / \ell^{22}$, we have $K \ell^5 \le \sqrt{N K}\,\ell^2 = O_a(N^{6/7} S^{2/7} \beta^{3/7} \ell^2 (\ln\ell)^{-2/7})$.
5. **Terminal exact repairs.** Fewer than $v$ exact rank comparisons cost $O_a(v \ell^2) = O_a\!\left(N^{6/7} S^{2/7} \beta^{3/7} \ell^2 (\ln\ell)^{-2/7}\right)$ bits.
6. **Small-suffix exit.** If the suffix shrinks below $m$ terms, exchanging the remaining terms costs $O(m \beta) \le O(h \beta) \ll N^{6/7} S^{2/7} \beta^{3/7} \ell^2$ bits.

**Case 2 (Fallback: $S^2 \beta^3 > c_a N / \ell^{22}$).** Skip block recovery and evaluate all $p \le 2N$ nodes directly by exact rank comparison in $O_a(N \ell^2)$ bits. Because $N < c_a^{-1} S^2 \beta^3 \ell^{22}$, we have $N = N^{6/7} N^{1/7} < c_a^{-1/7} N^{6/7} S^{2/7} \beta^{3/7} \ell^{22/7}$, so $O_a(N \ell^2) = O_a(N^{6/7} S^{2/7} \beta^{3/7} \ell^{36/7}) \le O_a(N^{6/7} S^{2/7} \beta^{3/7} \ell^6)$.

This proves **Theorem 2**.

**Proof of Theorem 1.** If the left-hand side of (1) exceeds $c N$, there is nothing to prove; otherwise $\sum_\lambda J_\lambda \le N$, so the total number of invocations of Theorem 2 across all reads, cuts, signs, and $O_a(\ell)$ dyadic scales is $O_a(N \ell)$. Applying Theorem 2 with $\beta = O_a(\ell)$ to each invocation, capping all budgets (aborting on overflow), and taking fresh public coins with per-test failure probability $N^{-C_{\mathrm{err}}}$ (for $C_{\mathrm{err}}$ large enough) yields total prefix simulation error at most $1/100$ even along adaptive paths, at total prefix bit cost
$$O_a(\ell) \cdot \sum_\lambda J_\lambda \cdot O_a\!\left(N^{6/7} S_\lambda^{2/7} \ell^{3/7 + 36/7}\right) = O_a(\ell^7) \sum_\lambda J_\lambda \, N^{6/7} S_\lambda^{2/7}.$$
All read comparison outputs are public, so the public candidate induction of [sprint/residue_span.md, Section 2](../residue_span.md) and the distinct-input Match3 non-disjointness reduction of [sprint/uniform_grid.md, Section 6](../uniform_grid.md) simulate non-disjointness on $\lfloor N/4 \rfloor$ bits with error at most $1/3 + 1/100 + 1/100 < 2/5$, requiring $\Omega(N)$ bits of communication. This proves (1). $\square$

---

## 7. Independent Computational Verification

All algebraic, $p$-adic, analytic, and protocol steps were independently verified in [test_poly_window.py](test_poly_window.py) (zero external dependencies; full log in [test_output.txt](test_output.txt)):

1. **Test 1 ($p$-adic residue filter & operator identity):** 23,932 exact rational/integer checks of Lemma 3.1 across $d \in \{0,\dots,4\}$, $s \in \{1,2,3\}$, $p \ge s+d+1$; explicit counterexample confirming necessity of $p \ge s+d+1$; exact check of $P(-Q^{-1}\partial_t)(D e^{-Qjt})|_{t=0} = \sum (-Q^{-1})^m d_m P^{(m)}(j)$ and $Q_+^d$ integrality for $Q \in \{1/8, 1/2, 1, 2, 8\}$.
2. **Test 2 (Iterative residue kernel & Gram bound):** Exact rational RREF verification of $(\dim\ker A) t_p^2 \le \|A^\top A - t_p I\|_F^2$, exact jet-kernel congruence mod $p^s$ at every division-by-$t$ iteration $k = 0, \dots, d$ with $Q = 4 > 1$, and unique zero recovery from determining coordinates.
3. **Test 3 (Adversarial near-roots under shift):** Explicit integer polynomial $D_{\mathrm{adv}}(t)$ of degree $3$ with $D_{\mathrm{adv}}(3/2) \ne 0$ whose shifted operator image $\widetilde{D}_{\mathrm{adv}}$ vanishes identically at $t = 3/2 \in [1, 2]$, confirmed killed by both exact degree annihilation $(\partial_t - \alpha_i)^{d_i}$ (constant $7.5 \times 10^9$) and $d+1$ separated subintervals.
4. **Test 4 (Vertical Gaussian contour integral):** Composite trapezoidal quadrature verifying Lemma 2.2 ($J_0, \dots, J_5$) and exact integer extraction $Q_+^d \sum_{\mu_i < b} P_{i,l}(0)$ for polynomial-exponential sums at both $Q = 2$ and $Q = 1/2$.
5. **Test 5 (End-to-end varying-cut simulation):** 20 two-party instances with sign-changing denominators $q(t)$, poles, exact prefix cancellations, and 100-digit `Decimal` ground truth confirming exact ternary sign agreement.
6. **Test 6 (Asymptotic inequality verifier):** Simultaneous verification of all 12 analytic/algebraic inequalities and sublinearity ($\text{cost}/N < 1$) across polylogarithmic and polynomial regimes up to $d, H = N^{0.4}$ (`total_cost / N = 8.66e-5`).
