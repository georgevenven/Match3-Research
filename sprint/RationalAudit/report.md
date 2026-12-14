# Adversarial Audit of `sprint/rational_depth.md`

**Target:** [rational_depth.md](../rational_depth.md) (with linked local proofs [scalar_depth.md](../scalar_depth.md), [oscillation.md](../oscillation.md), and [direct-product.md](../direct-product.md)).  
**Independent Verification Script:** [audit_checks.py](audit_checks.py).

---

## 1. Executive Verdict

**The proof withstands adversarial refutation.** Conclusions (1) and (2) hold as stated. The core architecture—Bombieri–Pila with error allowance (Section 1), centered algebraic Wronskian conditioning (Section 2), analytic Lagrange interpolation into Taylor–Lagrange derivative recovery with $Z$-coefficient tail/filler elimination (Section 3), and moment-arrangement plus constant-cut encoding (Sections 4–5)—is mathematically sound.

We identified **one genuine wording/quantifier defect** (Section 4 line 162, easily repaired) and **three minor omitted verifications** in Section 2 (all true and easily filled). Beyond auditing, we establish:
1. **Rigorously sharper bounds**, including an immediate improvement to $r = \widetilde\Omega_{a,D}(N^{1/2^{D-1}})$ under joint success via (2), exp-polylog sender biases $w_i \in [e^{-\ell^c},1]$, and polylog reductions from $O_a(r\ell^{38})$ to $O_a(r\ell^{20})$ at $s_0=0$ (and $L_1: \ell^{18} \to \ell^5$).
2. **A sharp dichotomy for vector query curves $\gamma(t) \in \mathbb Q(t)^d$**, pairing an explicit $D=1, r=1$, $1$-cut Match3 refutation on the affine line $\gamma(t)=(t,1)$ with three rigorous positive generalizations (conical + exp-polylog bias, bounded-envelope affine lines, and fixed-degree polynomial curves under polylog spread and common-denominator values).

---

## 2. Adversarial Audit of Sections 1–5 and Conclusions (1)–(2)

### 2.1 Section 1 (Bombieri–Pila Determinant Method & Factor Height)
* **Height & spacing (line 35):** For $q = p_q/d_q \in [N^{-a}, N^a]$, dyadic $Q \in [N^{-a}/2, N^a]$ yields $O_a(\ell)$ intervals; $t=q/Q$ has numerator/denominator $\le 2N^{2a}$, $\lambda_i=Q(k_i-k_*)\le 0$ has height $\le 4N^{3a}$, and distinct $t$'s satisfy $|t-t'| \ge N^{-3a}$.
* **Analytic & perturbation bounds (lines 46–54):** On $|t-t_{\mathrm{mid}}|\le 1/2$, $\operatorname{Re}(t)\ge 9/16>0$ and $|t|\le 39/16$, so $|T|,|Z|\le N^{a+1}$ and $M=(3N^{a+1})^d = \exp(O_a(d\ell))$. In the rescaled variable $z = 2(t-t_{\mathrm{mid}})$, nodes satisfy $|z_k|\le 1/8$. Ordering distinct powers $0\le m_1<\dots<m_b$ and bounding $m_j\ge j-1$ rigorously yields $(b!)^2 M^b (8/7)^b 8^{-b(b-1)/2}$. With $d=\lceil C_a\ell\rceil$ and $b=(d+1)^2$, $b^2 \sim C_a^4\ell^4$ dominates $bd\ell \sim C_a^3\ell^4$ and $2b\log b$. Multilinearity gives perturbation $\exp(O_a(bd\ell+b\log b)-L_0)$; $L_0 = \Theta_a(\ell^4)$ already suffices (the paper's $\ell^5$ has slack). Verified numerically in `check_section_1()`.
* **Factor height (line 56):** Kronecker substitution $t=x, y=x^{2d+1}$ has zero monomial collisions for $0\le i,j\le d$, univariate degree $D_x \le 2d^2+2d$, and $\mathrm{lc}(\tilde F)\mid \mathrm{lc}(\tilde P)$. Cauchy's root bound gives $\log H(F) \le (D_x+1)\log(2(1+H(P))) = O_a(\ell^6)$, sound though loose (see Section 3.3).

### 2.2 Section 2 (Nonvanishing, Wronskian Height, and Point Choice)
* **Nonvanishing over $\mathbb Q$ vs $\mathbb C$ (lines 74–78):** Checked adversarially against factors $P \in \mathbb Z[t,y]$ that are irreducible over $\mathbb Q$ yet reducible over $\mathbb C$. On *any* local analytic branch $\phi$ of $P$, $A(t)+\phi(t)B(t)=0$ implies $P(t,R(x))=0$ formally in $\mathbb C(t,x)$ ($x=e^{t/b_0}$). A constant root $R\equiv \alpha\in\mathbb C$ would force its minimal polynomial over $\mathbb Q$ to divide all $t$-coefficients of $P(t,y)$, contradicting $\mathbb Q$-irreducibility and $t$-dependence. Thus $W$ vanishes on *no* complex branch of $P$, so $\gcd_{\mathbb Q(t)[y]}(P,W)=1$ and $\operatorname{Res}_y(P,W)\ne 0$.
* **Implicit differentiation & height (lines 82–96):** Differentiating $B_j/P_y^{2j}$ with $\frac{d}{dt}=\frac{1}{P_y}(P_y\partial_t - P_t\partial_y)$ yields
  $$B_{j+1} = P_y(P_y\partial_t - P_t\partial_y)B_j - 2j B_j(P_y\partial_t - P_t\partial_y)P_y$$
  exactly (verified symbolically to $<10^{-110}$ for $j=0,\dots,6$ on $y^3-ty-1=0$ in `check_section_2()`). Degree $\le 2(j+1)d_0$ and $\log\|B_j\|_1 = O(j(d_0+\log(2+j)))$. Clearing $q_i^{2m}$ and $P_y^{4m}$ column-by-column yields entries of degree and log-norm $O(m\,\mathrm{polylog}(N))$, so $\deg W$ and $\log\|W\|_1$ are $O(m^2\,\mathrm{polylog}(N))$ (since $\log((2m)!)=O(m\ell)$ for $m\le N$).
* **Omitted verification #1 — Resultant specialization under $\mathrm{lc}_y(W)(t_0)=0$ (lines 98–102):** Line 98 avoids zeros of $\mathrm{lc}_y(P)$, $\operatorname{Res}_y(P,P_y)$, and $\operatorname{Res}_y(P,W)$, but does not avoid zeros of $\mathrm{lc}_y(W)$. If $\mathrm{lc}_y(W)(t_0)=0$, the specialized degree drops to $d'_W < d_W$. Because $\mathrm{lc}_y(P)(t_0)\ne 0$, the Sylvester determinant satisfies
  $$\operatorname{Res}_y(P,W)(t_0) = \mathrm{lc}_y(P)(t_0)^{d_W - d'_W}\,\operatorname{Res}_y\big(P(t_0,\cdot), W(t_0,\cdot)\big) \ne 0,$$
  so $W_0(y) \not\equiv 0$ and $|\operatorname{Res}_y(P_0, W_0)| \ge 1$ still hold verbatim (verified via exact rational Sylvester determinants in `check_section_2()`).
* **Omitted verification #2 — Leading coefficient on the disk & $d_P=1$ (line 100):** Line 63 asserts $|\mathrm{lc}_y(P)(t)| \ge e^{-L_1}$ on the disk $|t-t_0|\le e^{-L_1}$ (essential for line 134), while line 100 only checks it at $t_0$. Adding the one-line Lipschitz bound $|\mathrm{lc}_y(P)(t)-\mathrm{lc}_y(P)(t_0)| \le e^{-L_1}\exp(\mathrm{polylog}(N)) < \frac12|\mathrm{lc}_y(P)(t_0)|$ closes this. When $d_P=1$, mutual root distance is vacuous, $|P_y(t_0,\alpha)|=|\mathrm{lc}_y(P)(t_0)|\ge q_0^{-d_0}$, and Rouché works on radius $\rho=1/4$.
* **Uniformity in $m\le N$:** The exclusion polynomial has degree $\le m^2\,\mathrm{polylog}(N) \le N^2\,\mathrm{polylog}(N)$, so the regular grid point $t_0$ has $\log q_0 = O(\ell)$ independent of $m$. Undoing $q_0^{\deg_t W}$, $\prod q_i^{4m}$, and $|P_y(t_0,\alpha)|^{4m^2}$ keeps $|\det M(t_0,\alpha)| \ge \exp(-m^2\,\mathrm{polylog}(N))$, and Cramer's rule gives $\|M(t_0,\alpha)^{-1}\|_\infty \le \exp(m^2 L_1)$ with $L_1$ independent of $m$.

### 2.3 Section 3 (Analytic Interpolation, Derivative Recovery, Tail & Filler Cases)
* **Analytic interpolation (lines 124–128):** Since $G(t)=Z(t)^{d_1}P(t,T(t)/Z(t))$ is real-valued on $I$ and entire with $|G(z)|\le \exp(\mathrm{polylog}(N))$ on the $1/2$-neighborhood of $I$ ($\operatorname{Re}(z)\ge 1/2$), real Lagrange remainder $\frac{G^{(u)}(\xi)}{u!}\prod_{k=1}^u (t-t_k)$ plus Cauchy on $|z-\xi|=1/2$ gives exact factor $2^u\cdot 8^{-u} = 4^{-u}$. On clustered rational hits ($|t_k-t_j|\ge N^{-3a}$), $|\ell_k(t)|$ genuinely reaches $(N^{3a}/u)^u$ (verified in `check_section_3()`), confirming $L_2 = \Theta_a(u\ell + L_0)$ is tight for Lagrange interpolation.
* **Branch isolation & derivative recovery (lines 130–144):** $t_0$ lies in the middle half of $I$, so $|t-t_0|\le e^{-L_1}$ has $\operatorname{Re}(t) \ge 1 + 1/32 - e^{-L_1} > 1$. On $|t-t_0|\le e^{-L_1}/2$, $E = 10^5(d_1+1)M_0$ forces $|f(t)-\phi_k(t)| \le e^{-10^5 M_0} \ll \frac12 e^{-L_1}$, locking onto one branch $\phi$ determined without knowing the multiplicities (since every actual symbol has $m_i\ge 1$, the occupied key set and $k_*$ are deterministic given $X$, tape, and prior table). With $\delta = \exp(-200 M_0/h)$ and $4h$ nodes $t_0+j\delta$, Cauchy truncation error is $\le 2e^{2L_1}(4h\delta e^{L_1})^{4h} \le e^{-700 M_0}$, and restoring $l!\delta^{-l}$ for $l<2h$ yields $|R^{(l)}(t_0)| \le e^{-299 M_0} < e^{-100 M_0}$ uniformly for $2\le h\le N$ (since $14h\ell \ll h^2 L_1 = M_0$). Verified in `check_section_3()`.
* **Tail case $m < h$ (lines 148–154):** Every omitted exponent has $\lambda < -20 M_0$. Since $\operatorname{Re}(t)\ge 1$ on $|t-t_0|\le e^{-L_1}$, $|R_{\mathrm{tail}}^{(l)}(t_0)| \le (2m)! e^{2m L_1} e^{-20 M_0 + 2L_1} < e^{-17.5 M_0} < e^{-10 M_0}$ (even at $h=2, m=1$). Applying $\|M^{-1}\|_\infty \le e^{m^2 L_1} < e^{M_0}$ forces all near coefficients $< e^{-8 M_0}$, contradicting that the $\lambda=0$ second coefficient $-\sum_{i:\lambda_i=0} m_i w_i$ has magnitude $\ge N^{-a}$ (crucially immune to arbitrary cancellation in $v_i$, verified with $v_i\equiv 0$ in `check_section_3()`). Thus $m<h$ has **probability zero**. Note also: if $h > 3n+1$, then $m \le 3n+1 < h$ automatically routes to this zero-probability case.
* **Filler case $m = h$ (lines 155–156):** At most one of the $h$ selected near levels ($-20M_0\le \lambda_j \le 0$) contains exclusively the filler $F$, leaving $k \in \{h-1,h\}$ selected ordinary symbols. Freezing all other ordinary counts gives at most $k+1 \le h+1$ possible filler counts $m_F^*$. Fixing $(\phi, m_F^*)$ and subtracting two valid count vectors **cancels all frozen ordinary terms, the filler $F$, and every tail term identically** (zero tail error!). Inverting $M$ bounds $\|\Delta c\|_\infty \le 2e^{-99 M_0}$, whereas any nonzero $\Delta m_{s_j}\in\{\pm 1\}$ changes the second coefficient by $e^{\lambda_j t_0} w_{s_j} \ge e^{-40 M_0} N^{-a} \gg 2e^{-99 M_0}$. Hence at most one assignment works per $(\phi, m_F^*)$, yielding probability $\le d_1(k+1)2^{-k} \le d_1(h+1)2^{-(h-1)}$. Verified exhaustively with a filler-only level in `check_section_3()`.

### 2.4 Sections 4–5 and Conclusions (1)–(2)
* **Defect found (line 162 — Dirichlet approximation on constant cuts):** Line 162 states: *"Also apply the constant-cut bound (3) of `oscillation.md` to all possible rational cuts, of which there are $N^{O_a(1)}$."* When $v_i\in\mathbb R$ is irrational (allowed by line 3), Dirichlet's theorem produces rationals $\theta$ of height $\le N^a$ with $0 < |v_i-\theta| < N^{-2a} \ll N^{-a}$ (explicit example in `check_sections_4_5()`: at $N=100, a=2$, $|\sqrt{2} - 8119/5741| = 1.07\times 10^{-8} \ll 10^{-4}$), violating the $|v_i-\theta|\ge N^{-a}$ hypothesis required by `oscillation.md`.  
  **Fix:** Restrict the union bound to the cuts $\theta$ *occurring in the actual receiver cut lists of the fixed candidate table*. Given fixed $X$, tape, and valid candidate table (invalid tables are already discarded at line 160), this cut set is fixed prior to sampling multiplicities, has size $\le 3N^{2a} = N^{O_a(1)}$, and obeys $|v_i-\theta|\ge N^{-a}$ for every $v_i\ne \theta$.
* **Encoding & $X$-independence (lines 164–177):** For $\lambda_i \ge -U$ with $U = 2L_2 + C_a\ell$ and Taylor degree $\lceil 20 U\rceil$, $(2eU/(20U))^{20U} \ll e^{-U}$, so $\widehat Z(t) \ge \frac12 N^{-a} > 0$ and $|\widehat f(t)-f(t)| \le 4N^{2a+1}e^{-U} \le e^{-L_2}/8$. Crucially, the linear forms $\sum_r t^r M_r^{(T)} - \theta \sum_r t^r M_r^{(Z)}$ depend only on candidate receiver $(q,\theta)$, **not** on $X$ or $k_*$, and are invariant under common positive rescaling of $w_i$. Distinct cuts are $\ge N^{-2a} \gg e^{-L_2}$ apart, so at most one cut is flagged per query. Priority (named constant cuts $>$ individual corrections $>$ $\widehat f$) handles exact ties and inactive receivers cleanly.
* **Conclusions (1) and (2) (lines 179–184):** Iterating $s_{j+1} \le r(s_j+1)^2 \ell^{O_a(1)}$ from $s_0=0$ gives $s_D \le r^{2^D-1}\ell^{O_{a,D}(1)}$. Markov ($1 - \frac{1/3}{5/12} = 1/5$) and Hoeffding ($\exp(-2n/144) = e^{-n/72}$) yield $s_D = \Omega(N)$, proving (1). For (2), with $n=\lfloor N/8\rfloor$, $K=4N^2$, $P=t\lfloor n/t\rfloor \le n$, all $4P+t+1$ tags are distinct mod $N^4$, max offset is $Pt \le N^2/64 \ll K$, max triple sum is $< 193 N^2 \ll N^4/2$, and filler count $\ge N/4 \ge 1$ (verified exhaustively for $N\in\{64,128,256\}$ in `check_sections_4_5()`). Public counts allow Alice and Bob to simulate the last layer in $O(tC)$ bits with joint success $> 2^{-s_{D-1}}/2$, so Klauck's strong direct product theorem proves (2).

---

## 3. Rigorously Sharper Parameters

### 3.1 Stronger Depth Exponent for All-Scalar-Rational Networks Under Joint Success
Conclusion (1) gives $r = \widetilde\Omega_{a,D}(N^{1/(2^D-1)})$ under marginal $2/3$ accuracy. When **joint** $2/3$ accuracy is required, every scalar rational read compares $f(q)$ against a strictly increasing list of at most $3N^{2a}$ cuts, so its complete ternary sign vector is determined by binary search in $\le 2a\log_2 N + 3$ exact-mean threshold tests. By [direct-product.md](../direct-product.md), a scalar rational last layer has one-target communication cost $C = O_a(r\log^2 N)$. Substituting into (2) immediately yields:
$$r^{2^{D-1}-1}\cdot r \ge N/\ell^{O_{a,D}(1)} \implies r = \widetilde\Omega_{a,D}\!\left(N^{\,1/2^{D-1}}\right) \qquad (D \ge 2),$$
nearly doubling the exponent in (1) at every depth ($N^{1/2}$ vs $N^{1/3}$ at $D=2$; $N^{1/4}$ vs $N^{1/7}$ at $D=3$; $N^{1/8}$ vs $N^{1/15}$ at $D=4$).

### 3.2 Extension to Exp-Polylog Sender Factors (Polylogarithmic Sender Biases)
The assumption $w_i \in [N^{-a}, 1]$ (logarithmic bias spread $a\ln N$) can be weakened rigorously to **$w_i \in [e^{-\ell^c}, 1]$** for any fixed $c\ge 1$ (polylogarithmic bias spread $\ell^c$). Taking $d=\lceil C_a\ell^c\rceil$ in Section 1 ($b^2 \sim \ell^{4c}$ still dominates $bd\ell^c$), $L_1 \ge 100\ell^{c+1}$ in Section 3, and $z = \lceil C h\ell^c\rceil$ in `oscillation.md` preserves both (1) and (2) verbatim.

### 3.3 Tightening the Polylogarithmic Factors ($L_1: \ell^{18}\to \ell^5$; $s_1: r\ell^{38}\to r\ell^{20}$)
Four elementary, 100% rigorous tightenings drastically shrink the hidden polylog exponents in (10):
1. **Mahler measure on $P(x, x^{d+1})$ for factor height (Section 1):** Since $M(\tilde F) \le M(\tilde P) \le \|\tilde P\|_2 \le (d+1)H(P)$ and $H(F)=\|\tilde F\|_\infty \le 2^{d^2+2d}M(\tilde F)$, we obtain $\log H(F) \le \log H(P) + O(d^2) = O_a(\ell^4)$ (down from $O_a(\ell^6)$ via Kronecker–Cauchy; verified in `check_section_1()`). This cuts the number of possible factors from $2^{O_a(\ell^8)}$ to $2^{O_a(\ell^6)}$, reducing $c'$ from $8$ to $6$.
2. **Separate degree/height tracking + Mahler measure in $\operatorname{Res}_y(P_0, W_0)$ (Section 2):** Tracking $d=\deg P=O_a(\ell)$ separately from $H_0=\log H(F)=O_a(\ell^4)$ gives $\deg W = O(m^2 d)$ and $\log\|W_0\|_1 = O(m^2 H_0)$. Using $|\mathrm{lc}(P_0)|\prod_\beta \max(1,|\beta|) = M(P_0) \le \|P_0\|_2 = \exp(O(H_0))$ in the resultant product yields
   $$\log|W_0(\alpha)|^{-1} \le d_P\log\|W_0\|_1 + (\deg W_0)\log M(P_0) = O(m^2 d H_0) = O_a(m^2\ell^5),$$
   reducing $L_1$ from $O_a(\ell^{18})$ (under the paper's unified $d_0=H_0=O_a(\ell^6)$) to **$O_a(\ell^5)$**.
3. **Eliminating multiplicative $\deg_y P$ from $E, u, L_2, U$ (Section 3):** Because distinct branches satisfy $|\phi_j(t)-\phi_k(t)| \ge e^{-L_1}$, at most one branch $\phi_{k^*}$ lies within $\frac12 e^{-L_1}$ of $f(t)$, and every other branch has $|f(t)-\phi_k(t)| \ge \frac12 e^{-L_1}$. Thus
   $$|f(t)-\phi_{k^*}(t)| \le \frac{|P(t,f(t))|}{|\mathrm{lc}_y(P)(t)|\,(\frac12 e^{-L_1})^{d_1-1}} \le 2^{d_1-1} e^{-E + d_1 L_1}.$$
   Setting $E = 10^5 M_0 + 2 d_1 L_1$ replaces the multiplicative factor $(d_1+1)=\Theta_a(\ell)$ by an additive term (verified in `check_section_3()`), saving a full factor of $\ell$ in $E, u, L_2, U$, and $s'$.
4. **Finer subinterval splitting (Section 1):** Splitting $[1,2]$ into $K=\lceil \ell^c\rceil$ subintervals replaces $8^{-b(b-1)/2}$ by $K^{-b(b-1)/2}$, allowing $d = O_a(\ell/\log\ell)$ at only polylog interval cost.

Combined (using 1–3), recurrence (10) sharpens from $s' \le O_a(r(s+\ell^8)^2 \ell^{22})$ to **$s' \le O_a(r(s+\ell^6)^2 \ell^8)$** (at $s_0=0$: $O_a(r\ell^{20})$ vs $O_a(r\ell^{38})$).

### 3.4 Structural Diagnosis of the $m^2 \to m$ Barrier ($N^{1/(2^D-1)}$ vs $N^{1/D}$)
Every step in Sections 3–4 is linear in $M_0$; the *sole* source of $s' \propto s^2$ (giving $2^D-1$ instead of $D$) is the $m^2$ in Section 2's $\exp(m^2 L_1)$. Exact numerical checks (`check_section_2()`) expose a sharp dichotomy:
* **Determinant barrier is intrinsic:** For $\lambda_j = -j/100$, $\log|\det M(t_0)|$ genuinely scales as $-\Theta(m^2\log 100)$. Even after dividing out the squared Vandermonde $V(\lambda)^2$, the remaining algebraic Hankel-type factor $\det M / V(\lambda)^2$ involves $\sum_{l=0}^{m-1} 2l = \Theta(m^2)$ derivatives of $\phi$, so its degree in $(t,y)$ is still $\Theta(m^2 d)$. Any Cramer/resultant proof bounding $\|M^{-1}\|_\infty$ via $|\det M|^{-1}$ alone is therefore **intrinsically stuck at $\exp(\Theta(m^2))$**.
* **True inverse norm scales linearly:** Across clustered, spread, mixed, and geometric exponents, $\log\|M(t_0)^{-1}\|_\infty$ empirically grows only as **$O(m)$** (e.g., $\approx 4.2 m$ for $\lambda_j=-j/100$), because cofactors share the $m^2$-scale determinant factors.
* **Special case $\deg_y P = 1$:** When $P(t,y)=a(t)y-b(t)$ is linear in $y$, $R(t)=a(t)T(t)-b(t)Z(t)$ is an exponential polynomial with degree-$\le d$ coefficients, where iterated Rolle (generalizing `oscillation.md`) gives a rigorous **linear-in-$h$** zero bound $O_a(h d\ell)$. Extending linear-in-$h$ to $\deg_y P \ge 2$ remains the main open technical bottleneck to reaching $r=\widetilde\Omega_{a,D}(N^{1/D})$.

---

## 4. Generalizations to Vector Query Curves $\gamma(t) \in \mathbb Q(t)^d$

Consider scores $s_i(t) = \langle \gamma(t), k_i \rangle$ along a 1D rational/polynomial curve $\gamma(t) \in \mathbb Q(t)^d$ with rational $t, k_i$ of height $\le N^a$.

### 4.1 Sharp Negative Barrier: Even an Affine Line Breaks Depth 1
**Counterexample (verified in `check_vector_query_curves()`):** Take the **degree-1 affine line** $\gamma(t) = (t, 1) \in \mathbb R^2$. On Section 4's Match3 hard inputs ($n=\lfloor N/8\rfloor$), assign:
* $A_j^{(b)}$: key $k = M(2j, -j^2)$ with $M = \lceil 10\ln N\rceil$ (height $O(N^2\log N) \le N^3$), value $v = b$, $w = 1$;
* $B_j, T_j, F$: key $k = (0, -M(n+2)^2)$, value $v = 0$;
* Receiver $T_i$: query $q_i = \gamma(i) = (i, 1)$.

Then $\langle q_i, k_{A_j}\rangle = M i^2 - M(i-j)^2$, giving $f(q_i) = X_i \pm O(N^{-9})$. A **single layer ($D=1$), $r=1$ read, and $1$ constant cut ($\theta=1/2$)** decodes all $n$ bits with $100\%$ accuracy for every multiplicity vector $m_i\in\{1,2\}$ (verified over 50 trials at $N=128$, max error $2.10\times 10^{-21}$).

More generally, *any* non-radial $C^2$ curve ($\gamma(t)\wedge \gamma'(t)\not\equiv 0$) admits supporting hyperplanes producing $\Omega(N)$ upper-envelope breakpoints on polynomial-height keys, refuting any unconditional extension without constraining either upper-envelope complexity or non-radial logit spread.

### 4.2 Three Rigorous Positive Generalizations

1. **Radial / conical curves with exp-polylog transverse bias:**
   If $\gamma(t) = \psi(t) v_0 + u$ (or a menu of $J$ such curves) with $\psi\in\mathbb Q(t)$ of bounded degree/height and $|\langle u, k_i\rangle| \le \ell^c$, reparameterizing by $q=\psi(t)$ and absorbing $e^{\langle u,k_i\rangle}$ into $w_i \in [e^{-\ell^c}, 1]$ (Section 3.2) recovers (1)–(2) with $rJ$ in place of $r$.

2. **Affine query lines $\gamma(t) = u + t v$ with bounded upper-envelope complexity $K_{\mathrm{env}}$:**
   Write $s_i(t) = \alpha_i + t\beta_i$. Suppose the upper envelope of $\{s_i(t)\}$ has at most $K_{\mathrm{env}}$ pieces on the query range. Breakpoints are rationals of height $O(N^{4a})$. Partition each envelope piece $[A,B]$ into $O_a(\ell)$ dyadic subintervals approaching $A$ and $B$ (so each $1/2$-rescaled disk stays inside the vertical strip $\operatorname{Re}(t)\in[A,B]$). Two exact affine properties carry **Sections 1–3 verbatim**:
   * **Vertical-strip nonpositivity:** $\operatorname{Re}(\tilde\alpha_i + z\tilde\beta_i) = \tilde\alpha_i + (\operatorname{Re} z)\tilde\beta_i \le 0$ on the entire vertical strip $\operatorname{Re}(z)\in[A,B]$.
   * **Linearity tail bound:** For any affine $\Delta_i \le 0$ on $[u_0-1/2, u_0+1/2]$ and $|u-u_0|\le e^{-L_1}$, $\Delta_i(\operatorname{Re} u) \le (1-2e^{-L_1})\Delta_i(u_0)$, so tail senders ($\Delta_i(u_0) < -20 M_0$) remain $\le e^{-19 M_0}$ on the entire complex disk (verified in `check_vector_query_curves()`).
   If additionally the bias spread on each piece is $\le \ell^c$ (for the constant-cut `oscillation.md` step), Conclusions (1)–(2) hold with $r K_{\mathrm{env}}$ replacing $r$.

3. **Fixed-degree polynomial curves $\gamma(t) \in \mathbb Q[t]^d$ ($\Delta = \deg\gamma \ge 2$):**
   * **Section 2 generalizes completely:** For distinct degree-$\le \Delta$ score polynomials $s_j(t) = \langle \gamma(t), k_j\rangle \in \mathbb Q[t]$ (mod constants), nonvanishing holds by a multivariate lexicographic argument in $x_k = e^{t^k/b_0}$ ($1\le k\le \Delta$): in any vanishing relation $\sum_{\mathbf n\in S} p_{\mathbf n}(t) \prod_{k=1}^\Delta x_k^{n_k} \equiv 0$, dividing by the lexicographically largest exponent (highest $n_\Delta$, then $n_{\Delta-1},\dots$) and sending real $t\to+\infty$ forces every $p_{\mathbf n}\equiv 0$. Derivatives of $e^{s_j(t)-s_j(t_0)}$ are Bell polynomials in $s'_j(t),\dots,s^{(\Delta)}_j(t)$ of degree $\le l(\Delta-1)$ and log-height $O(l(\ell+\log l))$, preserving the $m^2\,\mathrm{polylog}(N)$ Wronskian height bound (verified for $\Delta=2$ in `check_vector_query_curves()`).
   * **Two genuinely new obstructions for $\Delta \ge 2$:**
     (i) *Complex-disk blowup:* Even when $s_i(t)-s_*(t)\le 0$ on all of $\mathbb R$ (e.g. $-c(t-t_1)^2$), $\operatorname{Re}(-c(t_1+iy)^2) = +cy^2$ explodes exponentially on any $O(1)$-disk when $c$ is polynomial (verified in `check_vector_query_curves()`).
     (ii) *Constant-cut Rolle blowup:* Eliminating $m$ exponentials with degree-$\Delta$ exponents takes $\sum_{k=1}^m \Delta^{k-1} = \Theta(\Delta^m)$ differentiations, exponential in $m$ for $\Delta\ge 2$ if arbitrary real $v_i$ allow arbitrarily tiny nonzero combinations.
   * **Rigorous theorem for $\Delta \ge 2$:** Suppose $\gamma(t)\in\mathbb Q[t]^d$ has fixed degree $\Delta$ with $\gamma(0)=0$ (so $s_i\equiv s_j \pmod{\text{const}} \iff s_i = s_j$), total score spread $|\langle\gamma(z), k_i\rangle| \le \ell^c$ on the $1/2$-neighborhood of $[1,2]$, and $v_i, w_i$ lie on a common-denominator rational grid of denominator $\le N^a$ (still allowing **zero margin** and $N^{2a}$ rational cuts!). Then there is no tail case ($m<h$ has zero tail error, and for constant cuts any nonzero rational combination $\sum_{i:s_i=s_j} m_i w_i(v_i-\theta)$ has magnitude $\ge N^{-3a}$), so Sections 1–5 go through completely, yielding (1)–(2) with constants depending on $(a, D, \Delta, c)$.

---

## 5. Summary of Independent Checks (`audit_checks.py`)

Running `python3 sprint/RationalAudit/audit_checks.py` passes all 5 adversarial test suites:
1. **Check 1:** Bombieri–Pila analytic minor ($3.45\times 10^{-62} \le 1.54\times 10^{-7}$), multilinearity perturbation ($3.59\times 10^{-71} \le 5.72\times 10^{-14}$), and factor height ($\log H(F)=11.51 \le \text{Mahler}=31.98 \ll \text{Kronecker–Cauchy}=505.17$).
2. **Check 2:** Exact symbolic $B_j/P_y^{2j}$ matching $\phi^{(j)}(t_0)$ to $<10^{-110}$ for $j=0\dots 6$ on $y^3-ty-1=0$; exact resultant specialization under $\mathrm{lc}_y(W)(t_0)=0$ ($75/8 = (5/2)^2\cdot 3/2$); Wronskian scaling confirming $|\det M|=\exp(-\Theta(m^2))$ while $\|M^{-1}\|_\infty = \exp(O(m))$.
3. **Check 3:** Clustered Lagrange interpolation remainder ($2.44\times 10^{-18}\le 3.49\times 10^{-10}$, confirming $\max|\ell_k|=1.40\times 10^{68}$); root-separation sharpening ($9.75\times 10^{-39} \ll 4.54\times 10^{-5}$); Taylor–Lagrange derivative recovery (max rel error $3.36\times 10^{-50}$); tail case $m<h$ with $v_i\equiv 0$ and $\lambda\le -500$; exhaustive filler case $m=h=4$ with a filler-only level.
4. **Check 4:** Dirichlet counterexample to literal line 162 ($|\sqrt 2 - 8119/5741|=1.07\times 10^{-8} \ll 10^{-4}$); exhaustive $t$-block Match3 tag verification for $N\in\{64,128,256\}$.
5. **Check 5:** Affine line $\gamma(t)=(t,1)$ solving Match3 at $D=1, r=1, 1$ cut ($N=128$, 50 trials, max error $2.10\times 10^{-21}$); affine vertical-strip bound vs quadratic complex-disk blowup ($-98.5 \le -98.0$ vs $+100.0$); nonsingular degree-2 polynomial-curve Wronskian ($|\det|=7.71\times 10^9, \|M^{-1}\|_\infty=11.68$).
