# Modular Jets for Rational-Query Attention: Sharp Case-1 Resolution and Exact Large-Spread Barrier

## 1. Setup and Summary of Results

We work in the setting of [rational_depth.md](../rational_depth.md) restricted to **common grid keys**, **unit weights** ($w_i = 1$), and **dyadic values**:
- On a dyadic query interval $Q \le q \le 2Q$ ($t = q / Q \in I \subset [1, 2]$, $|I| = 1/8$, say $I = [1, 1.125]$), the shifted frequencies $\lambda_i = Q(k_i - k_*) \le 0$ lie on a common rational grid $\lambda_i \in M^{-1}\mathbb{Z}_{\le 0}$ with $M \le N^a$ and $\lambda_1 = 0$ occupied.
- Multiplicities are $m_i \in \{1, 2\}$ on $3n$ ordinary symbols plus one positive filler count determined by $\sum_i m_i = N$. Values satisfy $v_i \in D_v^{-1}\mathbb{Z}$ with $D_v = 2^b \le N^a$ and $|v_i| \le N^a$.
- Set $Z(t) = \sum_i m_i e^{\lambda_i t}$, $T(t) = \sum_i m_i v_i e^{\lambda_i t}$, $f(t) = T(t)/Z(t)$.
- Let $P(t, y) = \sum_{j=0}^d c_j(t) y^j = \sum_{m=0}^{d_t} t^m q_m(y) \in \mathbb{Z}[t, y]$ be primitive and irreducible over $\mathbb{Q}$, depending on both $t$ and $y$, with $d := \deg_y P \ge 1$, $d_t := \deg_t P \ge 1$, $\log \|P\|_\infty \le H$, all $\operatorname{polylog}(N)$. Define the entire exponential polynomial
  $$G(t) := Z(t)^d P\!\left(t, \frac{T(t)}{Z(t)}\right) = \sum_{j=0}^d c_j(t) T(t)^j Z(t)^{d-j}.$$

**Goal.** For budget $h \in [2, N]$, establish an $O(h \operatorname{polylog} N)$ bound on exceptional nonhorizontal queries at tolerance $e^{-L_2}$ with $L_2 = O(h \operatorname{polylog} N)$ and failure probability $\le 2^{-\Omega(h)}$ (avoiding the $h^2$ cost of [rational_depth.md](../rational_depth.md) even when there are $< h$ top levels).

### Verdict: What Modular Jets Proves vs. the Genuine Large-Spread Barrier

We prove that the Modular Jets method **completely eliminates the $h^2$ cost** in three major regimes (including **all** $\ge h$-top-level instances for arbitrary oscillatory-Laplace algebraic curves, with **no gap required**), and we prove a **sharp potential-theoretic, LP, and perturbation barrier** showing that **no** truncation-plus-extrapolation-to-$0$ or multiscale complex-analytic refinement of Modular Jets can close the gapless large-spread regime when $\sqrt{h} \ll m < h$:

1. **Theorem 1 (Bounded-Spread Modular Jets & Multiplicative Gap — Deterministic, Arbitrary $m \le N$):** If all frequencies of $(T, Z)$ lie in $[-K, 0]$ (or if there exists **any** empty shell $(-\Gamma K, -K)$ with $\Gamma = 3 d$ and $K \le E / (3 d)$), then $\|G\|_{L^\infty(I)} \ge \exp(-2.3 d K - \operatorname{polylog} N)$ deterministically — completely independent of the number of frequencies $m \le N$ and valid for every irreducible $P(t, y)$.
2. **Theorem 2 (Complete Resolution of Case 1: $\ge h$ Top Levels, No Gap Required):** If $[-K_0, 0]$ ($K_0 = E / (C d^2 L_1) = h \operatorname{polylog} N$) contains at least $h$ distinct occupied frequencies, then subtracting two valid count vectors cancels **all** frequencies below $-K_0$ (even if gapless down to $-N^a$). Applying the shifted Modular Jets operator $D^{dk}(D - D^p)^m$ to $\Delta G$ with vanishing order $k \le h - 2$ and a good prime $p = O(h \operatorname{polylog} N)$ proves that $u = O(h \operatorname{polylog} N)$ queries on $P(t, \theta) = 0$ at tolerance $e^{-O(h \operatorname{polylog} N)}$ occur with probability at most $d h 2^{-(h-1)}$, unconditionally for **every** irreducible algebraic curve $P(t, y)$.
3. **Proposition 3 (Additional Closed Subcases of $< h$ Top Levels):** Deterministic impossibility at cost $O(h \operatorname{polylog} N)$ also holds whenever total active levels in $[-2 E, 0]$ satisfy $m_{\text{total}} \le \sqrt{h}$ (old Wronskian), or when some shell $(-\Gamma K, -K)$ has $r = 1$ frequency for irrational $P(t, y)$ ($d \ge 2$). We also identify the exact Riccati/autonomous-ODE obstruction that breaks frozen-jet shell elimination for rational $\varphi$ (at $r = 1$) and general algebraic $\varphi$ (at $r \ge 2$).
4. **Theorem 4 (Exact Potential-Theoretic, Multiscale, and Dyadic-LP Barrier):**
   - *Perturbation barrier:* Even a single frequency $\lambda_* \le -E - O(\log N)$ perturbs $G$ on $I$ by $\ll e^{-E}$ while shifting $G^{(r)}(0)$ by $\Omega(E^r)$; thus extrapolation to $t = 0$ strictly requires truncation at some $K < E$.
   - *Exact harmonic-measure threshold:* For any subharmonic $u$ with $u \le 0$ on $\{\operatorname{Re} t \ge 0\}$, $u \le -K \operatorname{Re}(t)$ on $\{\operatorname{Re} t < 0\}$, and $u \le -\beta K$ on $I$, forcing $u(0) < 0$ requires $\beta > \beta_*(I) := 1 / c_I$, where $c_I = \lim_{\delta \to 0^+} \omega(\delta; I, \mathbb{H}_0)/\delta$. We prove $c_{[1, \infty)} = 2/\pi$ ($\beta_*(I) > \pi/2 \approx 1.5708 > 1$ for every $I \subset [1, \infty)$) and compute $\beta_*([1, 1.125]) \approx 2.2359$, giving the sharp degree-$d$ gap factor $d \cdot \beta_*(I) \approx 2.2359 \, d$.
   - *Multiscale invariance:* By conformal/scaling invariance ($t \mapsto T_* t$) and the semigroup property of harmonic measure, hopping right-ward to $[T_*, 2 T_*]$ before extrapolating left-ward to $0$ leaves the threshold $d \cdot \beta_*(I)$ identically unchanged.
   - *Sharpness via explicit dyadic common-grid exponential sums:* High-precision (50-digit) Simplex LP constructs sparse, bounded-$\ell_1$ ($\|c\|_1 = 2$) exponential sums $F(t) = \sum c_j e^{-s_j t}$ on a common grid $s_j \in [0, K]$ with exact dyadic coefficients, $F(0) = 1$, and $\|F\|_{L^\infty([1, 1.125])} \le e^{-2.236 K}$ (matching $\beta_*(I)$). Thus **no** analytic or linear-functional extrapolation to $t = 0$ can reduce the constant below $\beta_*(I) > 1$ (whereas eliminating the gap by a single truncation requires $\alpha < 1$).
5. **Theorem 5 (Adversarial Gapless Configuration $\Lambda_{\text{adv}}^*$):** Placing $m = \lceil h^{3/4} \rceil$ single-symbol log-uniform frequencies across $[-2 E, 0]$ (remaining symbols at $-N^a$) against $P(t, y) = (t^2 + 1) y^2 - 1$ simultaneously evades Theorems 1–2, Proposition 3, the old Wronskian, multiscale complex extrapolation, and all five regimes of [SharpWronskian/proof.md](../SharpWronskian/proof.md). Breaking this sole remaining regime requires proving deterministic Target B for $\sqrt{h} < m < h$ gapless frequencies on oscillatory-Laplace curves (equivalent to the Right-Ward Remez Conjecture of [SharpWronskian/proof.md](../SharpWronskian/proof.md), Proposition 5C).

All algebraic identities, potential-theoretic thresholds, dyadic LP extremizers, and obstructions are independently verified in [verify_all.py](verify_all.py) (output in [verify_all.txt](verify_all.txt)).

---

## 2. The Modular Jets Operator and Theorem 1 (Bounded Spread & Gap)

Let $p$ be a prime with $p \nmid M D_v$, and consider the $\mathbb{Z}_{(p)}$-algebra of exponential polynomials
$$\mathcal{R}_p := \mathbb{Z}_{(p)}[t] \otimes_{\mathbb{Z}_{(p)}} \mathbb{Z}_{(p)}\bigl[\{e^{\mu t} : \mu \in M^{-1}\mathbb{Z}\}\bigr].$$
Let $D = \frac{d}{dt} = \partial_t + \partial_e$ on $\mathcal{R}_p$, where $\partial_t(t^k e^{\mu t}) = k t^{k-1} e^{\mu t}$ differentiates only the explicit polynomial factor and $\partial_e(t^k e^{\mu t}) = \mu t^k e^{\mu t}$ differentiates only the exponential factor.

**Lemma 1 (Frobenius Splitting of $D^p$ on $\mathcal{R}_p$).** *For every prime $p \nmid M$ and every $F \in \mathcal{R}_p$,*
$$D^p F \equiv \partial_e F \pmod{p \mathcal{R}_p}, \qquad (D - D^p)^m F \equiv \partial_t^m F \pmod{p \mathcal{R}_p} \quad (\forall m \ge 0). \tag{1}$$

*Proof.* By $\mathbb{Z}_{(p)}$-linearity it suffices to check $F = t^k e^{\mu t}$ with $k \ge 0$ and $\mu = a / b \in M^{-1}\mathbb{Z}$ ($p \nmid b$). By Leibniz's rule,
$$D^p(t^k e^{\mu t}) = \sum_{j=0}^p \binom{p}{j} (D^j t^k) \mu^{p-j} e^{\mu t}.$$
For $1 \le j \le p - 1$, $p \mid \binom{p}{j}$. For $j = p$, $D^p(t^k) = p! \binom{k}{p} t^{k-p} \in p \mathbb{Z}[t]$. For $j = 0$, Fermat's Little Theorem gives $a^p \equiv a \pmod p$ and $b^{p-1} \equiv 1 \pmod p$, so $\mu^p - \mu = (a^p - a b^{p-1})/b^p \in p \mathbb{Z}_{(p)}$. Hence $D^p(t^k e^{\mu t}) \equiv \mu t^k e^{\mu t} = \partial_e(t^k e^{\mu t}) \pmod{p \mathcal{R}_p}$. Subtracting from $D = \partial_t + \partial_e$ gives $D - D^p \equiv \partial_t \pmod{p \mathcal{R}_p}$. Since $D, D^p, \partial_t$ preserve $p \mathcal{R}_p$, induction on $m$ yields $(D - D^p)^m \equiv \partial_t^m \pmod{p \mathcal{R}_p}$. $\square$

**Lemma 2 (Nonzero Resultant $R_P$ of the $t$-Coefficients of $P$).** *Write $P(t, y) = \sum_{m=0}^{d_t} t^m q_m(y)$ with $q_m \in \mathbb{Z}[y]$. Since $P$ is irreducible over $\mathbb{Q}$ and depends on both $t$ and $y$, pick $m_0$ with $\deg q_{m_0} \ge 1$. There exists an integer $t_1 \in \{0, 1, \dots, d d_t\}$ such that*
$$R_P := \operatorname{Res}_y\bigl(q_{m_0}(y), \, P(t_1, y)\bigr) \in \mathbb{Z} \setminus \{0\}, \qquad \log |R_P| = O\bigl(d(H + d_t \log(2 + d d_t))\bigr) = \operatorname{polylog}(N). \tag{2}$$

*Proof.* Since $P$ is irreducible and depends on $t$, no root $\alpha \in \overline{\mathbb{Q}}$ of $q_{m_0}(y)$ can satisfy $P(t, \alpha) \equiv 0$ in $t$ (else the minimal polynomial of $\alpha$ in $\mathbb{Q}[y]$ would divide $P(t, y)$). Each of the at most $d$ roots $\alpha$ of $q_{m_0}$ makes $P(t, \alpha) = 0$ for at most $d_t$ values of $t$. Hence some integer $t_1 \in \{0, \dots, d d_t\}$ avoids all roots of $P(t, \alpha)$ for every root $\alpha$ of $q_{m_0}$, so $\gcd_{\mathbb{Q}[y]}(q_{m_0}(y), P(t_1, y)) = 1$ and $R_P \ne 0$. The Sylvester matrix bound yields (2). $\square$

**Theorem 1 (Bounded-Spread Modular Jets & Multiplicative Gap).** *Let $I = [1, 1.125]$, let $\beta_*(I) := 1 / c_I \approx 2.2359$ (defined in Section 4), and fix any $\eta > 0$ (e.g. $\beta_*(I) + \eta = 2.3$). Suppose $(T, Z)$ satisfies the Section 1 grid/dyadic hypotheses with $1 \le Z(0) \le N$.*
1. *(Bounded spread)* *If all occupied frequencies satisfy $-K \le \lambda_i \le 0$, then*
   $$\|G\|_{L^\infty(I)} \ge \exp\bigl(-(\beta_*(I) + \eta) d K - \operatorname{polylog}(N)\bigr). \tag{3}$$
2. *(Multiplicative gap)* *If there exists any $K \in [1, \frac{E}{3 d}]$ such that no occupied frequency lies in $(-3 d K, -K)$, then $\|G\|_{L^\infty(I)} \ge \exp(-2.3 d K - \operatorname{polylog}(N)) > e^{-E}$ deterministically (for $E \ge \operatorname{polylog}(N)$).*

*Proof.*
1. Choose a good prime $p > d_t$ not dividing $M, D_v, Z(0)$, or $R_P$. The number of excluded primes is at most $d_t + \log_2(M D_v N |R_P|) = \operatorname{polylog}(N)$, so Chebyshev's bound gives a good prime $p = \operatorname{polylog}(N)$. Set $R_{\text{jet}} := d_t p = \operatorname{polylog}(N)$.
   - **Jet nonvanishing:** Suppose $G^{(r)}(0) = 0$ for all $0 \le r \le R_{\text{jet}}$. Since $G \in \mathcal{R}_p$ and $(D - D^p)^m$ uses only derivatives of orders $\le m p \le R_{\text{jet}}$, Lemma 1 evaluated at $t = 0$ gives, for every $0 \le m \le d_t$,
     $$0 = (D - D^p)^m G(0) \equiv (\partial_t^m G)(0) = m! \, Z(0)^d q_m(y_0) \pmod p, \qquad y_0 := \frac{T(0)}{Z(0)} \in \mathbb{Z}_{(p)}.$$
     Since $p > d_t$ and $p \nmid Z(0)$, we get $q_m(y_0) \equiv 0 \pmod p$ for all $0 \le m \le d_t$, whence $q_{m_0}(y_0) \equiv 0$ and $P(t_1, y_0) = \sum_m t_1^m q_m(y_0) \equiv 0 \pmod p$. By Bézout's identity for the resultant, $R_P \in \mathbb{Z}[y] q_{m_0}(y) + \mathbb{Z}[y] P(t_1, y)$, forcing $R_P \equiv 0 \pmod p$, contradiction.
   - **Rational lower bound:** Thus there exists $0 \le r_0 \le R_{\text{jet}}$ with $G^{(r_0)}(0) \ne 0$. Since $Z^{(s)}(0) \in M^{-s}\mathbb{Z}$ and $T^{(s)}(0) \in D_v^{-1} M^{-s}\mathbb{Z}$, Leibniz's rule gives $\operatorname{denom}(G^{(r_0)}(0)) \mid D_v^d M^{r_0}$, so
     $$|G^{(r_0)}(0)| \ge D_v^{-d} M^{-r_0} = \exp(-\operatorname{polylog}(N)). \tag{4}$$
   - **Optimal-$\delta$ Two-Constants extrapolation:** Put $\varepsilon := \|G\|_{L^\infty(I)}$ and suppose $\varepsilon < 1$. On $\mathbb{C}$, $|G(t)| \le M_G \exp(d K (-\operatorname{Re} t)_+)$ with $M_G := (d+1)(d_t+1) e^H (1 + |t|)^{d_t} (N^{a+1})^d$; on any bounded region $|t| \le 4$, $\log M_G = \operatorname{polylog}(N)$. Fix $\delta > 0$ small enough (depending only on $\eta$ and $I$) so that on $\Omega_\delta := \{\operatorname{Re}(t) > -\delta, |t| < 4\}$, the harmonic measure satisfies $\omega(t; I, \Omega_\delta) \ge \frac{\delta}{\beta_*(I) + \eta/2}$ for all $|t| \le \delta_1 := \delta^2$ (using the exact linear asymptotic $\omega(\delta; I, \mathbb{H}_0) = c_I \delta + O(\delta^2)$ from Section 4 and continuity of harmonic measure near $0$). By the Two-Constants Theorem on $\Omega_\delta \setminus I$,
     $$\sup_{|t| \le \delta_1} \log |G(t)| \le \frac{\delta}{\beta_*(I) + \eta/2} \log \varepsilon + d K \delta + \operatorname{polylog}(N).$$
     Cauchy's integral formula on $|t| = \delta_1$ gives $\log |G^{(r_0)}(0)| \le r_0 \log(r_0 / \delta_1) + \sup_{|t| \le \delta_1} \log |G(t)|$. Comparing with (4) yields $\frac{\delta}{\beta_*(I) + \eta/2} \log(1/\varepsilon) \le d K \delta + \operatorname{polylog}(N)$, proving (3).
2. Let $(T_{\text{top}}, Z_{\text{top}})$ retain only frequencies in $[-K, 0]$ (which includes $\lambda_1 = 0$, so $1 \le Z_{\text{top}}(0) \le N$), and let $G_{\text{top}} = Z_{\text{top}}^d P(t, T_{\text{top}}/Z_{\text{top}})$. Since every dropped frequency satisfies $\lambda_i \le -3 d K$ and $t \ge 1$ on $I$, $|T - T_{\text{top}}|, |Z - Z_{\text{top}}| \le N^{a+1} e^{-3 d K}$ on $I$, hence $|G - G_{\text{top}}| \le \exp(-3 d K + \operatorname{polylog}(N))$ on $I$. Combining with (3) for $G_{\text{top}}$ yields $\|G\|_{L^\infty(I)} \ge \exp(-2.3 d K - \operatorname{polylog}(N)) - \exp(-3 d K + \operatorname{polylog}(N)) > e^{-E}$. $\square$

---

## 3. Theorem 2: Complete Resolution of Case 1 ($\ge h$ Top Levels, No Gap Needed)

We now show that whenever there are $\ge h$ distinct occupied frequencies in $[-K_0, 0]$ (for $K_0 = h \operatorname{polylog} N$), **subtracting two count vectors eliminates all frequencies below $-K_0$ completely**, and a shifted Modular Jets argument proves the sharp $O(h \operatorname{polylog} N)$ query/tolerance bound for **every** irreducible algebraic $P(t, y)$, including oscillatory-Laplace curves, with **zero gap assumption**.

**Theorem 2 (Sharp Case-1 Bound via Subtracted Modular Jets).** *Fix the tape, input symbols, candidate preceding table, and an irreducible $P(t, y) \in \mathbb{Z}[t, y]$ depending on both $t$ and $y$. Let $L_1 = \operatorname{polylog}(N)$ be the branch-separation parameter of [rational_depth.md](../rational_depth.md) Section 2 depending only on $P$ (so at a fixed regular rational $t_0 \in I$, all $d$ branches $\phi_1, \dots, \phi_d$ are holomorphic and $e^{-L_1}$-separated on $D(t_0, e^{-L_1})$). Let $K_0 := h L_K$ (any $L_K = \operatorname{polylog}(N)$), and set $E := C_1 d^2 L_1 K_0 + C_1 d L_1 h \operatorname{polylog}(N) = h \operatorname{polylog}(N)$ for a sufficiently large constant $C_1$. If the fixed key table has at least $h$ distinct occupied frequencies in $[-K_0, 0]$, then for $u = O(E) = O(h \operatorname{polylog} N)$ and $L_2 = O_a(E \log N + L_0) = O(h \operatorname{polylog} N)$, the event that at least $u$ distinct rational queries in $I$ satisfy $P(t, \theta) = 0$ and $|f(t) - \theta| \le e^{-L_2}$ has probability at most*
$$d \cdot h \cdot 2^{-(h - 1)}. \tag{5}$$

*Proof.*
**Step 1 (From hits to a fixed branch on $I'$).** Exactly as in [rational_depth.md](../rational_depth.md) Section 3, Lagrange interpolation at $u = O(E)$ hits gives $|P(t, f(t))| \le e^{-E}$ on $I$. On the real interval $I' := [t_0 - \rho, t_0 + \rho] \subset I$ ($\rho := e^{-L_1}/2$), branch separation forces a single branch $\phi \in \{\phi_1, \dots, \phi_d\}$ to satisfy $|T(t) - \phi(t) Z(t)| \le e^{-E / (2 d)}$ for all $t \in I'$.

**Step 2 (Freezing outside $[-K_0, 0]$ and subtracting).** Among the $\ge h$ distinct occupied frequencies in $[-K_0, 0]$, at least $h - 1$ contain an ordinary symbol (at most one contains exclusively the filler). Pick one ordinary symbol from each of $h - 1$ such distinct levels, forming a set $S$ with $|S| = h - 1$ and distinct frequencies $\{\lambda_j : j \in S\} \subset [-K_0, 0]$. Freeze all ordinary counts outside $S$, fix the branch $\phi$ ($d$ choices), and fix the filler count ($h$ possible values, since $\sum_{j \in S} m_j \in \{h - 1, \dots, 2h - 2\}$).

Suppose for contradiction that two distinct count assignments $m \ne m'$ on $S$ (sharing the frozen counts and filler count) both satisfy $|T - \phi Z| \le e^{-E/(2d)}$ on $I'$. Put $\sigma_j := m_j - m'_j \in \{-1, 0, 1\}$ (not all zero), and subtract:
$$\Delta Z(t) := Z(t) - Z'(t) = \sum_{j \in S} \sigma_j e^{\lambda_j t}, \qquad \Delta T(t) := T(t) - T'(t) = \sum_{j \in S} \sigma_j v_j e^{\lambda_j t}.$$
**Every frequency outside $S$ (including the entire tail below $-K_0$) cancels identically.** On $I'$, $|\Delta T(t) - \phi(t) \Delta Z(t)| \le 2 e^{-E/(2d)}$. Define the entire exponential polynomial
$$\Delta G(t) := \Delta Z(t)^d P\!\left(t, \frac{\Delta T(t)}{\Delta Z(t)}\right) = \sum_{j=0}^d c_j(t) \Delta T(t)^j \Delta Z(t)^{d-j}.$$
Since $P(t, \phi(t)) = 0$, factoring $\Delta T^j - (\phi \Delta Z)^j = (\Delta T - \phi \Delta Z) \sum_{l=0}^{j-1} \Delta T^l (\phi \Delta Z)^{j-1-l}$ gives
$$|\Delta G(t)| \le \exp\Bigl(-\frac{E}{2 d} + \operatorname{polylog}(N)\Bigr) \qquad (t \in I'). \tag{6}$$

**Step 3 (Extrapolation from $I'$ to $D(0, 1/4)$).** Because all frequencies of $\Delta T, \Delta Z$ lie in $[-K_0, 0]$, on the disk $\Omega := D(t_0, 3)$ (which satisfies $I' \subset \Omega$, $D(0, 1/4) \subset D(t_0, 2.25) \subset \Omega$, and $\min_\Omega \operatorname{Re}(t) \ge -2$), we have
$$\sup_{t \in \Omega} |\Delta G(t)| \le \exp\bigl(2 d K_0 + \operatorname{polylog}(N)\bigr).$$
Using the inverse Joukowsky map $w(t) = \frac{t - t_0}{\rho} + \sqrt{(\frac{t - t_0}{\rho})^2 - 1}$ on $\Omega \setminus I'$, we have $|w| = 1$ on $I'$, $|w| \ge 5.9/\rho$ on $\partial \Omega$ ($|t - t_0| = 3$), and $|w| \le 4.5/\rho$ on $|t| \le 1/4$ ($|t - t_0| \le 2.25$). By the maximum principle for $\log |\Delta G| - \alpha \log |w|$, for every $|t| \le 1/4$ the harmonic measure satisfies
$$\omega(t; I', \Omega) \ge \frac{\log(5.9/4.5)}{\log(5.9/\rho)} \ge \frac{c_0}{L_1}$$
for an absolute constant $c_0 > 0$. Hence by Two-Constants and Cauchy's integral formula on $|t| = 1/4$, for every $r \ge 0$,
$$|\Delta G^{(r)}(0)| \le r! \, 4^r \exp\Bigl(-\frac{c_0 E}{2 d L_1} + 2 d K_0 + \operatorname{polylog}(N)\Bigr). \tag{7}$$

**Step 4 (Leading vanishing order $k$ and shifted Modular Jets).** Since $\sigma_j$ ($j \in S$) are not all zero and $\{\lambda_j : j \in S\}$ are distinct, the $|S| \times |S|$ Vandermonde matrix $(\lambda_j^r)_{0 \le r < |S|, j \in S}$ is nonsingular, so $\Delta Z \not\equiv 0$ has vanishing order $\operatorname{ord}_0(\Delta Z) \le |S| - 1 = h - 2$. Set
$$k := \min\bigl(\operatorname{ord}_0(\Delta Z), \, \operatorname{ord}_0(\Delta T)\bigr) \in \{0, 1, \dots, h - 2\}, \qquad a_k := \Delta Z^{(k)}(0), \quad b_k := \Delta T^{(k)}(0).$$
Then $(a_k, b_k) \ne (0, 0)$, $M^k a_k \in \mathbb{Z}$, $D_v M^k b_k \in \mathbb{Z}$, and
$$\max\bigl(|M^k a_k|, \, |D_v M^k b_k|\bigr) \le h N^{O(a h)} = \exp\bigl(O(a h \log N)\bigr).$$
Thus whichever of $M^k a_k$ or $D_v M^k b_k$ is nonzero has at most $O(a h \log N)$ prime factors. Since $P$ is primitive and $\deg_y P = d$, $c_d(t) \not\equiv 0$ has integer content $\operatorname{content}(c_d) \le e^H$ with $O(H)$ prime factors. Choose a prime $p$ satisfying:
$$p > \max(d k, d_t), \qquad p \nmid M D_v R_P \operatorname{content}(c_d), \qquad p \nmid M^k a_k \text{ (if } a_k \ne 0\text{) or } p \nmid D_v M^k b_k \text{ (if } a_k = 0\text{)}.$$
The total number of excluded primes above $d h + d_t$ is $O(a h \log N + \operatorname{polylog}(N))$, so Chebyshev's bound yields a good prime $p = O(h \operatorname{polylog}(N))$. Set $R := d k + d_t p = O(h \operatorname{polylog}(N))$.

For every $0 \le r \le R$, $\operatorname{denom}(\Delta G^{(r)}(0)) \mid D_v^d M^r = \exp(O(a (d + R) \log N))$. By our choice of $E = C_1 d^2 L_1 K_0 + C_1 d L_1 h \operatorname{polylog}(N)$ (with $C_1$ sufficiently large), (7) implies $|\Delta G^{(r)}(0)| < D_v^{-d} M^{-r}$, and hence
$$\Delta G^{(r)}(0) = 0 \qquad \forall \, 0 \le r \le d k + d_t p.$$

Now apply $D^{dk} (D - D^p)^m$ to $\Delta G$ and evaluate at $t = 0$ for each $0 \le m \le d_t$. Since $D^{dk}(D - D^p)^m$ uses only derivatives of orders $\le d k + m p \le R$, the LHS is $0$. By Lemma 1 (and because $D$ preserves $p \mathcal{R}_p$),
$$0 = D^{dk}(D - D^p)^m \Delta G(0) \equiv D^{dk}\bigl(\partial_t^m \Delta G\bigr)(0) \pmod p.$$
Since $\Delta T$ and $\Delta Z$ both vanish to order $\ge k$ at $t = 0$, every product $\Delta T^j \Delta Z^{d-j}$ vanishes to order $\ge d k$ at $t = 0$. In the Leibniz expansion of $D^{dk}(\sum_j c_j^{(m)}(t) \Delta T^j \Delta Z^{d-j})|_{t=0}$, every term differentiating $c_j^{(m)}(t)$ vanishes, leaving solely
$$D^{dk}\bigl(\partial_t^m \Delta G\bigr)(0) = \frac{(dk)!}{(k!)^d} \sum_{j=0}^d c_j^{(m)}(0) b_k^j a_k^{d-j} = \frac{(dk)!}{(k!)^d} \, m! \sum_{j=0}^d q_{m, j} b_k^j a_k^{d-j},$$
where $q_m(y) = \sum_{j=0}^d q_{m, j} y^j$. Because $p > \max(d k, d_t)$, we have $p \nmid (dk)!$, $p \nmid k!$, and $p \nmid m!$.
- If $a_k \ne 0$: dividing by $\frac{(dk)!}{(k!)^d} m! a_k^d \not\equiv 0 \pmod p$ yields $q_m(b_k / a_k) \equiv 0 \pmod p$ for all $0 \le m \le d_t$, forcing $R_P \equiv 0 \pmod p$, contradiction.
- If $a_k = 0$: then $b_k \ne 0$ and only $j = d$ survives, yielding $c_d^{(m)}(0) \equiv 0 \pmod p$ for all $0 \le m \le d_t$, forcing $p \mid \operatorname{content}(c_d)$, contradiction.

Thus for each of the $d$ branches and $h$ filler counts, at most one count assignment on $S$ can occur. Since the $h - 1$ counts on $S$ are independent uniform choices in $\{1, 2\}$, this proves (5). $\square$

---

## 4. Proposition 3: Additional Closed Subcases of $< h$ Top Levels

Before isolating the exact barrier, we record two further subcases of $< h$ top levels closed at cost $O(h \operatorname{polylog} N)$, plus the exact obstruction to multi-frequency shell elimination:

**Proposition 3.** *Suppose $[-K_0, 0]$ has $< h$ occupied levels.*
1. *(Few active levels in $[-2 E, 0]$)* *If $[-2 E, 0]$ contains at most $m_{\text{total}} \le \sqrt{E / (20 L_1)} = \Theta(\sqrt{h} \operatorname{polylog} N)$ distinct occupied levels, then the Wronskian derivative test of [rational_depth.md](../rational_depth.md) Section 2–3 (which has no $e^{|\lambda_j|}$ factor!) proves deterministic impossibility at cost $m_{\text{total}}^2 L_1 \le E / 20$.*
2. *(Single-frequency shell elimination for irrational $P$)* *Suppose $P(t, y)$ is irrational ($d \ge 2$) and some shell $(-3 d^2 L_1 K, -K)$ ($K \le E / (C d^2 L_1)$) contains exactly $r = 1$ occupied frequency $\mu$ (with coefficients $A = m_\mu v_\mu$, $B = m_\mu > 0$). Applying the order-1 annihilator $\mathcal{L}_1[u] := (A - B \phi)(u' - \mu u) + B \phi' u$ to $R = T - \phi Z$ kills $(A - B \phi) e^{\mu t}$ identically, leaving a polynomial $Q(t, \phi; T_{\text{top}}, T'_{\text{top}}, Z_{\text{top}}, Z'_{\text{top}})$ whose Galois norm $\widetilde{G}(t) = \prod_{\alpha=1}^d Q(t, \phi_\alpha; \cdot)$ has frequencies in $[-2 d K, 0]$. Extrapolating $\widetilde{G}$ to $t = 0$ and applying Lemma 1 forces $Q(t, \phi(t); X_0, X_1, Y_0, Y_1) \equiv 0$ modulo a good prime $p$, where $(X_0, X_1, Y_0, Y_1) = (T_{\text{top}}(0), T'_{\text{top}}(0), Z_{\text{top}}(0), Z'_{\text{top}}(0))$. If $B X_0 - A Y_0 \ne 0$, this is a constant-coefficient Riccati ODE $\phi' = \alpha \phi^2 + \beta \phi + \gamma$, whose only algebraic solutions are rational functions (impossible since $d \ge 2$). If $B X_0 - A Y_0 = 0$, it forces $Y_1 - \mu Y_0 = 0$; yet $Y_1 - \mu Y_0 = \sum_{j \in S_{\text{top}}} m_j (\lambda_j - \mu) > 0$ (since every $\lambda_j \ge -K > \mu$), contradicting $p \nmid M(Y_1 - \mu Y_0)$.*
3. *(Obstruction to $r \ge 2$ shell elimination)* *Two independent obstructions stop shell elimination at $r \ge 2$:*
   - *Degree blowup:* Eliminating $r$ frequencies with distinct values $v_j$ via the $(r+1) \times (r+1)$ Wronskian $\mathcal{L}_r[u] = \det W(g_1, \dots, g_r, u)$ produces polynomial coefficients of degree $\Theta(r^2 d)$ (exceeding $h \operatorname{polylog} N$ whenever $r \gg \sqrt{h}$).
   - *Autonomous-ODE vanishing:* Freezing $(T_{\text{top}}^{(j)}(0), Z_{\text{top}}^{(j)}(0))$ turns $\mathcal{L}_r[R_{\text{top}}] = 0$ into a constant-coefficient autonomous order-$r$ ODE for $\phi(t)$. Even at $r = 1$ for rational $\phi(t) = (t+1)^{-1}$ ($\phi' = -\phi^2$, verified in [verify_all.py](verify_all.py)), and at $r = 2$ for irrational $\phi(t) = \sqrt{t+1}$ ($2 \phi \phi'' + 2(\phi')^2 = 0$), the frozen ODE can vanish identically in $t$.

---

## 5. Theorem 4: Exact Potential-Theoretic, Multiscale, and Dyadic-LP Barrier

We now prove that the **Large Spread / Gapless Loophole** is a genuine structural barrier for the Modular Jets paradigm (and for any truncation-plus-analytic-extrapolation argument to $t = 0$).

**Theorem 4 (Sharpness of the Multiplicative Gap Factor $d \cdot \beta_*(I)$).** *Let $I = [a_0, b_0] \subset [1, \infty)$ with $a_0 = 1$, and let $\mathbb{H}_0 = \{\operatorname{Re}(t) > 0\}$.*

1. **(Single-Frequency Perturbation Barrier):** *For any $(T_0, Z_0)$ with $|G_0(t)| \le e^{-10 E}$ on $I$, adding one frequency $\lambda_* = -E - 10 a d \log N$ with $m_* = 1$ and arbitrary dyadic $v_* \in [-N^a, N^a]$ changes $G$ on $I$ by at most $O(N^{a d} e^{\lambda_*}) \ll e^{-E}$, yet shifts $G^{(r)}(0)$ by $\Omega(E^r)$ (and $G(0)$ by $\Omega(1)$). Hence **no** argument (analytic, sparse, algebraic, or real-line) can force $G^{(r)}(0) = 0$ on the untruncated $G$ whenever any frequency $\lambda_* \le -E - O(\log N)$ is present.*

2. **(Exact Harmonic-Measure Threshold $\beta_*(I) > \pi/2 > 1$):** *Define the boundary derivative of harmonic measure in $\mathbb{H}_0 \setminus I$,*
   $$c_I := \lim_{\delta \to 0^+} \frac{\omega(\delta; I, \mathbb{H}_0)}{\delta}, \qquad \beta_*(I) := \frac{1}{c_I}.$$
   *For any subharmonic function $u$ on $\mathbb{C}$ satisfying $u(t) \le 0$ on $\{\operatorname{Re} t \ge 0\}$, $u(t) \le -K \operatorname{Re}(t)$ on $\{\operatorname{Re} t < 0\}$, and $u(t) \le -\beta K$ on $I$, the mean-value inequality on $|t| = \delta$ gives*
   $$u(0) \le \frac{\delta K}{\pi}\bigl(1 - \beta c_I\bigr) + O(\delta^2 K). \tag{8}$$
   *Thus forcing $u(0) < 0$ requires $\beta > \beta_*(I)$. Moreover, for $I = [1, \infty)$, conformal mapping $\zeta = 1/t^2$, $w = \sqrt{1 - \zeta}$ yields the exact formula*
   $$\omega(\delta; [1, \infty), \mathbb{H}_0) = \frac{2}{\pi} \arcsin(\delta) \implies c_{[1, \infty)} = \frac{2}{\pi}, \qquad \beta_*([1, \infty)) = \frac{\pi}{2} \approx 1.570796. \tag{9}$$
   *By domain monotonicity, every finite subinterval $I \subset [1, \infty)$ satisfies $\beta_*(I) > \frac{\pi}{2} > 1$. For $I = [1, 1.125]$, solving the exact Green's-function integral equation $\int_{1}^{1.125} \log\frac{x+y}{|x-y|} \mu(y)\,dy = 1$ gives $c_{[1, 1.125]} = 0.44724\dots$ and*
   $$\beta_*([1, 1.125]) \approx 2.2359 > 1. \tag{10}$$
   *For degree $d = \deg_y P$, $G_{\le K}$ has frequencies in $[-d K, 0]$, so the exact Two-Constants gap threshold is $d \cdot \beta_*(I) \approx 2.2359 \, d$.*

3. **(Multiscale Complex-Extrapolation Invariance):** *Suppose one first extrapolates $G$ right-ward inside $\mathbb{H}_0$ to an interval $I_* = [T_*, b_0 T_*]$ ($T_* \ge 1$) where dropped frequencies $\lambda < -K$ decay faster as $e^{-K T_*}$, and then extrapolates $G_{\le K}$ left-ward from $I_*$ to $0$. Under the scaling $t = T_* u$, $I_*$ maps to $I = [1, b_0]$ and $\{\operatorname{Re} t > -\delta\}$ maps to $\{\operatorname{Re} u > -\delta / T_*\}$, so*
   $$\omega(0; I_*, \mathbb{H}_{-\delta}) \cdot (K T_*) = \left(c_I \frac{\delta}{T_*} + O(\delta^2)\right) \cdot K T_* = c_I \delta K + O(\delta^2 K),$$
   *identically canceling $T_*$. (For a fixed-length interval $[T_*, T_* + 1/8]$, the capacity shrinks by $T_*^{-1}$, worsening the bound by $1/\log T_*$.) By the semigroup/Markov property of harmonic measure, no multi-step chain of complex-plane extrapolations can improve the single-step threshold $d \cdot \beta_*(I)$.*

4. **(Tightness via Bounded-$\ell_1$ Common-Grid Dyadic Extremal Sums):** *One might ask whether restricting to exponential sums $F(t) = \sum c_j e^{-s_j t}$ with $s_j \in [0, K]$ on a common grid, dyadic coefficients, and strictly bounded $\ell_1$-norm $\|c\|_1 \le 2$ (rather than arbitrary subharmonic functions) could beat $\beta_*(I)$ and achieve a constant $\alpha < 1$ (which would close the gapless loophole via a single truncation at $K = O(h \operatorname{polylog} N)$). It cannot: our 50-digit Simplex LP in [verify_all.py](verify_all.py) constructs explicit sparse common-grid exponential sums matching $\beta_*([1, 1.125]) \approx 2.236$:*

| $K$ | Grid | Sparsity `nnz` | $\|c\|_1$ | $F(0)$ | $\|F\|_{L^\infty([1, 1.125])}$ | $\beta = -\frac{\log \|F\|_I}{K}$ |
|---:|:---:|---:|---:|---:|---:|---:|
| $4$ | $\frac{1}{4}\mathbb{Z}$ | $4$ | $2.0000$ | $1$ | $1.078 \times 10^{-4}$ | $2.2838$ |
| $8$ | $\frac{1}{3}\mathbb{Z}$ | $6$ | $2.0000$ | $1$ | $1.433 \times 10^{-8}$ | $2.2576$ |
| $12$ | $\frac{1}{2}\mathbb{Z}$ | $8$ | $2.0000$ | $1$ | $2.196 \times 10^{-12}$ | $2.2371$ |
| $12$ (dyadic $2^{-46}$) | $\frac{1}{2}\mathbb{Z}$ | $8$ | $2.0000$ | $1$ (exact) | $2.200 \times 10^{-12}$ | $2.2369$ |
| $16$ | $\frac{1}{2}\mathbb{Z}$ | $10$ | $2.0000$ | $1$ | $3.566 \times 10^{-16}$ | $2.2231$ |

*In particular, at $K = 12$ with exact dyadic coefficients ($D_v = 2^{46}$) on $\frac{1}{2}\mathbb{Z}$, $8$ terms suffice to achieve $\|F\|_{L^\infty(I)} = 2.20 \times 10^{-12} = e^{-2.2369 K} \ll e^{-K}$ with $\|c\|_1 = 2$ and $F(0) = 1$ exactly. Consequently, no linear-functional or analytic extrapolation from $I$ to $0$ on $[-K, 0]$ can force $F(0)$ small whenever the truncation error on $I$ is $\ge e^{-2.235 d K}$ — and in any gapless frequency distribution, the truncation error at every scale $K \in [1, E]$ is $\approx e^{-K} \gg e^{-2.235 d K}$.*

*Proof of (8) and (9).* On $\mathbb{H}_0$, the Two-Constants Theorem gives $u(t) \le -\beta K \omega(t; I, \mathbb{H}_0)$ for $\operatorname{Re}(t) > 0$. Near $t = 0$, $\omega(t; I, \mathbb{H}_0)$ extends oddly across $i\mathbb{R}$ as a harmonic function with Taylor expansion $c_I \operatorname{Re}(t) + O(|t|^2)$. Averaging $u(\delta e^{i\theta})$ over $\theta \in [-\pi, \pi]$ (using $u \le -\beta K c_I \delta \cos\theta + O(\delta^2 K)$ for $|\theta| < \pi/2$ and $u \le K \delta |\cos\theta|$ for $|\theta| > \pi/2$) yields (8). For (9), $\zeta = 1/t^2$ maps the first quadrant $\setminus [1, \infty)$ to the lower half-plane with $i(0,\infty) \mapsto (-\infty, 0)$ (where $\omega = 0$), $(1, \infty) \mapsto (0, 1)$ ($\omega = 1$), and $(0, 1) \mapsto (1, \infty)$ (Neumann $\partial_n \omega = 0$ by symmetry). Applying $w = \sqrt{1 - \zeta}$ maps to the upper half-plane with $\omega = 1$ on $(-1, 1)$ and $\omega = 0$ on $(-\infty, -1) \cup (1, \infty)$, so $\omega(w) = \frac{1}{\pi}\arg\frac{w-1}{w+1}$. At $t = \delta \in (0, 1)$, $w = i\sqrt{\delta^{-2} - 1}$, giving $\omega(\delta) = \frac{2}{\pi}\arcsin(\delta)$. $\square$

---

## 6. Theorem 5: The Exact Remaining Adversarial Configuration $\Lambda_{\text{adv}}^*$

Combining Theorems 1–4 and [SharpWronskian/proof.md](../SharpWronskian/proof.md) isolates the **exact** surviving obstruction to an unconditional $O(h \operatorname{polylog} N)$ query/tolerance bound.

**Theorem 5 (Adversarial Gapless Instance $\Lambda_{\text{adv}}^*$).** *For any $\operatorname{polylog}(N) \ll h \ll N$ and $E = h \operatorname{polylog}(N)$, define:*
- *Curve:* $P(t, y) = (t^2 + 1) y^2 - 1$ ($\varphi(t) = (t^2 + 1)^{-1/2} = \int_0^\infty J_0(s) e^{-st}\,ds$, degree $d = 2$, holomorphic in $\{\operatorname{Re} t > 0\}$, oscillatory inverse Laplace transform).
- *Keys ($\Lambda_{\text{adv}}^*$):* $m := \lceil h^{3/4} \rceil$ distinct grid points in $[-2 E, 0]$ given by $\lambda_1 = 0$ and $\lambda_j = -\operatorname{round}_{M^{-1}}((2 E)^{(j-1)/(m-1)})$ ($j = 2, \dots, m$), with exactly $1$ ordinary symbol per key and distinct dyadic values $v_j \in D_v^{-1}\mathbb{Z}$; all remaining $N - m$ symbols sit at $\lambda_{\text{trash}} = -N^a \ll -2 E$.

*Then $\Lambda_{\text{adv}}^*$ simultaneously defeats all six mechanisms at tolerance $e^{-h \operatorname{polylog} N}$ and failure probability $2^{-h}$:*
1. **Bounded-Spread Modular Jets & Gap (Theorem 1):** Consecutive frequency ratio is $(2 E)^{1/(m-1)} = 1 + O(\frac{\log h}{h^{3/4}}) \ll 2 d \cdot \beta_*(I) \approx 4.47$, so no multiplicative gap exists at any scale $K \in [1, 2 E]$.
2. **Subtracted Modular Jets (Theorem 2 / Case 1):** Even though Theorem 2 requires no gap, $[-K_0, 0]$ has at most $m = h^{3/4}$ coins, so uniqueness yields probability at best $2^{-h^{3/4}} \gg 2^{-h}$.
3. **Old Wronskian ([rational_depth.md](../rational_depth.md) Section 2):** Costs $m^2 L_1 = h^{3/2} L_1 \gg h \operatorname{polylog}(N)$.
4. **Sparse-Shell Elimination (Proposition 3):** Every $\Gamma$-shell $[-\Gamma^j, -\Gamma^{j-1})$ in $[-2 E, -1]$ ($\Gamma = 3 d$) contains $r = \Theta(\frac{h^{3/4} \log \log N}{\log h}) \gg \sqrt{h}$ frequencies, blowing up the annihilator degree to $\Theta(r^2 d) = \widetilde{\Theta}(h^{3/2})$ (plus the autonomous-ODE vanishing obstruction).
5. **Multiscale Complex Extrapolation (Theorem 4):** Scaling invariance fixes the threshold at $d \cdot \beta_*(I) \approx 4.47$ at every scale.
6. **All Five Regimes of [SharpWronskian/proof.md](../SharpWronskian/proof.md):** $P$ is irrational ($d = 2$), $h_Z = h^{3/4} \gg \operatorname{polylog} N$, $\varphi$ is oscillatory-Laplace (not completely monotone/Bernstein), $\varphi$ has no right-half-plane branch points, and $\Lambda_{\text{adv}}^*$ is log-uniform (non-equispaced).

**Exact Reduction.** Because $\Lambda_{\text{adv}}^*$ has only $m = h^{3/4} \ll h$ coins in $[-2 E, 0]$, probability $\le 2^{-h}$ cannot come from coin-flip entropy; it **must** come from deterministic impossibility ($\|T - \varphi Z\|_{L^\infty(I)} > e^{-E}$). Thus eliminating $h^2$ unconditionally across all $< h$ top-level distributions is **equivalent** to proving Target B of [SharpWronskian/proof.md](../SharpWronskian/proof.md) (i.e., the Right-Ward Remez Conjecture, Proposition 5C) for $\sqrt{h} < m < h$ gapless frequencies against oscillatory-Laplace algebraic curves — a barrier that Modular Jets alone cannot cross due to the sharp potential-theoretic threshold $\beta_*(I) \approx 2.2359 > 1$.
