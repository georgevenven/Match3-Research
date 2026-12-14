# Hostile Referee Report on `sprint/vector_depth.md`

**Target:** `sprint/vector_depth.md` (with referenced results in `sprint/rational_depth.md`, `sprint/oscillation.md`, `sprint/scalar_depth.md`, and `sprint/direct-product.md`).  
**Verdict:** **SOUND** (no fatal gaps, quantifier swaps, silent circular dependencies, or counterexamples to the main claim for $r \ge 1$, $D \ge 1$, $N \ge 2$). Seven minor hygiene/boundary conditions are logged below; none threaten the proof architecture. Explicit conservative powers are derived in Section 4 and cross-checked by `sprint/VectorReferee/adversarial_tests.py`.

---

## 1. Non-Circular Parameter Dependency DAG

A primary hostile concern is whether the covering scale $\rho$, regular-system polynomial degrees/heights, union-bound size, or Taylor degree $J$ exhibit circular growth across descent levels or with the branching count $\beta$. Tracing the exact dependency order confirms a strict DAG:

1. **Fixed parameters:** $D, d \ge 1$, $a \ge 1$, $p := d + 1 \ge 2$, $\ell := \log_2(2N)$, $r \ge 1$, $B \ge 0$.
2. **Section 1 covering scales (depend ONLY on $a, p, \ell$, independent of $\beta, h, B, s$):**
   - For $2 \le b \le p$: $L_b = \lceil C_{a,p}\ell^b \rceil$, $M_b = (L_b + 1)^b$, $R_b = \lfloor ((b-1)! M_b / 2)^{1/(b-1)} \rfloor - (b-2)$.
   - Covering tolerance $\rho = \min(\tfrac{1}{4}N^{-2a}, \min_{2 \le b \le p} 2^{-R_b - 1}/(b L_b)) = \exp(-\Theta(\ell^{p^2/(p-1)}))$.
   - Covering polynomial bounds (including all partial derivatives used in Section 2): individual degree $\le L_{\max} = L_p = O(\ell^p)$, total degree $\le p L_p$, bit-height $H_{\text{sys}} = O(\ell^{p^2 + p + 1})$.
3. **Individual regular-system universe (depends ONLY on $a, p, \ell$):**
   - Bit-length of one regular system $(b, \text{dep coords}, P_1, \dots, P_{p-b})$: $S_{\text{sys}} = O(\ell^{2p^2 + p + 1})$.
   - Total individual systems $\le 2^{O(\ell^{2p^2 + p + 1})}$, each with $O_p(\ell^{p\gamma_p})$ connected components.
4. **Random-count threshold $h$ (depends ONLY on $s, a, p, \ell$):**
   - $h = \lceil C(s + \ell^{C'}) \rceil$ with $C' = 2p^2 + p + 1$ kills the union bound over $2^s$ tables, $r \le N$ reads, all individual systems/components, and all $N^{O_{a,p}(1)}$ permitted rational demands to $\le N^{-3}$.
   - Union bound is taken over **individual** systems, never over collections of covering polynomials.
5. **Per-layer derivative, contraction, and Taylor parameters (depend on $h, B, \ell, a, p$):**
   - Wronskian $W$: degree $O(h^2 \ell^p)$, log $\ell_1$-norm $O(h^2 \ell^{p^2+p+1})$; $P_1 = O(h^2 \ell^{p^2+p+1} + B)$.
   - Contraction lift radius $R = \exp(-O(\ell^{p^2+p+1}))$ (uses $h \le N \implies \|z\|_\infty \le N^2+2$).
   - Interpolation step $\log(1/\epsilon) = O(h^2 \ell^{p^2+p+1} + B)$; $P_2 = O(h^3 \ell^{p^2+p+1} + hB)$.
   - Global Taylor approximant $G$: degree $J = O(P_2 + B + \ell) = O(h^3(1+B)\ell^{p^2+p+1})$, chosen **before** descent.
6. **Descent complexity $\beta$:**
   - Every descent target ($W = \pm \delta_W$, $G = \pm \delta_G$ in $U$) has complexity $\beta = O(h^3(1+B)\ell^{p^2+p+1})$.
   - Section 1 returns $\operatorname{poly}_p(\beta, \ell)$ equations whose **degrees and heights** remain bounded by $(L_{\max}, H_{\text{sys}})$—zero growth across the $\le p$ descent steps.

---

## 2. Section-by-Section Hostile Audit

### Section 1: Binyamini–Novikov Theorem 1 & Determinant Covering
- **Theorem invocation (`arXiv:1802.07577`, Annals 2019, Theorem 1):** Covers any quantifier-free semialgebraic $Y \subset [0,1]^p$ of dimension $\mu$ and complexity $\beta$ by $C_p \beta^{\gamma_p} R^\mu$ semialgebraic $C^R$ charts $\phi: (0,1)^\mu \to Y$ with $\|\phi\|_{C^R} \le 1$ (which is strictly stronger than $|\partial^\alpha \phi| \le \alpha!$). Lower-dimensional strata (e.g., isolated points when $\mu \ge 1$) are covered by degenerate/constant $C^R$ charts.
- **No quantifier elimination on $\pi Y$:** Charts are constructed on $Y \subset (-2N^{a+1}, 2N^{a+1})^p$ first, then composed with the coordinate projection $\pi$; this preserves both $\beta$ and the derivative bounds.
- **Box containment:** For all $N \ge 2$ and $a \ge 1$, $\lceil N^a \rceil + 2 < 2N^{a+1}$, so $U \subset (-2N^{a+1}, 2N^{a+1})^p$. Rescaling by $M_{\text{box}} = \lceil 2N^{a+1} \rceil$ maps permitted rationals into $(0,1)^p$ with bit-height $O_a(\ell)$ and shrinks sup-distance by $(2M_{\text{box}})^{-1} \le 1$.
- **Leibniz & directional Taylor remainder:** For $K \le bL$ factors with $|\partial^\gamma \phi_k|/\gamma! \le 1$, exact combinatorial counting gives $\prod_{r=1}^\mu \binom{\alpha_r+K-1}{\alpha_r} \le K^{|\alpha|} \le (bL+1)^{|\alpha|}$ (since $\frac{K+s-1}{s} \le K$ for $K,s \ge 1$). On a sub-box of side $\le \frac{1}{8p(bL+1)}$ centered at $c \in (0,1)^\mu$, convexity of $(0,1)^\mu$ keeps $[c, u] \subset (0,1)^\mu$ without needing boundary derivatives; directional remainder is $\le \binom{R+\mu-1}{\mu-1} (16p)^{-R} \le 16^{-R} \le 4^{-R}$.
- **Determinant rank collapse:** With $\binom{R-1+\mu}{\mu} \le M/2$ (monotonic in $\mu \le b-1$), column expansion of $\det(B+E)$ forces $\ge M/2$ error columns, giving $|\det A| \le 2^M M! 2^M 2^{-RM/2}$. Nonzero minor lower bound $\exp(-O_{a,p}(ML\ell))$ is contradicted since $R/(L\ell) \asymp C_{a,p}^{1/(b-1)} \ell^{1/(b-1)} \to \infty$. Cofactor relation and unscaling preserve nonzero status and bit-height $O_{a,p}(ML\ell + M\log M)$.
- **Zero-dimensional / $b=1$ case:** Spacing of distinct permitted rationals is $\ge N^{-2a}$, so $\rho < \tfrac{1}{2}N^{-2a}$ yields at most one permitted rational per point of $\pi Y$, each cut out by a degree-1 integer linear form $q_1 x_1 - p_1 = 0$.

### Section 2: Regular Pieces, Singular Descent, and Nearby Levels
- **Singular roots of $P(\pi x) = 0$:** Taking a minimum-order $m \ge 1$ partial derivative $\partial^\alpha P(\pi x) \ne 0$ and setting $Q = \partial^{\alpha - e_k} P$ guarantees $Q(\pi x) = 0$, $\partial_{x_k} Q(\pi x) \ne 0$, and $\partial_{y_{\text{old}}} Q \equiv 0$. The enlarged Jacobian is block upper-triangular, so $\Delta_{\text{new}} = \pm \Delta_{\text{old}} \cdot \partial_{x_k} Q \ne 0$. Number of multi-indices $\alpha$ is $\le (L_b + 1)^b = O(\ell^{p^2})$, and coefficient height grows by at most $O(b L_b \log L_b) \ll H_{\text{sys}}$.
- **Nearby levels $G = \pm \delta$:** Because $U$ has finitely many connected real-analytic components $V_1, \dots, V_K$, a level $\{x \in U : G(x) = \delta\}$ has dimension $b$ iff $G \equiv \delta$ on some $V_j$ (at most $K$ bad $\delta$). Avoiding $\pm c_j$ forces $\dim\{x \in U : G(x) = \pm \delta\} \le b-1$ globally in $U$ without adding inequalities to isolate components. On any component where $G$ is nonconstant, any finite zero set lies within $\rho$ of $G = \pm \delta$ for a single sufficiently small $\delta > 0$.

### Section 3: Grouping, Wronskian Nonvanishing, Clearing, and Random Counts
- **Degeneracies verified:**
  1. *$q$ constant on $V$, $\theta$ varies:* all $g_i - g_j$ are constant $\implies 1 < h$ group $\implies$ immediate Type A termination.
  2. *$\theta$ constant on $V$:* dropping $v_i = \theta$ before grouping guarantees either $0 < h$ surviving groups (identically zero) or $|v_i - \theta| \ge N^{-a}$ at every surviving symbol whenever $V$ contains an actual demand point.
  3. *Nonconstant $\theta$ with $v_i = \theta(x)$ (even for all $i$):* the paired list $\{e^{g_j}, \theta e^{g_j}\}$ still recovers $-\Delta m_{i_j} w_{i_j} e^{g_{i_j}(x)}$ from the second column, independent of $v_i - \theta(x)$.
  4. *One selected $g_1$ constant on $V$ (e.g., $g_1 \equiv 0$ for the anchor):* pairwise differences $g_i - g_j$ remain nonconstant, so both the direction choice $z$ and the shortest-relation independence proof still hold unchanged.
- **Direction $z$:** At a point in the open dense intersection $\bigcap_\psi \{d\psi \ne 0\} \subset V$, at most $\binom{h}{2} + 1 \le h^2$ proper hyperplanes in $\mathbb{R}^b$ cannot cover $\{1, \dots, h^2 + 2\}^b$ (each hyperplane hits at most $(h^2+2)^{b-1}$ points), yielding nonzero $z \in \mathbb{Z}^b$ with $\|z\|_\infty \le h^2 + 2$.
- **Algebraicity & Wronskian:** Extending a $\mathbb{C}(t)$-derivation over characteristic 0 forces $P_y(x(t)) \cdot \partial y(t) = 0 \implies \partial \equiv 0$, proving algebraicity of $x(t)$ over $\mathbb{C}(t)$. Shortest-relation differentiation shows $e^{g_j(x(t))}$ are independent over algebraic germs, hence (4) is $\mathbb{C}$-independent and $\det A(x) \not\equiv 0$ on $V$.
- **Exact denominator clearing:** With $D_z = \Delta^{-1}\mathcal{D}$ and $q_i \le N^{2ad}$ clearing denominators of $g_i$, induction confirms $H_l = N_l / (\Delta^{2l} q_i^l)$ with
  $$N_{l+1} = q_i \Delta \mathcal{D}(N_l) - 2l q_i N_l \mathcal{D}(\Delta) + \Delta \mathcal{D}(q_i g_i) N_l,$$
  giving $\deg W = O(h^2 \ell^p)$, $\log \|W\|_1 = O(h^2 \ell^{p^2+p+1})$, and $\|A(x)^{-1}\|_{\max} \le \exp(O(h^2 \ell^{p^2+p+1}))$ at rational $x$ with $W(x) \ne 0$.
- **Random count bound (5):** Fixing all ordinary counts outside the chosen ordinary representatives leaves either $h$ ordinary reps ($h+1$ possible filler counts, probability $\le (h+1)2^{-h}$) or $h-1$ ordinary reps plus the filler ($h$ possible filler counts, probability $\le h \cdot 2^{-(h-1)}$). Fixing a proposed filler count cancels all unselected symbols and the filler identically in $F_m - F_{m'}$, leaving at most one solution once $P_1 > C_1 h^2 \ell^{p^2+p+1} + B + 2a\ell + \log(4h)$.

### Section 4: Contraction Fixed Point, Interpolation, and Level Crossing
- **Banach contraction:** For $x = (u_0, y_0) \in U \cap \mathbb{Q}^p$, $\|J(x)^{-1}\|_\infty \le M_J = \exp(O(\ell^{p^2+p+1}))$ and derivatives up to order 2 on the unit polydisk are $\le M_2 = \exp(O(\ell^{p^2+p+1}))$. Taking $\delta_y = \min((4pm M_J M_2)^{-1}, N^{-C_a}, \rho/2, 1/2)$ and $r_t = \min(\delta_y/(4\|z\|_\infty), \delta_y/(2p M_J M_2 \|z\|_\infty))$ gives a $1/2$-contraction on $\overline{B}(y_0, \delta_y)$ for $|t| \le r_t$ with $r_t = \exp(-O(\ell^{p^2+p+1}))$ (using $h \le N$). Neumann series on $I - J(x)^{-1} P_y(x(t))$ keeps $\Delta(x(t)) \ne 0$ throughout the disk; real iterates stay in $V$ for real $t$.
- **Interpolation & IVT:** Cauchy remainder on $|t| \le u\epsilon < R/2$ gives $|E(t)| \le 2 M_F (u\epsilon/R)^u$, and Lagrange basis coefficient sums on $\{0,\dots,u-1\}$ are $\le u! \le (u+1)^u$, reproducing the exact bound in lines 125–126. Choosing $\log(1/\epsilon) = O(h^2 \ell^{p^2+p+1} + B)$ and $P_2 = O(h^3 \ell^{p^2+p+1} + hB)$ forces $|F(x(t_*))| > e^{-P_2}$ for some real $t_* \in [0, R/2]$. Global Taylor degree $J = O(P_2 + B + \ell)$ gives $|F - G| \le e^{-P_2}/100$ on every actual neighborhood, guaranteeing $|G(x(t_*))| > 9e^{-P_2}/10$ and an IVT crossing of $G = \pm \delta$ for a single $\delta \in (e^{-P_2}/3, 2e^{-P_2}/3)$ simultaneously for all flagged $W \ne 0$ points in $U$.

### Section 5: Encoding, Cutoffs, Match3, and Direct-Product Extension
- **Encoding & overlap consistency:** Global $G, G \pm e^{-P_2}/10$ signs settle all actual demands with $|G(x)| > e^{-P_2}/10$. Every flagged actual demand descends to either a Type A leaf ($< h$ groups, exact sign on all of $V$) or a Type B leaf ($b=0$, explicit representative sign). All overlapping terminal statements agree on actual demands; inactive entries take arbitrary defaults.
- **Cutoffs ($h > N$, $r > N$, $B \ge N$):** If $r > N$ or $B \ge N$, (2) is immediate. If $s_D < c_0 n$ and $C \ell^{C'} < c_0 n$ (else $N \le \ell^{O(C')}$ proves (2)), then $h \le N$ holds automatically at every layer; alternatively, $h > N$ allows directly listing $X$ and all $3n$ ordinary counts in $4n < h$ bits.
- **Match3 & $t$-block instances:** For $n = \lfloor N/8 \rfloor$, $6n < N$ leaves $m_F \ge 2$ for $N \ge 16$; max triple offset is $3n^2 < K = 4N^2$ and max triple sum is $< 204 N^2 < N^4$ for $N \ge 15$; only tags $1+3-4$ vanish. Both marginal Markov + Hoeffding ($1/5 \le DN^{-3} + 2^{s_D} e^{-n/72}$) and the $t$-block Klauck direct product bound ($(s_{D-1}+1)C = \Omega(N)$) hold cleanly.

---

## 3. Minor Hygiene / Boundary Notes (Non-Fatal)

1. **$N = 1$ and $r = 0$ boundary in (2):** With natural log $\ell = \ln(2N)$, $N=1$ gives $\ln 2 < 1$, so $[1 \cdot 1 \cdot \ln 2]^C < 1$. Also $r = 0$ is not explicitly excluded in line 7 (trivial for $N=1$, impossible for $N \ge 16$; similarly in the $D=1$ unrestricted last-layer bound). Fixing $r \ge 1$ and $\ell = \log_2(2N)$ (or $N \ge 2$ with an explicit multiplicative constant) eliminates this edge case.
2. **Complexity format in Binyamini–Novikov:** Express $\Delta(x) \ne 0$ as $\Delta(x)^2 > 0$ (or $(\Delta > 0) \lor (\Delta < 0)$) so $U$ and $W=\pm\delta, G=\pm\delta$ are explicitly quantifier-free semialgebraic sets with $O_p(1)$ polynomials.
3. **Scope of $h \le N$ in Section 3 line 74:** The numerator polynomials $U_j$ in $D_z = \Delta^{-1}\sum U_j \partial_j$ are linear in $z$ with $\|z\|_\infty \le h^2+2$, so their bit-height is $\operatorname{poly}(\ell) + O(\log h)$, which reduces to $\operatorname{poly}(\ell)$ under $h \le N$ (introduced in line 113).
4. **Regular point for local inversion (line 86):** When inverting $\phi(t)$ near $0$, take a nearby point $t_1$ where both $\phi'(t_1) \ne 0$ and $b_j(t_1) \ne 0, \infty$ so $c / b_j(\psi(w))$ is holomorphic near $\phi(t_1)$.
5. **Affine-to-linear lift (line 142):** $G(x) \pm e^{-P_2}/10$ are affine in the unknown coefficients of $G$; adjoining one constant coordinate $1$ converts them to linear forms for the arrangement bound.
6. **Inactive receiver cut-list sanitization (line 142):** Explicitly discard candidate $(q,\theta)$ at inactive receivers that violate the rational height bound (as in `scalar_depth.md`, line 172) so the linear-form count stays $N^{O_a(1)}$ on arbitrary candidate tables.
7. **Non-algorithmic component test:** Testing $x \in V_j$ in the decoder is information-theoretic (existence of a small public codebook of tables), not polynomial-time; the paper explicitly acknowledges this at line 47.

---

## 4. Explicit Conservative Powers

Let $p = d + 1 \ge 2$, $r \ge 1$, $B \ge 0$, $\ell = \log_2(2N)$, and let $\gamma_p \ge 1$ be the Binyamini–Novikov Theorem 1 degree exponent in ambient dimension $p$ ($C_{\text{BN}}(p, \mu, R, \beta) \le C_p \beta^{\gamma_p} R^\mu$).

| Quantity | Conservative Bound (Proof as Written) |
|---|---|
| Monomial degree $L_{\max}$, count $M_{\max}$, smoothness $R_{\max}$ | $O(\ell^p)$, $O(\ell^{p^2})$, $O(\ell^{p^2/(p-1)})$ |
| Covering tolerance $\log(1/\rho)$ | $O(\ell^{p^2/(p-1)}) \le O(\ell^{p+2})$ |
| System poly bit-height $H_{\text{sys}}$, system description $S_{\text{sys}}$ | $O(\ell^{p^2+p+1})$, $O(\ell^{2p^2+p+1})$ |
| Union-bound threshold $h = \lceil C(s + \ell^{C'}) \rceil$ | $C' = 2p^2 + p + 1$ |
| Wronskian $\deg W$, $\log\|W\|_1$, and $P_1$ | $O(h^2\ell^p)$, $O(h^2\ell^{p^2+p+1})$, $O(h^2\ell^{p^2+p+1} + B)$ |
| Contraction radius $\log(1/R)$ and step $\log(1/\epsilon)$ | $O(\ell^{p^2+p+1})$, $O(h^2\ell^{p^2+p+1} + B)$ |
| Tolerance $P_2$, Taylor degree $J$, descent complexity $\beta$ | $O(h^3(1+B)\ell^{p^2+p+1})$ |
| Global $G$-signs bit cost (Contribution 1) | $O_{a,p}\big(h^{3(p-1)}(1+B)^{p-1}\ell^{(p^2+p+1)(p-1)+1}\big)$ |
| Child systems per node $K$ (descent branching) | $O_p\big(h^{3\gamma_p}(1+B)^{\gamma_p}\ell^{(p+1)^2\gamma_p + 3p^2 - p}\big)$ |
| Descent tree leaves $O_p(K^p)$ × leaf cost (Contribution 2, dominant) | $O_{a,p}\big(h^{\kappa}(1+B)^{\lambda}\ell^{\nu}\big)$ |

Define the explicit exponents:
$$\kappa := 3p\gamma_p + 1, \qquad \lambda := p\gamma_p, \qquad C' := 2p^2 + p + 1, \qquad \nu := \big(p(p+1)^2 + p\big)\gamma_p + 3p^3 - p^2 + 1.$$
One layer satisfies $s_{j+1} \le C_{a,p}\, r (1+B)^{\lambda} \ell^{\nu} (s_j + \ell^{C'})^{\kappa}$ with $s_0 = 0$. By exact induction (verified in `adversarial_tests.py` Test 7e),
$$s_D \le O_{a,d,D}(1) \cdot r^{\frac{\kappa^D - 1}{\kappa - 1}} \, (1+B)^{\lambda \frac{\kappa^D - 1}{\kappa - 1}} \, \ell^{\nu \frac{\kappa^D - 1}{\kappa - 1} + \kappa^D C'}.$$
Since $s_D = \Omega(N)$, we obtain the **explicit conservative bound**:
$$N \le O_{a,d,D}(1) \cdot r^{\frac{\kappa^D - 1}{\kappa - 1}} \, (1+B)^{p\gamma_p \frac{\kappa^D - 1}{\kappa - 1}} \, \ell^{\nu \frac{\kappa^D - 1}{\kappa - 1} + \kappa^D C'},$$
and for the unrestricted last-layer extension:
$$N \le O_{a,d,D}(1) \cdot C \cdot r^{\frac{\kappa^{D-1} - 1}{\kappa - 1}} \, (1+B)^{p\gamma_p \frac{\kappa^{D-1} - 1}{\kappa - 1}} \, \ell^{\nu \frac{\kappa^{D-1} - 1}{\kappa - 1} + \kappa^{D-1} C'}.$$
A single conservative uniform exponent $E(d, D)$ for $N \le O_{a,d,D}(1)\,[r(1+B)\ell]^{E(d,D)}$ is
$$E(d, D) := \nu \frac{\kappa^D - 1}{\kappa - 1} + \kappa^D C'.$$

**Tightening remark:** Interpolating at $2u$ points in Section 4 (as in `rational_depth.md`, line 136) improves $\log(1/\epsilon)$ to $O(P_1/u)$ and $P_2, J$ from $O(h^3\operatorname{poly}(\ell) + hB)$ to $O(h^2\operatorname{poly}(\ell) + B)$, sharpening $\kappa$ from $3p\gamma_p + 1$ to $2p\gamma_p + 1$. Taking $L_b = \lceil C_{a,p}\ell^{b-1}\rceil$ also trims $\ell$-powers by one factor of $p$ without changing $\kappa$ or $\lambda$.
