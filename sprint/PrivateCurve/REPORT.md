# Independent Adversarial Audit & Extensions: PrivateCurve Proof

Audited proposal: the Taylor-bracketing + HKLM/GT + Möbius $4\times 4$ integer-determinant + divisor-bound lower bound $r(C + rR) \ge N^{1-o(1)}$ for position-free Layer-1 dot-product attention with uniform external floor mesh $\varepsilon$, $\Delta \le N^a \varepsilon$, and logit spread $B$. All claims, edge cases, counterexamples, and multi-layer lifts are independently verified in [verify_private_curve.py](verify_private_curve.py) with execution log [tests.txt](tests.txt).

---

## 1. Verdict

**SOUND** (modulo four crisp technical clarifications below that must be stated explicitly for full rigor). Every core algebraic and geometric step—`DirectTags` multiplicity preservation, odd-degree Taylor bracketing, $\rho=0$ and $\Delta=0$ exactness, 3-direction (sharpenable to 2-direction) simultaneous lower bounds, exact Möbius divided differences, shift-stabilized $4\times 4$ integer determinant vanishing, non-degeneracy of the integer hyperbola, and Wigert's divisor bound—holds rigorously and yields
$$r(C + rR) \ge N^{1 - o(1)}, \qquad R = \binom{m + d + 1}{d + 1},$$
giving near-$\sqrt{N}$ lower bounds at $m = O(\log N), B = o(\log N)$ and polynomial lower bounds for arbitrary $m$ at $B \le N^{-\beta}$.

---

## 2. Step-by-Step Verification

1. **Hard Input & `DirectTags.lean` Multiplicity Safety (Test 1):** Taking $t=1, r_{\text{DT}} = n$ in `DirectTags.lean` gives $2n+1$ distinct values in $[0, N^4)$. Repeating every actual slot $1 + c_i \ge 1$ times with leftover copies set to $t$ preserves Match3 equivalence under index reuse identically (zero spurious triples). Note that $c_t$ **cancels algebraically**: $m_t = (1+c_t) + (N - \sum_{i=1}^{2n}(1+c_i) - (1+c_t)) = N - \sum_{i=1}^{2n}(1+c_i) \ge 1$ whenever $2n(b+1) + 1 \le N$. Thus the free count cube is $\{0,\dots,b\}^{2n}$ (`slots` $= 2n$, not $2n+1$).
2. **Odd-Degree Taylor Remainder & Bracketing (Tests 2–3):** For odd $d$ and $u = s(q,z) - s(q,t) \in [-B_q, B_q]$, Lagrange's remainder satisfies $0 \le e^u - T_d(u) \le \frac{e^B}{(d+1)!} u^{d+1} =: e_q(z)$ (a degree-$(d+1)$ polynomial in $\tilde{k}(z) = k(z) - k(t)$). Setting $L^\pm(\theta) = \widehat{F}(\theta) \pm E(\theta)$ with $E(\theta) = \sum_j e_q(x_j)(|v(x_j)-v(t)| + |v(t)-\theta|)$ gives $L^- \le F \le L^+$ as linear forms on $(H + r)\binom{m+d+1}{d+1} \le 2rR$ additive statistics. Using $|v(t)-\theta| \le \Delta + |\mu-\theta|$ and $Z \ge N^{1-a}$ yields:
   - **Ambiguity predicate:** exact tie-aware condition is $L^-(\theta) < 0 \le L^+(\theta)$ (since $L^- = 0 \implies F \ge 0$ is already resolved).
   - **Window & uniqueness:** any ambiguous $\theta$ satisfies $|\mu - \theta| \le 8 N^a \eta_{\max} \Delta \le \rho \Delta N^{-10(a+2)} < \varepsilon/2$, so at most one $\theta \in \varepsilon\mathbb{Z}$ is ambiguous per $(q, c)$.
   - **$\rho=0$, $\Delta=0$, and sub-mesh $\Delta < \varepsilon/10$:** $\rho=0 \implies E \equiv 0$ (exact); $\Delta=0 \implies \theta = v(t)$ has $L^-=L^+=0$ (exact) and $\theta \ne v(t)$ is deterministically resolved even with $N^a \varepsilon$ inactive candidate range; $0 < \Delta < \varepsilon/10$ forces $\le 1$ ambiguous hit per good line (distinctness rules out $\ge 2$).
3. **Direction Vectors & Line Counting (Test 4):** Fixing $(x, y, q, \text{coord})$ with $\rho > 0, \Delta > 0$, only **two** directions $\{u_1, u_1 + \sigma u_2\}$ ($\sigma = \mathrm{sign}(u_2 \cdot w) \in \{\pm 1\}$) are needed (sharpening the prompt's three): both satisfy $u \cdot w \ge \rho$ (twice $\rho/2$) and at every $\mu \in [v_{\min}, v_{\max}]$, $\max(|u_1\cdot[w(v-\mu)]|, |(u_1+\sigma u_2)\cdot[w(v-\mu)]|) \ge \frac{1}{2} u_2\cdot[w(v-\mu)] \ge \frac{\Delta}{2 N^a}$. Projecting to $\mathbb{Z}^{2n}$ preserves $m_t \ge 1$ automatically and yields $\le \|\tilde{u}\|_1 (b+1)^{2n-1} \le 4(b+1)^{2n-1}$ lines per direction.
4. **Möbius Divided Differences, $4\times 4$ Integer Stability & Divisor Bound (Test 5):** Along any line with one good ambiguous point $j^*$, the Wronskian satisfies $|D_f| = |P_1 Z_0 - P_0 Z_1| \ge \frac{\Delta}{2} N^{1-2a}$, giving exact identities
   $$f[j_1, j_2] = \frac{D_f}{Z(j_1)Z(j_2)}, \qquad f[j_1, j_2, j_3] = \frac{-D_f Z_1}{Z(j_1)Z(j_2)Z(j_3)},$$
   with $|f[j_1,j_2]| \ge \frac{\Delta}{2} N^{-1-2a}$ and $|f[j_1,j_2,j_3]| \ge \frac{\Delta\rho}{4} N^{-2-2a}$. Since $2\delta \ll |f[j_1,j_2,j_3]|$, ambiguous integers $y_j = \mathrm{round}(f(j)/\varepsilon) - \text{shift} \in [0, N^a+1]$ are pairwise distinct and noncollinear ($A_3 \ne 0$). For every 4 hits, $|\det(M_{\text{int}})| \le 100 N^{-8a-18} < 1 \implies \det(M_{\text{int}}) = 0$. (Note: $\det[1,j,y,jy]$ is identically shift-invariant, but `- shift` is essential so Hadamard's bound avoids huge $v$-offset blowup.) Expanding along row 4 gives $(A_3 j + A_2)(A_3 y + A_1) = M$ where
   $$M := A_1 A_2 - A_0 A_3 = \pm \prod_{1\le u < v \le 3}(j_u - j_v)(y_u - y_v) \in \mathbb{Z}\setminus\{0\}, \qquad |M| \le 8 N^{3a+3},$$
   bounding hits per line by $2\tau(|M|) = N^{O((a+1)/\log\log N)} = N^{o(1)}$.
5. **HKLM + GT Simulation & Accounting:** Since $(x,y) \in \{0,1\}^{2n}$ is finite, for fixed $(\omega, c)$ every linear query $\langle q, S_A(x;c) + S_B(y;c) + S_{\text{pub}}(c)\rangle \gtreqless 0$ reduces via public rank-replacement on $\le 2^{n+1}$ reals to $(n+1)$-bit integer GT costing $O(\log n + \log(1/\delta))$ bits (zero Layer-1 bit-precision assumption!). Exact 3-way ties are handled via 2 GT queries per node (or $\pm\eta_{\min}$ hyperplane doubling in $\mathbb{R}^{D+1}$, Test 6d). Because line counting fixes $(x,y)$ and varies only public $c$, $\mathbb{E}_c[\text{repairs} \mid x,y,\omega] = N^{o(1)} rn^2/N$ holds **pointwise for every $(x,y)$**; Markov abort at $100\times$ expectation + union-bounded GT errors keeps worst-case error $\le 1/3 + 0.012 < 0.35$, contradicting $R_{0.35}(\mathrm{DISJ}_n) = \Omega(n)$.

---

## 3. Worst Loopholes, Required Clarifications & Sharp Boundaries

1. **Global vs. Support-Only $B$ Bound on Inactive Twins (Test 6a — Worst Potential Loophole):** To avoid leaking $(x_i, y_i)$, the protocol must evaluate and repair all $4n+1$ public candidates $q \in \mathcal{Q}$, including inactive $q = a_i^{1-x_i}$ attending to its active twin $a_i^{x_i}$. If $B$ were assumed only on active queries of the hard distribution, $s(a_i^{1-x_i}, a_i^{x_i}) \gg B$ would blow up $e_q$ and force $\Omega(nr)$ repairs. **Fix:** explicitly require the logit-spread bound $B$ across all valid $N$-row Match3 inputs (where $\{a_i^0, a_i^1, t\}$ co-occur).
2. **Uniformity of Mesh $\varepsilon$ is Essential (Test 6b):** An arbitrary non-uniform monotone $K$-level codebook ($K = b+1 \le N$) can place thresholds directly on a Möbius curve, yielding $100\%$ ($b+1$) hits on one line and breaking $\det(M_{\text{int}}) \in \mathbb{Z}$. For **piecewise-uniform** grids with $E$ uniform binades (e.g. $p$-bit floating point), partitioning hits by binade multiplies the per-line bound by $E$ ($O(\log N)$ binades preserves $N^{1-o(1)}$).
3. **Constant $a$ / $a = o(\log\log N)$ Boundary & Threshold (Test 6c):** Wigert's bound gives $\tau(|M|) \le N^{O((a+1)/\log\log N)}$, which is $N^{o(1)}$ only for $a = o(\log\log N)$ (and quantitatively requires $N \gg \exp(\exp(3a+3))$). Primorials show that by $a = \Omega(\log\log N)$, $\tau(|M|) \ge N^{\Omega(1)}$, breaking the $N^{o(1)}$ exponent.
4. **Calibrating $d = o(\log N)$ Across All $B_q \in (0, B]$ (Test 2b–2c):** A naive $d = \Theta(B)$ fails at $B = \log N / \sqrt{\log\log N}$ because $(eB/d)^d \gg N^{-20(a+2)}$. One must set $d = \max\!\big(e^2 B,\; \frac{25(a+2)\ln N}{\ln(\ln N/(B+1))}\big) = o(\log N)$, which uniformly handles both $B_q \ge 1$ and $B_q \to 0$ (using $\rho = 1 - e^{-B_q} \ge B_q/2$).

---

## 4. Extensions & Multi-Layer Lifting

### 4.1 Lifting Through Depth $L \ge 3$ (and the Sharp $K_1 \ge b$ Barrier)
After simulating Layers $1,\dots,\ell-1$, the exact outputs $H^{(1..\ell-1)}(q)$ of all $4n+1$ candidates $q \in \mathcal{Q}$ are **public**, so Layer $\ell$'s HKLM + GT cost remains $\widetilde{O}(r_\ell R_\ell)$. For Layer-$\ell$ repairs, replace $u_1, u_2$ by **$t$-anchored directions** $u' \in \mathcal{U}' := \{e_{i_1}-e_t,\; e_{i_1}\pm e_{i_2} - (1\pm 1)e_t : i_1, i_2 \in [2n]\}$ ($|\mathcal{U}'| = O(n^2)$, projected $\|\tilde{u}'\|_1 \le 2$, $|u'\cdot w| \ge \rho/2$, $|u'\cdot[w(v-\mu)]| \ge \Delta/(4N^a)$, Test 4). Along any line $c^{(0)} + j u'$ ($j \in [0, b]$, $b \le N/(2n)$), each Layer-1 pre-floor mean is a monotone Möbius function varying by at most
$$|f^{(1)}(j_2) - f^{(1)}(j_1)| \le \frac{2 e^{B_1} \Delta_1}{n}$$
(Test 7a), so $H^{(1)}(j)$ is piecewise constant on at most $P_1 \le 1 + (2n+1) r_1 \big(1 + \frac{2 e^{B_1} K_1}{n}\big) = O(r_1(n + e^{B_1} K_1))$ intervals ($K_s := \lceil \Delta_s/\varepsilon_s \rceil$). By induction, $H^{(1..\ell-1)}(j)$ is piecewise constant on $\le \prod_{s=1}^{\ell-1} O(r_s(n + e^{B_s} K_s))$ intervals, and on each constant interval Layer $\ell$ is an exact Möbius curve with $\le N^{o(1)}$ ambiguous hits. Summing over $\mathcal{U}'$ and balancing $n = \widetilde{\Theta}(C + \sum_{s=1}^{L-1} r_s R_s)$ yields the **depth-$L$ lower bound**:
$$\left(\prod_{s=1}^{L-1} r_s\right)\left(\prod_{s=1}^{L-2} \big(n + e^{B_s} K_s\big)\right) n^3 \ge N^{1 - o(1)} \qquad (L \ge 3).$$
For $L = 3$ with $K_1, R_1, R_2 = N^{o(1)}$ and $C = \widetilde{O}(r)$ ($r_1 = r_2 = r$), this gives $r \ge N^{1/6 - o(1)}$ (generally $r \ge N^{\frac{1}{2L} - o(1)}$ at $K_s, R_s = N^{o(1)}$), while allowing arbitrary polynomial $K_{L-1} = N^a$ on the penultimate layer.

**Sharp Multi-Layer Barrier ($K_1 \ge b$, Test 7b):** When an earlier layer has $K_1 = \Omega(N/n)$ (e.g. $K_1 = N^a, a \ge 1$), $H^{(1)}(t; j)$ becomes injective on all $b+1$ steps along a line, shattering all intervals to length $1$ and allowing an arbitrary post-L1 row-wise MLP to force $100\%$ Layer-2 grid hits along the entire line. Overcoming $K_1 \ge N/n$ for $L \ge 3$ therefore requires a non-line-slicing mechanism or restricting the post-L1 MLP.

### 4.2 Additional Sharpenings
- **Full $B \le a\log N$ at $m = o(\log N/\log\log N)$ (Test 2e):** Taking $d = \Theta_a(\log N)$ keeps $R = \binom{m+d+1}{m} = N^{o(1)}$ (and $\mathrm{polylog}(N)$ at $m = O(1)$), extending $r(C + rR) \ge N^{1-o(1)}$ from $B = o(\log N)$ to full polynomial weight ratios $e^B \le N^a$.
- **10× Smaller Degree at $B \le N^{-\beta}$ (Test 2d):** Separating $e^B$ from $N^a$ shows $\eta_{\max} \le \rho e^{-3B} N^{-(2a+3)}$ suffices for noncollinearity and $\det(M_{\text{int}}) = 0$, tightening odd $d$ from $\lceil 20(a+2)/\beta\rceil$ to $\lceil (2a+3)/\beta\rceil$ (saving an $\approx 10\times$ factor in the exponent of $R = m^{d+1}$).
