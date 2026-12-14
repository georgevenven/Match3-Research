# Independent Audit Report: `sprint/sector.md` §§1–3

Scope: Strictly §§1–3 of [sector.md](../sector.md) (lines 21–98), plus cross-checked dependencies in [uniform_grid.md](../uniform_grid.md), [rational_depth.md](../rational_depth.md), [window.md](../window.md), and [residue_span.md](../residue_span.md).

## Executive Verdict

**No fatal mathematical bugs found in §§1–3.** Every core claim, arithmetic reduction, local Bombieri–Pila + Bézout degree reduction, Wronskian nonvanishing, resultant exclusion, and Rolle quantitative estimate holds under adversarial degenerations.

We identify:
1. **Two minor precision/wording tightenings** (horizontal factor qualification in §1; Taylor rounding precision if expanding at $t=0$; clarifying the scalar factor $\Lambda_{k-1}$ in the §3 Rolle iteration).
2. **One structural height tightening in §1:** every retained constant-degree factor $P$ with $>d_*^2$ flagged pairs actually has **logarithmic height $O_a(\ell)$** (not merely $\ell^{O_a(1)}$), collapsing all polylog exponents in §3 to $O_a(\ell)$.
3. **A much simpler, Wronskian-exclusion-free proof of §3** (reusing `rational_depth.md` §2 + $P^h$ + a $4dm$-point branch-switch pigeonhole) that eliminates Rolle's theorem and the $u \gg g^4$ bottleneck, raising the maximum valid $g$ from $N^{0.235}$ to **$N^{2/5 - e/2}/\ell \approx N^{0.40}$** (and in-place Sylvester-cascade Rolle gives $u \gg g^3$, $g \approx N^{0.313}$).
4. **An explicit adversarial Siegel/finite-difference barrier** proving §3 itself fails when $g\ell \gtrsim 2B + L$ and any $e^{-B}$-truncation argument fails when $g\ell \gtrsim B$.

---

## 1. Line-by-Line Audit of Section 1 (lines 21–47)

### 1.1 Common Arithmetic & Normalization (lines 23–33)
- **Verified:** Under the Theorem hypothesis ($a_i = s p_i/D$, $a_i v_i = s q_i/D$ with $1 \le p_i \le N^a$, $|q_i| \le N^a$, $D \le N^a$), normalizing by $a_{\max} = s p_{\max}/D$ yields rationals $p_i/p_{\max}, q_i/p_{\max}$. Every reduced denominator on either side divides $p_{\max} \le N^a$, so $D_A = \operatorname{lcm}(\text{Alice denoms}) \mid p_{\max} \le N^a$ and $D_B \mid p_{\max} \le N^a$. Announcing $D_A, D_B$ costs $O_a(\ell)$ bits; multiplying by $D_A D_B$ gives integer pairs bounded by $2N^{3a+1} = N^{O_a(1)}$.
- **Verified:** Subtracting the active extreme key and discarding hypothetical keys outside the active range guarantees $j_1 = 0$, $b'_1 \ge 1$, $b'_i \ge 0$, $s \le 2N$, $\le 2N$ candidate queries, and $t$-spacing $\ge N^{-4a}$.
- **Sharpening:** Multiply by $\operatorname{lcm}(D_A, D_B) \mid p_{\max} \le N^a$ instead of $D_A D_B$ to save a factor $N^a$ in coefficient bounds (reducing $d_*$ and $D_0$ by $\sim 1.3\times$).

### 1.2 Preliminary Flagging & Global Polylog Curve (line 34)
- **Verified:** Taylor approximation + linear point location costs $\ell^{O_a(1)}$ bits. Rational spacing ($N^{-2a} \gg 2e^{-\ell^{c_a}}$) ensures at most one flagged $\theta$ per candidate $t$, hence $\le 2N$ flagged pairs. `rational_depth.md` §1 yields $P_{\text{glob}} \in \mathbb{Z}[t,y]$ of bidegree $O_a(\ell)$ and log height $O_a(\ell^4)$ (for $c_a \ge 6$), computable publicly from the flagged set alone.
- **Minor precision note:** When directly exchanging rounded Taylor coefficients at $t = 0$ on $[1,2]$ of degree $d' = \Theta(c_a L_0)$, $t^{d'}$ reaches $2^{d'}$; rounding must be to $2^{-2d' - 2L_0}$ (or expand at $t=3/2$ where $|t-3/2| \le 1/2$). Either way, total cost is $O(L_0^2) = \ell^{O_a(1)}$ bits, deterministic and error-free.

### 1.3 Local Bombieri–Pila Determinant & Bézout Degree Reduction (lines 36–41)
- **Verified:** On each of $\lceil\sqrt N\rceil$ pieces of length $\le \frac{1}{8\sqrt N}$ inside a subinterval of length $1/8$, disks $D(t_{\text{mid}}, 1/2)$ satisfy $\Re z \ge 1/2$, so $|T(z)|, |Z(z)| \le N^{O_a(1)}$ independent of $\lambda_s$. Scaling $w = 2(z - t_{\text{mid}})$ gives $|w| \le \frac{1}{8\sqrt N}$ and analytic $m\times m$ determinant bound $(m!)^2 N^{O_a(m d_1)} (O(N^{-1/2}))^{m(m-1)/2}$.
- **Verified:** Because $b'_1 \ge 1$ and $j_1 = 0$, $Z(t) \ge 1$ on $[1,2]$, so multiplying row $\nu$ by $Z(t_\nu)^{d_1} \ge 1$ preserves the rational minor lower bound $N^{-3a m d_1}$. The perturbation is $N^{O_a(m d_1)} e^{-\ell^{c_a}} \ll N^{-3a m d_1}$ for any $c_a > 1$ since $m, d_1 = O_a(1)$. Taking $m - 1 = d_1^2 + 2 d_1 > 4(C_2 + C_3) d_1$ forces a nonzero rational relation $Q_k \in \mathbb{Q}[t,y]$ of total degree $\le d_* = 2 d_1$ on each piece.
- **Verified (Bézout & $\mathbb{Q}$ vs $\mathbb{C}$):** For any $\mathbb{Q}$-irreducible factor $F$ of $P_{\text{glob}}$ with $\deg F > d_*$, $\gcd_{\mathbb{Q}[t,y]}(F, Q_k) = 1 \implies \gcd_{\mathbb{C}[t,y]}(F, Q_k) = 1$ (resultant/Euclid invariance under field extension). Bézout gives $\le d_* \deg F$ intersections per piece; summing over high-degree factors and pieces gives $\le 8\lceil\sqrt N\rceil d_* \deg P_{\text{glob}} = O_a(\sqrt N\,\ell^{O_a(1)})$ individually resolved pairs.
- **Minor wording fix (line 41):** "A horizontal factor with rational points gives a single constant cut, handled by `window.md`" should read **"with flagged pairs"**: an extraneous linear factor $q y - p$ of $P_{\text{glob}}$ with no flagged pairs could have height $> N^a$, outside `window.md`'s hypothesis; restricting to factors containing a flagged pair guarantees height $\le N^a$ (and at most $\deg P_{\text{glob}} = \ell^{O_a(1)}$ cuts, total cost $\widetilde O_a(N^{6/7})$).
- **Sharpening 1 (Constant-degree height $O_a(\ell)$):** Any irreducible factor $P$ of total degree $d' \le d_*$ containing $> d_*^2$ flagged pairs is uniquely determined (up to scalar) by those pairs: any other $Q$ of degree $\le d'$ vanishing on them must be divisible by $P$ by Bézout. Thus a maximal $(\binom{d'+2}{2}-1)\times(\binom{d'+2}{2}-1)$ cofactor minor gives primitive $P$ with **logarithmic height $O_a(\ell)$** (tested in [check_s1_arith_bezout.py](check_s1_arith_bezout.py)). Factors with $\le d_*^2$ flagged pairs are resolved individually.
- **Sharpening 2 (Smaller $d_*$ and $D_0$):** Using total-degree monomials $i+j \le d_*$ together with $\operatorname{lcm}(D_A, D_B)$ cuts $D_0 = 4(d_*+1)^2$ nearly in half (e.g., for $a=1$: $D_0$ drops from $15{,}876$ to $8{,}836$, nearly doubling $e$).

### 1.4 Homogenization $P^h$ (lines 42–47)
- **Verified:** $P^h(t, x, y) \not\equiv 0$ holds not only for rational $(x,y) \ne (0,0)$, but for every complex $(x,y) \ne (0,0)$ (a constant root $y=c\in\mathbb{C}$ would make $\operatorname{minpoly}_{\mathbb{Q}}(c)$ divide $P$, contradicting $\mathbb{Q}$-irreducibility and $t$-dependence).

---

## 2. Line-by-Line Audit of Section 2 (lines 48–73)

- **$D_0 = 4(d_*+1)^2$:** $\deg_t c_d + \deg_t \operatorname{Res}_y(P, P_y) \le d_* + (2d-1)d_* \le 2d_*^2 + d_* < 4(d_*+1)^2$, nonzero since $c_d \not\equiv 0$ and $\operatorname{char}(\mathbb{Q}) = 0$ makes irreducible $P$ separable in $y$. Holds also for $d = 1$ (where $\operatorname{Res}_y(c_1 y + c_0, c_1) = c_1$).
- **Band overlap & accounting:** Next anchor satisfies $H_{r+1} > b'_r + B \ge H_r + K + B$, so $H_{r+2} + (K - B) > H_r + 3K + B > H_r + 2K + B$: intervals $H_r + [K-B, 2K+B]$ have overlap at most $2$, giving total band size $O(NB/K) = O(N^{1-e})$.
- **Parameter balance note:** At (2), $g = N^{0.05}, u = N^{0.94}, v = \Theta(N^{0.97})$, so list-test cost $\widetilde O(N^2/(gv)) = \widetilde O(N^{0.98})$ exceeds $v = N^{0.97}$ (and is still $\ll N$). Simply increasing $g$ to $N^{0.10}$ drops list tests below $v$.

---

## 3. Line-by-Line Audit of Section 3 (lines 74–98) & Degeneration Attacks

### 3.1 Validity of Current Proof
- **Linear independence & nonvanishing of all $m$ leading Wronskians (lines 82–87):** Verified on every complex branch, including when $P$ splits over $\mathbb{C}$ (e.g., $y^2 - 2t^2$), when $B_j = 0$, or when $A_j/B_j$ is constant across $j$.
- **Degrees & heights of stripped minors and resultants (line 88):**
  - Implicit derivatives $\phi^{(r)} = B_r(t,\phi)/P_y^{2r}$ have $\deg B_r = O_a(r)$ (constant $d_*$, no polylog in degree!) and $\log\|B_r\|_1 = O_a(r(H_P + \ell))$.
  - Cleared stripped Wronskian $\widetilde{W}_k$ has degree $O_a(k^2)$ and log norm $g^2 \ell^{O_a(1)}$ (or $O_a(g^2\ell)$ via §1 cofactor height).
  - Sylvester resultant $R_k(t) = \operatorname{Res}_y(P, \widetilde{W}_k)$ has size $(d + D_k) = O_a(g^2)$, factorial cost $\log((d+D_k)!) = O_a(g^2 \ell)$, degree $O_a(g^2)$, and log norm $g^2\ell^{O_a(1)}$.
  - **Sharpness check ([check_s3_wronskian_rolle.py](check_s3_wronskian_rolle.py)):** Even for rational $(t-3)y - 1$ and algebraic $y^2 - t$, $\deg_t R_k = k^2$ exactly ($3k^2$ for the cusp $y^2 - (2t-3)^3$; $2k^2$ for $y^2 - 2t^2$). So $\Theta_a(k^2)$ is sharp.
  - **Degeneration check — degree drop of $\widetilde{W}_k$ in $y$ at fixed $t$:** Because $c_d(t) \ne 0$ on the complement, the Sylvester identity $R_k(t) = c_d(t)^{\deg_y \widetilde{W}_k} \prod_{r=1}^d \widetilde{W}_k(t, \phi_r(t))$ holds **identically** even where the leading $y$-coefficient of $\widetilde{W}_k$ vanishes (verified to 74 digits in [check_s3_wronskian_rolle.py](check_s3_wronskian_rolle.py)). Edge case $\deg_y \widetilde{W}_k = 0$ ($R_k = \widetilde{W}_k^d$) also holds.
  - **Degeneration check — singular / near-horizontal curves:** Singularities (cusps, nodes, vertical tangents/asymptotes) lie in roots of $c_d \operatorname{Res}_y(P, P_y)$ and are excluded cleanly. Near-horizontal $M(y - \theta_0) - t$ with $A_j = \theta_0 B_j$ loses at most $M^{-m} = \exp(-m H_P)$, absorbed in $\exp(-g^2 \ell^{O_a(1)})$.
- **Exclusion intervals & complement bounds (line 88):** $O_a(g^3)$ intervals of radius $N^{-c}$ remove $\le O_a(g^3)$ nodes and leave $\le O_a(g^3)+1$ components. On the complement, $|R_k(t)| \ge N^{-c\deg R_k} = \exp(-O_a(g^2\ell))$, $|\phi|, 1/|P_y| \le \exp(\ell^{O_a(1)})$, and $|W^{\text{strip}}_k(t)|^{\pm 1} \le \exp(g^2 \ell^{O_a(1)})$.
- **Pigeonhole & Rolle cascade (lines 90–98):**
  - Under $u \gg g^4$, some (component, real branch) contains $m < g$ nodes. Interpolant $E$ has $\|E\|_1 \le \exp(-L + O_a(g\ell))$, so $|E^{(r)}| \le \exp(-L + O_a(g\ell)) \ll 1$ since $L = u\ell^3 \gg g\ell$.
  - **Clarity note on line 95:** The iterated operator $T_k w = \frac{d}{dt}(T_{k-1}w / T_{k-1}f_k)$ is not itself monic; rather $T_k w = \Lambda_k \mathcal{L}_k w$ with $\Lambda_k = W_{k-1}/W_k \ne 0$. Because $\Lambda_{k-1}$ cancels in $T_{k-1}w / T_{k-1}f_k = \operatorname{Wr}(f_1,\dots,f_{k-1},w)/W_k$, all divisors are nonzero and $T_{m-1}(S-E)(t_*)=0 \iff \mathcal{L}(S-E)(t_*)=0$.
  - Exponential cancellation in $\mathcal{L}$, nonpositive mode bound $\exp(g^2\ell^{O_a(1)})$, and $|\mathcal{L} f_m| \ge \exp(B - g^2\ell^{O_a(1)})$ (and $m=1$) all check out.

---

## 4. Simpler Proof of Section 3 & Strongest $g$ Exponent

### 4.1 Replacement Proof: $P^h$ + `rational_depth.md` §2 (No Wronskian Exclusions, No Rolle)
Suppose $(A_i, B_i) \ne (0,0)$ for some suffix index with $H - \lambda_i > B$. Choose the **minimal** such index $i^*$ (maximizing $\alpha_* = H - \lambda_{i^*} > B$), so $(A_j, B_j) = (0,0)$ for all $\lambda_j < \lambda_{i^*}$. Let $0 = \mu_1 < \mu_2 < \cdots < \mu_m < \alpha_*$ ($m < g$) be $\mu_j = \lambda_{i_j} - \lambda_{i^*}$ over the nonzero positive modes, and set
$$U_{\text{pos}}(t) = \sum_{j=1}^m A_{i_j} e^{-\mu_j t}, \qquad V_{\text{pos}}(t) = \sum_{j=1}^m B_{i_j} e^{-\mu_j t}.$$
1. **Truncation at $e^{-B}$:** Multiplying $S(t)$ by $e^{-\alpha_* t}$ makes all nonpositive modes $\lambda_r \ge H$ have $\lambda_r - \lambda_{i^*} \ge \alpha_* > B$, so at every common node $(t,\theta)$ on $P(t,\theta)=0$ in $I \subset [1,2]$,
   $$|U_{\text{pos}}(t) - \theta V_{\text{pos}}(t)| \le 2 e^{-L-B} + N^{O_a(1)} e^{-B} \le N^{O_a(1)} e^{-B}.$$
2. **Entire homogenization:** Define $G_{\text{ent}}(t) = P^h(t, U_{\text{pos}}(t), V_{\text{pos}}(t))$. On the closed $1/2$-neighborhood of $I$ ($\Re t \ge 1/2$), $|U_{\text{pos}}|, |V_{\text{pos}}| \le N^{O_a(1)}$, so $|G_{\text{ent}}| \le N^{O_a(1)}$ (using cofactor height $H_P = O_a(\ell)$). At every common node $(t,\theta)$, $P^h(t,\theta V_{\text{pos}}, V_{\text{pos}}) = 0$, so factoring out $(U_{\text{pos}} - \theta V_{\text{pos}})$ gives $|G_{\text{ent}}(t)| \le N^{O_a(1)} e^{-B}$ (even when $V_{\text{pos}}(t) = 0$).
3. **Interpolation on $I$:** Interpolating $G_{\text{ent}}$ at $w = \min(u, \lfloor B / (2C_0\ell) \rfloor)$ common nodes (using real derivative remainder $4^{-w} N^{O_a(1)}$ on disks of radius $1/2$, as in `rational_depth.md` §3) yields for **all $t \in I$**:
   $$|G_{\text{ent}}(t)| \le \exp\big(-c_a \min(u, B/\ell)\big).$$
4. **Single-point derivative test with branch-switching pigeonhole:** Apply `rational_depth.md` §2 to $(P, I, \{-\mu_j\}_{j=1}^m)$ to get one rational $t_0$ in the middle half of $I$ with $L_1 = O_a(\ell)$ (since $\deg P \le d_* = O_a(1)$ and $H_P = O_a(\ell)$). On $[t_0 - e^{-L_1}/2, t_0 + e^{-L_1}/2]$, $\prod_{r=1}^d |U_{\text{pos}}(t) - \phi_r(t) V_{\text{pos}}(t)| = |G_{\text{ent}}(t)|/|c_d(t)|$. Note $V_{\text{pos}}(t_0)$ may vanish (causing branch switching), so evaluate at $4dm$ points $t_0 + s\delta$ ($0 \le s < 4dm$, $\delta = \exp(-10 m L_1)$). By pigeonhole, one fixed branch $\phi$ satisfies $|U_{\text{pos}} - \phi V_{\text{pos}}| \le \exp(-c_a \min(u, B/\ell)/d + L_1)$ at $4m$ distinct integers $s_1 < \cdots < s_{4m} < 4dm$. Taylor truncation at order $4m-1$ + Lagrange interpolation yields $|(U_{\text{pos}} - \phi V_{\text{pos}})^{(l)}(t_0)| \le \exp(-5 m^2 L_1)$ for $0 \le l < 2m$ whenever $\min(u, B/\ell) \ge C'_a g^2 \ell$. Inverting the $2m\times 2m$ matrix of `rational_depth.md` §2 gives $|A_{i^*}|, |B_{i^*}| \le \exp(-4 m^2 L_1) < 1$, contradicting $(A_{i^*}, B_{i^*}) \in \mathbb{Z}^2 \setminus \{(0,0)\}$!

Verified end-to-end at an exact branch-switch singularity $V_{\text{pos}}(t_0) = 0$ in [check_g_exponent_and_new_proof.py](check_g_exponent_and_new_proof.py).

### 4.2 In-Place Upgrade of the Rolle Proof ($u \gg g^4 \to u \gg g^3$)
If keeping the Rolle approach, exclude $N^{-c}$-intervals **only** around roots of $c_d, \operatorname{Res}_y(P,P_y), R_{m-1}, R_m$ ($O_a(g^2)$ components total). On each component $J$ and branch $\phi$, apply the exact Jacobi/Sylvester identity
$$\frac{d}{dt}\left(\frac{G_k}{W_{k+1}}\right) = \frac{W_k G_{k+1}}{W_{k+1}^2}, \qquad G_k = \operatorname{Wr}(f_1,\dots,f_k, w),$$
which drops distinct zeros by at most $2 r_{k+1}(J,\phi) + r_k(J,\phi) + 1$ per step ($r_k =$ real zeros of $W_k$ in $J$ on $\phi$). Summing $3\sum_{k<m} r_k(J,\phi) + m + 1$ over all $O_a(g^2)$ pairs $(J,\phi)$ gives $O_a(g^3)$, so **$u \gg g^3$** suffices (with $\deg E < M \le O_a(g^3)$, still easily absorbed by $L = u\ell^3 \gg g^3 \ell$).

### 4.3 Summary of $g$ Exponent Bounds & Hard Adversarial Barrier

| Method (for $B = N^{4/5-e}$, $u = N^{47/50}$) | Constraint on $g$ | Max $g$ exponent |
|---|---|---|
| `sector.md` §3 as written | $u \gg g^4$, $B \gg g^2 \ell^{O_a(1)}$ | $47/200 = 0.235$ |
| Sylvester-cascade Rolle + cofactor $H_P$ | $u \gg g^3$, $B \gg g^2 \ell$ | $47/150 \approx 0.313$ |
| **New $P^h$ + `rational_depth.md` §2** | **$u \gg g^2 \ell$, $B \gg g^2 \ell^2$** | **$2/5 - e/2 \approx 0.400$** |
| **Adversarial Siegel barrier** (for $B$-truncation) | $B \gg g \ell$ (and $2B + L \gg g\ell$ for §3 itself) | $4/5 - e \approx 0.800$ |

**Adversarial counterexample on $g$:** Taking $m = g-1$ clustered positive modes $\alpha_j = B + 1 + j N^{-a}$ and integer coefficients via Siegel's lemma (or binomial finite differences for $m \le A\log_2 N$) produces nonzero $A_j \in [-N^A, N^A]$ with $\max_{[1,2]}|\sum A_j e^{\alpha_j t}| \le \exp(2(B+1) - c_a g\ell) \le e^{-L}$ whenever $c_a g\ell > 2(B+1) + L$ (with $S_- \equiv 0$, verified in [check_g_exponent_and_new_proof.py](check_g_exponent_and_new_proof.py)). Thus $g \ll B/\ell$ is a hard barrier for any proof truncating nonpositive modes at $e^{-B}$, while closing the gap from $B^{1/2}/\ell$ to $B/\ell$ would require avoiding the quadratic $m^2$ loss in Cramer's rule for algebraic-exponential derivative matrices.

---

## 5. Verification Scripts Created in `sprint/SectorFirst/`
- [check_s1_arith_bezout.py](check_s1_arith_bezout.py) — Common arithmetic, bidegree vs total-degree $D_0$, cofactor $O_a(\ell)$ height recovery.
- [check_s3_wronskian_rolle.py](check_s3_wronskian_rolle.py) — Exact Sylvester resultant at degree-drop points, exact $\Theta(k^2)$ degrees on degenerate curves, Jacobi/Sylvester identity, clustered-exponent Wronskian vs ratio scaling.
- [check_g_exponent_and_new_proof.py](check_g_exponent_and_new_proof.py) — Explicit Siegel/binomial counterexample to §3 for large $g$, end-to-end test of the new $P^h$ + `rational_depth.md` §2 proof at an exact $V_{\text{pos}}(t_0)=0$ branch-switch singularity, and parameter comparison.
