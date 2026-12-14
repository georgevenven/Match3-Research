# Critical Verification of `uniform_grid.md` and Sparse-Grid Obstructions at $U \ge N^2$

## Executive Summary

1. **Critical verification of [uniform_grid.md](../uniform_grid.md):** The theorem and proof are **mathematically sound and depth-uniform**. Every step—the prime-root multiplicity bound (Section 1), Bombieri–Pila curve covering (Section 2), small/large scale complex interpolation (Sections 3–4), adaptive fingerprint/shift + HKLM point-location protocol (Section 5), and distinct-row Match3 reduction (Section 6)—checks out with only minor editorial remarks.
2. **New deterministic improvement beyond $\sqrt{U}$ (Theorems 1–2):** We prove a **Wronskian Cluster Multiplicity Theorem** (eliminating arbitrarily large inter-cluster offsets $D_r \le U$) and an **Empty-Shell $M$-Cluster Theorem** (requiring *no* inter-cluster gap hypothesis and handling adaptive cancellation $S_{\text{tr}} \equiv 0$ by recursive cluster shifting). Together with GCD reduction, this replaces $\sqrt{U_\lambda}$ in `(2)` of `uniform_grid.md` by
   \[
     M_\lambda^{5/2}\sqrt{W_\lambda/g_\lambda}\,(\log 2N)^{O_a(M_\lambda)},
   \]
   giving a deterministic $N^{1-\delta}$ bound per read for arbitrary $U_\lambda \le N^a$ (including $U_\lambda \gg N^2$) whenever keys lie in $M_\lambda \le c_a \frac{\ln N}{\ln\ln N}$ clusters of diameter $W_\lambda \le N^{2-3\delta}$.
3. **Sharp obstructions to a uniform deterministic $N^{1-\delta}$ bound for arbitrary $N$-sparse supports at $U \ge N^2$:** Replacing $\sqrt{U}$ by $N^{1-\delta}$ uniformly for all fixed $a \ge 2$ hits **two independent sharp barriers**:
   - **Barrier A (Inverse Prouhet–Tarry–Escott at $Q \approx 1/U$, cut $y_0$):** Proving $\operatorname{ord}_{X=1}(S) \le N^{1-\delta}$ for all $N$-sparse $S(X)\in\mathbb{Z}[X]$ with $\deg S \le N^a$, $\|S\|_1 \le N^a$ would rule out all large ideal/near-ideal PTE solutions in $[0, N^a]$ (an open Diophantine problem; ideal solutions achieve $m = s/2$ with $U = 302 \approx 0.52 s^2 < s^2$ at $s=24$). Any $S$ with multiplicity $m$ forces $\sup_{[1,2]}|S(e^{-t/U})| \le e^{-m\ln m + O_a(m+\ell)}$, flagging all $\Theta(N^{2a})$ queries at $L \ll m\ln m$, and even after shifting out $(e^{-Qt}-1)^m$ the quotient $Q_S$ requires $\Omega(m)$ additive moments.
   - **Barrier B (Middle-scale $Q \approx 1/N$, $U = N^2$ analytic wall—independent of PTE):** Both left-half-plane truncation ($\eta$-cancellation) and right-half-plane two-constants ($R_0$-cancellation) hit $\Omega(N)$ at $Q = 1/N$. Concrete gap-free supports $J_{\text{quad}}=\{k^2:0\le k<N\}$ and $J_{\text{hyb}}$ simultaneously defeat GCD reduction, Sections 3–4, empty-shell truncation, and Vandermonde/Turán cutoffs.

All claims and adversarial constructions are verified in [tests.py](tests.py) (12/12 tests pass).

---

## 1. Critical Audit of `sprint/uniform_grid.md`

We audited every lemma, inequality, cross-reference ([grid_depth.md](../grid_depth.md), [rational_depth.md](../rational_depth.md), [interactive_depth.md](../interactive_depth.md), [opposite.md](../opposite.md)), and protocol step in [uniform_grid.md](../uniform_grid.md).

| Section | Audited Claim / Step | Verdict | Notes |
|---|---|---|---|
| Statement & Norm. (L15, L43, L107) | Common denominator $\le N^a$ preserved after normalizing by $\max(a_A, a_B)$; $a_A/a_B$ found by rank binary search. | **Valid** | If $a_i = p_i/D$ ($1\le p_i \le N^a$), dividing by $p_{\max}/D$ cancels $D$ and leaves common denominator $p_{\max} \le N^a$ and $N^{-a} \le a_i' \le 1$. Ratio $a_A/a_B = p_A/p_B$ has height $\le N^a$, found in $O_a(\ell^3)$ bits. |
| Section 1 (L28–39) | Prime-root multiplicity bound $(X-1)^m \mid P \implies m = O_a(\sqrt{U}\ell^2)$. | **Valid** | $\Phi_p$ irreducibility + norm $\prod_{\nu=1}^{p-1}(1-\zeta^\nu)=p$ gives $p^m \le \|P\|_1^{p-1}$ whenever $P(\zeta_p)\ne 0$; prime count from `grid_depth.md` ensures $\sum_{p\le X_0}(p-1) > U$ for $X_0 = \lceil C_a \sqrt{U}\ell\rceil$. (Tightening to $O(\sqrt{U\ln\|P\|_1})$ is classical via Borwein–Erdélyi–Kós 1999.) |
| Section 2 (L41–60) | Bombieri–Pila covering polynomial $P(t,y)$ from `rational_depth.md` Sec. 1; denominator clearing for $y_* \in \{y_0, y_\infty\}$. | **Valid** | Disk of radius $1/2$ around midpoint of each length-$1/8$ subinterval of $[1,2]$ lies in $\Re t \ge 9/16 > 0$, so $|T|,|Z| \le N^{O_a(1)}$ independent of $Q,U$. Works even when $\deg_y \tilde{P} = 0$. |
| Section 3 (L62–68) | Small scale $Q \le 1/K$: `grid_depth.md` Sec. 1–2 for $\theta \ne y_0$; contour on $\|w\|=8$ for $G_0(t)=S(e^{-Qt})$ at $y_0$. | **Valid** | $Q U \le K \implies \max_{|z|\le 8}|G(z)| \le \exp(K\ell^{O_a(1)})$; $|z-t_i|/|w-t_i|\le 3/6$; $G_0^{(m)}(0) = m!(c_m/D_0)(-Q)^m$ beats Cauchy error for $c_1$ large, $c_2 > c_1+2$. |
| Section 4 (L70–95) | Large scale $Q > 1/K$: Blaschke interpolation on $\Re z > 0$, integer witness $R \in [\lceil K\ell^{c_0}\rceil, \lceil K\ell^{c_0}\rceil + s]$, shifted $H(t)=e^{Q j_* t}S(e^{-Qt})$ for $y_\infty$. | **Valid** | $|1+t|\ge \max(1,|t|)$ on $\Re t\ge 0$; integer $R$ prevents denominator growth in $p_0(R)$; $|b_i(R)|=(R-t_i)/(R+t_i)\le e^{-1/R}$ holds for all $R \ge 4, t_i \in [1,2]$. |
| Section 5 (L97–109) | Fingerprint binary search for $j_*$, Taylor truncation, HKLM point location, exact rank comparisons, depth-independent error budget. | **Valid** | Omitting $j < j_*$ before shifting avoids $e^{Q j_* t}$ error blowup (Test 1.4). Total reads $< N$ (else (2) is trivial), so total primitive randomized calls across *all* depths $D$ is $N^{O_a(1)}$; fresh public coins with per-call error $N^{-C_a}$ give total error $\le 1/100$ without depth dependence. |
| Section 6 (L111–117) | Distinct-row Match3 mod $N^4$ reduction from $n=\lfloor N/4\rfloor$ non-disjointness. | **Valid** | Tag sums in $\{-16\} + \{4,12,-16,30\} + \{4,12,-16,30\}$ vanish only for $4+12-16=0$ (exhaustive check in Test 1.3 for both reuse conventions). |

**Minor editorial / scope observations (none invalidating the theorem):**
1. **Symbol collision:** $L = K\ell^{c_2}$ (Sections 2–5) and $L = \lfloor N^4/100\rfloor$ (Section 6) share the letter $L$.
2. **Input-dependent grid scale (L16):** Absorbing an unknown key-grid step $\Delta_k$ into $q$ preserves the height hypothesis on $q$ only if $\Delta_k$ is rational of polynomial height (handled automatically when Eq. (1) is taken as the model definition).
3. **Small $N$ cutoff:** $R \ge 4$ in Section 4 and $48L_{\text{tag}} + O(N) < N^4/2$ in Section 6 require $N \ge N_0(a)$, absorbed into $\Omega(N)$.

**Exact source of the $\sqrt{U}$ bottleneck:** `uniform_grid.md` balances two constraints at split threshold $Q_{\text{split}}$:
- Small scales ($Q \le Q_{\text{split}}$) need $u \gtrsim Q_{\text{split}} U$ (LHP contour growth) and $u \gtrsim \operatorname{ord}_{X=1}(S)$.
- Large scales ($Q > Q_{\text{split}}$) need $u \gtrsim 1/Q_{\text{split}}$ (Blaschke witness $R \sim \text{polylog}(N)/Q_{\text{split}}$).

Balancing $Q_{\text{split}} U = 1/Q_{\text{split}}$ forces $Q_{\text{split}} = 1/\sqrt{U}$ and $K = \sqrt{U}$, which becomes vacuous ($\ge N$) at $U \ge N^2$.

---

## 2. New Deterministic Theorems Strictly Beating $\sqrt{U}$ for Arbitrary $U \le N^a$

We prove two new deterministic theorems that exploit **support structure** and **GCD scaling** to break the $\sqrt{U}$ barrier completely when $U \ge N^2$.

### Theorem 1 (Wronskian Cluster Multiplicity Theorem — Inverse PTE for Multi-Cluster Supports)

Let $S(X) = \sum_{r=1}^M X^{D_r} P_r(X) \in \mathbb{Z}[X] \setminus \{0\}$ with $0 \le D_1 < \dots < D_M \le U \le N^a$, $\deg P_r \le W$, and $\|S\|_1 \le N^{O_a(1)}$. If $(X-1)^m \mid S(X)$, then (independent of $U$ up to $\log U = O_a(\ell)$):
\[
  m \;=\; O_a\!\left(M^{5/2}\sqrt{W}\,\ell^2\right) \qquad \text{(elementary, self-contained)},
\]
and via Borwein–Erdélyi–Kós (1999, Theorem 5.1),
\[
  m \;=\; O_a\!\left(M^{3/2}\sqrt{W\,\ell}\right).
\]

**Proof.** Merge any overlapping intervals $[D_r, D_r + W]$ into $M' \le M$ pairwise disjoint intervals $[D'_s, D'_s + W_s]$ with $\sum_{s=1}^{M'} W_s \le M W$, rewriting $S(X) = \sum_{s=1}^{M'} f_s(X)$ where $f_s(X) = X^{D'_s}\tilde{P}_s(X)$, $\tilde{P}_s \not\equiv 0$, $\deg \tilde{P}_s \le W_s$. Put $\theta = X\frac{d}{dX}$. For $0 \le k < M'$,
\[
  \theta^k f_s(X) = X^{D'_s} Q_{s,k}(X), \qquad Q_{s,k}(X) = (\theta + D'_s)^k \tilde{P}_s(X),
\]
where $\deg Q_{s,k} \le W_s$ and $\|Q_{s,k}\|_1 \le (W_s + D'_s)^k \|\tilde{P}_s\|_1 \le (2U)^k N^{O_a(1)}$. Define the $M' \times M'$ integer polynomial determinant
\[
  R(X) \;=\; \det\!\big(Q_{s,k}(X)\big)_{0\le k < M',\; 1\le s \le M'}.
\]
1. **Nonvanishing:** $X^{\sum D'_s} R(X) = \det(\theta^k f_s(X))$ is the $\theta$-Wronskian of $f_1, \dots, f_{M'}$. Because the intervals $[D'_s, D'_s + W_s]$ are pairwise disjoint, $f_1, \dots, f_{M'}$ have pairwise disjoint monomial supports and are linearly independent over $\mathbb{C}$, so $R(X) \not\equiv 0$.
2. **Degree & height (free of $U$ in degree):** Column $s$ has degree $\le W_s$, so $\deg R \le \sum_{s=1}^{M'} W_s \le M W$. Expanding the determinant gives $\ln\|R\|_1 \le \ln(M'!) + \frac{M'(M'-1)}{2}\ln(2U) + O_a(M'\ell) = O_a(M^2\ell)$.
3. **Divisibility at $X=1$:** Adding columns $2,\dots,M'$ to column $1$ of $\det(\theta^k f_s)$ turns column $1$ into $(\theta^k S(X))_{0\le k<M'}$. Since $(X-1)^{m-k} \mid \theta^k S(X)$ and $\gcd(X, X-1)=1$, we obtain $(X-1)^{m - M' + 1} \mid R(X)$.

Applying the prime-root bound of `uniform_grid.md` Section 1 to $R(X)$ with $X_0 = \lceil C_a \sqrt{MW}\ell \rceil$ yields $m - M' + 1 \le \frac{X_0}{\ln 2}\ln\|R\|_1 = O_a(M^{5/2}\sqrt{W}\ell^2)$. Applying Borwein–Erdélyi–Kós (1999) ($m_R \le C\sqrt{\deg R \cdot \ln(2\|R\|_1)}$) yields $O_a(M^{3/2}\sqrt{W\ell})$. $\square$

*(Verified symbolically in Test 2.1, including cases where every individual cluster has $P_r(1) \ne 0$.)*

---

### Theorem 2 (Empty-Shell $M$-Cluster Depth-Uniform Match3 Lower Bound)

In the model of `uniform_grid.md`, suppose in each prefix read $\lambda$, the occupied keys $J_\lambda \subset \{0,\dots,U_\lambda\}$ ($U_\lambda \le N^a$) satisfy $g_\lambda = \gcd_{j\in J_\lambda}(j - j_{\min})$ and after dividing by $g_\lambda$ can be covered by at most $M_\lambda$ intervals of length at most $W_\lambda \ge 1$ (**with arbitrary, unknown offsets and no gap assumption**). Then
\[
  C \;+\; \sum_{\lambda} M_\lambda^{5/2}\sqrt{W_\lambda}\,(\log(2N))^{O_a(M_\lambda)} \;\ge\; \Omega(N),
\]
with constants independent of depth $D$. In particular, for every fixed $a \ge 1$ (including $U_\lambda = N^a \gg N^2$), whenever $M_\lambda \le c_a \frac{\ln N}{\ln\ln N}$ (e.g., any constant $M_\lambda = O(1)$) and $W_\lambda \le N^{2-3\delta}$, each read costs at most $O_a(N^{1-\delta})$ bits.

**Proof.** Fix a read $\lambda$ and one query sign. First, Alice and Bob exchange their local $\gcd$ of key differences from $j_{\max}$ ($O_a(\ell)$ bits), computing $g = g_\lambda$ and replacing $j \mapsto j/g$, $q \mapsto g q$ (adjusting $a$ to $2a$). Thus assume $g = 1$ and $J \subset \bigcup_{r=1}^M [D_r, D_r+W]$. Put $K_0 = \lceil M^{5/2}\sqrt{W}\rceil$ and $R_{\text{gap}} = \ell^{C_a}$ with $C_a$ large enough that $R_{\text{gap}} > 20 c_a \ell^{c_2}$ (where $c_a, c_2$ are the truncation and tolerance exponents of `uniform_grid.md` Sections 3–5).

- **Large scales $Q > 1/\sqrt{W}$:** `uniform_grid.md` Section 4 applies verbatim with $K = \lceil \sqrt{W}\rceil$, costing $\sqrt{W}\ell^{O_a(1)}$ bits independent of $U$.
- **Small/middle scales $Q \le 1/\sqrt{W}$:** Every cluster image $[Q D_r, Q(D_r + W)]$ has width $Q W \le \sqrt{W} \le K_0$. Consider the $2M+1$ disjoint shells
  \[
    I_k = \big(R_{\text{gap}}^{k-1} K_0,\; R_{\text{gap}}^k K_0\big], \qquad k = 1, \dots, 2M+1.
  \]
  Each shell has length $(R_{\text{gap}}-1)R_{\text{gap}}^{k-1}K_0 > K_0 \ge Q W$, so each of the $M$ clusters intersects at most $2$ shells. By pigeonhole, at least one shell $I_{k^*}$ is completely empty. Alice and Bob exchange $(2M+1)$-bit occupancy bitmasks for $I_1,\dots,I_{2M+1}$ ($O(M)$ bits) to agree publicly on the first empty shell $I_{k^*}$, and set $B_{\text{head}} = R_{\text{gap}}^{k^*-1} K_0 \le R_{\text{gap}}^{2M} K_0$ and $L_{\text{local}} = B_{\text{head}} \ell^{c_2}$.
  - Every key above $I_{k^*}$ satisfies $Q j > R_{\text{gap}} B_{\text{head}} > 20 c_a L_{\text{local}}$, contributing $\ll e^{-2 L_{\text{local}}} N^{-10a-10}$ on $[1,2]$. Let $Z_{\text{tr}}, T_{\text{tr}}$ be the polynomials retaining only keys with $Q j \le B_{\text{head}}$, and let $y_0^{\text{tr}} = T_{\text{tr}}(1)/Z_{\text{tr}}(1)$ (announced in $O_a(\ell)$ bits).
  - **Cuts $\theta \ne y_0^{\text{tr}}$:** Since $Z_{\text{tr}}, T_{\text{tr}}$ have exponent span $\le B_{\text{head}}$, `grid_depth.md` Sections 1–2 bound the flagged pairs with $|f_Q(t)-\theta| \le e^{-L_{\text{local}}}$ by $B_{\text{head}}\ell^{O_a(1)}$.
  - **Exceptional cut $\theta = y_0^{\text{tr}}$ (adaptive cancellation handling):** Form $S_{\text{tr}}(X) = T_{\text{tr}}(X) - y_0^{\text{tr}} Z_{\text{tr}}(X)$ and test $S_{\text{tr}} \equiv 0$ by $\mathbb{F}_2$ fingerprinting ($O_a(\ell)$ bits).
    - If $S_{\text{tr}} \not\equiv 0$, Theorem 1 yields $\operatorname{ord}_{X=1}(S_{\text{tr}}) = O_a(K_0 \ell^2) \le O_a(B_{\text{head}}\ell^2)$, so `uniform_grid.md` Section 3 bounds the flagged pairs at $y_0^{\text{tr}}$ by $B_{\text{head}}\ell^{O_a(1)}$.
    - If $S_{\text{tr}} \equiv 0$, exclude $y_0^{\text{tr}}$ from the ordinary pass, test $S \equiv 0$ and locate $j_* = \min\{j : c_j \ne 0\}$ by Step 2 binary search ($O_a(\ell^2)$ bits), drop all $j < j_*$, shift to $H(t) = e^{Q j_* t} S(e^{-Qt})$, and recurse on $H(t)$ for this single cut. Because the cluster containing $j=0$ lies strictly below $I_{k^*}$, it vanishes completely, strictly reducing the number of surviving clusters from $M$ to at most $M-1$. Hence recursion terminates in at most $M$ rounds.

Total cost per read is $O_a(M \cdot B_{\text{head}} \ell^{O_a(1)}) = M^{5/2}\sqrt{W}\,\ell^{O_a(M)}$, giving the theorem via `uniform_grid.md` Section 6. $\square$

---

### Lemma 3 (4-Line Vandermonde / Turán Anti-Concentration for Sparse Heads)

For any $r$-term exponential sum $F_{\text{head}}(e^{-q}) = \sum_{i=0}^{r-1} c_i e^{-j_i q}$ with $0 = j_0 < j_1 < \dots < j_{r-1}$ and any $q_0 > 0$, setting $h = q_0/(r-1)$ and $x_i = e^{-j_i h} \in (0,1)$,
\[
  |c_0| \;\le\; \left(\prod_{i=1}^{r-1}\frac{1+x_i}{1-x_i}\right) \max_{0\le k < r} |F_{\text{head}}(e^{-(q_0+kh)})|
         \;\le\; \exp\!\big(r\ln(20 + 20/q_0)\big)\sup_{q\in[q_0,2q_0]}|F_{\text{head}}(e^{-q})|.
\]
**Proof.** Let $L_0(x) = \prod_{i=1}^{r-1}\frac{x-x_i}{1-x_i} = \sum_{k=0}^{r-1}\gamma_k x^k$. Then $\sum_{k=0}^{r-1}\gamma_k F_{\text{head}}(e^{-(q_0+kh)}) = c_0$, and since $x_i\in(0,1)$, $\sum_k |\gamma_k| \le \prod_{i=1}^{r-1}\frac{1+x_i}{1-x_i}$. Using $1-e^{-u} \ge \min(u/2, 1/2)$ and $j_i \ge i$ gives the second inequality. $\square$

Combining Lemma 3 with Blaschke interpolation on a single cut $F = F_{\text{head}} + F_{\text{tail}}$ yields near-zero bound
\[
  u \;\lesssim\; \min_{1\le r \le s} \max\!\left(r\ell^2,\; \frac{r^2\ell^3}{Q j_r}\right),
\]
which sharply characterizes when sparse leading terms win (e.g., $j_r \gg r^2/(Q N^{1-\delta})$) and pinpoints the exact extremal threshold $j_r = r^2$ at $Q = 1/N$ where it breaks!

---

## 3. Sharp Obstructions to a Uniform Deterministic $N^{1-\delta}$ Bound at $U \ge N^2$

When $U \ge N^2$ and supports $J \subset \{0,\dots,U\}$ of size $\le N$ are unrestricted, **two independent obstructions** block any uniform deterministic $N^{1-\delta}$ improvement via the `uniform_grid.md` / near-zero / point-location framework.

### Obstruction 1: The Inverse Prouhet–Tarry–Escott (PTE) Barrier ($Q \approx 1/U$, cut $y_0$)

Suppose $S(X) = \sum_{i=1}^s c_i X^{j_i} \in \mathbb{Z}[X]\setminus\{0\}$ ($s \le N$, $0\le j_i \le U \le N^a$, $\|S\|_1 \le N^a$) has multiplicity $m = \operatorname{ord}_{X=1}(S)$.

1. **Uniform collapse on $[1,2]$ at $Q = 1/U$:** Since $\sum c_i j_i^k = 0$ for $0\le k < m$ and $0 \le Q j_i t \le 2$,
   \[
     \sup_{t\in[1,2]} |S(e^{-t/U})| \;=\; \sup_{t\in[1,2]}\left|\sum_{k=m}^\infty \frac{(-t/U)^k}{k!}\sum_{i=1}^s c_i j_i^k\right| \;\le\; 2\|S\|_1\frac{2^m}{m!} \;=\; \exp\!\big(-m\ln m + O_a(m+\ell)\big).
   \]
   Thus any tolerance-$e^{-L}$ near-zero protocol with $L < m\ln m - O_a(m+\ell)$ flags **all $\Theta(N^{2a})$ rational queries** $t \in [1,2]$ at $\theta = y_0$.
2. **Shifting out $(e^{-Qt}-1)^m$ does not bypass $m$:** Although Alice and Bob can locate $m$ via $\mathbb{F}_2$ fingerprints on power sums $\mu_k = \sum c_i j_i^k$ in $O_a(\ell^2)$ bits and write $S(X)=(X-1)^m Q_S(X)$ ($|Q_S(1)| \ge 1$), by Cauchy/maximum modulus $\max_{|X-1|\le m/U}|Q_S(X)| \le \|S\|_1 (eU/m)^m$, and the Taylor tail ratio at $Q=1/U$ involves $U^m/m! \ge N^m$ (for $U \ge N^2$), requiring $r \ge \Omega(m)$ additive moments $\mu_m, \dots, \mu_{m+r}$ (and $u \ge \Omega(m\ln(U/m))$ interpolation nodes) to resolve $Q_S(e^{-Qt})$.
3. **Diophantine status:** For $U \ge N^2$, no upper bound better than Descartes' $m \le N-1$ is known for $N$-sparse integer polynomials of height $N^a$. Proving $m \le N^{1-\delta}$ uniformly for $a \ge 2$ would disprove the existence of all sufficiently large **ideal** ($m = s/2$) and near-ideal ($m \ge s^{1-\delta}$) PTE solutions in $[0, s^a]$—a major open Diophantine problem (Borwein–Ingalls 1994; Coppersmith–Mossinghoff–Scheinerman–VanderKam 2024). In fact, known ideal solutions satisfy $U < s^2$: at $s=24$, Kuosa–Meyrignac–Chen (1999) gives $m=12=s/2$, $\|S\|_1 = 24$, $U = 302 \approx 0.52 s^2 < s^2$ (Test 3.1: $-\ln\sup_{[1,2]}|S(e^{-t/U})| = 26.12 \approx m\ln m = 29.82$).
4. **Why modern Vinogradov / additive tools do not break this:** Vinogradov's Mean Value Theorem (Bourgain–Demeter–Guth 2015; Wooley 2016) gives $J_{s,k}(U) \ll_{s,k,\epsilon} U^\epsilon(U^s + U^{2s - k(k+1)/2})$, which (i) exceeds the trivial diagonal $s! U^s$ by $U^\epsilon$ and therefore cannot forbid off-diagonal PTE solutions, and (ii) has implied constants growing super-exponentially in $k$ (inapplicable for $k = N^{1-\delta}, U = N^a$). Conversely, recent sparse PTE results for small-doubling sets (Croot–Mao–Yip 2026) construct rather than forbid PTE solutions.

---

### Obstruction 2: Middle-Scale $Q = 1/N$, $U = N^2$ Analytic Wall (Independent of PTE)

Even if an oracle gave $m = O_a(\sqrt{N})$ at $X = 1$, for $U \ge N^2$ the middle scale $Q \in (N^{1-\delta}/U, N^{-(1-\delta)})$ (centered at $Q = 1/N$ for $U = N^2$) encounters **two exact scaling cancellations** and concrete gap-free adversarial supports:

1. **Wall 1 (LHP Truncation $\eta$-Cancellation):** Dropping terms with $Q j > 3L$ leaves exponent span $B_{\text{tr}} = 3L$. To reach the modular derivative witness at $z=0$ from $[1,2]$ via any shifted half-plane $\Re z > -\eta$ ($\eta > 0$), growth on $\Re z = -\eta$ is $\exp(\Omega(d\eta B_{\text{tr}}))$ while the Blaschke product of $u$ nodes in $[1,2]$ at $z=0$ decays as $\exp(-O(u\eta))$. The parameter $\eta$ cancels identically, forcing $u \ge \Omega(d B_{\text{tr}}) = \Omega(d L)$, contradicting $L \gg u\ell$ unless an empty ratio shell separates $B_{\text{head}} \ll L/(d\ell)$ from $3L$.
2. **Wall 2 (RHP Two-Constants $R_0$-Cancellation):** Inside $\Re z > 0$, any witness $R \in [R_0, 2R_0]$ derived from Nevanlinna's two-constants theorem on $\mathbb{D}\setminus[e^{-2q_0}, e^{-q_0}]$ ($q_0 = Q R_0$) gives $\max_{[q_0,2q_0]}|F_{\text{head}}(e^{-q})| \ge \exp(-C\ln M / q_0)$. Plugging this into the Blaschke bound $u \gtrsim R_0 \cdot (-\ln|F(R)|)$ cancels $R_0$ identically:
   \[
     u \;\gtrsim\; R_0 \cdot \frac{C\ln M}{Q R_0} \;=\; \frac{C\ln M}{Q} \;=\; \Omega(N\ln N) \quad \text{at } Q = 1/N.
   \]
3. **Adversarial gap-free supports defeating all five deterministic regimes simultaneously (Test 3.3):**
   - **Quadratic support:** $J_{\text{quad}} = \{k^2 : 0 \le k < N\} \subset [0, N^2]$ at $Q = 1/N$.
   - **Dense+geometric hybrid:** $J_{\text{hyb}} = \{0, \dots, N/2-1\} \cup \{\lfloor (N/2)(2N)^{k/(N/2)}\rfloor : 1\le k \le N/2\} \subset [0, N^2]$ at $Q = 1/N$.
   Both satisfy $\gcd(J)=1$, $Q j_{s-1} = \Theta(N)$, $1/(Q j_1) = N$, $\max_{r\ge 1} j_r/j_{r-1} \le 4$ (no empty shell), and $\min_{1\le r \le s}\max(r, r^2/(Q j_r)) = \Theta(N)$ (kills Lemma 3). Moreover, LLL reduction on $J_{\text{quad}}$ at $Q = 1/N$ explicitly produces tiny-coefficient polynomials ($c_0 \ne 0$, $\|c\|_\infty \le 6$) with $\sup_{[1,2]}|S(e^{-t/N})|$ decaying as $\exp(-\Omega(\sqrt{N\ln N}))$ (Test 3.2).

---

### Obstruction 3: Sparse Anti-Concentration and Point Location Limitations

- **Why sparse anti-concentration cannot restore depth-uniformity:** Probabilistic anti-concentration (Littlewood–Offord / Halász / the random-multiplicity anchor test of [interactive_depth.md](../interactive_depth.md)) bounds $\Pr[|S(t)|\le \tau]$ over randomized multiplicities, failing on adaptive worst-case coefficients. Even when random multiplicities are injected, union-bounding over $s$ bits of prior transcript requires failure probability $< 2^{-s}$, forcing parameter $h \gtrsim s$ per layer and re-introducing exponential depth loss $r^{2^{D-1}-1}$.
- **Why point location cannot bypass $L$:** Direct HKLM point location in ambient coefficient space $\mathbb{R}^{U+1}$ costs $\Omega(U)$; communicating unknown $N$-sparse supports costs $\Omega(N\log(U/N))$. In Taylor/moment space, the dimension is $d' = O_a(L + \ell)$, giving total cost $\widetilde{\Theta}_a(L + u(L))$. Notably, coarse comparisons ($|f_Q(t)-\theta| > N^{-10a}$) only require degree $O_a(\ell)$ rational approximation and carry at most $O_a(\ell^3)$ bits of entropy across all rational $(q,\theta)$ of height $\le N^a$; hence **100% of the super-polylogarithmic complexity lives in sub-inverse-polynomial near-zeros**.

---

## 4. Concrete Adversarial Tests and Verification Results

Running `python3 sprint/SparseGrid/tests.py` executes 12 exact-arithmetic and high-precision tests:

- **Tests 1.1–1.4 (`uniform_grid.md` audit):** Prime-root bound $p^m \le \|P\|_1^{p-1}$ and $\sum_{p\le X_0}(p-1) > U$; contour/Blaschke/half-plane inequalities; exhaustive distinct-row Match3 mod $N^4$ verification under both reuse conventions; exponential error blowup ($10^{-12} \to 3.73 \times 10^{20}$) when $j < j_*$ is not dropped before shifting.
- **Tests 2.1–2.3 (New theorems):** Symbolic exact Wronskian verification for $M=2$ ($U=10^6, \deg R = 10 \le 10$) and $M=3$ ($U=30002$, every $P_r(1)\ne 0$, $m_S=6$, $\deg R = 4 \le 6$, $m_R = 4 = m_S - M + 1$); Empty-Shell pigeonhole across 56 dyadic scales at $U=10^{16}$; Vandermonde/Turán anti-concentration tightness on $(1-X)^{r-1}$ and $J_{\text{quad}}$.
- **Tests 3.1–3.5 ($U \ge N^2$ obstructions):**
  - **Ideal PTE table (Test 3.1):** Verified exact ideal multiplicities $m = s/2$ for $s \in \{6, 8, 12, 14, 20, 24\}$, culminating in $s=24, m=12, U=302 < 576=s^2$ with $-\ln\sup_{[1,2]}|S(e^{-t/U})| = 26.12$.
  - **LLL middle-scale smallness on $J_{\text{quad}}$ at $Q=1/N$ (Test 3.2):**
    - $N=10, U=81$: $c_0=+1, \|c\|_\infty=2, \sup_{[1,2]}|S| = 8.07 \times 10^{-5}$ ($-\ln\sup = 9.42$).
    - $N=14, U=169$: $c_0=-3, \|c\|_\infty=6, \sup_{[1,2]}|S| = 1.30 \times 10^{-6}$ ($-\ln\sup = 13.56$).
    - $N=18, U=289$: $c_0=-1, \|c\|_\infty=2, \sup_{[1,2]}|S| = 7.95 \times 10^{-8}$ ($-\ln\sup = 16.35$).
  - **Gap-free multi-scale barrier (Test 3.3):** Verified for $N \in \{64, 256, 1024, 4096\}$ that $J_{\text{quad}}$ and $J_{\text{hyb}}$ hit $\Omega(N)$ across all 5 analytic regimes at $Q=1/N$.
  - **$\eta$- and $R_0$-cancellation (Test 3.4)** and **adaptive $S_{\text{tr}}\equiv 0$ two-cluster shift recovery (Test 3.5):** unshifted $\sup = 3.72 \times 10^{-47}$ (flags all queries) vs. shifted $\inf = 1.00 \times 10^{-3}$ (cleanly resolved).
