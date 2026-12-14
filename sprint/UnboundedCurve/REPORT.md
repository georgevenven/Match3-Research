# Unbounded-Logit Lower Bounds and Sharp Limitations for Position-Free $D=2$ `outputGrid` Match3

We investigate unconditional polynomial lower bounds for position-free Boolean all-row / variable-target Match3 modulo $M = N^4$ at depth $D = 2$ under [`PosFree.outputGrid`](../../work/PosFree.lean) (exact softmax followed by an arbitrary external affine floor $\lfloor(f - a_0)/\epsilon\rfloor$ with polynomial digit range $\max_z v_c(z) - \min_z v_c(z) \le N^a \epsilon$ for fixed $a \ge 1$, **no** numerical margin, arbitrary receiver/coordinate/tape-dependent offset $a_0$ and mesh $\epsilon$, arbitrary local maps, and **unbounded logits** $B = \infty$), focusing on head dot-product dimension $d_k = m \in \{1, 2\}$ with many heads $H$ and $r$ total first-layer scalar head outputs.

Building on [curvature.md](../curvature.md), [repeated.md](../repeated.md), and [balanced.md](../balanced.md), we establish **three rigorous lower-bound theorems** for $d_k = 1$ at $B = \infty$ and **four matching sharp limitations / counterexamples** showing that every structural hypothesis in the theorems is strictly necessary. All finite components, end-to-end exact solvers, and barriers are verified in exact `Fraction` / 140-digit `Decimal` arithmetic in [verify_unbounded_curve.py](verify_unbounded_curve.py) (output log in [tests.txt](tests.txt)).

---

## Summary of Results

Let $C \ge 1$ denote the remaining one-target last-layer communication cost as in [repeated.md](../repeated.md) ($C = O(1 + H_2 m_2 p_2 \log^2(2N))$ for externally rounded exact softmax; $C = O(1 + H_2(m_2+1)(p_2+\log(2N)))$ for internally floored `FullHead`). For $d_k = 1$, head $h \in [H]$ has score $s_h(q, z) = a_h(q) b_h(z)$ and sender-only values $v_c(z)$. Define:
- **Key aspect ratio** $\Lambda_k := \max_{h \in [H]} \frac{\max_{z,z'}|b_h(z)-b_h(z')|}{\min_{b_h(z)\ne b_h(z')}|b_h(z)-b_h(z')|}$ (with $\Lambda_k = 1$ if constant; more generally let $T \le \lceil\log_2 \Lambda_k\rceil + 2$ bound the number of non-empty dyadic shells of $|b_h(z) - b_h(z^*)|$ around the extreme keys).
- **Value sub-grid ratio** $\Lambda_v$: when $v_c(z) \in \epsilon_{v,c}\mathbb{Z} + v_{\text{shift},c}$ with $\Delta_c / \epsilon_{v,c} \le \Lambda_v$.

| Result | Regime ($D=2$ `outputGrid`, Match3 mod $N^4$, $\Delta_c \le N^a\epsilon$, no margin, $B=\infty$) | $\Lambda_k$ | $\Lambda_v$ | $d_k$ & $H$ | Conclusion |
|---|---|---|---|---|---|
| **Lemma 1** | Unbounded-weight curvature + tiny signed-mass step | Arbitrary | Arbitrary | Any $d_k$ | Unresolved prob. $\le N^{o(1)}/(b+1)$ at **all** $B = \infty$ |
| **Theorem 1** | Random-$t$ Match3, **arbitrary randomized** network | Bounded | **Unbounded ($\infty$)** | $d_k=1$, **many $H$** | $r^5(C + r R) \ge N^{1-o(1)}$, $R = O_a(\log(2\Lambda_k)\log(2N))$ ($W \ge N^{1/6-o(1)}$) |
| **Theorem 2** | Even **fixed-tag** Match3, **arbitrary randomized** network | Bounded | Bounded | $d_k=1$, **many $H$** | $r(C + r R') \ge N^{1-o(1)}$, $R' = O_a(\log(2\Lambda_k)\log(2N\Lambda_v))$ ($W \ge N^{1/2-o(1)}$) |
| **Theorem 3** | Random-$t$ Match3, **deterministic** (or fixed $a,b,v$ tables) | **Unbounded ($\infty$)** | $\Lambda_v \le N^{O(1)}$ | $d_k=1$, small $H$ | $\max(r^{2H}, r(C+r)) \ge N^{1-o(1)}$ (full $r(C+r) \ge N^{1-o(1)}$ at $H=1$) |
| **Limitation 1** | Fixed-tag Disjointness (arbitrary unknown multiplicities) | $2^{Cn}$ | **Boolean ($\Lambda_v=1$)** | $d_k=1, H=1$ | **Exact 0-error solver** at $p = 4\log_2 N + 7$ ($\Omega(N^{-4})$ margin) |
| **Limitation 2** | Fixed-tag Disjointness (arbitrary unknown multiplicities) | **Integer ($\Lambda_k=n$)** | $e^{Cn^2}$ | $d_k=1, H=1$ | **Exact 0-error solver** at **$K = 2$ ($p=1$ bit!)**, $B = O(n^2\log N)$ |
| **Limitation 3** | Fixed-tag Disjointness (arbitrary unknown multiplicities) | **Integer ($\Lambda_k=n^2$)** | **Boolean ($\Lambda_v=1$)** | **$d_k=2$**, $H=1$ | **Exact 0-error solver** at $p = \log_2 N + 2$, $B = O(n^2\log N)$ |
| **Limitation 4** | Random-$t$ Match3 (arbitrary public shields & mults) | $2^{CM}$ | **Boolean ($\Lambda_v=1$)** | $d_k=1, H=1$ | **$\Omega(n)$ bits** $I(Y; \text{Alice's Layer-1 outputs})$ at $K = N+1$ ($a=1$) |

---

## 1. Core Tool: Unbounded-Weight Curvature and Tiny Signed Mass (Lemma 1)

In [curvature.md](../curvature.md), the logit bound $B \le a\ln N$ entered the multiplicity line-counting bound via $w_i \ge N^{-a}$. We remove **all** lower bounds on $w_i$ by separating the at most two grid thresholds closest to $v(i_{\max})$ from all other grid thresholds.

**Lemma 1 (Unbounded-Weight 5-Direction Möbius Bound + Signed-Mass Linear Step).** *Let $w_1, \dots, w_S \in (0, 1]$ have $\max_i w_i = 1$, $\rho := \max_i w_i - \min_i w_i > 0$, and $v_1, \dots, v_S \in \mathbb{R}$ have $\Delta := \max_i v_i - \min_i v_i \le N^a \epsilon$. Suppose multiplicities are $m_i = m_i^{(0)} + 1 + c_i$ with $c \in \{0, \dots, b\}^S$ uniform random, plus fill copies on a fixed anchor so $\sum_i m_i = N$ and $m_i \ge 1$. Let $i_{\max}, i_{\min}, v_{\max}, v_{\min} \in [S]$ attain the weight and value extremes, and let $\Theta_* := \{\theta \in \epsilon\mathbb{Z} + a_0 : |v_{i_{\max}} - \theta| \le \epsilon/2\}$ ($|\Theta_*| \le 2$).*
1. *(General grid thresholds $\theta \notin \Theta_*$):* *For any $\lambda \le \min\!\bigl(\frac{\rho\epsilon}{64 N^3}, \frac{\epsilon}{100 N^2 (N^a + 2)}\bigr)$, the probability over $c \in \{0,\dots,b\}^S$ that $\exists \theta \in (\epsilon\mathbb{Z}+a_0) \setminus \Theta_*$ with $|f(c) - \theta| \le \lambda$ is at most $\frac{N^{o(1)}}{b+1}$.*
2. *(Special thresholds $\theta_* \in \Theta_*$):* *Put $F(c, \theta_*) := \sum_i m_i w_i (v_i - \theta_*)$ and $M(\theta_*) := \max_{i \in [S]} w_i |v_i - \theta_*|$. If $M(\theta_*) = 0$ then $F \equiv 0$. Otherwise $\Pr_c\bigl[|F(c, \theta_*)| \le \frac{1}{5} M(\theta_*)\bigr] \le \frac{2}{b+1}$.*

**Proof.**
*(1)* Set $u_1 = e_{i_{\max}} - e_{i_{\min}}$, $u_2^+ = e_{i_{\max}} - e_{v_{\min}}$, $u_2^- = e_{i_{\max}} - e_{v_{\max}}$, and form the $\le 5$ nonzero directions $\mathcal{U} = \{u_1, u_1 \pm u_2^+, u_1 \pm u_2^-\}$ (all satisfying $\sum_i u_i = 0$ and $\|u\|_1 \le 4$, so extra fill copies are constant along every progression $c + ju$). If $|f(c) - \theta| \le \lambda < \epsilon/4$ for some $\theta \notin \Theta_*$, then $|v_{i_{\max}} - f(c)| > \epsilon/4$. Since $f(c) \in [v_{\min}, v_{\max}]$, if $v_{i_{\max}} - f(c) > \epsilon/4$ then $v_{\min} - f(c) \le 0$, so
$$u_2^+ \cdot [w(v - f(c))] = 1\cdot(v_{i_{\max}} - f(c)) - w_{v_{\min}}(v_{\min} - f(c)) > \frac{\epsilon}{4};$$
symmetrically, if $v_{i_{\max}} - f(c) < -\epsilon/4$ then $|u_2^- \cdot [w(v - f(c))]| > \epsilon/4$. In either case, letting $u_2 \in \{u_2^+, u_2^-\}$ be the working vector: if $|u_1 \cdot [w(v-f)]| \ge \epsilon/8$ then $u_1$ has $|u_1 \cdot w| = \rho$ and $|u_1 \cdot [w(v-f)]| \ge \epsilon/8$; otherwise both $u_1 \pm u_2$ satisfy $|(u_1 \pm u_2)\cdot[w(v-f)]| \ge \epsilon/8$ and since $(u_1+u_2)\cdot w + (u_1-u_2)\cdot w = 2\rho$, at least one has $|(u_1 \pm u_2)\cdot w| \ge \rho$.

On any maximal progression $c + ju$ containing a point $j_*$ with $|u\cdot w| \ge \rho$ and $|u\cdot[w(v-f(j_*))]| \ge \epsilon/8$, note $1 \le Z(j) \le N$ (since $m_{i_{\max}} \ge 1, w_{i_{\max}} = 1$). Thus $|D| = Z(j_*)|u\cdot[w(v-f(j_*))]| \ge \epsilon/8$, giving $|f[i,j]| \ge \frac{\epsilon}{8N^2}$ and $|f[i,j,k]| \ge \frac{\rho\epsilon}{8N^3}$. Perturbing hits within $\lambda$ to integer grid indices $z_j$ shifts divided differences by $\le 4\lambda < \frac{\rho\epsilon}{8N^3}$ (preserving distinctness and noncollinearity) and shifts every $4 \times 4$ determinant $\det(1, j, y_j, j y_j) = 0$ by $< 1$, forcing exact vanishing. As in [curvature.md](../curvature.md) Eq. (6), every hit yields a distinct signed divisor of a nonzero $N^{O_a(1)}$ integer, giving at most $N^{o(1)}$ hits per progression and $\le \frac{N^{o(1)}}{b+1}$ overall.

*(2)* Let $i^* \in \arg\max_i w_i |v_i - \theta_*|$. If all nonzero $w_i(v_i - \theta_*)$ share the same sign, then $|F(c, \theta_*)| \ge m_{i^*} M(\theta_*) \ge M(\theta_*)$ for **every** $c$. Otherwise some $j^*$ has opposite sign to $i^*$; along $u = e_{i^*} - e_{j^*}$ ($\sum u_i = 0$, $\le 2(b+1)^{S-1}$ progressions), $F(c + ju, \theta_*)$ is linear in $j$ with slope $|w_{i^*}(v_{i^*}-\theta_*) - w_{j^*}(v_{j^*}-\theta_*)| \ge M(\theta_*)$, so at most one integer $j$ per progression satisfies $|F| \le \frac{1}{5} M(\theta_*)$. $\square$

*(Verified in Test 1 of [verify_unbounded_curve.py](verify_unbounded_curve.py) with weight ratios down to $10^{-80}$, $\rho = 10^{-25}$, and $v_{i_{\max}} - \theta_* = 10^{-60}$.)*

---

## 2. Theorem 1: Unbounded Logits & Arbitrary Values ($d_k=1$, Many Heads, Random-$t$ Match3)

**Theorem 1 (Hybrid Dyadic-Shell + `repeated.md` Lower Bound at $B = \infty, \Lambda_v = \infty$).** *Consider any randomized $D = 2$ position-free `outputGrid` network solving Boolean Match3 mod $N^4$ at a designated row (worst-input error $\le 1/3$, coins independent of input) with $d_k = 1$, $r$ total first-layer scalar outputs across $H$ heads, arbitrary affine grids $\max_z v_c(z) - \min_z v_c(z) \le N^a \epsilon_c$, arbitrary real queries $a_h(q)$ ($B = \infty$), arbitrary real values $v_c(z)$ ($\Lambda_v = \infty$), and key aspect ratio $\Lambda_k$ (or $\le T$ dyadic shells per head). Then*
$$r^5\bigl(C + r R\bigr) \;\ge\; N^{1 - o(1)}, \qquad R = O_a\bigl(\log(2\Lambda_k)\log(2N)\bigr).$$
*In particular, when $\log(2\Lambda_k) = N^{o(1)}$ and $C = \widetilde{O}(r)$, $W = m p H D \ge N^{1/6 - o(1)}$ unconditionally at arbitrary logits and arbitrary value precision.*

### Proof Sketch (Full Protocol & Conditional Exchangeability)

1. **Random-$t$ hybrid input distribution (tape-independent):** Reduce two-party non-disjointness on $n$ bits. Set $L = \lceil A n r^2 \rceil$ ($A = 10^5$). Sample $t, U_0, U_1, \dots, U_L$ and $A_i^0, A_i^1, B_i^0$ ($i \in [n]$) iid uniformly in $\mathbb{Z}_{N^4}$, and set $B_i^1 = -t - A_i^1 \pmod{N^4}$. Private slots $A_i^{x_i}, B_i^{y_i}$ and $t$ have multiplicity **1** each. Split the remaining rows into two independent multiplicity budgets on the $L$ public shields $U_1, \dots, U_L$:
   - **Budget 1 ($\le N/4$ rows, for [repeated.md](../repeated.md)):** $b_1 = \lfloor N/(4L)\rfloor$, $J = \lceil 200\ell\rceil$, $B_1 = \lfloor b_1/(2J)\rfloor$, $m_l^{(1)} = JB_1 + \sum_{j=1}^J \varepsilon_l^j c_j^{\text{rep}} \in [0, b_1]$.
   - **Budget 2 ($\le N/4$ rows, for Lemma 1):** $b_2 = \lfloor N/(4L)\rfloor - 1$, $c_l^{\text{curv}} \in \{0, \dots, b_2\}$ iid uniform, giving $U_l$ total multiplicity $m_l = m_l^{(1)} + 1 + c_l^{\text{curv}} \ge 1$. Fill all remaining rows ($\ge N/2$) with $U_0$.
   Accidental Match3 hits occur with probability $O(N^2 / N^4) = O(N^{-2})$.

2. **Public extremum containment event $E_{\text{all}}$:** Fix an arbitrary tie-breaking total order $\prec_h$ compatible with $b_h$, and let $u_{\max, h}, u_{\min, h} \in \{U_1, \dots, U_L\}$ be the $\prec_h$-extremes of $U_1, \dots, U_L$. By exchangeability of each of the $4n + 2$ symbols $\{A_i^0, A_i^1, B_i^0, B_i^1, t, U_0\}$ against $\{U_1, \dots, U_L\}$ across $H$ key functions $b_h$ and $r$ value functions $v_c$:
   $$\Pr[\neg E_{\text{all}}] \le \frac{4r(4n+2)}{L+1} \le \frac{24}{A r} \le 10^{-3}.$$
   If $\neg E_{\text{all}}$ occurs (which is public), abort and output $0$. On $E_{\text{all}}$, **every** key and value extreme of the actual input lies inside $\{U_1, \dots, U_L\}$ and is **public** (independent of $(x, y)$).

3. **Part 1 — Resolving $\Theta_*(q, c)$ ($|\Theta_*| \le 2$) via [repeated.md](../repeated.md) with Conditional Exchangeability:**
   For each candidate $q \in \{U_0, t, U_1, \dots, U_L, A_i^0, A_i^1, B_i^0, B_i^1\}$ and coordinate $c$ (in head $h$), define $\Theta_*(q, c)$ as the $\le 2$ grid thresholds within $\epsilon_c/2$ of $v_c(u_{\max, h})$ (if $a_h(q) > 0$) or $v_c(u_{\min, h})$ (if $a_h(q) < 0$). Run [repeated.md](../repeated.md)'s protocol on Budget 1 (holding $c^{\text{curv}}$ fixed as an additive shift of $P$) with ONLY $K_{\text{eff}} = 2$ cuts per $(q, c)$!
   - *Hoeffding bound:* Conditioning on $(U_0, \dots, U_L, t, \text{tape}, q)$ fixes $\Theta_*(q, c)$ completely, so Hoeffding over unordered private pairs holds verbatim.
   - *Exact conditional exchangeability for Eq. (4) of [repeated.md](../repeated.md):* Although $\Theta_*(q, c)$ depends on $(u_{\max, h}, u_{\min, h})$, conditioning on the indices $(l_{\max}, l_{\min})$ and values $(u_{\max, h}, u_{\min, h})$, the remaining $L - 2$ references $\{U_l : l \notin \{l_{\max}, l_{\min}\}\}$ together with a fresh private option $z$ conditioned on $u_{\min, h} \preceq_h z \preceq_h u_{\max, h}$ are **$L - 1$ iid uniform draws** from $\{y : u_{\min, h} \preceq_h y \preceq_h u_{\max, h}\}$ (exact exchangeability, verified in Test 3). Hence for each option $z$ (dropping $q$'s own index if $q = U_{l_0}$):
     $$\mathbb{E}\!\left[\mathbf{1}_{E_{\text{all}}} \mathbf{1}_{\text{light}}(z) \frac{f(z)^2}{\|d\|_2^2}\right] \le \mathbb{E}\!\left[\mathbf{1}_{u_{\min, h} \preceq_h z \preceq_h u_{\max, h}} \frac{5 f(z)^2}{\sum_{l \notin \{l_{\max}, l_{\min}, l_0\}} f(U_l)^2 + f(z)^2}\right] \le \frac{5}{L - 2}.$$
   - Thus Part 1 resolves all $\Theta_*(q, c)$ (with $\le 1$ unrevealed marked bit per candidate, $0$ at $t$) at expected bit cost $O\!\bigl(\frac{nr + n^2 r^2}{L} + \frac{L^2 r \ell^{7/2}}{N}\bigr)$.

4. **Part 2 — Resolving all $\theta \notin \Theta_*(q, c)$ via Dyadic Shells + HKLM + Lemma 1:**
   On $E_{\text{all}}$, for each head $h$ and sign $a_h(q) > 0$ (symmetrically $a_h(q) < 0$), partition all symbols by $d_h(z) = b_h(u_{\max, h}) - b_h(z) \ge 0$ into $T_h + 1 \le \lceil\log_2 \Lambda_k\rceil + 2$ public dyadic shells $S_0 = \{d_h = 0\}$, $S_k = \{2^{k-1}\delta_h \le d_h < 2^k \delta_h\}$. Set $K_0 = 50(a+1)$ and even degree $d = O_a(\log N)$ with $\frac{(2 K_0 \ln N)^{d-1}}{d!} \le N^{-50(a+1)}$.
   - For $k \le k^*(q)$ (where $a_h(q) 2^{k-1}\delta_h \le K_0 \ln N$), every $z \in S_k$ has $u_z = a_h(q) d_h(z) \in [0, 2 K_0 \ln N]$; approximate $e^{-u_z}$ by $T_d(-u_z) = \sum_{j=0}^{d-1}(-u_z)^j/j!$ with nonnegative polynomial error $E_z = u_z^d/d!$.
   - For tail shells $k > k^*(q)$, approximate $e^{-u_z}$ by $0$ with error $E_z = N^{-K_0}$.
   - *Automatic $\rho$-preservation:* If $\rho \le 1/2$, then $u_z \le 2\rho < K_0 \ln N$ for all $z$, so the tail is empty and $E_z \le \rho N^{-50(a+1)}$; if $\rho > 1/2$, $E_z \le N^{-50(a+1)} < 2\rho N^{-50(a+1)}$ everywhere.
   - All $Q = O(L r N^a)$ bracketed forms (as in [curvature.md](../curvature.md) Eq. (3)) are linear in an additive statistics vector $P_A(x) + P_B(y) + P_{\text{pub}}$ of dimension $p = O(r R)$, $R = O_a(\log(2\Lambda_k)\log(2N))$. HKLM Theorem 1.5 with $O(\ell^2)$-bit real comparisons evaluates all signs in $O_a(r R \log^5(2N))$ bits.
   - Any unresolved $\theta \notin \Theta_*(q, c)$ satisfies $|f - \theta| \le 20 \rho \Delta_c N^{1 - 50(a+1)} \le \rho \epsilon_c N^{-40(a+1)} =: \lambda$ (since $Z \ge 1$). Since $i_{\max}, i_{\min}, v_{\max}, v_{\min} \in \{U_1, \dots, U_L\}$, Lemma 1(1) on Budget 2 gives unresolved probability $\le N^{o(1)}/(b_2 + 1) \le N^{o(1)} L / N$ per $(q, c)$, hence expected Part-2 repair cost $N^{o(1)} L^2 r / N$.

5. **Accounting:** Combining Part 1, Part 2, and $C$, take $n = \lceil c_0(C + r R \log^5(2N))\rceil$ and $L = \lceil A n r^2\rceil$. If $r^5(C + r R) \le N^{1-\eta}$, then $L^2 r / N = O(n^2 r^5 / N) = o(n)$ and all error probabilities sum below $2/5$, contradicting Razborov's $\Omega(n)$ disjointness bound. $\square$

---

## 3. Theorem 2: Sharp Square-Root Bound with Bounded Key & Value Sub-Grids ($B = \infty$)

When values also lie on a polynomial-resolution sub-grid ($v_c(z) \in \epsilon_{v,c}\mathbb{Z} + v_{\text{shift},c}$, $\Delta_c/\epsilon_{v,c} \le \Lambda_v$), we eliminate public shields completely and recover the sharp square-root exponent of [curvature.md](../curvature.md) at $B = \infty$ (even on fixed-tag Match3!).

**Theorem 2 (Sharp $N^{1/2-o(1)}$ Bound at $B = \infty$).** *Under the setting of Theorem 1 (even on the fixed-tag Match3 construction of [curvature.md](../curvature.md)), if $d_k = 1$ and $v_c(z) \in \epsilon_{v,c}\mathbb{Z} + v_{\text{shift},c}$ with $\Delta_c / \epsilon_{v,c} \le \Lambda_v$, then*
$$r\bigl(C + r R'\bigr) \;\ge\; N^{1 - o(1)}, \qquad R' = O_a\bigl(\log(2\Lambda_k)\log(2N\Lambda_v)\bigr).$$
*In particular, for $\log(2\Lambda_k), \log(2\Lambda_v) = N^{o(1)}$ and $C = \widetilde{O}(r)$, $W \ge N^{1/2 - o(1)}$ at $B = \infty$ with arbitrary receiver-dependent grid offsets $a_0(q)$ and zero margin.*

**Proof.** Use [curvature.md](../curvature.md)'s $S = 2n + 1$ fixed-tag slots with iid uniform multiplicities $1 + c_i$, $c_i \in \{0, \dots, b\}$, $b = \lfloor N/S \rfloor - 1$. Fix $(x, y, \text{tape})$ (independent of $c$).
1. **Revealing two extreme keys per coordinate ($O(r \log N)$ bits):** For each head $h$ and sign $a_h > 0$ (symmetrically $a_h < 0$), Alice and Bob exchange the indices (among the $4n+1$ public candidates) of $b_{\max, h} := \max_{i \in [S]} b_h(z_i)$ and $b_{\max, c}^{\ne} := \max\{b_h(z_i) : v_c(z_i) \ne v_c(z_{\max, h})\}$. (If two slots tie at $b_{\max, h}$ with distinct values, $b_{\max, c}^{\ne} = b_{\max, h}$.) This costs $O(r \log N)$ bits and makes the partition $G_1 = \{i : v_c(z_i) = v_c(z_{\max, h})\}$, $G_2 = [S] \setminus G_1$ and their dyadic shells around $b_{\max, h}$ and $b_{\max, c}^{\ne}$ completely public.
2. **Group 1 + Group 2 linear bracketing:** With $\gamma := e^{a_h(q)(b_{\max, c}^{\ne} - b_{\max, h})} \in (0, 1]$ (public!), the normalized signed numerator is
   $$F(c, \theta) = (v_c(z_{\max, h}) - \theta)\!\sum_{i \in G_1} m_i e^{a_h(q)(b_h(z_i)-b_{\max, h})} \;+\; \gamma \!\sum_{i \in G_2} m_i e^{a_h(q)(b_h(z_i)-b_{\max, c}^{\ne})}(v_c(z_i)-\theta).$$
   Using dyadic-shell degree $d = O_a(\log(2N\Lambda_v))$ and tail cutoff $K_0 = 50(a+1)\ln(2N\Lambda_v)/\ln N$ (verified in Test 2), both sums are linear in $p = O(r R')$ additive statistics. For **every** $\theta \in \epsilon_c\mathbb{Z} + a_0(q)$:
   - If $|v_c(z_{\max, h}) - \theta| < \epsilon_{v,c}/2$, every $i \in G_2$ has $|v_c(z_i) - \theta| > \epsilon_{v,c}/2$, so $M(\theta) \ge \max(|v_c(z_{\max, h})-\theta|, \gamma \epsilon_{v,c}/2)$, and the total error radius is $\le 4 N \Lambda_v (N\Lambda_v)^{-50(a+1)} M(\theta) \ll \frac{1}{10} M(\theta)$.
   - If $|v_c(z_{\max, h}) - \theta| \ge \epsilon_{v,c}/2$, then $M(\theta) \ge \epsilon_{v,c}/2$ and the same bound holds.
   - Simultaneously, the error divided by $Z \ge 1$ is $\le \rho \epsilon_c N^{-40(a+1)}$ for all $\rho > 0$.
3. **Repairs:** By Lemma 1(1) for $\theta \notin \Theta_*$ and Lemma 1(2) for $\theta \in \Theta_*$, each $(q, c)$ has unresolved probability $\le N^{o(1)}/(b+1) \le N^{o(1)} n / N$, giving expected repair cost $N^{o(1)} r n^2 / N$. Setting $n = \lceil c_0(C + r R' \log^5(2N))\rceil$ yields $r(C + r R') \ge N^{1-o(1)}$. $\square$

---

## 4. Theorem 3: Removing $\Lambda_k$ Completely via Random-$t$ Subset Isolation ($d_k = 1$)

On fixed-tag Disjointness, removing $\Lambda_k$ allows an exact $H=1, r=1$ solver (Limitation 1 below). On **variable-$t$ Match3 mod $N^4$**, random-$t$ coupling defeats that solver via interval subset isolation.

**Theorem 3 (Subset-Isolation Lower Bound at $\Lambda_k = \infty, B = \infty$).** *Consider any deterministic (or fixed-$a_h, b_h, v_c$-table) $D = 2$ position-free `outputGrid` network solving Boolean Match3 mod $N^4$ with $d_k = 1$, $H$ heads, $r$ scalar outputs, completely arbitrary real queries $a_h(q)$ and keys $b_h(z)$ ($\Lambda_k = \infty, B = \infty$), $\Delta_c \le N^a \epsilon_c$, and polynomial value sub-grid $\Lambda_v \le N^b$ (fixed $a, b$). Then*
$$\max\!\Bigl(r^{2H},\; r(C + r)\Bigr) \;\ge\; N^{1 - o(1)}.$$
*In particular, for a single head ($H = 1$) with arbitrary unbounded keys and queries, $r(C + r) \ge N^{1-o(1)}$ unconditionally; for any constant $H$, $r \ge N^{1/(2H)-o(1)}$ when $C = O(r)$.*

**Proof.** Suppose $(68 r^2 + 4)^{2H} \le N^2/8$ and $r(C + r \log^5(2N)) \le N^{1-\eta}$ (else the theorem holds).
1. **Anchors & cutoffs:** Include the $\le 4r$ global extreme anchors $u_{\text{top}, h}, u_{\text{bot}, h}, u_{\text{top}, c}^{\ne}, u_{\text{bot}, c}^{\ne}$ as fixed public slots. Their keys fix $b_{\max, h}, b_{\min, h}, b_{\max, c}^{\ne}, b_{\min, c}^{\ne}$ identically on every input, so for $K_0 = 50(a+b+2)$ all $2r$ cutoffs $\tau_h^{(1)}(q), \tau_{h, c}^{(2)}(q)$ are fixed functions of $q \in \mathbb{Z}_M$.
2. **Interval isolation:** Partition each $b_h$-line into $K = 68 r^2 + 4$ equal-measure intervals $I_{h,1}, \dots, I_{h,K}$ (ties broken by index; a cutoff hits at most one interval's open interior). Averaging over uniform distinct $(u_1, v_1), \dots, (u_H, v_H) \in [K]^2$ and uniform $(x, y, t)$ with $x + y + t = 0$: the union bound over $8r^2$ anchor-cutoff hits and $18r$ hits among $(x, y, t)$ leaves probability $\ge 1/2$ that no cutoff of any anchor, $t$, $x$, or $y$ splits the opposite side's key interval. Hence there exist $(u, v)$ and $t$ (avoiding $\le 16r^2$ anchor sums) with $|P_t| = |\{(x, y) \in S_A \times S_B : x + y = -t\}| \ge \frac{M}{4 K^{2H}} \ge 2 N^2$ (verified in Test 4). Greedily choose $n$ clean disjoint slots $(A_i^0, A_i^1, B_i^0, B_i^1) \in S_A^2 \times S_B^2$ with zero accidental Match3 hits, and assign uniform multiplicities $1 + c_i$, $c_i \in \{0, \dots, b\}$, $S = 2n + 1 + 4r$.
3. **Simulation:**
   - For $q \in \mathcal{Q}_{\text{tiny}, h} := \{q : |a_h(q)|(b_{\max, h} - b_{\min, h}) \le N^{-10(a+b+2)}\}$, global degree-20 Taylor + HKLM evaluates all signs in $O_{a,b}(r \log^5(2N))$ bits with exact $\rho_q$-proportional error.
   - For $q \notin \mathcal{Q}_{\text{tiny}, h}$, we have $\rho_q \ge \frac{1}{2} N^{-10(a+b+2)}$. Because no cutoff of $q \in S_A$ splits $I_{h, v_h}$, Bob's Group-1 and Group-2 contributions to every $q \in S_A$ are either dead ($\le N^{-K_0}$) or have spread $\le K_0 \ln N$ across all of $S_B$. Bob sends his $O_{a,b}(r \log N)$ normalized moments in $[0, N]$ and $[0, N\Delta_c]$ quantized to $D\log_2 N$ bits ($D = 200(a+b+2)$), costing $O_{a,b}(r \log^2(2N))$ bits; Alice adds her own exact contribution. Symmetrically Alice sends her quantized moments to Bob, and both evaluate $t$ and the anchors.
   - Error is uniformly $\le N^{-90(a+b+2)} M(\theta)$ and $\le \rho_q \epsilon_c N^{-70(a+b+2)} Z(c)$ for all $c$. By Lemma 1, Alice and Bob each report expected $N^{o(1)} r n^2 / N$ unresolved tests, repaired by real comparisons, contradicting Razborov's bound at $n = \lceil c_0(C + r\log^5(2N))\rceil$. $\square$

---

## 5. Four Sharp Limitations & Exact Counterexamples

The four limitations below (all verified end-to-end in [verify_unbounded_curve.py](verify_unbounded_curve.py)) prove that **none** of the hypotheses in Theorems 1–3 can be dropped without fundamentally new techniques.

### Limitation 1: Golden-Ratio Staircase Solves Fixed-Tag Disjointness at $d_k=1, H=1, \Lambda_v=1$
**Proposition 1 (Necessity of $\Lambda_k$ in Thm. 2 and Random $t$ in Thm. 3).** *On [curvature.md](../curvature.md)'s fixed-tag Disjointness family with arbitrary unknown positive multiplicities summing to $N$, there is an explicit deterministic $D=2, d_k=1, H=1, r=1$ `PosFree.outputGrid` network with Boolean values $v \in \{0, 1\}$ ($\Lambda_v = 1$) and grid mesh $\epsilon = (100 N^4)^{-1}$ ($p = 4\log_2 N + 7$ bits, $\Omega(N^{-4})$ margin) solving Disjointness with **zero error**.*

**Construction.** Set $C = 20\log_2 N$, $b(t) = 0, v(t) = 0$; $b(B_j^1) = -2^{Cj}, v(B_j^1) = 1$; $b(B_j^0) = b(A_j^0) = b(A_j^1) = -2^{C(n+1)}, v = 0$; and $a(A_k^1) = (\ln\phi) 2^{-Ck}$ where $\phi = (1+\sqrt{5})/2$. At receiver $A_k^1$, letting $U_k = \sum_{j<k} m_j y_j$:
$$f(A_k^1) = \frac{U_k + m_k y_k \phi^{-1}}{m_t + U_k + m_k y_k \phi^{-1}} \pm O(N^{-19}).$$
If $y_k = 0$, $f(A_k^1)$ is within $O(N^{-19})$ of a rational $p/q$ with $0 \le p < q \le N$. If $y_k = 1$, for every such $p/q$, $M := m_k(q-p) \in [1, N^2]$ and quadratic irrationality $|P + M\phi^{-1}| \ge 1/(3M) \ge 1/(3N^2)$ gives $|f(A_k^1) - p/q| \ge \frac{1}{7N^4} \gg \epsilon$. Thus `act` at $A_k^1$ decodes $y_k$ bit-exactly; uniform Layer-2 attention aggregates $\bigvee_k (x_k \land y_k)$ (Test 5: 256/256 exact 0-error). $\square$

### Limitation 2: Gaussian Completion-of-the-Square Solves Fixed-Tag Disjointness at $K = 2$ ($1$ Bit!)
**Proposition 2 (Necessity of $\Lambda_v$ in Thm. 2 and Random $t$ in Thm. 1).** *On fixed-tag Disjointness with arbitrary unknown multiplicities, an explicit deterministic $D=2, d_k=1, H=1, r=1$ `outputGrid` network with **integer keys** $b(z) \in \{0, 1, \dots, n\}$ ($\Lambda_k = n$), polynomial logits $B = 20 n^2 \ln N$, and **only two output values** $\{-1, 0\}$ ($K = 2, p = 1$ bit!) solves Disjointness with **zero error**.*

**Construction.** Set $C = 10\ln N$, $b(B_j^1) = b(A_j^1) = j$, $b(B_j^0) = b(A_j^0) = b(t) = 0$, $v(B_j^1) = e^{-Cj^2}$, $v(A_j^1) = -\frac{1}{2N} e^{-Cj^2}$ (all other $v = 0$), and $a(A_k^1) = 2 C k$. Completing the square in the numerator at $\theta = 0$:
$$e^{-Ck^2} F(A_k^1, 0) = \sum_{j=1}^n e^{-C(j-k)^2}\!\left(m(B_j^1) y_j - \frac{m(A_j^1) x_j}{2N}\right) = \begin{cases} \ge +\frac{1}{2} - O(N^{-8}) > 0 & (y_k = 1), \\ \le -\frac{1}{2N} + O(N^{-8}) < 0 & (y_k = 0). \end{cases}$$
Hence $\lfloor f(A_k^1) \rfloor = 0$ iff $y_k = 1$ and $-1$ iff $y_k = 0$ (Test 6: 400/400 exact 0-error). $\square$

### Limitation 3: Sharp $d_k = 1$ vs. $d_k = 2$ Parabola Dichotomy
**Proposition 3 (Failure of Theorem 2 at $d_k = 2$).** *At $d_k = 2, H = 1, r = 1$, with **integer keys** $k(z) \in [0, n] \times [-n^2, 0]$ ($\Lambda_k = O(n^2)$), **Boolean values** $v \in \{0, 1\}$ ($\Lambda_v = 1$), polynomial logits $B = O(n^2 \log N)$, and $\epsilon = (4N)^{-1}$ ($p = \log_2 N + 2$ bits), an explicit deterministic $D=2$ `outputGrid` network solves fixed-tag Disjointness with arbitrary unknown multiplicities and **zero error**.*

**Construction.** Place $k(B_j^1) = k(A_j^1) = (j, -j^2)$ on the discrete parabola (all other keys at $(0, -n^3)$), $v(B_j^1) = 1$ (all other $v = 0$), and $q(A_k^1) = (2Ck, C)$ ($C = 10\ln N$). Then $\langle q(A_k^1), k(B_j^1)\rangle - Ck^2 = -C(j-k)^2$, so $f(A_k^1) \ge 1/(2N)$ if $y_k = 1$ and $\le N^{-9}$ if $y_k = 0$ (Test 7: 400/400 exact 0-error). Geometrically, an interval in $\mathbb{R}^1$ has $2$ extreme points (yielding Theorem 1–2), whereas an $n \times n^2$ lattice in $\mathbb{R}^2$ has a convex hull with $n$ extreme points. $\square$

### Limitation 4: Layer-1 Simulation Entropy Barrier at $K = N + 1$ ($\Lambda_k = \infty$, Random $t$)
**Proposition 4 (Obstruction to Tape-Independent Layer-1 Simulation at $\Lambda_k = \infty$).** *Even on random-$t$ Match3 with arbitrary public shields $U_1, \dots, U_L$ and random multiplicities, a single $d_k=1, H=1$ head with $b(z) = -2^{Cz}$, $a(q) = 2^{-C(q+1/2)}$, Boolean $v(z) = \Delta(z \bmod 2)$, and $\Delta = N\epsilon$ ($K = N + 1$, right at the threshold where [repeated.md](../repeated.md) vacates!) implements the exact 1D prefix mean $f(q) = \mathrm{avg}\{v(z_j) : z_j \le q\} \pm O(N^{-40}\Delta)$. On Alice's bottom $n/4$ sorted keys (where $W_k \le N/3$), expanding $\frac{E_k^{\text{known}} + E_k^B}{W_k^{\text{known}} + W_k^B}$ to first order gives*
$$\frac{f(A_{(k)})}{\epsilon} = \text{known}_k + \frac{N}{W_k^{\text{known}}}\bigl(E_k^B - \alpha_k W_k^B\bigr) + O\!\left(\frac{n^2}{N}\right), \qquad \frac{N}{W_k^{\text{known}}} \ge 3.$$
*Hence Alice's $n$ rounded outputs $\lfloor f(A_{(k)})/\epsilon\rfloor$ determine Bob's signed prefix sums $E_k^B - \alpha_k W_k^B$ to $\pm 1$, yielding $I(Y;\, \text{Alice's Layer-1 outputs}) = \Omega(n)$ bits (Test 8: 100% block-sign recovery across disjoint blocks at $K = N+1$). Therefore, **no** tape-independent two-party protocol that simulates Alice's $n$ Layer-1 states can beat $\Omega(n)$ communication at $\Lambda_k = \infty, K \ge N+1$; overcoming this for many heads requires either bounding $\Lambda_k$ (Theorems 1–2), tape-dependent subset isolation (Theorem 3), or bypassing full Layer-1 state simulation.*
