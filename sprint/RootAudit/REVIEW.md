# RootAudit: Rigorous Review of `sprint/oscillation.md` and Bilinear Root Bounds for $F/G - F'/G'$

This report audits every proof step and numerical hypothesis in [oscillation.md](../oscillation.md), establishes its sharpest query-free generalization, and analyzes the roots and sign changes of
\[
\Delta(q) = \frac{F(q)}{G(q)} - \frac{F'(q)}{G'(q)}, \qquad H(q) = F(q)G'(q) - F'(q)G(q)
\]
for two independent count vectors $m, m'$ on the same or different key sets over $q > 0$, under finite $O(\log N)$-bit operands, bounded weight ratios, biases $w_j = \exp(b_j)$, and no margin.

---

## 1. Line-by-Line Audit of `sprint/oscillation.md`

### 1.1 Verdict
The core proof of [oscillation.md](../oscillation.md) is **sound**. Every central inequality—the Rolle recurrence, the $Q$-free interpolation estimate (2), the triangular integer-uniqueness bound (3), the Match3 tag reduction at $n = \lfloor N/8 \rfloor$, the layer-1 expectation/Markov trick, and the Hamming-ball lower bound—verifies cleanly. We identify **four minor implicit assumptions/gaps** that should be made explicit, plus **three immediate sharpenings**.

### 1.2 Verification of Core Steps
1. **Rescaling and Rolle recurrence (lines 29–34).** Scaling $w_i(v_i-\theta)$ by $\max_r |w_r(v_r-\theta)|$ gives $N^{-a} \le |a_i| \le 1$ on retained symbols; translating keys by $k_{\min}$ and dividing by $R > 0$ multiplies $t$ and $Q$ by $R$ while preserving signs (since $e^{t k_{\min}} > 0$) and putting $x_1 > \dots > x_u \in [0, 1]$ with $x_p - x_{p+1} \ge N^{-a}$. Differentiating
   \[
   F_j(t) = \sum_{l \ge j} A_l \Big(\prod_{p < j} (x_l - x_p)\Big) e^{(x_l - x_j) t}
   \]
   kills the constant $l = j$ term and yields $F_{j+1}(t) = e^{(x_j - x_{j+1})t} F'_j(t)$ identically.
2. **Interpolation bound (2) (lines 36–40).** For $d = z - j + 1 \ge 1$ and $t \in [Q, 2Q]$, each surviving term has $\delta_{jl} = x_j - x_l > 0$, $\big|\prod_{p < j}(x_l - x_p)\big| \le 1$, and $\delta_{jl}^d e^{-\delta_{jl} t} = t^{-d} u_0^d e^{-u_0} \le Q^{-d} d!$ (using $u_0^d e^{-u_0} \le (d/e)^d \le d!$). Summing $|A_l|$ gives $|F_j^{(d)}(t)| \le N d! Q^{-d}$. Lagrange interpolation at $d$ distinct zeros in $[Q, 2Q]$ evaluated at $t_0 = 3Q/2$ has $|t_0 - t_m| \le Q/2$, so $d!$ and $Q^d$ cancel identically:
   \[
   |F_j(3Q/2)| \le \frac{N d! Q^{-d}}{d!} (Q/2)^d = N 2^{-(z - j + 1)}.
   \]
3. **Triangular decoding and filler union bound (3) (lines 42–48).** At most one of the top $h$ retained levels contains the filler $F$ alone, leaving $k \in \{h-1, h\}$ distinct ordinary symbols at distinct levels. Fixing all unselected ordinary counts leaves at most $k + 1 \le h + 1$ possible sums of selected counts, hence at most $k + 1$ possible filler counts $m_F$. For each proposed $m_F$, descending through selected levels $j$ fixes all $l > j$ (including $F$ wherever it sits); the selected count $m_{i_j}$ has coefficient magnitude $\ge N^{-a} \cdot N^{-a(j-1)} = N^{-aj}$, while the permitted interval length satisfies
   \[
   2N \cdot 2^{-(z - j + 1)} \le (2N)^{1 - (a + 5.5)h} < N^{-ah} \le N^{-aj}
   \]
   for all $N \ge 1, a \ge 0, h \ge 1, 1 \le j \le h$. Thus at most one integer works per $m_F$.
   - *Crucial edge case verified:* Restricting (3) to **nonzero** sign functions is essential because when $u < h$, $F_1 \equiv 0$ can occur with probability $1/2$ (no $2^{-(h-1)}$ decay), whereas when $u \ge h$, even $F_1 \equiv 0$ satisfies (2) and is already covered by $(h+1)2^{-(h-1)}$.
4. **Match3 tags, offsets, and filler at $n = \lfloor N/8 \rfloor$ (line 52).** With $M_{\text{tag}} = 4N^2$ and tags $\{1, 7, 3, -4, 16\}$, the unique zero-sum tag triple is $\{-4, 1, 3\}$. For $N \ge 20$: $n = \lfloor N/8 \rfloor \ge 2$; $m_F \ge N - 6n \ge N/4 \ge 5$; max absolute triple sum is $\le 48 M_{\text{tag}} + 3n^2 \le 193 N^2 < N^4/2$ (no wraparound mod $N^4$); and all $4n+1$ symbols are distinct mod $N^4$.
5. **Layer-1 expectation/Markov trick and Hamming ball (lines 58–66).** Using $\sum_{h=1}^\infty (h+1)2^{-(h-1)} = 6$, each list satisfies $\mathbb{E}[Z] \le 7((a+6)\ell + 1) = O_a(\ell)$, giving $\mathbb{E}[\text{bits}] = O_a(r K (L+1)\ell^2)$ via length-prefixed run lists. Padding to $100\times$ the upper bound adds $\le 1/100$ failure probability by Markov. With worst-input marginal error $\le 1/3$, Markov gives $\Pr[d_H(Y, X) \le 5n/12] \ge 1/5$, while Hoeffding gives $2^{-n} \sum_{j \le 5n/12} \binom{n}{j} \le e^{-n/72}$, forcing $s_D = \Omega(n) = \Omega(N)$.

### 1.3 Minor Gaps / Implicit Assumptions to Fix in `oscillation.md`
1. **Sign of $a$ (line 7):** Must explicitly state $a \ge 0$ (otherwise $z = \lceil(a+6)h\log_2(2N)\rceil$ can be negative for $a < -6$, and ratio $\le N^a$ is vacuous for $a < 0$).
2. **Degree of polynomial local cut list (line 7):** "a local list of polynomial length" has an unnamed degree $c$; naming $\le K$ cuts via `(representative_label, index)` costs $O((c+1)rK\log(2N))$ bits, so the hidden constant in (1) depends on $c$ (or requires length $\le N^a$).
3. **Explicit contradiction regime $s_d \le N$ in the union bound (line 54):** The union bound $2^s \cdot 2rK(L+1) \cdot (h+1)2^{-(h-1)} \le 4N(h+1)(2N)^{-10} \le N^{-3}$ requires $h = \lceil s + 10\ell \rceil \ll N^6$. Since (1) already holds if $(C''_a rK(L+1)\ell^2)^D \ge c n$, one must explicitly assume the contradiction regime $s_d \le N$ for all $d < D$.
4. **Inactive labels with tied queries (line 56):** Works cleanly provided tie-breaking among equal candidate $|q(\alpha)|$ is deterministic (e.g. by label ID); extending runs across inactive slots preserves exact signs on all active labels.

### 1.4 Immediate Sharpenings of `oscillation.md`
1. **Tighter constants in (3):** Since $k = h - 1$ gives $h$ filler counts and $k = h$ gives $(h+1)2^{-h} \le h 2^{-(h-1)}$ for $h \ge 1$, (3) tightens to $h 2^{-(h-1)}$. Using $z = \lceil (a+1)h\log_2(2N) + \log_2(2N) \rceil$ (and optionally $\prod_{p < j}(x_p - x_j) \ge (j-1)! N^{-a(j-1)}$) tightens the leading constant $(a+6)$ to $(a+1)$.
2. **Weaker numerical hypotheses:** The gap bound $x_p - x_{p+1} \ge N^{-a}$ is only ever needed among the **top $h$ retained levels** (lower levels only need $x_l \in [x_1 - R, x_h]$), and the coefficient lower ratio $|a_i| \ge N^{-a}$ is only needed for **one ordinary symbol** at each of $h - 1$ of the top $h$ retained levels.
3. **Complete Elimination of the Query Interval Hypothesis $L$ (Global Query-Free Theorem):**

> **Theorem 1 (Query-Free Global Extension of `oscillation.md`).** *Keep the key-gap and coefficient-ratio hypotheses of [oscillation.md](../oscillation.md) ($a \ge 0$), and drop the dyadic query-interval assumption $L$ entirely (allowing arbitrary real queries $q \in (-\infty, \infty)$). Then for every cut $\theta$ and $1 \le h \le N$, the total number of distinct positive roots of $F_1(t)$ on $(0, \infty)$ satisfies*
> \[
> \Pr\Big[F_1 \not\equiv 0 \text{ and } \#\text{zeros of } F_1 \text{ on } (0, \infty) \ge C_a h \log^2(2N)\Big] \le C'_a \log(2N) \cdot h 2^{-(h-1)}.
> \]
> *Consequently, Eq. (1) of [oscillation.md](../oscillation.md) sharpens to*
> \[
> \Big(r K \min\big(L + 1,\, \log(2N)\big) \log^2(2N)\Big)^D \ge \Omega_{a,D}(N),
> \]
> *holding with **zero** assumptions on the query scalars $q \in \mathbb{R}$ when $L$ is omitted.*

*Proof.* Partition $t = |q| R \in (0, \infty)$ into three regimes:
- **Low-$t$ regime $(0, 1]$:** Since $0 \le x_j - x_l \le 1$ and $e^{-(x_j - x_l)t} \le 1$ for $t \ge 0$, every $d \ge 1$ satisfies $|F_j^{(d)}(t)| \le \sum_{l > j} |A_l| \le N$ uniformly on $[0, 1]$. Interpolating at $d = z_0 - j + 1$ zeros evaluated at $t_0 = 1/2$ gives $|F_j(1/2)| \le N / (d! \, 2^d)$, yielding failure probability $\le h 2^{-(h-1)}$ with $z_0 = \lceil (a+2)h\log_2(2N) \rceil$ (and even $O\big(\frac{ah\log(2N)}{\log(2+ah\log(2N))}\big)$ via $d!$).
- **High-$t$ regime $[T_{\text{hi}}, \infty)$:** Set $T_{\text{hi}} := N^a \ln(4 N^{ah + 1})$. Consider $\mathcal{E}_{\text{hi}} = \{\forall j \in \{1, \dots, h\},\ |A_j| < \frac{1}{2} N^{-a}\}$. For fixed unselected ordinary counts and each of the $\le h + 1$ proposed filler counts, changing the selected ordinary count $m_{i_j} \in \{1, 2\}$ shifts $A_j$ by $a_{i_j}$ with $|a_{i_j}| \ge N^{-a}$, so at most one choice lands in $(-\frac{1}{2}N^{-a}, \frac{1}{2}N^{-a})$. Thus $\Pr[\mathcal{E}_{\text{hi}}] \le h 2^{-(h-1)}$. On $\mathcal{E}_{\text{hi}}^c$, pick any $j \le h$ with $|A_j| \ge \frac{1}{2} N^{-a}$. For all $t \ge T_{\text{hi}}$,
  \[
  |F_j(t)| \ge |A_j| \prod_{p < j} (x_p - x_j) - N e^{-N^{-a} T_{\text{hi}}} \ge \tfrac{1}{2} N^{-aj} - \tfrac{1}{4} N^{-ah} \ge \tfrac{1}{4} N^{-ah} > 0,
  \]
  so $F_j$ has no zeros on $[T_{\text{hi}}, \infty)$. By Rolle's theorem $j - 1$ times, $F_1$ has at most $j - 1 \le h - 1$ zeros on $[T_{\text{hi}}, \infty)$.
- **Middle regime $[1, T_{\text{hi}}]$:** Covered by $M = \lceil \log_2 T_{\text{hi}} \rceil = O((a+1)\log(2N))$ dyadic intervals $[2^k, 2^{k+1}]$ (for $h \le N$), each bounded by (3) of [oscillation.md](../oscillation.md). Union bounding over $M + 2$ events completes the proof. $\square$

---

## 2. Roots and Sign Changes of $F/G - F'/G'$ for Two Independent Count Vectors

### 2.1 Setup and Hypotheses
Let $S, S'$ ($|S|, |S'| \le N$) be sender sets on the **same or different** key sets, with:
- **Finite $O(\log N)$-bit operands:** keys $k_i, k'_j$ and values $v_i, v'_j$ in $[-N^a, N^a]$ on an $N^{-a}$-grid (so distinct keys, distinct values, and distinct sum-keys $k_a + k'_b$ all differ by at least $N^{-a}$).
- **Biases and bounded ratios:** positive weights $w_i = e^{b_i}, w'_j = e^{b'_j}$ with $\max_i w_i / \min_i w_i \le N^a$ and $\max_j w'_j / \min_j w'_j \le N^a$ (normalize $\max_i w_i = \max_j w'_j = 1$, so $w_i, w'_j \in [N^{-a}, 1]$). Both grid-valued and arbitrary real (transcendental) $w_i = e^{b_i}$ are handled below.
- **No margin:** arbitrary ties $v_i = v'_j$, identical keys/values, and exact zeros are allowed.
- **Independent count vectors:** ordinary multiplicities $m_i, m'_j \stackrel{\text{iid}}{\sim} \operatorname{Unif}\{1, 2\}$, with an optional single filler symbol per set enforcing $\sum m_i = \sum m'_j = N$.

Set
\[
f(q) = \frac{F(q)}{G(q)} = \frac{\sum_{i \in S} m_i w_i v_i e^{q k_i}}{\sum_{i \in S} m_i w_i e^{q k_i}}, \qquad
f'(q) = \frac{F'(q)}{G'(q)} = \frac{\sum_{j \in S'} m'_j w'_j v'_j e^{q k'_j}}{\sum_{j \in S'} m'_j w'_j e^{q k'_j}},
\]
and $\Delta(q) = f(q) - f'(q)$, whose zeros and signs agree identically with
\[
H(q) = F(q) G'(q) - F'(q) G(q) = \sum_{l=1}^U D_l e^{y_l q},
\]
where $y_1 > y_2 > \dots > y_U$ are the distinct sum-keys $\{k_a + k'_b\}$ and $D_l = \sum_{k_a + k'_b = y_l} (A_a B'_b - B_a A'_b)$.

### 2.2 Exact Barrier to Naive Rolle-on-$H$ (Why Bilinear Dependence Breaks `oscillation.md`'s Method)
Applying [oscillation.md](../oscillation.md) directly to $H(q) = \sum_{l=1}^U D_l e^{y_l q}$ fails in **two distinct ways**:

1. **Non-triangularity:** When $m'$ is frozen, each ordinary count $m_{i_a}$ at key $k_a$ enters $H$ at **all** sum-levels $k_a + k'_b$ ($b = 1, \dots, u'$). In $H_r(3Q/2)$ at $y_r = k_a + k'_1$, variables $m_{i_{a'}}$ with $a' < a$ still appear in the tail $l > r$ via $k_{a'} + k'_{b'} < k_a + k'_1$. Thus the Rolle system $H_1(3Q/2), \dots, H_R(3Q/2)$ is **not triangular** in $m$.
2. **Exact $\sqrt{R}$ Vanishing Barrier (Example 1):** Let $S$ have keys $k_a = 1 - a \delta$ and $S'$ have perturbed keys $k'_b = 1 - b(\delta + \epsilon)$ (all sum-keys distinct), with two ordinary symbols of values $\{0, 1\}$ and unit weights at every level. Then $\mu_a = A_a/B_a, \mu'_b = A'_b/B'_b \in \{1/3, 1/2, 2/3\}$ with $\Pr[\mu_a = 1/2] = 1/2$ independently, and $D_{(a, b)} = B_a B'_b (\mu_a - \mu'_b)$. The event $\mu_1 = \dots = \mu_h = \mu'_1 = \dots = \mu'_h = 1/2$ has probability **$2^{-2h}$** and forces **all $R = h(h+1)/2 = \Theta(h^2)$ top sum-level coefficients $D_1 = \dots = D_R = 0$ simultaneously** (while $H \not\equiv 0$ with probability $1 - 2^{-\Omega(u)}$). At large $Q$, all $R = h(h+1)/2$ Rolle inequalities $|H_r(3Q/2)| \le N^2 2^{-(z - r + 1)}$ hold with probability $\ge 2^{-2h - 1} = 2^{-\Theta(\sqrt{R})}$, even though $H$ has $O(1)$ actual roots on $[Q, 2Q]$.

Hence **any proof that merely extracts $R$ top-level Rolle constraints on $H$ necessarily pays a square-root loss ($2^{-\Omega(\sqrt{R})}$)**.

### 2.3 Breaking the Bilinear $h^2$ Barrier: Two-Block Elimination with Linear Exponent $h$
Remarkably, the **bilinear dependence itself does NOT cost a square root** in the active-window regime. Unlike [scalar_depth.md](../scalar_depth.md) (where adversarial receiver queries force $h^2$ cross-sums $q_i + q_l$ and condition number $N^{-O(h^2)}$), here $q$ is a continuous variable and we choose our **own deterministic sample points** in $I_\beta \subset [Q, 2Q]$ on **equal-step arithmetic progressions**. This requires three new lemmas.

#### Lemma 1 (Complex Analyticity of $f, f'$ on Dyadic Rectangles)
*Normalize $\max_i w_i = \max_j w'_j = 1$ (so $w_i, w'_j \in [N^{-a}, 1]$) and $|v_i|, |v'_j| \le N^a$. For any $Q > 0$, set $\rho := \frac{\pi Q}{6(a+3)\ln(2N)}$. Then both $f(z) = F(z)/G(z)$ and $f'(z) = F'(z)/G'(z)$ are holomorphic on $[Q/2, 5Q/2] \times [-\rho, \rho]$ and satisfy $|f(z)|, |f'(z)| \le 4 N^a$ there. Likewise, for $R_{\max} = \max(k_{\max}-k_{\min}, k'_{\max}-k'_{\min})$, both are holomorphic and bounded by $\frac{2}{\sqrt{3}} N^a$ on the strip $|\operatorname{Im} z| \le \frac{\pi}{3 R_{\max}}$.*

*Proof.* Set $\widetilde{G}(z) = e^{-z k_1} G(z) = \sum_i m_i w_i e^{-z(k_1 - k_i)}$ and $\Delta_{\text{near}} = \frac{2(a+3)\ln(2N)}{Q}$. For $z = x + iy$ with $x \ge Q/2$ and $|y| \le \rho = \frac{\pi}{3\Delta_{\text{near}}}$: terms with $k_1 - k_i \le \Delta_{\text{near}}$ have $|y(k_1 - k_i)| \le \pi/3$, hence $\cos(y(k_1 - k_i)) \ge 1/2$, contributing real part $\ge \frac{1}{2} \sum_{\text{near}} m_i w_i e^{-x(k_1 - k_i)} \ge \frac{1}{2} N^{-a}$; terms with $k_1 - k_i > \Delta_{\text{near}}$ have total magnitude $\le N (2N)^{-(a+3)} \le \frac{1}{8} N^{-a-2}$. Thus $|\widetilde{G}(z)| \ge \operatorname{Re}\widetilde{G}(z) \ge \frac{1}{4}\widetilde{G}(x)$, while $|\widetilde{F}(z)| \le N^a \widetilde{G}(x)$, giving $|f(z)| \le 4N^a$. The strip bound follows identically by centering at $\frac{1}{2}(k_{\max}+k_{\min})$ so $|y(k_i - k_0)| \le \pi/6$ and $\cos(\pi/6) = \sqrt{3}/2$. $\square$

#### Lemma 2 (Exact Polynomial Product Derivative Inequality)
*For every pair of polynomials $P, Q \in \mathbb{C}[z]$ of degree $< h$,*
\[
\|P' Q\|_{L^2(\mathbb{T})} \le 2 h^2 \|P Q\|_{L^2(\mathbb{T})}, \qquad
\Big\|\Big(z \frac{d}{dz}\Big)^m P \cdot Q\Big\|_{L^2(\mathbb{T})} \le (3 h^2)^m \|P Q\|_{L^2(\mathbb{T})} \quad (m \ge 1).
\]

*Proof.* First, for any polynomial $R(z) = \sum_{k=0}^D r_k z^k$ of degree $D \le 2h - 2$ and any $\alpha \in \mathbb{C}$, write $(z - \alpha)R(z) = \sum_{k=0}^{D+1} c_k z^k$ (so $c_0 = -\alpha r_0$, $c_k = r_{k-1} - \alpha r_k$, $c_{D+1} = r_D$). If $|\alpha| \le 1$, backward telescoping gives $r_k = \sum_{j=k+1}^{D+1} \alpha^{j-k-1} c_j$, so $|r_k| \le \sqrt{D+1}\,\|(z-\alpha)R\|_2$; if $|\alpha| > 1$, forward telescoping gives $r_k = -\sum_{j=0}^k \alpha^{-(k-j+1)} c_j$, yielding the same bound. Summing $|r_k|^2$ over $0 \le k \le D$ gives $\|R\|_2 \le (D+1)\|(z-\alpha)R\|_2 \le (2h-1)\|(z-\alpha)R\|_2$. Now factor $P(z) = c\prod_{r=1}^{\deg P}(z - \alpha_r)$. Then $P'Q = \sum_{r=1}^{\deg P} R_r$ where $(z - \alpha_r) R_r = P Q$ and $\deg R_r \le 2h - 3$. By the triangle inequality, $\|P'Q\|_2 \le (h-1)(2h-1)\|PQ\|_2 \le 2h^2\|PQ\|_2$. Since $z\frac{d}{dz}(P) = z P'$ has the same $L^2(\mathbb{T})$ norm as $P'$, iterating $(z\frac{d}{dz})^m P$ via $\|(z\frac{d}{dz})^m P \cdot Q\|_2 = \|z(P^{(m-1)}_{\text{op}})' Q\|_2 \le 2h^2 \|(z\frac{d}{dz})^{m-1} P \cdot Q\|_2$ yields the second bound (with constant $2h^2 \le 3h^2$). $\square$

#### Lemma 3 (Bernstein-Ellipse Chebyshev Rescaling)
*Let $g$ be holomorphic on $D(q_\beta, \rho)$ with $|g(z)| \le M$, let $I_\beta = [q_\beta - \rho/4, q_\beta + \rho/4]$, and set $\sigma := \sup_{t \in I_\beta} |g(t)| > 0$ and $K_0 := \lceil \log_2(M/\sigma) \rceil \ge 1$. Put $\eta := 1/K_0$ and $r := \frac{\rho \eta^2}{16}$. Then for every $t \in I_\beta$, $g$ is holomorphic on $D(t, r)$ and satisfies*
\[
\sup_{z \in D(t, r)} |g(z)| \le 10 K_0 \sigma.
\]

*Proof.* Affine-map $I_\beta$ to $[-1, 1]$ so $D(q_\beta, \rho)$ maps to $D(0, 4)$, which contains the Bernstein ellipse $E_2$ (semi-axes $\frac{5}{4}, \frac{3}{4}$). Expand $g(z) = \sum_{k=0}^\infty a_k T_k(z)$. By orthogonality on $[-1, 1]$, $|a_k| \le 2\sigma$; by Cauchy's bound on $E_2$, $|a_k| \le 2M \cdot 2^{-k}$. On $E_{1+\eta}$, $|T_k(z)| \le (1+\eta)^k$. Splitting at $K_0$:
\[
\sup_{z \in E_{1+\eta}} |g(z)| \le \sum_{k=0}^{K_0} 2\sigma (1+\eta)^{K_0} + \sum_{k > K_0} 2M \Big(\frac{1+\eta}{2}\Big)^k \le (2 K_0 + 6) e \sigma \le 10 K_0 \sigma
\]
(for $K_0 \ge 2$; for $K_0 = 1$, $M \le 2\sigma$ trivially). Every point of $[-1, 1]$ has distance at least $\frac{\eta^2}{4}$ to $\partial E_{1+\eta}$, which scales back to $r = \frac{\rho \eta^2}{16}$. $\square$

#### Theorem 2 (No-Square-Root-Loss Active-Window & Small-Sumset Theorem)
*Let $Q \ge q_{\text{lo}} := \frac{1}{4 R_{\max}}$ (or cover $(0, q_{\text{lo}}]$ by $D(0, \frac{\pi}{3 R_{\max}})$). For a fixed $r_* \in \{1, \dots, U\}$ (the first index with $D_{r_*} \ne 0$) and $W = \frac{d}{100}$ with $d = C_a h \log(2N)$, define the active sum-levels $\mathcal{L}_{\text{act}}(r_*) := \{l \ge r_* : Q(y_{r_*} - y_l) \le W\}$, and let $A_{\text{act}}, B_{\text{act}}$ be the sets of $S$-levels and $S'$-levels participating in $\mathcal{L}_{\text{act}}(r_*)$.*

1. **(Active-Window Regime: $\max(|A_{\text{act}}|, |B_{\text{act}}|) \ge 2h$).** *Conditioned on $r_*$ (with arbitrary real or grid biases $w_i, w'_j \in [N^{-a}, 1]$ and no margin),*
   \[
   \Pr_{m, m'}\Big[\Delta \not\equiv 0,\ \text{first nonzero sum-level is } r_*,\ \#\text{zeros of } \Delta \text{ on } [Q, 2Q] \ge C'_a h \log^2(2N)\Big] \le C''_a \log(2N) \cdot h 2^{-(h-1)}.
   \]
2. **(Small-Sumset / Structured Key Sets).** *Whenever every active window satisfies $|\mathcal{L}_{\text{act}}(r_*)| = O(\max(|A_{\text{act}}|, |B_{\text{act}}|))$ (for example: equally spaced keys $k_a = k_0 + a\delta, k'_b = k'_0 + b\delta$; same or different sets with bounded doubling; or $|S'| = O(1)$), **Case 1** ($\max(|A_{\text{act}}|, |B_{\text{act}}|) < 2h$) is deterministically impossible at $d = C_a h \log(2N)$, yielding*
   \[
   \Pr_{m, m'}\Big[\Delta \not\equiv 0 \text{ and } \#\text{sign changes of } \Delta \text{ on } q > 0 \ge C'_a h \log^3(2N)\Big] \le C''_a N^2 \log^2(2N) \cdot h 2^{-(h-1)}
   \]
   *— exact **$2^{-\Omega(h)}$ decay** (for $h \ge C \log(2N)$) with **zero square-root loss**.*
3. **(Arithmetic-Lattice $h^2$-Sumset).** *Even when $|A_{\text{act}}|, |B_{\text{act}}| < 2h$ generate an arithmetic-lattice sumset of size $M = \Theta(h^2)$ (e.g. $k_a = a\delta, k'_b = b \cdot 2h \delta$), the Borwein–Erdélyi–Kós Remez bound on degree-$M$ bounded-coefficient polynomials gives $\sup_{I_\beta} |H_{\text{act}}| \ge e^{-O(\sqrt{M \ln L} \log(2N))} = e^{-O(h \sqrt{a} \log^{3/2}(2N))}$, again eliminating the square-root loss!*

*Proof Sketch of Theorem 2(1).* Let $\widetilde{H}(z) = e^{-y_{r_*} z} H(z)$. Since $|\widetilde{H}(z)| \le N^{O(a)}$ on $\operatorname{Re}(z) \ge Q/2$, covering $[Q, 2Q]$ by $M_\beta = O_a(\log(2N))$ intervals $I_\beta = [q_\beta - \rho/4, q_\beta + \rho/4]$ yields some $I_\beta$ with $d \ge z / M_\beta$ zeros, hence $\sup_{I_\beta} |\widetilde{H}(t)| \le N^{O(a)} (2/3)^d$. Suppose WLOG $|A_{\text{act}}| \ge 2h$; pick $2h$ levels $a_1 < \dots < a_{2h}$ in $A_{\text{act}}$ and set $k_* = k_{a_{2h}}$. Since $a_{2h} \in A_{\text{act}}$, $k_* + k'_1 \ge y_{r_*} - W/Q$, so $e^{(y_{r_*} - k_* - k'_1)t} \le e^{2W} = e^{d/50}$ on $I_\beta$. Dividing $\widetilde{H}(t)$ by $e^{-k'_1 t} G'(t) \ge N^{-a}$ gives
\[
\Big|\sum_{i \in S} m_i w_i (v_i - f'(t)) e^{t(k_i - k_*)}\Big| \le N^{O(a)} e^{d/50} (2/3)^d \le N^{O(a)} (0.7)^d =: \eta \qquad \forall t \in I_\beta.
\]
Freeze $m'$ and set $\sigma := \sup_{I_\beta} |f'(t) - f'(q_\beta)|$ and threshold $\delta_\theta := e^{-2W}(h N^a)^{-C h}$:
- **Subcase A ($\sigma \le \delta_\theta$):** $f'(t)$ is within $\delta_\theta$ of the constant $\theta_* = f'(q_\beta)$ on $I_\beta$.
  - If no single value $v_*$ is uniform on $\ge h + 1$ of $\{a_1, \dots, a_{2h}\}$, then at least $h$ of those levels contain a symbol with $|v_i - \theta_*| \ge \frac{1}{2} N^{-a}$, and the equal-cut exponential matrix bound (`scalar_depth.md` Eq. (2) at $u = h$) gives $\Pr_m[\dots] \le 2^{-(h-1)}$ via filler-annihilating orthonormal $U$.
  - If a unique value $v_*$ is uniform on $\ge h + 1$ of $\{a_1, \dots, a_{2h}\}$, then either $|\theta_* - v_*| \ge \frac{1}{2} N^{-a}$ (equal-cut works on those $\ge h+1$ levels), or $|\theta_* - v_*| < \frac{1}{2} N^{-a}$. In the latter case, rewrite $H = F_{\text{sh}} G' - F'_{\text{sh}} G$ with $F_{\text{sh}} = F - v_* G$, $F'_{\text{sh}} = F' - v_* G'$. Because those $v_*$-levels participate in $\mathcal{L}_{\text{act}}(r_*)$, they must pair with some non-$v_*$ level of $S'$, so $k_* + k'^{\text{nz}}_1 \ge y_{r_*} - W/Q$. On those $\ge h + 1$ levels, $m_{i_a}$ enters only through $-w_{i_a} \widetilde{F}'_{\text{sh}}(t) e^{t(k_a - k_*)}$, where $\widetilde{F}'_{\text{sh}}(t) = e^{-k'^{\text{nz}}_1 t} F'_{\text{sh}}(t)$ is a single constant-cut ($v_*$) sum on $m'$. Outside the single-cut failure event of probability $\le h 2^{-(h-1)}$ on $m'$ (by `oscillation.md` on $m'$), $|\widetilde{F}'_{\text{sh}}(t)|$ is not tiny on $I_\beta$, and the $h$-level exponential matrix bound on $m$ yields $\le 2^{-(h-1)}$. (If $F'_{\text{sh}} \equiv 0$, then $\Delta = f - v_*$ is directly bounded by `oscillation.md` on $m$.)
- **Subcase B ($\sigma > \delta_\theta$):** By Lemma 3, $K_0 = \lceil \log_2(8N^a / \sigma) \rceil = O(W + ah\log(2N))$ and $\sup_{D(t, r)} |f'(z) - f'(q_\beta)| \le 10 K_0 \sigma$ with $r = \frac{\rho}{16 K_0^2}$. Thus $|(f')'(t)| \le 10 K_0 \sigma / r$, so there exist two subintervals $J_1, J_2 \subset I_\beta$ of length $\ge \frac{r}{30 K_0}$ on which $|f'(t) - f'(s)| \ge \sigma / 3$. Pick **equal-step** arithmetic progressions $t_i = t_0 + i \delta_t \in J_1$ and $s_j = s_0 + j \delta_t \in J_2$ ($0 \le i, j < h$) with $\delta_t := \frac{r}{1000 h^2 K_0}$ (independent of $\sigma$!).
  If neither $h$-row block satisfies $\|\lambda^\top A_I\|_\infty \ge \eta_0 \|\lambda\|_\infty$, take unit-$\ell_\infty$ witnesses $\lambda, \mu$ and eliminate $v_l$ by cross-multiplying. Because $t_i + s_j = (t_0 + s_0) + (i+j)\delta_t$, the resulting exponential sum has **only $2h - 1$ distinct exponents** (not $h^2$!), with coefficients $c_r$ given by the polynomial $R(z) = P(z)\widetilde{Q}(z) - \widetilde{P}(z) Q(z)$. Expanding $\theta_i = \theta_0 + \sum_{m \ge 1} \gamma_m (i\delta_t)^m$ and $\phi_j = \phi_0 + \sum_{m \ge 1} \gamma'_m (j\delta_t)^m$ with $|\gamma_m|, |\gamma'_m| \le 10 K_0 \sigma r^{-m}$ and applying Lemma 2 gives:
  \[
  \|R\|_2 \ge |\phi_0 - \theta_0| \|PQ\|_2 - 20 K_0 \sigma \sum_{m=1}^\infty \Big(\frac{3 h^2 \delta_t}{r}\Big)^m \|PQ\|_2 \ge \frac{\sigma}{6} \|PQ\|_2.
  \]
  By Gelfond's lemma ($\|PQ\|_2 \ge 2^{-2h}\|P\|_\infty \|Q\|_\infty$), $\max_r |c_r| \ge \frac{\sigma}{6\sqrt{2h}} 2^{-2h}$. Applying `scalar_depth.md` Eq. (2) at $u = 2h - 1$ (using only $M_x \le 2$ and $\widetilde{\delta}_y \ge \frac{1}{8} N^{-2a}$, independent of $M_y$!) gives relative lower bound $\gamma_{\text{exp}} = (h K_0 N^a)^{-O(h)}$. Since $\sigma$ enters only to power $1$ (not $2h-2$!), $\gamma_{\text{exp}} \cdot \sigma \cdot 2^{-2h} \ge (h K_0 N^a)^{-O(h)} e^{-2W}$. Taking $d = C_a h \log(2N)$ with $W = d/100$ forces a contradiction, so at least one $h$-row block has conditioning $\gg \eta$ and admits at most one integer tuple on $h - 1$ ordinary columns, giving probability $\le 2^{-(h-1)}$. $\square$

### 2.4 Unconditional Global $h^2 \operatorname{polylog}(2N)$ Theorem (Arbitrary Key Sets, Grid & Transcendental Biases)

> **Theorem 3 (Unconditional Global Bilinear Root Bound over All $q > 0$).** *For arbitrary sender sets $S, S'$ (same or different keys, finite $O(\log N)$-bit keys and values, no margin, and positive biases $w_i, w'_j \in [N^{-a}, 1]$ either on an $N^{-a}$-grid or arbitrary real/transcendental), and $h \ge C \log(2N)$:*
> \[
> \Pr_{m, m'}\Big[\Delta \not\equiv 0 \text{ and } \#\text{sign changes of } \Delta \text{ on } q > 0 \ge C_a h^2 \log^3(2N)\Big] \le 2^{-\Omega(h)}.
> \]
> *Equivalently, $\Pr[\Delta \not\equiv 0 \text{ and } \#\text{sign changes} \ge Z] \le 2^{-\Omega(\sqrt{Z / (C_a \log^3(2N))})}$ for all $Z \ge C'_a \log^5(2N)$.*

*Proof.* Set $d = C_a h^2 \log(2N)$, $W = d/100$, and $z = C'_a h^2 \log^2(2N)$ per dyadic interval $[Q, 2Q]$.
1. **Finite-grid weights ($w_i, w'_j \in N^{-a}\mathbb{Z}$):** Every nonzero $D_{r_*}$ satisfies $|D_{r_*}| \ge N^{-3a}$, so $H$ has **zero** roots on $[Q_{\text{hi}}, \infty)$ for $Q_{\text{hi}} = N^a \ln(4 N^{6a+2})$. The remaining ray $(0, Q_{\text{hi}}]$ is covered by $(0, q_{\text{lo}}]$ plus $O_a(\log(2N))$ dyadic intervals $[Q, 2Q]$. On each interval and each $r_* \in \{1, \dots, U\}$ (union bound $\le N^2$):
   - **Case 1 ($R_{\text{act}} < 4h^2$):** Truncating $\widetilde{H} = H_{\text{act}} + H_{\text{tail}}$ gives $\sup_{I_\beta} |H_{\text{act}}| \le N^{O(a)}((2/3)^d + e^{-W})$. Yet $H_{\text{act}}$ has $u = R_{\text{act}} < 4h^2$ terms with leading term $|D_{r_*}| e^0 \ge N^{-3a}$. By `scalar_depth.md` Eq. (2) at $u < 4h^2$, $\sup_{I_\beta} |H_{\text{act}}| \ge (h N^a \log(2N))^{-O(h^2)} N^{-3a} \gg N^{O(a)} e^{-d/100}$: **deterministically impossible (probability $0$)**.
   - **Case 2 ($R_{\text{act}} \ge 4h^2$):** By $|A_{\text{act}}|\cdot|B_{\text{act}}| \ge R_{\text{act}} \ge 4h^2$, we have $\max(|A_{\text{act}}|, |B_{\text{act}}|) \ge 2h$, so **Theorem 2(1)** gives probability $\le C''_a \log(2N) \cdot h 2^{-(h-1)}$.
2. **Arbitrary real (transcendental) biases $w_i = e^{b_i} \in [N^{-a}, 1]$:** Here $D_r$ may be nonzero yet arbitrarily tiny, so instead of the first nonzero $D_{r_*}$, apply the **Ascending-Order Triangular Lemma**:
   - At $Q = \infty$, the top $4h^2$ sum-levels cover $\ge 2h$ levels of $S$ (WLOG). Processing $a = 1, \dots, 2h$ in **ascending** order, $D_{r(a)}$ at $y_{r(a)} = k_a + k'_1$ involves only pairs $(a', b')$ with $a' \le a$, with equality uniquely at $(a, 1)$ where $m_{i_a}$ has coefficient $w_{i_a} B'_1 (v_{i_a} - \mu'_1)$.
   - Using a threshold ladder $\tau_b := \frac{1}{2} N^{-2a} (10 N^{3a})^{-(h-b)}$ ($1 \le b \le h$) on the exceptional-value shift $A'_b - v_* B'_b$ (so $\log(1/\tau_1) = O(ah\log(2N))$), the probability that $|D_r| < \tau_1$ for all $r \le 4h^2$ (after dropping identically-zero pairs $v_i \equiv v'_j \equiv v_*$) is at most $O(h) 2^{-(h-1)}$.
   - On the complement, let $r_* \le 4h^2$ be the first index with $|D_{r_*}| \ge \tau_1$. Applying Rolle $r_* - 1 < 4h^2$ times annihilates all $l < r_*$, leaves $\ge z - 4h^2$ zeros, gives leading coefficient $\ge \tau_1 N^{-4ah^2}$, yields $\le 4h^2$ zeros on $[T_{\text{hi}}, \infty)$ for $T_{\text{hi}} = N^a \ln(4 N^{O(a h^2)} / \tau_1)$ (still only $O_a(\log(2N))$ middle dyadic intervals!), and closes Case 1 & Case 2 identically. $\square$

### 2.5 Exact Localization of the Remaining $h$ vs. $h^2$ Question
Our analysis pinpoints the **exact** source of the square-root loss in Theorem 3:
- **NOT** from bilinear dependence in the active window (Theorem 2(1) eliminates $h^2$ completely via equal-step progressions + Lemma 2!).
- **ONLY** from Case 1 when $\sqrt{h} \le \max(|A_{\text{act}}|, |B_{\text{act}}|) < 2h$ and the active sumset $\mathcal{L}_{\text{act}}$ is an unstructured $4h^2$-sparse subset of the $N^{-a}$-grid (degree up to $N^{2a}$).
- **Sharp Deterministic Equivalence:** If $S, S'$ have $m = \lfloor h^{3/4} \rfloor$ levels each (only $2m \ll h$ random bits), hitting any single pair $(m^*, m'^*)$ has probability $2^{-2m} \gg 2^{-h}$. Thus achieving $2^{-\Omega(h)}$ for $h \operatorname{polylog} N$ zeros unconditionally for all $N^{-a}$-grid key sets is **equivalent** to proving that every deterministic $m$-level $F/G - F'/G'$ with $N^{-a}$-grid operands and bounded ratios has at most $O_a(m \operatorname{polylog}(2N))$ real zeros (the sparse bilinear Borwein–Erdélyi–Kós problem).
- **Sharp Counterexample for Unrounded Reals (Chebyshev–Lobatto):** If keys are merely separated by $\ge N^{-a}$ (not constrained to an $N^{-a}$-grid), the Chebyshev–Lobatto nodes $t_r = \cos(r\pi/M)$ with coefficients $c_0 = 1, c_M = (-1)^M, c_r = 2(-1)^r$ (bounded ratio $2$, minimum gap $\approx \frac{\pi^2}{2 M^2}$) vanish at $q = 0$ to **exact order $M$** (not $\sqrt{M}$!). Rounding $t_r$ to an $N^{-a}$-grid immediately destroys this vanishing once $M \gg \frac{a\log N}{\log\log N}$, explaining why finite $O(\log N)$-bit operands are essential.

### 2.6 Implications When $K$ (Receiver-Varying Cuts) Grows
- In [oscillation.md](../oscillation.md), our Theorem 1 improves the depth-$D$ lower bound to $\big(r K \min(L+1, \log(2N)) \log^2(2N)\big)^D \ge \Omega_{a,D}(N)$, completely removing $L$ when $q$ is unrestricted.
- When $K$ grows (e.g. $K = \Theta(N)$ receiver-specific cuts), encoding $K$ separate cuts per read via `oscillation.md` becomes trivial ($K \sim N$), whereas comparing two independent count realizations $f_m(q) - f_{m'}(q)$ (or bounding crossings across varying receiver cuts via our equal-step two-block elimination) avoids the $K$ factor completely:
  - In the active-window / structured-key regimes (Theorem 2), sign-change tails decay **$2^{-\Omega(h)}$ at $O_a(h \log^3(2N))$** (linear in $h$, matching `oscillation.md` up to one $\log N$).
  - For completely arbitrary $N^{-a}$-grid key sets (Theorem 3), we get unconditional **$2^{-\Omega(h)}$ at $O_a(h^2 \log^3(2N))$** (matching the $h^2$ scaling of [scalar_depth.md](../scalar_depth.md) without any margin or query-separation assumption, and allowing biases of logarithmic spread).

---

## 3. Summary of Exhaustive Verification (`audit_tests.py`)

All 9 test suites in [audit_tests.py](audit_tests.py) (full output in [audit_tests.log](audit_tests.log)) passed completely:
1. **Match3 tags/offsets/filler (`N = 20..128`):** Unique zero-sum tag triple `(-4, 1, 3)`, distinctness of all $4n+1$ symbols, no wraparound mod $N^4$, filler $\ge N/4$, exhaustive Match3 verification for $N \le 32$.
2. **`oscillation.md` Eq. (2) & (3):** Strict interval check $2N \cdot 2^{-(z-j+1)} < N^{-aj}$ across all $N, a \ge 0, h, j$; confirmation that unconstrained $a = -7$ breaks $z$; Rolle recurrence verified to $10^{-80}$; exhaustive $2^k$-state enumeration verifying both $(h+1)2^{-(h-1)}$ and sharpened $h 2^{-(h-1)}$.
3. **Query-free global extension:** Verified $F_j(t)$ constant-sign on $[T_{\text{hi}}, 100 T_{\text{hi}}]$ and global $(0, 1]$ derivative bound $|F_j^{(d)}(t)| \le N$.
4. **Lemma 2 (Polynomial Product Derivative Inequality):** Verified $\|P'Q\|_2 \le 2h^2 \|PQ\|_2$ and $\|(z\frac{d}{dz})^m P \cdot Q\|_2 \le (3h^2)^m \|PQ\|_2$ ($m = 1..4$, $h = 2..16$) across adversarial root pairs.
5. **Lemma 3 (Bernstein-Ellipse Rescaling & $\sigma$-Cancellation):** Verified at $\sigma \sim 10^{-13}$ that $\sup_{E_{1+\eta}}|g(z)| \le 10 K_0 \sigma$ and $\|P\widetilde{Q} - \widetilde{P}Q\|_2 / (|\phi_0 - \theta_0|\|PQ\|_2) > 0.8$ on equal-step progressions independent of $\sigma$.
6. **Equal-Step Two-Block Conditioning:** High-precision (`100`-digit `Decimal`) verification that $-\log_{10} \max(\sigma_{\min}(B_1), \sigma_{\min}(B_2))$ scales **linearly in $h$** (not $h^2$) across smooth, alternating, tied/no-margin, and biased instances.
7. **Barriers (Example 1 & Chebyshev–Lobatto):** Exact enumeration confirming $\Pr[D_1 = \dots = D_{h(h+1)/2} = 0] = 2^{-2h} + 2 \cdot 4^{-2h} = 2^{-\Theta(\sqrt{R})}$; exact 100-digit verification of Chebyshev–Lobatto order-$M$ vanishing ($< 10^{-95}$ moments for $j < M$) and immediate collapse under $10^{-6}$-grid rounding.
8. **10-Configuration Sign-Change Stress Suite:** 4,000 Monte Carlo trials over $q \in [10^{-4}, 10^4]$ covering same/perturbed/two-scale/geometric/parabolic-bias/Example-1/exceptional-top-20/shift-periodic/filler-constrained/random-grid instances.
9. **Ascending-Order Triangular Lemma & Threshold Ladder:** Exhaustive enumeration confirming exact $2^{-h}$ tail under transcendental biases $w_i = e^{b_i}$ and 2-symbol cancellation levels.
