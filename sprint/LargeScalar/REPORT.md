# Scale-Free Pure & Signed Exponential Submatrix Inversion at Arbitrarily Large Logits

This note resolves the analytic submatrix-inversion step for position-free exact softmax lower bounds at arbitrary depth (see [curvature.md](../curvature.md) for motivation). Both the pure exponential problem and the signed comparison problem admit **completely scale-free** inverse norm bounds $N^{O(\mathrm{poly}(h))}$ with **zero dependence** on $\max(q_i k_j)$, requiring only $M_q, M_k \ge 33 h^2$ rows and keys.

---

## 1. Setup and Notation

Let $h \ge 1$ be an integer. We are given:
- Sorted positive queries $0 < q_1 < q_2 < \dots < q_{M_q}$ with row thresholds $t_1, \dots, t_{M_q} \in \mathbb{R}$,
- Sorted nonnegative keys $0 \le k_1 < k_2 < \dots < k_{M_k}$ with column values $v_1, \dots, v_{M_k} \in \mathbb{R}$,
- The signed comparison matrix $A \in \mathbb{R}^{M_q \times M_k}$ with entries
  $$A_{ij} = (v_j - t_i) \exp(q_i k_j),$$
  and the pure exponential matrix $E_{ij} = \exp(q_i k_j)$.

Define the positive separation and amplitude parameters:
$$\delta_q := \min_{i \ne i'} |q_i - q_{i'}|, \qquad \delta_{q+q} := \min_{q_i + q_\ell \ne q_{i'} + q_{\ell'}} |(q_i + q_\ell) - (q_{i'} + q_{\ell'})|, \qquad \delta_{\min} := \min(\delta_q, \delta_{q+q}),$$
$$\delta_k := \min_{j \ne j'} |k_j - k_{j'}|, \qquad \delta_{\mathrm{val}} := \min\bigl(\{|v_j - t_i| : v_j \ne t_i\} \cup \{|t_i - t_\ell| : t_i \ne t_\ell\}\bigr), \qquad V := \max_{i, j} |v_j - t_i|.$$
Under the polynomial-mesh hypothesis ($|q_i|, |k_j|, |v_j|, |t_i| \le N^C$ and all distinct quantities, including pairwise sums $q_i + q_\ell$, separated by $\ge N^{-c}$), we have $\delta_{\min}, \delta_k, \delta_{\mathrm{val}} \ge N^{-c}$ and $V \le 2 N^C$, while $q_i k_j$ may be as large as $N^{2C}$.

For $m \ge 1$ and $\delta_1, \delta_2 > 0$, define
$$L_1(m; \delta_1, \delta_2) := \left(1 - \exp\!\left(-\frac{\delta_1 \delta_2}{e m}\right)\right)^{-\binom{m}{2}}$$
(with $L_1(1; \delta_1, \delta_2) := 1$), and put $L(h) := L_1(h^2; \delta_{\min}, \delta_k)$. Since $1 - e^{-x} \ge \frac{x}{1+x}$ for $x > 0$, on a mesh of step $\ge N^{-c}$ we have $L_1(h; \delta_q, \delta_k) \le (1 + e h N^{2c})^{\binom{h}{2}} = N^{O(c h^2)}$ and $L(h) \le (1 + e h^2 N^{2c})^{\binom{h^2}{2}} = N^{O(c h^4)}$.

---

## 2. Part 1: Scale-Free Pure Exponential Inversion

### Theorem 1 (Pure Exponential Vandermonde Inversion)
Let $h \ge 1$, $0 \le q_1 < \dots < q_h$, and $0 \le k_1 < \dots < k_h$ with minimum gaps $\delta_q, \delta_k > 0$. Let $E_{ij} = \exp(q_i k_j)$ and $M(q, k) = \sum_{i=1}^h q_i k_i$. Then $E$ is invertible, and for every $i, j \in \{1, \dots, h\}$:
$$|(E^{-1})_{j, i}| \le \frac{e^{-\Delta_{i, j}}}{R_h(q; k)} \le L_1(h; \delta_q, \delta_k) = \left(1 - \exp\!\left(-\frac{\delta_q \delta_k}{e h}\right)\right)^{-\binom{h}{2}},$$
where $R_h(q; k) := \det(E) / e^{M(q, k)}$ and $\Delta_{i, j} \ge 0$. In particular,
$$\|E^{-1}\|_2 \le h \|E^{-1}\|_{\max} \le h \, L_1(h; \delta_q, \delta_k) \le N^{O(c h^2)},$$
with **no dependence** on $\max q_i$, $\max k_j$, or $\max(q_i k_j)$.

### Proof of Theorem 1

#### Lemma 1.1 (Exact Integral Recursion & Normalized Determinant Bounds)
For any $m \ge 1$ and any real $q_1 < \dots < q_m$, $k_1 < \dots < k_m$, define $D_m(q; k) := \det_{1 \le i,j \le m}(e^{q_i k_j})$ and $R_m(q; k) := D_m(q; k) / e^{\sum_{i=1}^m q_i k_i}$. Then:
1. **Shift invariance:** Writing $\tilde q_i = q_i - q_1$ and $\tilde k_j = k_j - k_1$,
   $$R_m(q_1, \dots, q_m; k_1, \dots, k_m) = R_m(0, \tilde q_2, \dots, \tilde q_m; 0, \tilde k_2, \dots, \tilde k_m).$$
2. **Exact integral recursion (for $m \ge 2$):**
   $$R_m(q; k) = \int_{\tilde k_1}^{\tilde k_2} dx_2 \cdots \int_{\tilde k_{m-1}}^{\tilde k_m} dx_m \; R_{m-1}(\tilde q_2, \dots, \tilde q_m; x_2, \dots, x_m) \prod_{j=2}^m \left(\tilde q_j e^{\tilde q_j (x_j - \tilde k_j)}\right).$$
3. **Two-sided scale-free bounds:** For every $h \ge 1$,
   $$\left(1 - \exp\!\left(-\frac{\delta_q \delta_k}{e h}\right)\right)^{\binom{h}{2}} \le R_h(q; k) \le 1.$$

*Proof.*
(1) Since $q_i k_j = q_1 k_1 + \tilde q_i k_1 + q_1 \tilde k_j + \tilde q_i \tilde k_j$, factoring $e^{q_1 k_1 + \tilde q_i k_1}$ from row $i$ and $e^{q_1 \tilde k_j}$ from column $j$ multiplies the determinant by $\exp\bigl(\sum_{i=1}^m (q_1 k_1 + \tilde q_i k_1 + q_1 \tilde k_i)\bigr) = \exp\bigl(M(q, k) - M(\tilde q, \tilde k)\bigr)$. Dividing by $e^{M(q, k)}$ yields shift invariance.

(2) In $D_m(0, \tilde q_2, \dots, \tilde q_m; 0, \tilde k_2, \dots, \tilde k_m)$, the first row and first column are all $1$'s. Subtracting column $j-1$ from column $j$ for $j = m, m-1, \dots, 2$ zeroes entries $(1, 2), \dots, (1, m)$ and replaces $(i, j)$ ($i, j \ge 2$) by
$$e^{\tilde q_i \tilde k_j} - e^{\tilde q_i \tilde k_{j-1}} = \tilde q_i \int_{\tilde k_{j-1}}^{\tilde k_j} e^{\tilde q_i x_j} \, dx_j.$$
Expanding along row $1$, pulling $\prod_{i=2}^m \tilde q_i$ out of the rows, and using multilinearity in columns gives
$$D_m(0, \tilde q_2, \dots, \tilde q_m; 0, \tilde k_2, \dots, \tilde k_m) = \left(\prod_{j=2}^m \tilde q_j\right) \int_{\tilde k_1}^{\tilde k_2} dx_2 \cdots \int_{\tilde k_{m-1}}^{\tilde k_m} dx_m \; D_{m-1}(\tilde q_2, \dots, \tilde q_m; x_2, \dots, x_m).$$
Dividing both sides by $\exp\bigl(M(\tilde q, \tilde k)\bigr) = \prod_{j=2}^m e^{\tilde q_j \tilde k_j}$ and rewriting $D_{m-1}(\tilde q; x) = R_{m-1}(\tilde q; x) \prod_{j=2}^m e^{\tilde q_j x_j}$ gives the exact recursion.

(3) **Upper bound and positivity:** By induction on $m$. For $m = 1$, $R_1 = 1$. For $m \ge 2$, on the interior of the box we have $\tilde k_1 < x_2 < \tilde k_2 < \dots < x_m < \tilde k_m$, so by the inductive hypothesis $0 < R_{m-1}(\tilde q; x) \le 1$ pointwise. Integrating gives
$$0 < R_m(q; k) \le \prod_{j=2}^m \left(\tilde q_j \int_{\tilde k_{j-1}}^{\tilde k_j} e^{\tilde q_j (x_j - \tilde k_j)} \, dx_j\right) = \prod_{j=2}^m \left(1 - e^{-\tilde q_j(\tilde k_j - \tilde k_{j-1})}\right) < 1.$$
(This proves both strict total positivity and the Koteljanskii-type bound $\det E \le e^{M(q, k)}$ in two lines without external citations.)

**Lower bound:** Fix any $\theta \in (0, 1)$. We prove by induction on $m \ge 1$ that for all sorted $q, k$ with gaps at least $\delta_q, \delta_k$,
$$R_m(q; k) \ge \prod_{r=0}^{m-2} \prod_{j=1}^{m-1-r} \left(1 - \exp\!\bigl(-\theta (1 - \theta)^r \, j \delta_q \delta_k\bigr)\right).$$
For $m = 1$ this is $1 \ge 1$. For $m \ge 2$, since the integrand is nonnegative, restrict each integral to the upper subinterval $x_j \in [\tilde k_j - \theta(\tilde k_j - \tilde k_{j-1}),\, \tilde k_j]$. On this sub-box, for every $j \in \{3, \dots, m\}$,
$$x_j - x_{j-1} \ge \bigl(\tilde k_j - \theta(\tilde k_j - \tilde k_{j-1})\bigr) - \tilde k_{j-1} = (1 - \theta)(\tilde k_j - \tilde k_{j-1}) \ge (1 - \theta)\delta_k,$$
while the $q$-gaps of $\tilde q_2, \dots, \tilde q_m$ remain $\ge \delta_q$. Applying the inductive hypothesis to $R_{m-1}(\tilde q; x)$ with $(\delta_q, (1-\theta)\delta_k)$ pulls out a constant factor equal to the $r = 1, \dots, m-2$ portion of the product. The remaining factored integral is
$$\prod_{j=2}^m \left(\tilde q_j \int_{\tilde k_j - \theta(\tilde k_j - \tilde k_{j-1})}^{\tilde k_j} e^{\tilde q_j (x_j - \tilde k_j)} \, dx_j\right) = \prod_{j=2}^m \left(1 - e^{-\theta \tilde q_j (\tilde k_j - \tilde k_{j-1})}\right) \ge \prod_{j=1}^{m-1} \left(1 - e^{-\theta j \delta_q \delta_k}\right),$$
using $\tilde q_j = q_j - q_1 \ge (j - 1)\delta_q$. Multiplying completes the induction.

Finally, for $h \ge 2$, set $m = h$ and $\theta = \frac{1}{h}$. For every $0 \le r \le h - 2$, $(1 - 1/h)^r \ge (1 - 1/h)^{h-1} > e^{-1}$ (since $(h-1)\ln(1 + \frac{1}{h-1}) < 1$). Thus $\theta (1 - \theta)^r j \ge \frac{1}{e h}$ for every factor, yielding $R_h(q; k) \ge \bigl(1 - e^{-\delta_q \delta_k / (e h)}\bigr)^{\binom{h}{2}}$. $\square$

#### Lemma 1.2 (Minor Exponent Dominance)
For $0 \le q_1 < \dots < q_h$ and $0 \le k_1 < \dots < k_h$, let $M^{(i, j)}$ be the diagonal exponent sum of the $(h-1)\times(h-1)$ minor $E^{(i, j)}$ obtained by deleting row $i$ and column $j$. Then $\Delta_{i, j} := M(q, k) - M^{(i, j)}$ satisfies
$$\Delta_{i, j} = \begin{cases} q_i k_i & \text{if } i = j, \\[3pt] q_i k_i + \sum_{r=i+1}^j q_r (k_r - k_{r-1}) & \text{if } i < j, \\[3pt] q_i k_j + \sum_{r=j}^{i-1} (q_i - q_r)(k_{r+1} - k_r) & \text{if } i > j. \end{cases}$$
In particular, $\Delta_{i, j} \ge 0$ for all $i, j \in \{1, \dots, h\}$.

*Proof.*
- $i = j$: $M^{(i,i)}$ simply omits $q_i k_i$, so $\Delta_{i,i} = q_i k_i \ge 0$.
- $i < j$: In $E^{(i, j)}$, row $r$ pairs with column $r$ for $r < i$ and $r > j$, and row $r$ pairs with column $r-1$ for $i+1 \le r \le j$. Hence $\Delta_{i,j} = q_i k_i + \sum_{r=i+1}^j q_r (k_r - k_{r-1}) \ge 0$.
- $i > j$: Row $r$ pairs with column $r$ for $r < j$ and $r > i$, and row $r$ pairs with column $r+1$ for $j \le r \le i-1$. Thus
  $$\Delta_{i,j} = q_i k_i + \sum_{r=j}^{i-1} q_r(k_r - k_{r+1}) = q_i k_j + q_i \sum_{r=j}^{i-1}(k_{r+1} - k_r) - \sum_{r=j}^{i-1} q_r(k_{r+1} - k_r) = q_i k_j + \sum_{r=j}^{i-1} (q_i - q_r)(k_{r+1} - k_r) \ge 0. \quad \square$$

*Completion of Theorem 1.* By Cramer's rule and Lemmas 1.1–1.2,
$$|(E^{-1})_{j, i}| = \frac{\det E^{(i, j)}}{\det E} = \frac{R_{h-1}(q^{(i)}; k^{(j)})}{R_h(q; k)} e^{-\Delta_{i, j}} \le \frac{e^{-\Delta_{i, j}}}{R_h(q; k)} \le L_1(h; \delta_q, \delta_k). \quad \square$$

### Sharpness Counterexamples for Part 1
1. **Negative keys break scale-freeness (CE-1a):** Take $h=2$, $q = (1, 2)$, $k = (-L, 0)$ with $L > 0$. Then $E = \begin{pmatrix} e^{-L} & 1 \\ e^{-2L} & 1 \end{pmatrix}$ has $(E^{-1})_{1,1} = (e^{-L} - e^{-2L})^{-1} > e^L$, blowing up exponentially in $L$. Thus $q_i, k_j \ge 0$ (sorted in the same direction) is necessary.
2. **Row-normalized exponentials break scale-freeness (CE-1b):** If one normalizes each row by its maximum, $\widehat E_{ij} = e^{q_i(k_j - k_h)}$, then for $h=2$, $q = (L, L+1)$, $k = (0, 2)$ we get $\widehat E = \begin{pmatrix} e^{-2L} & 1 \\ e^{-2(L+1)} & 1 \end{pmatrix}$, whose inverse has $(1,1)$ entry $(e^{-2L} - e^{-2L-2})^{-1} > e^{2L}$. Thus the unnormalized matrix (or symmetric two-sided potential scaling $D_u^{-1} A D_w^{-1}$ with $D_u, D_w \ge I$) is essential.

---

## 3. Part 2: Signed Exponential Submatrix Selection at Arbitrarily Large Logits

### Why Naive Bounded-Logit Elimination Fails at Large Logits (CE-2)
In the bounded-logit proof, two $h$-row blocks $R_1, R_2$ with approximate unit left null vectors $\lambda, \mu$ satisfy $v_j P_1(k_j) - Q_1(k_j) = \delta_{1,j}$ and $v_j P_2(k_j) - Q_2(k_j) = \delta_{2,j}$ with $|\delta_{1,j}|, |\delta_{2,j}| \le \varepsilon$. Eliminating $v_j$ yields
$$\sum_{i \in R_1, \ell \in R_2} \lambda_i \mu_\ell (t_\ell - t_i) e^{(q_i + q_\ell) k_j} = P_2(k_j)\delta_{1,j} - P_1(k_j)\delta_{2,j}.$$
When $q_i k_j = \mathrm{poly}(N)$, $|P_2(k_j)|$ grows as $e^{q_{\max}^{(2)} k_j} = e^{\mathrm{poly}(N)}$, amplifying $\varepsilon = N^{-\mathrm{poly}(h)}$ to an exponentially huge right-hand side (e.g., $q_{\max}=13, k=300, \varepsilon=10^{-10} \implies |P_2(k)\delta_1| \approx 4 \times 10^{1683}$). Even projecting onto the top exponent $q_{\max}^{(1)} + q_{\max}^{(2)}$ only bounds $|\lambda_{\max}\mu_{\max}|$, which is vacuous when $\lambda$ places tiny weight on $q_{\max}^{(1)}$ while remaining unit-norm on smaller $q_i$.

To overcome this without exponential blowup in $h$, we combine:
1. A **single-threshold greedy partition** in $(q_b - q_a)(k_b - k_a) \le T$ with **mod-3 Cauchy–Schwarz gap amplification** (forcing inter-block gaps $> 4T$ using only a constant factor $3$ in sample size),
2. A **scale-free maxvol lemma** + local bounded-logit extraction inside large blocks, and **super-windows** of small blocks (defeating zero-diagonal monochromatic clusters), and
3. An exact **symmetric block-Legendre potential** $D_u^{-1} A D_w^{-1}$ ($D_u, D_w \ge I$) that collapses every diagonal block to a bounded-logit matrix with **no factor of $h$** in the exponent and damps every off-diagonal block by $e^{-\frac{3}{2} T}$, closing by a one-step Neumann series.

### Theorem 2 (Signed Exponential Submatrix Selection)
Let $h \ge 1$, $M_q \ge 33 h^2$, and $M_k \ge 33 h^2$ (for $h = 1$, $M_q, M_k \ge 1$ suffices). Let $A_{ij} = (v_j - t_i) e^{q_i k_j}$ with $0 < q_1 < \dots < q_{M_q}$ and $0 \le k_1 < \dots < k_{M_k}$. Then **either**:
1. **(Sharp Degenerate Exception)** There exists a single value $t^* \in \mathbb{R}$ such that **at most $h - 1$ rows** have $t_i \ne t^*$ **and at most $h - 1$ keys** have $v_j \ne t^*$;
**or**
2. **(Well-Conditioned $h \times h$ Submatrix)** There exist $h$ rows $R \subset \{1, \dots, M_q\}$ and $h$ keys $C \subset \{1, \dots, M_k\}$ such that $A_{R, C}$ is invertible and
   $$\|A_{R, C}^{-1}\|_2 \le \frac{64 h^{14} V^2 L(h)^3}{\delta_{\mathrm{val}}^3}.$$
   Under polynomial magnitude $V \le N^C$ and inverse-polynomial separation $\delta_{\min}, \delta_k, \delta_{\mathrm{val}} \ge N^{-c}$, this yields $\|A_{R, C}^{-1}\|_2 \le N^{O((C+c) h^4)}$, with **no dependence** on $\max(q_i k_j)$.

*(Remark on necessity of the exception: if $t_i = t^*$ on all $M_q$ rows and $v_j \ne t^*$ on only $h-1$ keys, then $\operatorname{rank}(A) \le h - 1$, so no invertible $h \times h$ submatrix exists. Exception (1) is strictly stronger than "some $t$ occurs on $\ge h$ rows with $< h$ keys $v \ne t$".)*

---

### Proof of Theorem 2

For $h = 1$, if (1) fails then some $(i, j)$ has $v_j \ne t_i$, giving $|A_{ij}^{-1}| = |v_j - t_i|^{-1} e^{-q_i k_j} \le \delta_{\mathrm{val}}^{-1}$. Assume $h \ge 2$ and that (1) fails.

#### Step 1: Global Multiplicity Pre-Check
Suppose some $t^*$ occurs on at least $h$ rows.
- If at least $h$ keys have $v_j \ne t^*$, choose $h$ rows $R$ with $t_i = t^*$ and $h$ keys $C$ with $v_j \ne t^*$. Then $A_{R, C} = E_{R, C} \operatorname{diag}(v_j - t^*)$, so by Theorem 1,
  $$\|A_{R, C}^{-1}\|_2 \le \delta_{\mathrm{val}}^{-1} \|E_{R, C}^{-1}\|_2 \le \frac{h}{\delta_{\mathrm{val}}} L_1(h; \delta_q, \delta_k) \le \frac{64 h^{14} V^2 L(h)^3}{\delta_{\mathrm{val}}^3}.$$
- If fewer than $h$ keys have $v_j \ne t^*$, then at least $M_k - (h - 1) \ge h$ keys have $v_j = t^*$. Since Exception (1) fails, at least $h$ rows must have $t_i \ne t^*$. Choosing $h$ rows $R$ with $t_i \ne t^*$ and $h$ keys $C$ with $v_j = t^*$ yields $A_{R, C} = \operatorname{diag}(t^* - t_i) E_{R, C}$, which again satisfies $\|A_{R, C}^{-1}\|_2 \le \frac{h}{\delta_{\mathrm{val}}} L_1(h; \delta_q, \delta_k)$.

Thus we may assume **every value of $t$ occurs on at most $h - 1$ rows globally**. Truncate to the first $M := 33 h^2$ rows and $M := 33 h^2$ keys. Since $A \ne 0$, $V \ge \delta_{\mathrm{val}}$.

#### Step 2: Scale-Free Maxvol and Local Bounded-Logit Extraction

**Lemma 2.1 (Scale-Free Maxvol).** *For any full-row-rank matrix $B \in \mathbb{R}^{r \times m}$ ($r \le m$), let $J \subset \{1, \dots, m\}$ ($|J| = r$) maximize $|\det B_{:, J}|$. Then*
$$\|B_{:, J}^{-1}\|_2 \le \frac{\sqrt{r m}}{\sigma_r(B)}.$$

*Proof.* Set $C := B_{:, J}^{-1} B \in \mathbb{R}^{r \times m}$. By Cramer's rule and maximality of $|\det B_{:, J}|$, $|C_{a, j}| \le 1$ for every $(a, j)$, so $\|C\|_2 \le \|C\|_F \le \sqrt{r m}$. Let $u \in \mathbb{R}^r$ be a unit left singular vector of $B_{:, J}$ with $\|u^T B_{:, J}\|_2 = \sigma_r(B_{:, J})$. Then $\sigma_r(B) \le \|u^T B\|_2 = \|u^T B_{:, J} C\|_2 \le \sqrt{r m} \, \sigma_r(B_{:, J})$, giving $\|B_{:, J}^{-1}\|_2 = \sigma_r(B_{:, J})^{-1} \le \sqrt{r m} / \sigma_r(B)$. $\square$

**Lemma 2.2 (Local Bounded-Logit Extraction).** *Let $I = [a, b] \subset \{1, \dots, M\}$ be a contiguous block of size $n_c = b - a + 1$ with diameter product $B_c := (q_b - q_a)(k_b - k_a) \le T$. Suppose $1 \le h_c \le h$ satisfies $n_c \ge 2 h_c^2$ and $n_c \ge h + h_c - 1$. Define the shifted block matrix $\widetilde A_{ij} = (v_j - t_i) e^{(q_i - q_a)(k_j - k_a)}$ for $i, j \in I$. Then there exist $R_c, C_c \subset I$ of size $h_c$ such that*
$$\|(\widetilde A_{R_c, C_c})^{-1}\|_2 \le \frac{2 h_c^4 L(h)}{\delta_{\mathrm{val}}} e^{B_c} \le \frac{2 h^4 L(h)}{\delta_{\mathrm{val}}} e^{T}.$$

*Proof.* We distinguish three cases inside $I$:
- **Case (i):** Some $t^*$ occurs on $\ge h_c$ rows of $I$, and $\ge h_c$ keys of $I$ have $v_j \ne t^*$. Choose $h_c$ such rows $R_c$ and $h_c$ such keys $C_c$. Then $\widetilde A_{R_c, C_c} = \widetilde E_{R_c, C_c} \operatorname{diag}(v_j - t^*)$ with shifted exponents $\tilde q_i = q_i - q_a \ge 0$, $\tilde k_j = k_j - k_a \ge 0$. By Theorem 1, $\|(\widetilde A_{R_c, C_c})^{-1}\|_2 \le \frac{h_c}{\delta_{\mathrm{val}}} L_1(h_c; \delta_q, \delta_k) \le \frac{2 h_c^4 L(h)}{\delta_{\mathrm{val}}} e^{B_c}$.
- **Case (ii):** Some $t^*$ occurs on $\ge h_c$ rows of $I$, and $< h_c$ keys of $I$ have $v_j \ne t^*$. Then at least $n_c - (h_c - 1) \ge h_c$ keys of $I$ have $v_j = t^*$ (as $n_c \ge 2 h_c^2 \ge 2 h_c - 1$). By the global multiplicity bound, at most $h - 1$ rows of $I$ have $t_i = t^*$, so at least $n_c - (h - 1) \ge h_c$ rows of $I$ have $t_i \ne t^*$. Choosing $h_c$ rows $R_c$ with $t_i \ne t^*$ and $h_c$ keys $C_c$ with $v_j = t^*$ gives $\widetilde A_{R_c, C_c} = \operatorname{diag}(t^* - t_i) \widetilde E_{R_c, C_c}$, so again $\|(\widetilde A_{R_c, C_c})^{-1}\|_2 \le \frac{h_c}{\delta_{\mathrm{val}}} L_1(h_c; \delta_q, \delta_k)$.
- **Case (iii):** Every $t$ occurs at most $h_c - 1$ times in $I$ (forcing $h_c \ge 2$). Let $R_1 \subset I$ be a contiguous $h_c$-subset minimizing $\Delta_1 := \max_{i \in R_1} q_i - \min_{i \in R_1} q_i$. Delete from $I$ all rows whose $t_i \in \{t_u : u \in R_1\}$; at most $h_c(h_c - 1)$ rows are deleted, leaving a set $S \subset I$ with $|S| \ge n_c - h_c(h_c - 1) \ge h_c(h_c - 1) + 1$. Every closed interval $[x, x + \Delta_1]$ contains at most $h_c$ points of $I$ (if it contained $h_c + 1$ points $x_1 < \dots < x_{h_c+1}$, then $x_2, \dots, x_{h_c+1}$ would have diameter $< \Delta_1$, contradicting minimality of $\Delta_1$). Greedily picking the smallest remaining point in $S$ and discarding $[x, x + \Delta_1]$ at each step removes at most $h_c$ points per step, so $h_c - 1$ steps discard at most $h_c(h_c - 1)$ points, guaranteeing an $h_c$-subset $R_2 \subset S$ whose consecutive $q$-gaps are strictly greater than $\Delta_1$.

  By construction, $t_i \ne t_\ell$ for all $(i, \ell) \in R_1 \times R_2$, and all $h_c^2$ sums $\tilde q_i + \tilde q_\ell$ are pairwise distinct (if $\tilde q_i + \tilde q_\ell = \tilde q_{i'} + \tilde q_{\ell'}$ with $\ell > \ell'$, then $\tilde q_\ell - \tilde q_{\ell'} > \Delta_1 \ge \tilde q_{i'} - \tilde q_i$, impossible), with pairwise separation $\ge \delta_{q+q} \ge \delta_{\min}$.

  Take $K_0 \subset I$ of size $h_c^2$ (possible since $n_c \ge 2 h_c^2 \ge h_c^2$), and put $B_1 = \widetilde A_{R_1, K_0}$, $B_2 = \widetilde A_{R_2, K_0} \in \mathbb{R}^{h_c \times h_c^2}$. Let $\varepsilon := \max(\sigma_{h_c}(B_1), \sigma_{h_c}(B_2))$. Choose unit vectors $\lambda \in \mathbb{R}^{R_1}$, $\mu \in \mathbb{R}^{R_2}$ with $\|\lambda^T B_1\|_2 \le \varepsilon$ and $\|\mu^T B_2\|_2 \le \varepsilon$. Writing $\delta_{1,j} = (\lambda^T B_1)_j$, $\delta_{2,j} = (\mu^T B_2)_j$, $P_1(k) = \sum_{i \in R_1} \lambda_i e^{\tilde q_i k}$, $P_2(k) = \sum_{\ell \in R_2} \mu_\ell e^{\tilde q_\ell k}$, elimination of $v_j$ on every $j \in K_0$ gives
  $$y_j := \sum_{i \in R_1, \ell \in R_2} \lambda_i \mu_\ell (t_\ell - t_i) e^{(\tilde q_i + \tilde q_\ell) \tilde k_j} = P_2(\tilde k_j) \delta_{1, j} - P_1(\tilde k_j) \delta_{2, j}.$$
  Since $0 \le \tilde q_i \tilde k_j \le B_c$, Cauchy–Schwarz gives $|P_1(\tilde k_j)|, |P_2(\tilde k_j)| \le \sqrt{h_c} e^{B_c}$, hence
  $$\|y\|_1 \le \sqrt{h_c} e^{B_c} (\|\delta_1\|_1 + \|\delta_2\|_1) \le 2 h_c^{3/2} e^{B_c} \varepsilon.$$
  Let $\widetilde E^{(2)}$ be the $h_c^2 \times h_c^2$ pure exponential matrix with sorted nonnegative exponents $\{\tilde q_i + \tilde q_\ell\}$ and keys $\{\tilde k_j : j \in K_0\}$, and let $w_{i,\ell} = \lambda_i \mu_\ell (t_\ell - t_i)$. By Theorem 1, $\|(\widetilde E^{(2)})^{-1}\|_{\max} \le L_1(h_c^2; \delta_{\min}, \delta_k) \le L(h)$, so
  $$\frac{\delta_{\mathrm{val}}}{h_c} \le \|w\|_\infty = \|y^T (\widetilde E^{(2)})^{-1}\|_\infty \le \|y\|_1 \|(\widetilde E^{(2)})^{-1}\|_{\max} \le 2 h_c^{3/2} e^{B_c} L(h) \, \varepsilon.$$
  Thus $\max(\sigma_{h_c}(B_1), \sigma_{h_c}(B_2)) \ge \frac{\delta_{\mathrm{val}}}{2 h_c^{5/2} e^{B_c} L(h)}$. Applying Lemma 2.1 to the better block $B_b$ ($r = h_c, m = h_c^2$) yields $C_c \subset K_0$ of size $h_c$ with
  $$\|(\widetilde A_{R_b, C_c})^{-1}\|_2 \le \frac{h_c^{3/2}}{\sigma_{h_c}(B_b)} \le \frac{2 h_c^4 e^{B_c} L(h)}{\delta_{\mathrm{val}}}. \quad \square$$

#### Step 3: Greedy Partition and Mod-3 Cauchy–Schwarz Gap Amplification
Set the single threshold
$$T := 2 \ln\!\left(\frac{4 h^5 V L(h)}{\delta_{\mathrm{val}}}\right) > 0.$$
Partition $\{1, \dots, M\}$ greedily from left to right into contiguous blocks $I_1 = [a_1, b_1], \dots, I_s = [a_s, b_s]$: put $a_1 = 1$; given $a_c \le M$, let $b_c$ be the largest index $\le M$ with $(q_{b_c} - q_{a_c})(k_{b_c} - k_{a_c}) \le T$, and if $b_c < M$ set $a_{c+1} = b_c + 1$.

Then every block satisfies $B_c = (q_{b_c} - q_{a_c})(k_{b_c} - k_{a_c}) \le T$, and for every $1 \le c \le s - 1$, maximality of $b_c$ gives
$$d_c e_c := (q_{a_{c+1}} - q_{a_c})(k_{a_{c+1}} - k_{a_c}) > T.$$
Partition $\{I_1, \dots, I_s\}$ into the three residue classes $\mathcal{C}_m = \{I_c : c \equiv m \pmod 3\}$ ($m \in \{0, 1, 2\}$), and choose $m^*$ maximizing $N' := \sum_{I_c \in \mathcal{C}_{m^*}} |I_c| \ge M / 3 = 11 h^2$.

**Gap amplification:** For any two consecutive blocks $I_c, I_{c+3} \in \mathcal{C}_{m^*}$, since $b_c < a_{c+1} < a_{c+2} < a_{c+3}$, Cauchy–Schwarz yields
$$(q_{a_{c+3}} - q_{b_c})(k_{a_{c+3}} - k_{b_c}) > (d_{c+1} + d_{c+2})(e_{c+1} + e_{c+2}) \ge \bigl(\sqrt{d_{c+1} e_{c+1}} + \sqrt{d_{c+2} e_{c+2}}\bigr)^2 > 4 T.$$

#### Step 4: Small-Block Super-Windows vs. Large-Block Allocation
Split $\mathcal{C}_{m^*}$ into small blocks $S_{\mathrm{small}} = \{I_c \in \mathcal{C}_{m^*} : |I_c| < 2 h\}$ (total size $N_{\mathrm{small}}$) and large blocks $S_{\mathrm{large}} = \{I_c \in \mathcal{C}_{m^*} : |I_c| \ge 2 h\}$ (total size $N_{\mathrm{large}}$). Since $N_{\mathrm{small}} + N_{\mathrm{large}} \ge 11 h^2$, at least one of the following holds:

- **Case 1 ($N_{\mathrm{small}} \ge 3 h^2$):** Group consecutive blocks of $S_{\mathrm{small}}$ in order into disjoint contiguous super-windows $W_1 < W_2 < \dots$, closing each super-window as soon as its index count reaches $\ge h$. Because every block in $S_{\mathrm{small}}$ has size $\le 2 h - 1$, each closed super-window has size in $[h, 3 h - 2]$. If fewer than $h$ super-windows closed, the total count would be at most $(h - 1)(3 h - 2) + (h - 1) = 3 h^2 - 4 h + 1 < 3 h^2$, contradiction. Take the first $h$ super-windows $W_1 < \dots < W_h$. Each $W_u$ contains $\ge h$ rows, hence at least two distinct values of $t_i$ (by the global multiplicity bound). Pick any $j_u \in W_u$ and any $i_u \in W_u$ with $t_{i_u} \ne v_{j_u}$, forming $1 \times 1$ blocks $R_u = \{i_u\}, C_u = \{j_u\}$ with endpoints $q_u^- = q_u^+ = q_{i_u}$, $k_u^- = k_u^+ = k_{j_u}$ (diameter $B_u = 0$), and $\|\widetilde A_u^{-1}\|_2 = |v_{j_u} - t_{i_u}|^{-1} \le \delta_{\mathrm{val}}^{-1}$. Between $W_u$ and $W_{u+1}$, the gap is at least the gap between two distinct blocks of $\mathcal{C}_{m^*}$, hence $> 4 T$.

- **Case 2 ($N_{\mathrm{large}} > 8 h^2$):** For each $I_c \in S_{\mathrm{large}}$ ($n_c = |I_c| \ge 2 h$), set $h_c := \min\bigl(h, \lfloor \sqrt{n_c / 2} \rfloor\bigr) \ge 1$. If some $h_c = h$, then $\sum h_c \ge h$. Otherwise $h_c + 1 > \sqrt{n_c / 2}$, so $n_c < 2(h_c + 1)^2 \le 8 h_c^2$, and summing gives
  $$8 h^2 < \sum_{I_c \in S_{\mathrm{large}}} n_c < 8 \sum_{I_c \in S_{\mathrm{large}}} h_c^2 \le 8 \left(\sum_{I_c \in S_{\mathrm{large}}} h_c\right)^2 \implies \sum_{I_c \in S_{\mathrm{large}}} h_c > h.$$
  Choose integers $0 \le \tilde h_c \le h_c$ summing to $h$ and discard blocks with $\tilde h_c = 0$. For each kept block $I_c = [a_c, b_c]$, we have $n_c \ge 2 h_c^2 \ge 2 \tilde h_c^2$ and $n_c \ge 2 h > h + \tilde h_c - 1$, so Lemma 2.2 extracts $R_c, C_c \subset I_c$ of size $\tilde h_c$ with $\|(\widetilde A_{R_c, C_c})^{-1}\|_2 \le \frac{2 h^4 L(h)}{\delta_{\mathrm{val}}} e^T$, block endpoints $q_c^- = q_{a_c}, q_c^+ = q_{b_c}, k_c^- = k_{a_c}, k_c^+ = k_{b_c}$, diameter $B_c \le T$, and consecutive inter-block gaps $(q_{c+1}^- - q_c^+)(k_{c+1}^- - k_c^+) > 4 T$.

#### Step 5: Symmetric Block-Legendre Potential and Neumann Contraction
Relabel the kept blocks from Step 4 as $1, \dots, p$ with chosen row/column sets $R = R_1 \cup \dots \cup R_p$ and $C = C_1 \cup \dots \cup C_p$ ($|R| = |C| = h$), block endpoints $q_c^- \le q_c^+$, $k_c^- \le k_c^+$, intra-block diameters $B_c = (q_c^+ - q_c^-)(k_c^+ - k_c^-) \le T$, and inter-block gaps $g_c^{(q)} g_c^{(k)} := (q_{c+1}^- - q_c^+)(k_{c+1}^- - k_c^+) > 4 T$.

Define the symmetric block-Legendre potential $(U_c, W_c)_{c=1}^p$ by $U_1 := 0$, $W_1 := q_1^- k_1^-$, and for $c = 1, \dots, p - 1$:
$$U_{c+1} - U_c := (q_c^+ - q_c^-) k_c^- + \tfrac{1}{2} B_c + (q_{c+1}^- - q_c^+) \frac{k_c^+ + k_{c+1}^-}{2},$$
$$W_{c+1} - W_c := q_c^- (k_c^+ - k_c^-) + \tfrac{1}{2} B_c + \frac{q_c^+ + q_{c+1}^-}{2} (k_{c+1}^- - k_c^+).$$
For $r \in R_c$ and $j \in C_{c'}$, set $u_r := U_c + (q_r - q_c^-) k_c^-$ and $w_j := W_{c'} + q_{c'}^- (k_j - k_{c'}^-)$, and form diagonal matrices $D_u = \operatorname{diag}(e^{u_r})$, $D_w = \operatorname{diag}(e^{w_j})$.

**Lemma 2.3 (Properties of $\widehat A := D_u^{-1} A_{R, C} D_w^{-1}$).**
1. $u_r \ge 0$ and $w_j \ge 0$ for all $r, j$ (so $D_u \ge I, D_w \ge I$).
2. $U_c + W_c = q_c^- k_c^-$ for every $c$; hence on every diagonal block ($c' = c$), $q_r k_j - u_r - w_j = (q_r - q_c^-)(k_j - k_c^-)$, so $\widehat A_{R_c, C_c} = \widetilde A_{R_c, C_c}$.
3. On every off-diagonal block ($c \ne c'$),
   $$u_r + w_j - q_r k_j \ge \frac{1}{2} g_{\min(c, c')}^{(q)} g_{\min(c, c')}^{(k)} - \frac{1}{2} B_{\min(c, c')} > \frac{3}{2} T.$$

*Proof.* (1) Every term in $U_1, W_1, U_{c+1} - U_c, W_{c+1} - W_c$ and in $u_r - U_c, w_j - W_{c'}$ is nonnegative because $0 < q_1^- \le q_1^+ < q_2^- \le \dots$ and $0 \le k_1^- \le k_1^+ < k_2^- \le \dots$.
(2) By induction on $c$: $(U_{c+1} - U_c) + (W_{c+1} - W_c) = (q_c^+ k_c^+ - q_c^- k_c^-) + (q_{c+1}^- k_{c+1}^- - q_c^+ k_c^+) = q_{c+1}^- k_{c+1}^- - q_c^- k_c^-$. For $r \in R_c, j \in C_c$, $q_r k_j - u_r - w_j = q_r k_j - q_c^- k_c^- - (q_r - q_c^-)k_c^- - q_c^-(k_j - k_c^-) = (q_r - q_c^-)(k_j - k_c^-)$.
(3) For $c < c'$, write $k_j - k_c^- = \sum_{m=c}^{c'-1}[(k_m^+ - k_m^-) + (k_{m+1}^- - k_m^+)] + (k_j - k_{c'}^-)$ and substitute $U_c + W_c = q_c^- k_c^-$ and $W_{c'} - W_c = \sum_{m=c}^{c'-1}(W_{m+1} - W_m)$:
$$u_r + w_j - q_r k_j = \sum_{m=c}^{c'-1} \left[(q_m^- - q_r)(k_m^+ - k_m^-) + \tfrac{1}{2} B_m + \left(\frac{q_m^+ + q_{m+1}^-}{2} - q_r\right)(k_{m+1}^- - k_m^+)\right] + (q_{c'}^- - q_r)(k_j - k_{c'}^-).$$
For $m = c$, since $q_c^- \le q_r \le q_c^+$, $(q_c^- - q_r)(k_c^+ - k_c^-) \ge -B_c$ and $\frac{q_c^+ + q_{c+1}^-}{2} - q_r \ge \frac{1}{2} g_c^{(q)}$, so the $m = c$ term is at least $\frac{1}{2} g_c^{(q)} g_c^{(k)} - \frac{1}{2} B_c$. Every term with $m > c$ and the boundary term $(q_{c'}^- - q_r)(k_j - k_{c'}^-)$ are nonnegative since $q_m^- > q_c^+ \ge q_r$. The case $c > c'$ is identical by swapping $(q, U, r) \leftrightarrow (k, W, j)$. Since $g_m^{(q)} g_m^{(k)} > 4 T$ and $B_m \le T$, the right-hand side exceeds $\frac{1}{2}(4T - T) = \frac{3}{2} T$. $\square$

*Completion of Theorem 2.* Split $\widehat A = \widehat A_{\mathrm{diag}} + \widehat A_{\mathrm{off}}$ into its block-diagonal and off-diagonal parts. By Step 4 and Lemma 2.3(2),
$$\|\widehat A_{\mathrm{diag}}^{-1}\|_2 = \max_{1 \le c \le p} \|\widetilde A_{R_c, C_c}^{-1}\|_2 \le \frac{2 h^4 L(h)}{\delta_{\mathrm{val}}} e^T.$$
By Lemma 2.3(3), every entry of $\widehat A_{\mathrm{off}}$ has magnitude at most $V e^{-\frac{3}{2} T}$, so $\|\widehat A_{\mathrm{off}}\|_2 \le \|\widehat A_{\mathrm{off}}\|_F \le h V e^{-\frac{3}{2} T}$. By the choice of $T = 2 \ln\bigl(4 h^5 V L(h) / \delta_{\mathrm{val}}\bigr)$,
$$\|\widehat A_{\mathrm{diag}}^{-1} \widehat A_{\mathrm{off}}\|_2 \le \frac{2 h^5 V L(h)}{\delta_{\mathrm{val}}} e^{-\frac{1}{2} T} = \frac{1}{2}.$$
By the Neumann series, $\widehat A = \widehat A_{\mathrm{diag}}(I + \widehat A_{\mathrm{diag}}^{-1} \widehat A_{\mathrm{off}})$ is invertible and
$$\|\widehat A^{-1}\|_2 \le 2 \|\widehat A_{\mathrm{diag}}^{-1}\|_2 \le \frac{4 h^4 L(h)}{\delta_{\mathrm{val}}} e^T = \frac{64 h^{14} V^2 L(h)^3}{\delta_{\mathrm{val}}^3}.$$
Finally, since $D_u, D_w \ge I$,
$$\|A_{R, C}^{-1}\|_2 = \|D_w^{-1} \widehat A^{-1} D_u^{-1}\|_2 \le \|\widehat A^{-1}\|_2 \le \frac{64 h^{14} V^2 L(h)^3}{\delta_{\mathrm{val}}^3}. \quad \square$$

---

## 4. Verification and Test Suite

All theorems, identities, constructive branches, and counterexamples are verified in arbitrary-precision `Decimal` arithmetic (`prec=110`, `Emax=10^9`) by [verify_large_scalar.py](verify_large_scalar.py), with full output recorded in [tests.txt](tests.txt):
- **Part 1 (15 instances, $h \in \{2,\dots,6\}$, logits up to $2 \times 10^6$):** Verified $R_h \in [L_1^{-1}, 1]$, Lemma 1.2's exact $\Delta_{i,j}$ formula, and $|(E^{-1})_{ji}| \le e^{-\Delta_{ij}} / R_h \le L_1(h)$ across tiny-gap, large-shift clustered, tropical, multi-scale, zero-origin, and random instances, plus CE-1a and CE-1b.
- **Part 2 (10 adversarial instances + CE-2):** Verified the complete constructive algorithm on huge-shift bounded logits ($q_i k_j \sim 10^6$), adversarial zero-diagonal tropical clusters of size $h-1$ (`case1_small_windows`), forced multi-block `case2_large_blocks` (`block_h=[2, 1]` exercising local Cases (i), (ii), and (iii)), dual reciprocal multi-scale inputs, planted near-null $R_1$ forcing $R_2$ selection, sharp global pure-row/col boundary recovery, and the degenerate rank-$(h-1)$ exception.
