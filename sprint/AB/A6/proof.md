# Exact Weighted Disjointness $P = Z \cdot \mathrm{DISJ}_n$ at Unbounded Rank and Dynamic Range

This note attacks the exact-cancellation gap for two-layer attention with rounded exact first-layer means when $P = Z \cdot \mathrm{DISJ}_n$ holds **exactly** on $\{0,1\}^n \times \{0,1\}^n$, while $Z$ has **unbounded rank** (up to full rank $2^n$), **arbitrarily large dynamic range**, and **non-algebraic** real weights.

We establish four genuinely new theorems—three unconditional and one conditional on `PlaneData` (the OpenAI planar spectral prices, used in the local [degree argument](../../Geometry/Certificate.lean))—along with formal barriers proving why naive dual weighting, unstructured LP rescaling, and unconditional 2-scale proofs fail, plus exact counterexamples showing every remaining hypothesis is sharp. All identities, bounds, reductions, barriers, and counterexamples are audited with exact rational arithmetic in `sprint/AB/A6/verify.py` (results in `sprint/AB/A6/tests.txt`).

---

## 1. Model, Primitives, and Why Existing Methods Fail

Let $X = Y = \{0,1\}^n$, $T = 2^n$, and $\mathrm{DISJ}_n(x,y) = 1[x \cap y = \varnothing] = \prod_{i=1}^n (1 - x_i y_i)$.

- **Row states.** There are $N = O(n)$ rows with states $R_1, \dots, R_N : X \times Y \to \Sigma$. Each $R_j(x,y)$ is a function of a receiver bit/symbol (taking at most $|\mathcal{S}| \le 2$ values, each indicator a rectangle $L_s(x) \wedge R_s(y)$) and $r$ monotonically rounded first-layer exact means
  $$q_{j,\ell}\!\left(\frac{A_{j,\ell}(x) + B_{j,\ell}(y)}{C_{j,\ell}(x) + D_{j,\ell}(y)}\right) \in U, \qquad |U| \le 2^p, \qquad C_{j,\ell}(x) + D_{j,\ell}(y) > 0,$$
  with arbitrary embeddings $A_{j,\ell}, C_{j,\ell} : X \to \mathbb{R}$ and $B_{j,\ell}, D_{j,\ell} : Y \to \mathbb{R}$. Thus $|\Sigma| \le 2 \cdot 2^{pr}$.
- **Pair-state indicators.** For any row pair $(a,b)$ and state pair $(\sigma, \tau) \in \Sigma^2$, let
  $$E_\alpha := \{(x,y) \in X \times Y : R_a(x,y) = \sigma \wedge R_b(x,y) = \tau\}, \qquad I_\alpha := 1_{E_\alpha}.$$
  In the **general case** ($m \le N^2$ row pairs), there are $M \le m |\Sigma|^2 \le 4 N^2 2^{2pr}$ table entries; in the **physical case** (fixed receiver row $a = \mathrm{recv}$, $b = j \in [N]$), $m = N$ and $M \le 4 N \cdot 2^{2pr}$.
- **Blocky/`Factors` and $\gamma_2$ bounds.** By `sprint/Geometry/Comparison.lean` (`Read.cell`) and `sprint/Geometry/Records.lean` (`RowRead.cell`, `read_cost`):
  - Every monotone threshold $1[q(\mathrm{val}) \ge t]$ has the `no_checkerboard` (nested/staircase) property, hence is a sum of at most $n+1$ blocky matrices $1[f(x)=g(y) \wedge P(x) \wedge Q(y)]$.
  - Every blocky matrix has `Factors` degree $(1,1)$ and factorization norm $\gamma_2 \le 1$ (via $u_x = 1[P(x)] e_{f(x)}$, $v_y = 1[Q(y)] e_{g(y)}$).
  - Each mean-cell $1[q(\mathrm{val}) = t]$ is a difference of two nested relations, so it has `Factors` degree $\le (2(n+1), 2(n+1))$ and $\gamma_2 \le 2(n+1)$.
  - By Hadamard submultiplicativity of both `Factors` and $\gamma_2$, every pair-state indicator satisfies
    $$\gamma_2(I_\alpha) \le (2(n+1))^{2r}, \qquad \mathrm{Factors}\big(I_\alpha,\ (2(n+1))^{2r},\ (2(n+1))^{2r}\big),$$
    and any sum $M_{\mathrm{tab}} = \sum_{\alpha=1}^M c_\alpha I_\alpha$ satisfies $\mathrm{Factors}(M_{\mathrm{tab}}, D, D)$ with
    $$D := B^2 = \left(2N \cdot (2^{p+1}(n+1))^r\right)^2 = 4N^2 (2^{p+1}(n+1))^{2r}, \qquad \log_2 D = O\big(r(p + \log n) + \log N\big).$$
- **Target equation.** We are given
  $$Z(x,y) = \sum_{\alpha=1}^M w_\alpha I_\alpha(x,y) > 0, \qquad P(x,y) = \sum_{\alpha=1}^M f_\alpha I_\alpha(x,y), \qquad P = Z \cdot \mathrm{DISJ}_n \quad \text{EXACTLY on } X \times Y,$$
  with every $w_\alpha > 0$. In the **physical case**, $Z = \sum_{j=1}^N w_j(R_{\mathrm{recv}}, R_j)$ and $P = \sum_{j=1}^N w_j(R_{\mathrm{recv}}, R_j) v_j(R_{\mathrm{recv}}, R_j)$ with $|v_j| \le V = \mathrm{poly}(n)$ and $w_j = e^{s_j} > 0$ (arbitrary real logits $s_j$).
- **Weighted disjointness test (`zeros.md` eq. (3)).** Let $U = \frac{1}{3}\bigl(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\bigr)$, marginal $\mu = (2/3, 1/3)$, and $W = \frac{1}{6}\bigl(\begin{smallmatrix}2&2\\2&-1\end{smallmatrix}\bigr)$. Then $W$ agrees with $U$ on $\mathrm{DISJ}_1$, $D^{-1} W D^{-1}$ has eigenvalues $\pm\sqrt{3}/2$ ($D = \mathrm{diag}(\sqrt{\mu})$), and for every matrix $F$ supported on $\mathrm{DISJ}_n = 1$:
  $$\big|\mathbb{E}_{U^{\otimes n}}[F]\big| = \big|\langle W^{\otimes n}, F \rangle\big| \le \left(\frac{\sqrt{3}}{2}\right)^n \gamma_2(F). \tag{1}$$
  Note $\log_2(2/\sqrt{3}) = 1 - \frac{1}{2}\log_2 3 \approx 0.20752$.

**Why prior methods fail.**
1. *Bounded $\gamma_2$ (`zeros.md`)* fails when $\max_\alpha w_\alpha / \mathbb{E}_{U^{\otimes n}}[Z] \gg (2/\sqrt{3})^n$ (arbitrarily large dynamic range).
2. *Low rank (`Fiber.lean`)* fails because even a single $r=1, p=1$ rounded mean $1[\pi(x) \le \pi(y)]$ gives a strictly positive $Z$ of **full rank $2^n$** on $\mathrm{DISJ}_n$ (and for scrambled $\pi$, full rank on every coordinate subcube; verified in `Test 2`).
3. *Algebraic coefficients (`zeros.md`)* fails for arbitrary real weights $w_\alpha > 0$ (e.g., rational weights with huge ratios, or non-algebraic weights with accidental linear cancellations).
4. *Signed profiles (`signed_profiles.md`)* require a small rectangle partition (ordinary communication protocol), which fails for real-comparison staircases ($1[x \le y]$ has deterministic communication complexity $\Omega(n)$).
5. *Intermediate-scale normalization (`normalization.md`)* requires both a bounded number of dyadic weight tiers $L = O(\log(\text{dynamic range}))$ and decision stability $\eta > 0$.

---

## 2. Part I: Zero-Preserving Rescalings (Unconditional)

A **zero-preserving rescaling** replaces $(w_\alpha, f_\alpha)$ by $(\tilde{w}_\alpha, \tilde{f}_\alpha)$ preserving $\tilde{P} = \tilde{Z} \cdot \mathrm{DISJ}_n$ while collapsing the dynamic range of $\tilde{Z}$ and $\tilde{P}$.

### Theorem 1 (Nonnegative-Value Collapse, Unconditional)
In the physical case $Z = \sum_{j=1}^N w_j(R_{\mathrm{recv}}, R_j)$ and $P = \sum_{j=1}^N w_j(R_{\mathrm{recv}}, R_j) v_j(R_{\mathrm{recv}}, R_j)$ with $w_j > 0$ arbitrary and **$v_j \ge 0$** (no upper bound $V$ required), if $P = Z \cdot \mathrm{DISJ}_n$ exactly, then unconditionally:
$$r\big(p + \log_2(2n+2)\big) + \log_2(2N) = \Omega(n).$$

**Proof.**
For any $(x,y)$ with $\mathrm{DISJ}_n(x,y) = 0$, $0 = P(x,y) = \sum_{j=1}^N w_j(x,y) v_j(x,y)$. Because every $w_j > 0$ and every $v_j \ge 0$, every summand must vanish: $v_j(R_{\mathrm{recv}}(x,y), R_j(x,y)) = 0$ for all $j \in [N]$. Conversely, when $\mathrm{DISJ}_n(x,y) = 1$, $P(x,y) = Z(x,y) > 0$, so at least one $j \in [N]$ satisfies $v_j(R_{\mathrm{recv}}(x,y), R_j(x,y)) > 0$.

Apply the zero-preserving rescaling $w_j \mapsto 1$, $v_j \mapsto 1[v_j > 0]$ by defining
$$\tilde{P}(x,y) := \sum_{j=1}^N 1\!\big[v_j(R_{\mathrm{recv}}(x,y), R_j(x,y)) > 0\big] = \sum_{\alpha : v_\alpha > 0} I_\alpha(x,y).$$
Then $\tilde{P}$ is supported on $\mathrm{DISJ}_n = 1$, satisfies $\tilde{P}(x,y) \ge 1$ on all of $\mathrm{DISJ}_n = 1$ (so $\mathbb{E}_{U^{\otimes n}}[\tilde{P}] \ge 1$), and has
$$\gamma_2(\tilde{P}) \le M (2n+2)^{2r} \le 4N \cdot 2^{2pr} (2n+2)^{2r}.$$
Applying (1) gives $1 \le (\sqrt{3}/2)^n \cdot 4N \cdot 2^{2pr}(2n+2)^{2r}$; taking $\log_2$ completes the proof. $\square$

*(Remark: The opposite one-sided bound $v_j \le 1$ forces $v_j = 1$ on $\mathrm{DISJ}_n = 1$ and $\sum_j 1[v_j < 1] \ge 1$ on $\mathrm{DISJ}_n = 0$, which reverses the support polarity and cannot directly feed into (1).)*

---

### Theorem 2 ($\mathbb{K}$-Linear Scale Collapse without Algebraicity, Unconditional)
In the physical case ($Z = \sum_{\alpha=1}^M w_\alpha I_\alpha$, $P = \sum_{\alpha=1}^M w_\alpha v_\alpha I_\alpha$, $w_\alpha > 0$, $|v_\alpha| \le V$, $P = Z \cdot \mathrm{DISJ}_n$ exactly), let $\mathbb{K} := \mathbb{Q}(\{v_\alpha : \alpha \in [M]\}) \subseteq \mathbb{R}$ be the subfield generated by the values. Suppose the weights admit a decomposition
$$w_\alpha = q_\alpha \cdot \beta_{t(\alpha)}, \qquad q_\alpha \in \mathbb{K}_{>0}, \quad \frac{\max_\alpha q_\alpha}{\min_\alpha q_\alpha} \le \Lambda,$$
where $\beta_1, \dots, \beta_d \in \mathbb{R}_{>0}$ are **$\mathbb{K}$-linearly independent** (with completely arbitrary dynamic range $\max_t \beta_t / \min_t \beta_t$ and no algebraicity assumption on $\beta_t$ or $v_\alpha$). Then unconditionally:
$$2r\big(p + \log_2(2n+2)\big) + \log_2(4N \Lambda V) \ge n \log_2\!\left(\frac{2}{\sqrt{3}}\right).$$

**Proof.**
Let $W_{\mathbb{K}} := \mathrm{span}_{\mathbb{K}}\{\beta_1, \dots, \beta_d\} \subseteq \mathbb{R}$. Because $\beta_1, \dots, \beta_d$ are linearly independent over $\mathbb{K}$, there is a well-defined $\mathbb{K}$-linear map $\phi : W_{\mathbb{K}} \to \mathbb{R}$ given by $\phi(\beta_t) = 1$ for every $t = 1, \dots, d$. Set $\tilde{w}_\alpha := \phi(w_\alpha) = q_\alpha > 0$, $\tilde{Z} := \sum_\alpha \tilde{w}_\alpha I_\alpha$, and $\tilde{P} := \sum_\alpha \tilde{w}_\alpha v_\alpha I_\alpha$. Since $v_\alpha \in \mathbb{K}$ and $I_\alpha(x,y), \mathrm{DISJ}_n(x,y) \in \{0,1\} \subseteq \mathbb{K}$, $\mathbb{K}$-linearity gives for every $(x,y) \in X \times Y$:
$$\tilde{P}(x,y) = \phi\!\left(\sum_\alpha w_\alpha v_\alpha I_\alpha(x,y)\right) = \phi\big(P(x,y)\big) = \phi\big(Z(x,y)\big)\mathrm{DISJ}_n(x,y) = \tilde{Z}(x,y)\mathrm{DISJ}_n(x,y).$$
Now let $q_{\min} = \min_\alpha q_\alpha > 0$ and $q_{\max} = \max_\alpha q_\alpha \le \Lambda q_{\min}$. On every $(x,y)$ with $\mathrm{DISJ}_n(x,y) = 1$, at least one weight fires, so $\tilde{Z}(x,y) \ge q_{\min}$ and $\mathbb{E}_{U^{\otimes n}}[\tilde{P}] = \mathbb{E}_{U^{\otimes n}}[\tilde{Z}] \ge q_{\min}$. Meanwhile, $\gamma_2(\tilde{P}) \le M \cdot q_{\max} V (2n+2)^{2r}$. Applying (1) and cancelling $q_{\min}$ yields
$$1 \le \left(\frac{\sqrt{3}}{2}\right)^n \Lambda V \cdot 4N \cdot 2^{2pr}(2n+2)^{2r}. \qquad \square$$

**Corollary (Generic Real Logits).** Fix any real values $v_\alpha$ with $|v_\alpha| \le V$. Outside the measure-zero union of proper $\mathbb{K}$-linear hyperplanes in $(e^{s_\alpha})_{\alpha \in [M]}$ (where the distinct scale classes $\beta_t$ fail to be $\mathbb{K}$-linearly independent), $P = Z \cdot \mathrm{DISJ}_n$ forces $r(p + \log n) + \log V = \Omega(n)$ unconditionally, regardless of dynamic range or rank. Theorem 2 strictly generalizes the Lindemann–Weierstrass method of `zeros.md` (which is the special case where $\beta_t = e^{s_t}$ with algebraic $s_t$ and rational-grid $v_\alpha$).

### Honest Audit: Why Unstructured LP-Vertex Rescaling Fails at $M \ge n$
Without structure on $(w, f)$, one can treat $(w_\alpha, f_\alpha) \in \mathbb{R}^{2M}$ as unknowns in the homogeneous linear system $P(x,y) = Z(x,y)\mathrm{DISJ}_n(x,y)$ together with $w_\alpha \ge 1$ (valid by homogeneity after scaling by $1/\min w^*$). Splitting $f = f^+ - f^-$ with $f^\pm \ge 0$ produces a nonempty pointed polyhedron defined by a $\{-1,0,1\}$ constraint matrix with at most $2m$ nonzeros per row. By Cramer's rule and Hadamard's inequality, every extreme point $(\tilde{w}, \tilde{f})$ satisfies $\tilde{w}_\alpha \ge 1$ and $|\tilde{f}_\alpha| \le (2m)^{2M}$, yielding $\log_2 \gamma_2(\tilde{P}) = O(M \log m)$. Because $M = m |\Sigma|^2 \ge N = \Theta(n)$ already, $M \log m = \Omega(n \log n) \gg n$ is vacuous for $r(p + \log n) = n^{\Omega(1)}$ (it only yields a bound in the sublinear-table regime $m |\Sigma|^2 = o(n/\log n)$). Overcoming $M \ge n$ requires either structured rescaling (Theorems 1–2), thresholding/deletion (Theorem 3), or spectral prices (Theorem 4).

---

## 3. Part II: Thresholded Heavy-Weight Deletion & Exact Annihilation (Unconditional)

In the physical case $Z = \sum_{j=1}^N w_j(x,y)$ and $P = \sum_{j=1}^N w_j(x,y) v_j(x,y)$ ($w_j > 0$, $|v_j| \le V$), define for every $(x,y) \in X \times Y$ and every threshold $\tau > 0$:
$$W_{\max}(x,y) := \max_{j \in [N]} w_j(x,y), \qquad C_\tau(x,y) := \big|\{j \in [N] : w_j(x,y) > \tau\}\big| \in \{0, 1, \dots, N\},$$
$$H_\tau := \{(x,y) \in X \times Y : C_\tau(x,y) \ge 1\}, \qquad P_{\le \tau}(x,y) := \sum_{j=1}^N w_j(x,y) v_j(x,y)\,1[w_j(x,y) \le \tau].$$
For any subset $H \subseteq X \times Y$, define its **$\mu^{\otimes n}$-vertex-cover measure**
$$\mathrm{vc}_\mu(H) := \min\big\{\mu^{\otimes n}(X') + \mu^{\otimes n}(Y') : X' \subseteq X,\ Y' \subseteq Y,\ H \subseteq (X' \times Y) \cup (X \times Y')\big\}.$$

### Lemma 3.1 (Automatic Quantile Scale — Zero Assumptions)
For every physical instance with $M$ table entries and every $\varepsilon \ge 0$:
1. There exists a table weight $\tau \in \{w_\alpha : \alpha \in [M]\}$ such that $U^{\otimes n}(W_{\max} = \tau) \ge 1/M$.
2. More generally, there exists $\tau \in \{w_\alpha\}$ such that simultaneously
   $$U^{\otimes n}(W_{\max} = \tau) \ge \frac{2^{-\varepsilon n}}{M} \qquad \text{and} \qquad U^{\otimes n}(W_{\max} > \tau) < 2^{-\varepsilon n}.$$

**Proof.**
Let $v_1 > v_2 > \dots > v_K > 0$ ($K \le M$) be the distinct table weights, and set $p_k := U^{\otimes n}(W_{\max} \ge v_k)$ with $p_0 = 0$ and $p_K = 1$. Let $k^* \in \{1, \dots, K\}$ be the least index with $p_{k^*} \ge 2^{-\varepsilon n}$. Then $\sum_{k=1}^{k^*} (p_k - p_{k-1}) = p_{k^*} \ge 2^{-\varepsilon n}$, so by pigeonhole some $k \le k^*$ has $U^{\otimes n}(W_{\max} = v_k) = p_k - p_{k-1} \ge 2^{-\varepsilon n}/k^* \ge 2^{-\varepsilon n}/M$, while by minimality of $k^*$ we have $U^{\otimes n}(W_{\max} > v_k) = p_{k-1} < 2^{-\varepsilon n}$. Part (1) is $\varepsilon = 0$. $\square$

### Theorem 3 (Unified Rectangle Deletion + Exact Heavy-Count Annihilation, Unconditional)
Let $P = Z \cdot \mathrm{DISJ}_n$ exactly in the physical case ($w_j > 0$, $|v_j| \le V$, arbitrary dynamic range, arbitrary rank, arbitrary real weights). Fix any threshold $\tau > 0$ and any rectangle $A \times B \subseteq X \times Y$. Let
$$S := \{C_\tau(x,y) : (x,y) \in A \times B,\ C_\tau(x,y) > 0\} \subseteq \{1, \dots, N\}, \qquad s := |S|.$$
Then:
$$U^{\otimes n}\!\big((A \times B) \cap \{W_{\max} = \tau\}\big) \le \left(\frac{\sqrt{3}}{2}\right)^n \cdot V \cdot 2^s \cdot \big(M (2n+2)^{2r}\big)^{s+1}. \tag{2}$$
In particular, since $U^{\otimes n}((A \times B)^c) \le \mu^{\otimes n}(A^c) + \mu^{\otimes n}(B^c)$, whenever $U^{\otimes n}(W_{\max} = \tau) - \mu^{\otimes n}(A^c) - \mu^{\otimes n}(B^c) \ge 2^{-\alpha n}$ with $\alpha < \log_2(2/\sqrt{3}) \approx 0.20752$, we obtain unconditionally:
$$(s + 1)\big(2r(p + \log_2(2n+2)) + \log_2(4N) + 1\big) + \log_2 V \ge \big(\log_2(2/\sqrt{3}) - \alpha\big) n. \tag{3}$$

**Proof.**
Define the annihilating polynomial $g(t) := \prod_{m \in S} (1 - t/m)$ (empty product $g \equiv 1$ if $s = 0$) and the matrix
$$Q(x,y) := P_{\le \tau}(x,y) \cdot 1_{A \times B}(x,y) \cdot g(C_\tau(x,y)).$$
We verify the exact pointwise identity
$$Q(x,y) = Z(x,y) \cdot 1_{A \times B}(x,y) \cdot 1_{C_\tau(x,y) = 0} \cdot \mathrm{DISJ}_n(x,y) \qquad \forall (x,y) \in X \times Y. \tag{4}$$
Indeed:
- If $(x,y) \notin A \times B$, both sides are $0$.
- If $(x,y) \in A \times B$ and $C_\tau(x,y) > 0$, then $C_\tau(x,y) \in S$, so $g(C_\tau(x,y)) = 0$ and both sides are $0$.
- If $(x,y) \in A \times B$ and $C_\tau(x,y) = 0$, then $g(0) = 1$ and no row has $w_j(x,y) > \tau$, so $P_{\le \tau}(x,y) = P(x,y) = Z(x,y) \cdot \mathrm{DISJ}_n(x,y)$.

Hence $Q$ is **exactly supported on $\mathrm{DISJ}_n = 1$**. On $(A \times B) \cap \{W_{\max} = \tau\}$, we have $C_\tau = 0$ and $Z \ge W_{\max} = \tau$, while $Z \cdot 1_{A \times B} \cdot 1_{C_\tau = 0} \ge 0$ everywhere. Therefore
$$\mathbb{E}_{U^{\otimes n}}[Q] \ge \tau \cdot U^{\otimes n}\!\big((A \times B) \cap \{W_{\max} = \tau\}\big).$$
Next, bound $\gamma_2(Q)$:
- $\gamma_2(1_{A \times B}) = 1$.
- $P_{\le \tau} = \sum_{\alpha : w_\alpha \le \tau} w_\alpha v_\alpha I_\alpha$, so $\gamma_2(P_{\le \tau}) \le M \cdot V\tau \cdot (2n+2)^{2r}$.
- $C_\tau = \sum_{\alpha : w_\alpha > \tau} I_\alpha$, so $\gamma_2(C_\tau) \le M (2n+2)^{2r}$.
- For each $m \in S \subseteq \{1, \dots, N\}$, $\gamma_2(1 - C_\tau/m) \le 1 + \gamma_2(C_\tau)/m \le 2 M (2n+2)^{2r}$.
By Hadamard submultiplicativity of $\gamma_2$,
$$\gamma_2(Q) \le \tau V \cdot 2^s \cdot \big(M(2n+2)^{2r}\big)^{s+1}.$$
Applying (1) to $Q$ and cancelling $\tau > 0$ proves (2). For the marginal bound, since both marginals of $U^{\otimes n}$ equal $\mu^{\otimes n}$,
$$U^{\otimes n}\big((A \times B)^c\big) = U^{\otimes n}\big((A^c \times Y) \cup (X \times B^c)\big) \le U^{\otimes n}(A^c \times Y) + U^{\otimes n}(X \times B^c) = \mu^{\otimes n}(A^c) + \mu^{\otimes n}(B^c).$$
Taking $\log_2$ in (2) with $M \le 4N \cdot 2^{2pr}$ yields (3). $\square$

### Corollaries of Theorem 3 (Unconditional, Unbounded Rank & Dynamic Range)
1. **Top-Band Coverage ($s = 0$, $A = X, B = Y$).** If the top weight band $[w_{\max}/\Lambda, w_{\max}]$ fires with $U^{\otimes n}$-probability $\ge 2^{-\alpha n}$ ($\alpha < 0.2075$), then taking $\tau = w_{\max}$ (so $C_\tau \equiv 0$, $s = 0$, and $\mathbb{E}_{U^{\otimes n}}[Z] \ge (w_{\max}/\Lambda) 2^{-\alpha n}$) yields $r(p + \log n) + \log(\Lambda V) = \Omega(n)$—even if lower weights span an arbitrarily huge dynamic range and $Z$ has full rank $2^n$.
2. **Vertex-Coverable Heavy Set ($s = 0$).** If at some threshold $\tau$ (e.g., the automatic quantile of Lemma 3.1), the heavy set $H_\tau$ satisfies $\mathrm{vc}_\mu(H_\tau) \le \frac{1}{2} U^{\otimes n}(W_{\max} = \tau)$, then choosing $A = X \setminus X'$, $B = Y \setminus Y'$ from an optimal vertex cover deletes $H_\tau$ completely on $A \times B$ ($s = 0$) and gives $r(p + \log n) + \log V = \Omega(n)$. (In particular, for a single staircase $S = \{u(x) \le v(y)\}$, $\mathrm{vc}_\mu(S) \le \inf_\theta (\mu^{\otimes n}(u \le \theta) + \mu^{\otimes n}(v > \theta))$.)
3. **Sublinear Heavy-Row Multiplicity ($s \le n^{1-\delta}$).** If at the automatic quantile scale $\tau$ (where $U^{\otimes n}(W_{\max} = \tau) \ge 1/M$), at most $s \le n^{1-\delta}$ heavy rows fire simultaneously on $A \times B$ (or $C_\tau$ takes at most $s$ distinct nonzero values), then Theorem 3 yields $r(p + \log n) = \Omega(n^\delta) = n^{\Omega(1)}$ unconditionally—with **infinitely many dyadic weight tiers** ($L = \infty$), **zero stability** ($\eta = 0$), **full rank $2^n$**, and **non-algebraic weights**, strictly transcending `normalization.md` in the exact regime.

*(Note: Theorem 3 also applies verbatim to general 2-row tables over all $m \le N^2$ row pairs under the physical domination condition $|f_e| \le V w_e$, simply replacing $4N$ by $4N^2$.)*

---

## 4. Part III: Exact Interpolation, Rare-Entry Restrictions, and the Two-Scale Dichotomy (under `PlaneData`)

Assume `PlaneData` over $\overline{\mathbb{R}}$ (the planar spectral price object of `sprint/Geometry/Certificate.lean`, which yields `degree_bound`: if $\mathrm{Factors}(\mathrm{DISJ}_k, a, b)$, then $(3^{k/2})^{\sqrt{5}-2} \le 4(ab)^2$).

### Theorem 4a (Exact Lagrange Interpolation for Full-Rank, Unbounded-Dynamic-Range $Z$)
In the **general case** ($Z$ a sum of strictly positive 2-row tables, $P$ a sum of signed 2-row tables with **unbounded** coefficients, $P = Z \cdot \mathrm{DISJ}_n$ exactly), let
$$S_{\mathrm{disj}} := \{Z(x,y) : (x,y) \in X \times Y,\ x \cap y = \varnothing\}, \qquad K := |S_{\mathrm{disj}}|.$$
(No restriction is placed on $\mathrm{rank}(Z)$, the dynamic range of $Z$, algebraicity, or the values of $Z$ on $\mathrm{DISJ}_n = 0$.) Then under `PlaneData`:
$$K \cdot \big(r(p + \log_2(2n+2)) + \log_2(2N)\big) = \Omega(n).$$
In particular, if $K \le n^{1-\delta}$ ($\delta > 0$), then $r(p + \log n) = \Omega(n^\delta) = n^{\Omega(1)}$.

**Proof.**
Every $z \in S_{\mathrm{disj}}$ is strictly positive ($z > 0$). Let $q(z) = \sum_{t=0}^{K-1} c_t z^t \in \mathbb{R}[z]$ be the unique Lagrange interpolating polynomial of degree at most $K-1$ satisfying $q(z) = 1/z$ for all $z \in S_{\mathrm{disj}}$. Consider the Hadamard product $q(Z) \odot P$:
- When $\mathrm{DISJ}_n(x,y) = 0$: $P(x,y) = 0$, so $q(Z(x,y)) P(x,y) = 0$ (even if $Z(x,y) \notin S_{\mathrm{disj}}$!).
- When $\mathrm{DISJ}_n(x,y) = 1$: $Z(x,y) \in S_{\mathrm{disj}}$, so $q(Z(x,y)) P(x,y) = q(Z(x,y)) Z(x,y) = 1$.

Thus $q(Z) \odot P = \mathrm{DISJ}_n$ **exactly** on $X \times Y$. By `Records.lean` (`read_cost`), both $Z$ and $P$ satisfy $\mathrm{Factors}(\cdot, D, D)$ with $D = 4N^2 (2^{p+1}(n+1))^{2r} \ge 2$. By `Incidence.lean` (`Factors.mul`, `Factors.scale`, `Factors.add`), $Z^{\odot t} \odot P$ has `Factors` degree $(D^{t+1}, D^{t+1})$, so
$$q(Z) \odot P = \sum_{t=0}^{K-1} c_t (Z^{\odot t} \odot P)$$
satisfies $\mathrm{Factors}(\mathrm{DISJ}_n, a, a)$ with $a = \sum_{t=0}^{K-1} D^{t+1} \le 2 D^K$. Applying `Certificate.lean` (`degree_bound`) gives
$$\big(3^{n/2}\big)^{\sqrt{5}-2} \le 4 (a^2)^2 \le 64 D^{4K}.$$
Taking $\log_2$ yields $\frac{\sqrt{5}-2}{2}(\log_2 3)\,n \le 6 + 4K \log_2 D$, where $\frac{\sqrt{5}-2}{2}\log_2 3 \approx 0.18708 > 0$. $\square$

---

### Theorem 4b (Probabilistic Disjointness-Preserving Restriction Eliminating All Rare Entries)
Fix $k \in \{1, \dots, n\}$ and let $\delta := \frac{1}{2 M \cdot 3^k}$. Partition the $M$ table entries into $U^{\otimes n}$-**rare** and $U^{\otimes n}$-**common** entries:
$$\mathcal{R} := \{\alpha \in [M] : U^{\otimes n}(E_\alpha) < \delta\}, \qquad \mathcal{C} := [M] \setminus \mathcal{R}, \qquad Z_{\mathcal{C}} := \sum_{\alpha \in \mathcal{C}} w_\alpha I_\alpha.$$
1. **(Exact Restriction Elimination.)** There exists a disjointness-preserving coordinate restriction $\rho^* \in \{(0,0),(1,0),(0,1)\}^{n-k}$ (fixing the last $n-k$ coordinates, leaving $k$ free coordinates) such that on the $k$-dimensional subcube $\mathcal{C}_{\rho^*} \cong \{0,1\}^k \times \{0,1\}^k$, **every** rare entry vanishes on all disjoint pairs:
   $$E_\alpha \cap \mathcal{C}_{\rho^*} \cap \{\mathrm{DISJ}_n = 1\} = \varnothing \qquad \forall \alpha \in \mathcal{R}.$$
   Hence $Z(x,y) = Z_{\mathcal{C}}(x,y)$ for every $(x,y) \in \mathcal{C}_{\rho^*} \cap \{\mathrm{DISJ}_k = 1\}$.
2. **(Consequence under `PlaneData`.)** Taking $k = \lfloor 0.05 n \rfloor$, let $K_{\mathcal{C}} := |Z_{\mathcal{C}}(\{\mathrm{DISJ}_n = 1\})|$ and let $R_{\mathcal{C}}$ be the partial rank of $Z_{\mathcal{C}}$ on $\{\mathrm{DISJ}_n = 1\}$ (minimum rank of a matrix agreeing with $Z_{\mathcal{C}}$ on disjoint pairs). Then under `PlaneData`:
   $$\min(K_{\mathcal{C}}, R_{\mathcal{C}}) \cdot \big(r(p + \log_2(2n+2)) + \log_2(2N)\big) = \Omega(n).$$

**Proof.**
Draw $\rho \sim U^{\otimes (n-k)}$ independently on the last $n-k$ coordinates. Any disjoint pair $(x,y) \in \mathrm{DISJ}_n$ belongs to $\mathcal{C}_\rho$ if and only if $\rho$ agrees with $(x,y)$ on the last $n-k$ coordinates, which happens with probability $3^{-(n-k)}$. Summing over $(x,y) \in E_\alpha \cap \mathrm{DISJ}_n$ gives the exact identity
$$\mathbb{E}_{\rho \sim U^{\otimes (n-k)}}\!\big[|E_\alpha \cap \mathcal{C}_\rho \cap \mathrm{DISJ}_n|\big] = |E_\alpha \cap \mathrm{DISJ}_n| \cdot 3^{-(n-k)} = 3^k \cdot U^{\otimes n}(E_\alpha).$$
Summing over all $\alpha \in \mathcal{R}$ yields
$$\mathbb{E}_{\rho}\!\left[\sum_{\alpha \in \mathcal{R}} |E_\alpha \cap \mathcal{C}_\rho \cap \mathrm{DISJ}_n|\right] = 3^k \sum_{\alpha \in \mathcal{R}} U^{\otimes n}(E_\alpha) < 3^k \cdot M \cdot \frac{1}{2M \cdot 3^k} = \frac{1}{2} < 1.$$
Since the random variable inside the expectation is a nonnegative integer, there exists $\rho^*$ for which the sum is $0$, proving (1). On $\mathcal{C}_{\rho^*}$, restricting $P$ and $Z$ preserves `Factors` degree $D$ by `Incidence.lean` (`Factors.relabel`), and $P|_{\mathcal{C}_{\rho^*}} = Z_{\mathcal{C}}|_{\mathcal{C}_{\rho^*}} \cdot \mathrm{DISJ}_k$ holds **exactly** on $\mathcal{C}_{\rho^*}$ (since $Z = Z_{\mathcal{C}}$ on $\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k$ and $P = 0$ on $\mathcal{C}_{\rho^*} \cap \{\mathrm{DISJ}_k = 0\}$). Applying Theorem 4a gives $K_{\mathcal{C}} \log D = \Omega(k)$; applying `Fiber.lean` (`erase_weight`) + `Certificate.lean` (`weighted_bound`) with $R_{\mathcal{C}}$ blocks of size $\lfloor k/R_{\mathcal{C}} \rfloor$ gives $R_{\mathcal{C}} \log D = \Omega(k)$. $\square$

---

### Theorem 4c (Complete Dichotomy for Top-Band + Structured Base; Complete Solution of 2-Scale Physical Softmax)
In the physical case ($Z = \sum_{j=1}^N w_j$, $P = \sum_{j=1}^N w_j v_j$, $w_j > 0$, $|v_j| \le V$, $P = Z \cdot \mathrm{DISJ}_n$ exactly), partition the table entries into a **top band** $\mathcal{T} := \{\alpha : w_\alpha \in [w_{\max}/\Lambda, w_{\max}]\}$ and a **base** $\mathcal{B} := [M] \setminus \mathcal{T}$, with $Z_{\mathcal{B}} := \sum_{\alpha \in \mathcal{B}} w_\alpha I_\alpha$. Let $K_{\mathcal{B}} := |Z_{\mathcal{B}}(\{\mathrm{DISJ}_n = 1\})|$ and let $R_{\mathcal{B}}$ be the partial rank of $Z_{\mathcal{B}}$ on $\{\mathrm{DISJ}_n = 1\}$. Then under `PlaneData`:
$$\min(K_{\mathcal{B}}, R_{\mathcal{B}}) \cdot \big(r(p + \log_2(2n+2)) + \log_2(2N)\big) + \log_2(\Lambda V) = \Omega(n).$$

**Corollary (Complete Solution of 2-Scale Physical Softmax).** If the weights take any **two** distinct positive real values $w_j(\sigma, \tau) \in \{\lambda_1, \lambda_2\}$ ($\lambda_1 > \lambda_2 > 0$ with **arbitrarily large ratio** $\lambda_1/\lambda_2$, **full rank $2^n$** of $Z$, and **non-algebraic** weights), then $\Lambda = 1$ and $Z_{\mathcal{B}} \equiv N\lambda_2$ ($K_{\mathcal{B}} = R_{\mathcal{B}} = 1$), so under `PlaneData`:
$$r\big(p + \log_2(2n+2)\big) + \log_2(VN) = \Omega(n).$$

**Proof of Theorem 4c.**
Set $k := \lfloor 0.05 n \rfloor$ and $\delta := \frac{1}{2M \cdot 3^k}$.
- **Case 1 (some $\alpha^* \in \mathcal{T}$ is $U^{\otimes n}$-common: $U^{\otimes n}(E_{\alpha^*}) \ge \delta$).** Then
  $$\frac{w_{\max}}{\Lambda} \cdot \frac{1}{2M \cdot 3^k} \le w_{\alpha^*} U^{\otimes n}(E_{\alpha^*}) \le \mathbb{E}_{U^{\otimes n}}[Z] = \mathbb{E}_{U^{\otimes n}}[P] \le \left(\frac{\sqrt{3}}{2}\right)^n M V w_{\max} (2n+2)^{2r}.$$
  Cancelling $w_{\max} > 0$ gives $(2/\sqrt{3})^n 3^{-k} \le 2 \Lambda V M^2 (2n+2)^{2r}$. Since $k \le 0.05 n$,
  $$\log_2\!\big((2/\sqrt{3})^n 3^{-k}\big) \ge \big(1 - 0.55\log_2 3\big) n > 0.1282\,n,$$
  yielding $r(p + \log n) + \log(\Lambda V N) = \Omega(n)$ **unconditionally**.
- **Case 2 (every $\alpha \in \mathcal{T}$ is $U^{\otimes n}$-rare: $\mathcal{T} \subseteq \mathcal{R}$).** By Theorem 4b(1), there exists $\rho^*$ leaving $k = \lfloor 0.05 n \rfloor$ free coordinates such that on $\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k$, **no** top-band entry fires; thus $Z|_{\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k} = Z_{\mathcal{B}}|_{\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k}$. (Crucially, top-band weights may still fire and cancel on $\mathcal{C}_{\rho^*} \cap \{\mathrm{DISJ}_k = 0\}$, which does not affect `PlaneData`!) Applying Theorem 4b(2) to $Z_{\mathcal{B}}$ on $\mathcal{C}_{\rho^*}$ yields $\min(K_{\mathcal{B}}, R_{\mathcal{B}})\cdot (r(p+\log n) + \log N) = \Omega(k) = \Omega(n)$. $\square$

---

## 5. Part IV: Formal Barriers, Minimal Open Frontier, and Sharp Counterexamples

### Barrier 1: Unconditional 2-Scale Physical Lower Bounds Imply Depth-2 Linear Circuit Lower Bounds
**Proposition (Two-Scale Physical Compilation).** Suppose $1 - \mathrm{DISJ}_n(x,y) = \sum_{j=1}^N c_j(R_{\mathrm{recv}}(x,y), R_j(x,y))$ holds exactly with arbitrary real coefficients $|c_j| \le C_{\max}$, such that every nonzero table entry $c_j(\sigma, \tau) \neq 0$ occurs only on $\mathrm{DISJ}_n = 0$. Then there exists a **2-scale physical** instance on $2N$ rows with $w_j \in \{1, 2N C_{\max}\}$, $|v_j| \le 2$, and $P = Z \cdot \mathrm{DISJ}_n$ **exactly**.

**Proof.** Use $N$ rows with constant $w \equiv 1, v \equiv 2$ (giving $Z_1 \equiv N, P_1 \equiv 2N$) and $N$ rows copying $R_1, \dots, R_N$ with $(w,v) = (1, 0)$ whenever $c_j(\sigma,\tau) = 0$ and $(w,v) = (2NC_{\max}, -c_j(\sigma,\tau)/C_{\max}) \in \mathbb{R}_{>0} \times [-1,1]$ whenever $c_j(\sigma,\tau) \neq 0$.
- On $\mathrm{DISJ}_n = 1$: every $c_j = 0$, so $Z = N + N = 2N$ and $P = 2N + 0 = 2N = Z$.
- On $\mathrm{DISJ}_n = 0$: $P = 2N + \sum_{j=1}^N 2N C_{\max} (-c_j/C_{\max}) = 2N - 2N(1 - \mathrm{DISJ}_n) = 0$. $\square$

**Implication.** Even for 2-scale physical softmax with $|v_j| \le 2$, proving $r(p+\log n) = n^{\Omega(1)}$ **unconditionally** requires ruling out unbounded-coefficient 2-row table representations of $1 - \mathrm{DISJ}_n$ (from gates supported on $\mathrm{DISJ}_n = 0$)—which is why `PlaneData` enters Theorem 4c! (Note that in the general case with unbounded $f_\alpha$, even $Z \equiv 1$ already reduces directly to `comparison_wires.md`.)

### Barrier 2: Impossibility of Pure Unthresholded Dual Weighting
**Proposition.** For **every** probability distribution $U$ supported on $\mathrm{DISJ}_n = 1$ and **every** dual matrix $W$ agreeing with $U$ on $\mathrm{DISJ}_n = 1$,
$$\gamma_2^*(W) \ge \max_{(x,y) \in \mathrm{DISJ}_n} U(x,y).$$
Consequently, for any matrix $Z = Z_0 + M \cdot E_{x^*,y^*}$ ($M > 0$, $(x^*, y^*) \in \mathrm{DISJ}_n$), $P = Z \cdot \mathrm{DISJ}_n$ satisfies $\gamma_2(P) \ge \|P\|_\infty \ge M$ and
$$\frac{\mathbb{E}_U[P]}{\gamma_2^*(W)\,\gamma_2(P)} \le \frac{U(x^*,y^*) M + \mathbb{E}_U[Z_0]}{U(x^*,y^*)\,M} \xrightarrow{M \to \infty} 1$$
(or $\to 0$ if $U(x^*,y^*) = 0$).

**Proof.** The point-mass matrix $E_{x^*,y^*} = e_{x^*} e_{y^*}^T$ is supported on $\mathrm{DISJ}_n = 1$ and has $\gamma_2(E_{x^*,y^*}) = 1$, so $\gamma_2^*(W) \ge \langle W, E_{x^*,y^*} \rangle = \langle U, E_{x^*,y^*} \rangle = U(x^*, y^*)$. Moreover, any factorization $P = A B^T$ gives $|P_{xy}| = |\langle a_x, b_y \rangle| \le \|a_x\|_2 \|b_y\|_2 \le \gamma_2(P)$, so $\gamma_2(P) \ge \|P\|_\infty \ge M$. $\square$

Thus **no fixed unthresholded dual matrix $W$** can ever refute $P = Z \cdot \mathrm{DISJ}_n$ at unbounded dynamic range; heavy-weight deletion/thresholding (Theorem 3), rescaling (Theorems 1–2), or restriction (Theorem 4) is mathematically unavoidable.

### Barrier 3: Unavoidable Intersecting Rare Events
Consider the $n$ rank-1 events $E_i := \{(x,y) : x_i = y_i = 1\}$ ($i = 1, \dots, n$). Each $E_i$ is realizable by a single $r=1, p=1$ rounded mean ($1[(x_i+y_i)/2 \ge 3/4]$) and satisfies $U^{\otimes n}(E_i) = 0$. Yet:
1. Every $k$-dimensional disjointness-preserving coordinate restriction $\mathcal{C}_\rho$ hits **exacty $k$** of the events $E_1, \dots, E_n$ (those $i$ among the $k$ free coordinates);
2. Every rectangle $A \times B$ disjoint from $\bigcup_{i=1}^n E_i$ lies inside $\mathrm{DISJ}_n = 1$, hence has disjoint coordinate supports $S_A \cap S_B = \varnothing$ and $U^{\otimes n}(A \times B) \le (2/3)^n < (\sqrt{3}/2)^n$;
3. Their heavy-row count $C_\tau(x,y) = |x \cap y|$ takes all $n$ nonzero values $\{1, \dots, n\}$, defeating degree-$s$ annihilation on $\{0,1\}^n$ (and taking all $k$ values on any $k$-dimensional subcube $\mathcal{C}_\rho$).

### Barrier 4: The Minimal Open Frontier (3-Scale Physical Softmax under `PlaneData`)
Even under `PlaneData`, the **3-scale physical** case $w_j(\sigma, \tau) \in \{\lambda_1, \lambda_2, \lambda_3\}$ with $\lambda_1 \gg \lambda_2 \gg \lambda_3 > 0$ isolates the exact remaining open question:
- Suppose $\lambda_1$ is $U^{\otimes n}$-rare (active only on $\mathrm{DISJ}_n = 0$, e.g., on $E_i = \{x_i = y_i = 1\}$ so $C_{\lambda_2} = |x \cap y|$ takes $n$ values), while $\lambda_2$ and $\lambda_3$ both fire frequently on $\mathrm{DISJ}_n = 1$ (e.g., via $N$ full-rank staircases $1[\pi_j(x) \le \pi_j(y)]$).
- Theorem 4b deletes $\lambda_1$ on $\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k$, leaving $Z|_{\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k} = \lambda_2 Z_2 + \lambda_3 (N - Z_2)$, which still has **both** full rank $2^k$ and $N+1 = \Theta(n)$ distinct values on $\mathrm{DISJ}_k = 1$ (blocking both `Fiber.lean` and Theorem 4a!).
- Meanwhile, on $\mathcal{C}_{\rho^*} \cap \{\mathrm{DISJ}_k = 0\}$, $\lambda_1$ still fires and cancels, keeping $\gamma_2(P|_{\mathcal{C}_{\rho^*}}) \propto \lambda_1 \gg \lambda_2$ (blocking Theorem 3 at scale $\lambda_2$!).
Resolving this 3-scale scenario—either by an extension of `PlaneData` to arbitrary positive weights $Z \cdot \mathrm{DISJ}_n$ or by eliminating high-rank multi-valued $Z$ on $\mathrm{DISJ}_n = 1$—is the exact remaining gap.

### Sharp Counterexamples to Dropped Hypotheses
Each structural assumption in the problem statement is strictly necessary (`Test 7` in `verify.py` verifies all three with exact arithmetic for $n = 3, 4$):
1. **Dropping exactness** (allowing error $|P/Z - \mathrm{DISJ}_n| \le \varepsilon$ for arbitrarily small $\varepsilon = 2^{-2^{2^n}}$): solved with **$r = 1, p = 1$**, $N = n + 1$ rows, $|v_j| \le 1$, and **full rank $\mathrm{rank}(Z) = 2^n$**. Take row $0$ to be the full-rank staircase $w_0 = 1 + 1[\mathrm{int}(x) \le \mathrm{int}(y)]$, $v_0 = 1$, and rows $j = 1, \dots, n$ to compute $R_j = x_j y_j$ with $(w_j, v_j) = (1, 1)$ when $x_j y_j = 0$ and $(2n/\varepsilon, 0)$ when $x_j y_j = 1$. Then $P/Z = 1$ exactly on $\mathrm{DISJ}_n = 1$ and $0 \le P/Z \le \varepsilon$ on $\mathrm{DISJ}_n = 0$.
2. **Dropping strict positivity $Z > 0$** (allowing $Z \ge 0$, nonzero on $2^n$ disjoint pairs): solved **exactly** with **$r = 1, p = 2$** (3 levels), $N = 1$ row, and **full rank $\mathrm{rank}(Z) = 2^n$** via $P = Z = 1[\mathrm{int}(x) + \mathrm{int}(y) = 2^n - 1] = 1[x = \bar{y}]$.
3. **Dropping monotonicity of rounding**: solved **exactly** with **$r = 1, p = 1$**, $N = 1$ row via base-4 encoding $A(x) = \sum_{i=0}^{n-1} 4^i x_i$, $B(y) = \sum_{i=0}^{n-1} 4^i y_i$, $C = D = 1$: since $x_i + y_i \in \{0,1,2\} < 4$, there are no base-4 carries and $x \cap y = \varnothing$ iff no base-4 digit of $A(x)+B(y)$ equals $2$.

---

## 6. Exact Verification Summary (`verify.py` / `tests.txt`)

Running `python3 sprint/AB/A6/verify.py` audits all seven components with exact rational arithmetic (`fractions.Fraction`):
1. Exact dual matrix $W$, marginals $\mu$, $(D^{-1} W D^{-1})^2 = \frac{3}{4} I_2$, and $\langle W^{\otimes n}, F \rangle = \mathbb{E}_{U^{\otimes n}}[F]$ for $n = 1, \dots, 4$.
2. Exact rounded means satisfying `no_checkerboard`, yielding full rank $2^n$ ($n=2,3,4$) and scrambled resistance to all 1-dim coordinate subcubes ($n=2$).
3. Exact Gaussian-elimination proof that 2-row tables of $R_i = x_i y_i$ cannot represent $Z \cdot \mathrm{DISJ}_3$ for any $Z > 0$ (rank $7$ vs $8$).
4. Exact formal-vector-space verification of Theorem 2 ($\mathbb{K}$-linear projection $\phi(\beta_t) = 1$).
5. Exact verification of Lemma 3.1, marginal bound, and the Theorem 3 identity (4) on all 64 pairs at $n = 3$ with dynamic range $10^{30}$ and cancelling signed $v_j$.
6. Exact Lagrange interpolation $q(Z) \odot P = \mathrm{DISJ}_3$ for full-rank $Z$ (dynamic range $10^{20}$, wild values on $\mathrm{DISJ}_3 = 0$), exhaustive enumeration of the restriction identity $\mathbb{E}_\rho[|E \cap \mathcal{C}_\rho \cap \mathrm{DISJ}_n|] = 3^k U^{\otimes n}(E)$ for $(n,k) \in \{(4,2), (5,2)\}$, and end-to-end 2-scale dichotomy witness at $n = 4, k = 2$.
7. Exact verification of Barrier 1 (2-scale physical compilation with $C = 10^{12}$, $|v_j| \le 2$ for $n = 2, 3$), Barrier 2 (tilted and uniform $U$), Barrier 3 (exhaustive check of $E_i$ at $n = 3, 4$), and Counterexamples 1–3 ($n = 3, 4$).
