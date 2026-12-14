# Independent Review, Tightening, Linear Regimes, Barriers, and Full-Softmax Extension for Sparse-Layer Match3 Lower Bounds

Verified companion script: [`sprint/SparseReview/verify_sparse.py`](verify_sparse.py) (log in [`sprint/SparseReview/tests.txt`](tests.txt); `ALL SPARSE REVIEW VERIFICATIONS PASSED`).

---

## 1. Verdict & Line-by-Line Audit of the Candidate Proof

**Verdict:** The core architecture of the candidate proof — backwards product-poset **Möbius inversion** across the $D - 1$ pair-local $B$-sparse layers $\to$ Layer-1 simulation via **$\gamma_2$ factorization norm** $\to$ **Sherstov pattern-matrix dual** for $\mathrm{NOR}_n$ embedded in $\mathrm{DISJ}_r$ via `DirectTags` — is **mathematically sound** once three omitted hypotheses are made explicit. Moreover, the proof can be **strictly tightened** (eliminating the $1/\log N$ factor completely for fixed-grid Layer 1 and whenever $p = \Omega(\log N)$ for output-rounded ratios, and scaling with error $\delta$ all the way to **linear $\Omega(N)$** at $\delta \le 2^{-c_0 N}$ or $\delta = 0$).

### 1.1 Three Gaps / Unstated Hypotheses Found in the Candidate Statement

1. **Gap 1 — Monotonicity of Layer-1 output rounding is essential (omitted in candidate):**
   The candidate states *"output-rounded exact scalar ratios ($p$-bit declared finite output alphabet/head)"* without requiring **monotone** (interval-partition) rounding. If the rounding map $\rho : \mathbb{R} \to \Sigma$ ($|\Sigma| \le 2^p$) is non-monotone, $\mathrm{GT}$ queries cannot simulate it; indeed **Counterexample 1** solves $\mathrm{DISJ}_r$ deterministically at $D = 1, H = 1, m = 1, p = 1$ using uniform attention ($w \equiv 1$) and $v_z = 4^z X_z$, $v_{r+z} = 2\cdot 4^z Y_z$.
   - *Fix:* Require each of the $H m$ output coordinates to be quantized by a partition of $\mathbb{R}$ into at most $2^p$ intervals (which holds for `Grid.q R`, floor/ceil, nearest-grid, or any monotone map onto a $2^p$-element ordered alphabet). Also clarify that $2^p$ is the per-coordinate alphabet size (matching $C \approx Hmp$).
   - *Minor edge case (zero denominator):* For strictly positive weights $w_{u,h,j} > 0$, $a(X) + b(Y) > 0$ everywhere. If $w_{u,h,j} \ge 0$ allows $Z = 0$ (convention $0/0 = 0$), the event $a(X) + b(Y) = 0 \iff a(X) = 0 \land b(Y) = 0$ is a single combinatorial rectangle, adding at most $+1$ interval per coordinate.

2. **Gap 2 — Worst-case (every-row, every-coin, every-input) sparsity is mandatory:**
   - *Every row (not merely causal ancestors of $q_0$):* In the Möbius recursion, layer $\ell$ sums over all subsets $T \subseteq [N]$ of size $\le B$, including inactive rows $j \notin A^{(\ell)}_{q_0}$. When recursing to layer $\ell - 1$, if any non-ancestor row $j$ violates $|A^{(\ell-1)}_j| > B$, its truncated Möbius sum fails to cancel to $0$ and can explode to $\pm \binom{N}{B}$ (**Counterexample 4**). Thus $|A^{(\ell)}_u| \le B$ must hold for *all* $u \in [N]$ at layers $2, \dots, D-1$ (and for $q_0$ at layer $D$).
   - *Every coin $\omega$ (not merely high-probability sparsity):* Because a single sparsity-violating coin $\omega$ can produce an exponentially large Möbius value $\pm (2N+1)^{(B+1)^{D-1}}$ on a violating input $(X, Y)$, randomized convexity $\gamma_2(\mathbb{E}_\omega[M_\omega]) \le \sup_\omega \gamma_2(M_\omega)$ fails unless sparsity holds for every coin $\omega$ in the support (or fails with probability $< (2N+1)^{-(B+1)^{D-1}}$).
   - *High intersection sizes $|X \cap Y| > B$:* The lower bound fundamentally relies on all $(X, Y) \in \{0,1\}^r \times \{0,1\}^r$ (including $|X \cap Y| \gg B$), not merely Unique Disjointness $\mathrm{UDISJ}_r$ (**Counterexample 2**).

3. **Gap 3 — Suboptimal binary-search `GT` expansion loses $\min(p, \log N)$:**
   Simulating each $p$-bit coordinate via a depth-$p$ `GT` decision tree multiplies $p$ `GT` predicates per coordinate, giving $(2(r+2))^{v H m p} = 2^{O(v H m p \log N)}$ and causing the candidate's $1/\log N$ loss. Both **Multivariate Upper-Orthant Telescoping** (for output-rounded ratios) and **Exact Deterministic Protocol Kraft Factorization** (for fixed-grid ticks) eliminate this multiplicative $p \cdot \log N$ blowup.

---

## 2. Strengthened Main Theorem & Complete Proof

### Theorem 1 (Tightened Randomized Sparse-Layer Lower Bound with Error Scaling)
*Consider `DirectTags` ($t = 1$, $r = \lfloor(N-1)/2\rfloor$, $N \ge 32$) for exact $N$-token Match3 modulo $N^4$, with arbitrary positional local maps and public randomness $\omega$. Suppose a $D$-layer network ($D \ge 1$) consists of:*
- ***Layer 1 (unrestricted attention, $H$ heads, $m$ coordinates/head):*** *either (a) exact scalar ratios $\mu_{u,h,o} = \frac{\sum_j w_{u,h}(s^{(0)}_u, s^{(0)}_j) v_{h,o}(s^{(0)}_j)}{\sum_j w_{u,h}(s^{(0)}_u, s^{(0)}_j)}$ ($w_{u,h} > 0$) followed by monotone interval rounding to $\le 2^p$ values per coordinate, or (b) fixed-grid bounded internal ticks (`FullHead.head` with unnormalized exponential and weighted-summand integer ticks in $[-2^p, 2^p]$);*
- ***Layers $2, \dots, D$ (pair-local $B$-sparse):*** *each row $i$ computes $s^{(\ell)}_i = \Phi^{(\ell)}_i(s^{(\ell-1)}_i, A^{(\ell)}_i, (s^{(\ell-1)}_j)_{j \in A^{(\ell)}_i})$ for an arbitrary nonlinear combiner $\Phi^{(\ell)}_i$ (which may use absence $A^{(\ell)}_i = \emptyset$), where $A^{(\ell)}_i = \{j \in [N] : a^{(\ell)}_{i,j}(s^{(\ell-1)}_i, s^{(\ell-1)}_j, i, j, \omega) = 1\}$ satisfies $|A^{(\ell)}_i| \le B$ for every coin $\omega$, every row $i \in [N]$ (for $\ell = D$, $i = q_0$ suffices), and every $(X, Y) \in \{0,1\}^r \times \{0,1\}^r$.*

*If row $q_0$ outputs $\mathrm{NDISJ}_r(X, Y)$ with worst-input error $\le \delta \in [0, 1/2)$, then setting $v := (B + 1)^{D - 1}$:*
1. *(Constant error $\delta \in (0, 1/2)$, e.g., $\delta = 1/3$):*
   $$(B + 1)^{D - 1} \cdot \big(H m (p + \log_2 N) + \log_2 N\big) = \Omega(\sqrt{N}).$$
   *(In particular, whenever $p = \Omega(\log N)$, $(B+1)^{D-1}(Hmp + \log N) = \Omega(\sqrt{N})$ with **no** $1/\log N$ loss; and for fixed-grid Layer 1, $(B+1)^{D-1}(C_{\mathrm{grid}} + \log N) = \Omega(\sqrt{N})$ for **all** $p \ge 1$.)*
2. *(Small-error scaling, $\delta \in [2^{-c_0 N}, 1/3]$ for an absolute constant $c_0 > 0$):*
   $$(B + 1)^{D - 1} \cdot \big(H m (p + \log_2 N) + \log_2 N\big) = \Omega\!\left(\sqrt{N \log(1/\delta)}\right).$$
3. *(Deterministic / exponentially small error $\delta \le 2^{-\lfloor r/16 \rfloor - 1}$, including $\delta = 0$, **both** Layer-1 primitives):*
   $$(B + 1)^{D - 1} \cdot \big(H m (p + \log_2 N) + \log_2 N\big) = \Omega(N).$$

### Proof

**Step 1 (Product-Poset Möbius Recursion Across Layers $D \to 1$).**
Fix any public coin $\omega$, and let $F_\omega(X, Y) = 1 - 2 f_\omega(X, Y) \in \{-1, +1\}$ be the $\pm 1$ output at $q_0$. Suppose at layer $\ell \in \{2, \dots, D\}$ we have a bounded function $F(s^{(\ell)}_{i_1}, \dots, s^{(\ell)}_{i_u}) \in [-1, 1]$ on $u$ rows $I = \{i_1, \dots, i_u\}$. Let $\mathcal{P}_{\le B} := \{T \subseteq [N] : |T| \le B\}$. For any $\mathbf{S} = (S_1, \dots, S_u) \in \mathcal{P}_{\le B}^u$, let $U(\mathbf{S}) := I \cup \bigcup_{t=1}^u S_t$ (so $|U(\mathbf{S})| \le u(B + 1)$, allowing arbitrary overlaps and self-loops $i_t \in S_t$) and define the hypothetical evaluation (extending $\Phi^{(\ell)}_{i_t}$ arbitrarily on unrealized subsets of size $\le B$):
$$h_{\mathbf{S}}(s^{(\ell-1)}_{U(\mathbf{S})}) := F\!\left(\Phi^{(\ell)}_{i_1}(s^{(\ell-1)}_{i_1}, S_1, s^{(\ell-1)}_{S_1}), \dots, \Phi^{(\ell)}_{i_u}(s^{(\ell-1)}_{i_u}, S_u, s^{(\ell-1)}_{S_u})\right) \in [-1, 1].$$
Define the product-poset Möbius coefficients
$$\widehat{h}_{\mathbf{T}}(s^{(\ell-1)}_{U(\mathbf{T})}) := \sum_{S_1 \subseteq T_1} \cdots \sum_{S_u \subseteq T_u} (-1)^{\sum_{t=1}^u (|T_t| - |S_t|)} h_{\mathbf{S}}(s^{(\ell-1)}_{U(\mathbf{S})}).$$
Then $|\widehat{h}_{\mathbf{T}}| \le 2^{\sum_{t=1}^u |T_t|}$. On every input satisfying $|A^{(\ell)}_{i_t}| \le B$ for all $t \in [u]$, we have $\prod_{t=1}^u \prod_{j \in T_t} a^{(\ell)}_{i_t, j}(s^{(\ell-1)}_{i_t}, s^{(\ell-1)}_j) = \mathbf{1}[\forall t, T_t \subseteq A^{(\ell)}_{i_t}]$, and exchanging sums cancels every $\mathbf{S} \neq (A^{(\ell)}_{i_1}, \dots, A^{(\ell)}_{i_u})$ identically:
$$\sum_{\mathbf{T} \in \mathcal{P}_{\le B}^u} \widehat{h}_{\mathbf{T}}(s^{(\ell-1)}_{U(\mathbf{T})}) \prod_{t=1}^u \prod_{j \in T_t} a^{(\ell)}_{i_t, j}(s^{(\ell-1)}_{i_t}, s^{(\ell-1)}_j) = h_{(A^{(\ell)}_{i_1}, \dots, A^{(\ell)}_{i_u})} = F(s^{(\ell)}_I).$$
Normalizing each term by $w_{\mathbf{T}} := 2^{\sum_t |T_t|}$ produces $[-1, 1]$-bounded functions of at most $u(B + 1)$ layer-$(\ell - 1)$ states, with total $\ell_1$ weight
$$\sum_{\mathbf{T} \in \mathcal{P}_{\le B}^u} 2^{\sum_{t=1}^u |T_t|} = \left(\sum_{k=0}^B \binom{N}{k} 2^k\right)^u \le (2N + 1)^{uB}.$$
Recursing from $u_D = 1$ down to Layer 1 ($u_\ell \le (B + 1)^{D - \ell}$), the exponents telescope via $B \sum_{t=0}^{D-2} (B + 1)^t = (B + 1)^{D - 1} - 1 = v - 1$, yielding
$$F_\omega(X, Y) = \sum_\alpha w_\alpha \, g_\alpha\!\left(s^{(1)}_{U_\alpha}(X, Y)\right), \qquad |U_\alpha| \le v, \quad \|g_\alpha\|_\infty \le 1, \quad \sum_\alpha |w_\alpha| \le (2N + 1)^{v - 1}.$$
(For $B \ge 1$, this sharpens slightly to $(2eN/B + 1)^{v - 1}$.)

**Step 2 (Layer-1 $\gamma_2$ Bounds — Eliminating the $1/\log N$ Loss).**
Fix a subset $U \subseteq [N]$ with $|U| \le v$ and any $g(s^{(1)}_U) \in [-1, 1]$. Disclosing the private input bits $(x_u)_{u \in U}$ splits $g$ into $\sum_{\xi \in \{0,1\}^{v_{\mathrm{priv}}}} \mathbf{1}[x_U = \xi] \, g_\xi(s^{(1)}_U)$, where $v_{\mathrm{priv}} \le v$ and each $\mathbf{1}[x_U = \xi]$ is a combinatorial rectangle ($\gamma_2 = 1$). With $\xi$ fixed, every Layer-1 query $q^{(1)}_{u,h}$ ($u \in U$) is public.

- **Case (a): Monotone output-rounded exact scalar ratios (Multivariate Telescoping).**
  Let $L := |U| H m \le v H m$, and index the quantized coordinates by $q_1, \dots, q_L \in \{0, \dots, K - 1\}$ ($K \le 2^p$). By monotonicity, for each $\ell \in [L]$ and $c \in \{1, \dots, K - 1\}$, $\mathbf{1}[q_\ell(X, Y) \ge c]$ is a threshold test $\mu_\ell(X, Y) \succ_c \tau_c \iff A_\ell(X) - \tau_c a_\ell(X) \succ_c \tau_c b_\ell(Y) - B_\ell(Y)$ ($\succ_c \in \{\ge, >\}$). Since there are $\le 2^r$ values of $X$ and $\le 2^r$ values of $Y$, sorting their $\le 2^{r+1}$ distinct real values assigns $(r+1)$-bit ranks $\mathrm{rk}(\cdot) \in [2^{r+1}]$. Doubling ranks maps strict inequality to $2\,\mathrm{rk}(u) > 2\,\mathrm{rk}(v) + 1$ and weak inequality to $2\,\mathrm{rk}(u) + 1 > 2\,\mathrm{rk}(v)$, reducing both to strict $\mathrm{GT}_{r+2}$. Via disjoint prefix equalities $\mathbf{1}[a > b] = \sum_{k=0}^{r+1} \mathbf{1}[a_{<k} = b_{<k} \land a_k = 1 \land b_k = 0]$ (each summand is a block-diagonal matrix of rank-1 blocks, hence $\gamma_2 = 1$), $\gamma_2(\mathrm{GT}_{r+2}) \le r + 2$.

  Now expand $g_\xi : \{0, \dots, K - 1\}^L \to [-1, 1]$ in the upper-orthant threshold basis:
  $$g_\xi(q_1, \dots, q_L) = \sum_{c \in \{0, \dots, K - 1\}^L} (\Delta g_\xi)(c) \prod_{\ell=1}^L \mathbf{1}[q_\ell \ge c_\ell], \qquad (\Delta g_\xi)(c) := \sum_{S \subseteq \{\ell : c_\ell \ge 1\}} (-1)^{|S|} g_\xi(c - e_S).$$
  Each factor $\mathbf{1}[q_\ell \ge 0] \equiv 1$ has $\gamma_2 = 1$, each $\mathbf{1}[q_\ell \ge c_\ell]$ ($c_\ell \ge 1$) has $\gamma_2 \le r + 2$, and $|(\Delta g_\xi)(c)| \le 2^{|\{\ell : c_\ell \ge 1\}|}$. By triangle inequality and Hadamard submultiplicativity of $\gamma_2$,
  $$\gamma_2(g_\xi) \le \sum_{k=0}^L \binom{L}{k} (K - 1)^k \cdot 2^k (r + 2)^k = \big(1 + 2(K - 1)(r + 2)\big)^L \le 2^{L(p + \log_2 N + 2)}.$$
  Summing over $\xi \in \{0,1\}^{v_{\mathrm{priv}}}$ gives $\log_2 \gamma_2(g) \le v + v H m (p + \log_2 N + 2)$.

- **Case (b): Fixed-grid bounded internal ticks (`FullHead`, Interactive Kraft Bound).**
  No `GT` queries are needed. Alice and Bob run a deterministic communication protocol: disclose $x_U$ ($\le v$ bits); for each $(u, h)$, Alice sends $a_{u,h}(X)$ in $\le p + \lceil \log_2 N \rceil + 1$ bits, Bob computes $Z_{u,h} = a_{u,h}(X) + b_{u,h}(Y)$ and returns $b_{u,h}(Y)$ plus his $m$ partial summand tick sums $B_{u,h,o}(Y)$ in $(m + 1)(p + \lceil \log_2 N \rceil + 2)$ bits; Alice recovers $s^{(1)}_U$ bit-exactly and outputs $g(s^{(1)}_U)$. Total deterministic communication is $c \le v + v H (m + 2)(p + \lceil \log_2 N \rceil + 2)$. For any $c$-bit deterministic protocol with leaf rectangles $A_\ell \times B_\ell$, path bit counts $a(\ell) + b(\ell) \le c$, and values $g_\ell \in [-1, 1]$, setting $U_{x,\ell} = g_\ell 2^{(a(\ell)-b(\ell))/4}\mathbf{1}_{x \in A_\ell}$ and $V_{y,\ell} = 2^{(b(\ell)-a(\ell))/4}\mathbf{1}_{y \in B_\ell}$ satisfies $\|U_x\|_2^2 \le 2^{c/2}\sum_{\ell : x \in A_\ell} 2^{-b(\ell)} \le 2^{c/2}$ and $\|V_y\|_2^2 \le 2^{c/2}$ by Kraft's inequality, giving $\gamma_2(g) \le 2^{c/2}$.

Combining Steps 1–2 with convexity over public coins $\omega$, $M := \mathbb{E}_\omega[F_\omega]$ satisfies
$$\log_2 \gamma_2(M) \le O\!\Big((B + 1)^{D - 1}\big(H m (p + \log_2 N) + \log_2 N\big)\Big).$$

**Step 3 (Sherstov Pattern Matrix, Tensor-Power Scaling, and Exact Parity Dual).**
Let $F_{\mathrm{DISJ}}(X, Y) = 1 - 2\,\mathrm{NDISJ}_r(X, Y) \in \{-1, +1\}$, so $\|M - F_{\mathrm{DISJ}}\|_\infty \le 2\delta$. Embed the $(n, k)$-pattern matrix of $\mathrm{NOR}_n$ into $\mathrm{DISJ}_{2kn}$ ($2kn \le r$): map Alice's $x \in \{0,1\}^{kn}$ to $\tilde{x}_{i,j,0} = 1 - x^{(i)}_j$, $\tilde{x}_{i,j,1} = x^{(i)}_j$, and Bob's $(V, w) \in [k]^n \times \{0,1\}^n$ to $\tilde{y}_{i,j,b} = \mathbf{1}[j = V_i \land b = 1 - w_i]$. Then $\langle \tilde{x}, \tilde{y} \rangle = \sum_{i=1}^n (x^{(i)}_{V_i} \oplus w_i)$, so $\mathrm{DISJ}_{2kn}(\tilde{x}, \tilde{y}) = \mathrm{NOR}_n(x|_V \oplus w)$ identically.

For any dual function $\psi : \{0,1\}^n \to \mathbb{R}$ with $\|\psi\|_1 = 1$ and pure high degree $\ge d$ ($\widehat{\psi}(S) = 0$ for $|S| < d$), set $W_{x,(V,w)} := \psi(x|_V \oplus w)$. Then $\|W\|_1 = \frac{|\mathcal{X}||\mathcal{Y}|}{2^n}$, $\langle W, F \rangle = \frac{|\mathcal{X}||\mathcal{Y}|}{2^n}\langle \psi, \mathrm{NOR}_n \rangle$, and because the character pattern matrices $M_S(x,(V,w)) = \chi_S(x|_V \oplus w)$ have mutually orthogonal row and column spaces with $\|M_S\|_{\mathrm{op}} = \sqrt{|\mathcal{X}||\mathcal{Y}|}\,k^{-|S|/2}$, we have $\|W\|_{\mathrm{op}} \le 2^{-n}\sqrt{|\mathcal{X}||\mathcal{Y}|}\,k^{-d/2}$. Using $\gamma_2^*(W) \le \|W\|_{\mathrm{op}}\sqrt{|\mathcal{X}||\mathcal{Y}|}$,
$$\gamma_2(M) \ge \frac{\langle W, F \rangle - 2\delta \|W\|_1}{\|W\|_{\mathrm{op}}\sqrt{|\mathcal{X}||\mathcal{Y}|}} \ge \big(\langle \psi, \mathrm{NOR}_n \rangle - 2\delta\big) \, k^{d/2}.$$
- **Claim 1 (constant $\delta \in (0, 1/2)$):** Take $k = 4$, $n = \lfloor r/8 \rfloor$, and the LP dual $\psi$ at $\varepsilon' = (1 + 2\delta)/2$ of pure degree $d = \widetilde{\deg}_{\varepsilon'}(\mathrm{NOR}_n) = \Omega(\sqrt{n})$ (Paturi 1992; Sherstov 2011), giving $\gamma_2(M) \ge (\frac{1}{2} - \delta) 2^{\Omega(\sqrt{N})}$.
- **Claim 2 (error scaling $\delta \in [2^{-c_0 N}, 1/3]$):** Take $k = 8$, $n = \lfloor r/16 \rfloor$, split $n$ into $m = \min(n, \lfloor \frac{1}{4}\log_6(1/(4\delta)) \rfloor)$ blocks of size $n' = \lfloor n/m \rfloor$, and let $\Psi = \psi_0^{\otimes m}$ where $\psi_0$ is a constant-error dual for $\mathrm{NOR}_{n'}$ ($\langle \psi_0, \mathrm{NOR}_{n'} \rangle > 1/3$, degree $d_0 = c\sqrt{n'}$). Then $\|\Psi\|_1 = 1$, $\Psi$ has pure degree $m d_0 = \Omega(\sqrt{N \log(1/\delta)})$, and $\langle \Psi, \mathrm{NOR}_{mn'} \rangle = 2(\langle \psi_0, \mathrm{NOR}_{n'} \rangle / 2)^m \ge 2 \cdot 6^{-m} \ge 4\delta$, giving $\log_2 \gamma_2(M) \ge \Omega(\sqrt{N \log(1/\delta)}) - \log_2(1/\delta) = \Omega(\sqrt{N \log(1/\delta)})$.
- **Claim 3 (deterministic $\delta = 0$ or $\delta \le 2^{-\lfloor r/16 \rfloor - 1}$):** Take $k = 8$, $n = \lfloor r/16 \rfloor$, and the explicit **parity dual** $\psi(z) = 2^{-n}(-1)^{|z|}$ (pure degree $d = n$, $\|\psi\|_1 = 1$, $\langle \psi, \mathrm{NOR}_n \rangle = 2^{1-n}$). Then $\gamma_2(M) \ge (2^{1-n} - 2^{-n}) \cdot 8^{n/2} = 2^{n/2} = 2^{\Omega(N)}$, yielding **linear $\Omega(N)$** for *both* Layer-1 primitives. $\square$

*(Independent confirmation for deterministic fixed-grid: $\mathrm{rank}_{\mathbb{R}}(f) \le (N+1)^{v-1} 2^c$ vs. $\mathrm{rank}_{\mathbb{R}}(\mathrm{DISJ}_r) = 2^r$ also immediately gives $v(C_{\mathrm{grid}} + \log N) = \Omega(N)$.)*

---

## 3. Linear $\Omega(N)$ for Randomized $D = 2, B = 1$ (No Absence) & Exact Barriers to Linearizing General Randomized Bounds

### 3.1 Theorem 2 (Linear $\Omega(N)$ at Randomized $\delta = 1/3$ for $D = 2, B = 1$, Fixed-Grid, No Absence Acceptance)
Suppose $D = 2, B = 1$, Layer 1 uses fixed-grid bounded internal ticks (cost $C_{\mathrm{grid}} = H(m+2)(p + \log N)$), and row $q_0$ rejects on absence ($h_\emptyset \equiv 0$, accepting only when a unique source row $j \in A^{(2)}_{q_0}$ triggers acceptance). Then for every coin $\omega$ and every $(X, Y) \in \{0,1\}^r \times \{0,1\}^r$, there is **at most one** witness $j \in [N]$ such that $j \in A^{(2)}_{q_0}$ and $q_0$ accepts, verifiable in $O(C_{\mathrm{grid}})$ deterministic bits. This yields an **Unambiguous Arthur–Merlin ($\mathrm{UAM}$)** communication protocol of cost $O(C_{\mathrm{grid}} + \log N)$ for Set-Intersection ($\mathrm{NDISJ}_r$). By **Göös–Pitassi–Watson** (ITCS 2015 / *Algorithmica* 2016, $\mathrm{UAM}(\mathrm{Inter}_r) = \Omega(r)$),
$$C_{\mathrm{grid}} + \log N = \Omega(N).$$
*(Why $\mathrm{UAM}$ does not generalize to $B \ge 2$, $D \ge 3$, or arbitrary absence: when $h_{\{j\}} = 1$ and $h_{\{j,k\}} = 0$, Merlin cannot certify $A^{(2)}_{q_0} = \{j\}$ without proving that all $N - 1$ other rows are inactive — a $\mathsf{coNP}$ check.)*

### 3.2 Three Structural Barriers Explaining Why General Randomized $\gamma_2$ / Möbius Proofs Stop at $\Omega(\sqrt{N})$
1. **Chebyshev $\ell_1$-Rectangle Barrier on $\mathrm{DISJ}_r$ (verified in `verify_sparse.py` Test 4):**
   Define the approximate $\ell_1$-rectangle norm $\nu_\varepsilon(F) := \min\{\sum_k |c_k| : \|F - \sum_k c_k \mathbf{1}_{R_k}\|_\infty \le \varepsilon\}$. Expanding the shifted Chebyshev polynomial $P(z) = T_{D_0}(\frac{r+1-2z}{r-1})/T_{D_0}(\frac{r+1}{r-1})$ ($D_0 = \lceil 2\sqrt{r} \rceil$, $z = \langle X, Y \rangle = \sum_{i=1}^r X_i Y_i$) into monomials $z^d = \sum_{(i_1,\dots,i_d) \in [r]^d} \mathbf{1}_{X_{i_1}=\dots=1}\mathbf{1}_{Y_{i_1}=\dots=1}$ gives an explicit signed sum of combinatorial rectangles approximating $\mathrm{DISJ}_r$ within $< 0.05$ of $\ell_1$-weight
   $$\nu_{0.05}(\mathrm{DISJ}_r) \le \frac{T_{D_0}\!\left(\frac{3r+1}{r-1}\right)}{T_{D_0}\!\left(\frac{r+1}{r-1}\right)} = 2^{O(\sqrt{r})}.$$
   Therefore **no** proof passing through a signed expansion into rectangles or $\gamma_2$-bounded atoms can ever beat $\Omega(\sqrt{N})$ on $\mathrm{DISJ}_r$.
2. **Universal Quantum / $\gamma_2$ Barrier for *Every* Single-Row Match3 Bipartition:**
   For *any* fixed bipartition $(I_A, I_B)$ of the $N$ tokens and *any* single-row Boolean Match3 task mod $N^4$, checking $\exists j \in I_A, k \in I_B : x_j + x_k \equiv -x_{q_0} \pmod{N^4}$ reduces to set intersection of two sets of size $\le N$ over $\mathbb{Z}_{N^4}$. Grover search solves this with $Q_{1/3}(F) = O(\sqrt{N}\log N)$ qubits, so by Linial–Shraibman (2009), $\log_2 \widetilde{\gamma}_{2, 1/3}(F) = O(\sqrt{N}\log N)$ across *all* single-row 2-party reductions.
3. **$t$-Block $\mathrm{XOR}_t \circ \mathrm{DISJ}_{N/(2t)}$ Degrades the Bound:**
   Taking $\mathrm{XOR}_t$ across $t$ public target rows multiplies the $\gamma_2$ upper-bound exponent by $t$ (to $O(t v(C + \log N))$), whereas $\widetilde{\deg}_{1/3}(\mathrm{XOR}_t \circ \mathrm{OR}_{N/(2t)}) = \Theta(t\sqrt{N/t}) = \Theta(\sqrt{tN})$ only yields $v(C + \log N) = \Omega(\sqrt{N/t})$, strictly worse than $t = 1$.

*Open gap:* Between our $\Omega(\sqrt{N})$ randomized lower bound and the trivial $B$-ary tree / block-$\sqrt{N}$ upper bounds achieving $(B+1)^{D-1}C = \Theta(N)$, closing the $\sqrt{N}$ vs. $N$ gap for randomized $B \ge 2$ or $D \ge 3$ with absence remains genuinely open (requiring a non-signed measure that handles absence and multi-layer nonlinear combiners).

---

## 4. Four Verified Sharp Counterexamples

All four are implemented and verified end-to-end in [`verify_sparse.py`](verify_sparse.py) (Tests 1c & 5):

| # | Relaxed Hypothesis | Explicit Counterexample on `DirectTags` | Cost Achieved |
|---|---|---|---|
| **1** | Drop monotone output rounding | Uniform weights $w \equiv 1$, $v_z = 4^z X_z$, $v_{r+z} = 2\cdot 4^z Y_z$; non-monotone 1-bit $\rho(\mu)$ checks if any base-4 digit of $N\mu$ is $3$ | $D = 1, H = 1, m = 1, p = 1$ (0 errors on all $2^{2r}$ inputs) |
| **2** | Restrict inputs to $\mathrm{UDISJ}_r$ ($|X \cap Y| \le 1$, or $\le B$) | Layer 1: $a_z$ reads $Y_z$ via $-\beta(z-z')^2$, computes $w_z = X_z \wedge Y_z$. Layer 2: $q_0$ activates on $\{a_z : w_z = 1\}$ (pair-local!) | $D = 2, B = 1, H = 1, m = 1, p = 1$ (0 errors on all $\mathrm{UDISJ}_r$; kills Razborov corruption on $\mathrm{UDISJ}_r$!) |
| **3** | Replace pair-local sparsity with **normalized** `FullHead` support $\le 1$ or top-1 `RealHead` | Same Layer 1; Layer 2 sets $t(q_0, a_z) = 200\ln R \cdot (z+1)$ if $w_z = 1$ (else $e_j = 0$) and $t(q_0, q_0) = 0$. Normalized mass $q_R(e_j / Z) > 0$ holds for **exactly 1 row** ($z_{\max}$ or $q_0$) on *every* input! | $D = 2$, normalized support $= 1$, $H = 1, m = 1, p = 1$ (0 errors on **all** $2^{2r}$ inputs of TOTAL $\mathrm{DISJ}_r$!) |
| **4** | Allow sparsity violation on 1 non-ancestor row (or $1\%$ of coins) | Row $j \notin A^{(D)}_{q_0}$ has $|A^{(D-1)}_j| = N > B$: truncated Möbius sum fails to cancel and returns $+N$ ($B = 1$) or $+\binom{N}{2}$ ($B = 2$) instead of $0$ | Destroys exact identity and $\mathbb{E}_\omega[M_\omega]$ convexity |

---

## 5. Exact Extension to Full Continuous Softmax (`RealHead.head`)

By **Counterexample 3**, full continuous softmax (`RealHead.head`) **cannot** be covered unconditionally (even with exact top-1 concentration $> 1 - R^{-199}$!), because priority-weighted $\arg\max$ solves total $\mathrm{DISJ}_r$ at $D = 2, H = 1, m = 1, p = 1$.

However, Theorem 1 **extends with zero loss to full continuous softmax** (`RealHead.head`, strictly positive weights $e^{t_{i,h,j}} > 0$ on all $N$ tokens) under **Pair-Local Gapped Heavy-Hitter Stability** in layers $\ell = 2, \dots, D$:
- Each row $i$ and head $h$ has a **state-local threshold** $\theta^{(\ell)}_{i,h}(s^{(\ell-1)}_i, i, \omega)$ such that $A^{(\ell)}_i := \{j : \exists h, \langle q_{i,h}, k_{j,h} \rangle \ge \theta^{(\ell)}_{i,h}\}$ has $|A^{(\ell)}_i| \le B$ on every input/coin/row (strictly pair-local!).
- Whenever $A^{(\ell)}_i \neq \emptyset$ (e.g., always guaranteed by self-attention or a public BOS anchor in $A^{(\ell)}_i$), the tail weight satisfies $\sum_{j \notin A^{(\ell)}_i} e^{\langle q_{i,h}, k_{j,h} \rangle} \le \frac{\eta}{2} \sum_{j \in A^{(\ell)}_i} e^{\langle q_{i,h}, k_{j,h} \rangle}$ (automatically implied by a score gap $\max_j t_{i,h,j} \ge \theta_{i,h} + \ln(2N/\eta)$), and when $A^{(\ell)}_i = \emptyset$, the softmax mean lies within $\eta V$ of a state-local default.
- Every pre-rounding coordinate $\mu_{i,h,o}$ with $|v_{j,o}| \le V$ has rounding margin $> \eta V$.

Under these conditions, dropping all tail rows $j \notin A^{(\ell)}_i$ perturbs every $\mu_{i,h,o}$ by $\le \eta V$, leaving all rounded outputs and next states **identically unchanged** (verified in `verify_sparse.py` Test 5d), so all three bounds of Theorem 1 apply directly to full continuous softmax.

---

## 6. Closest Prior Art

- **Factorization norms & `GT`:** Mathias (1993, exact $\gamma_2$ of triangular matrices $\sim \frac{2\ln 2}{\pi} n$); Linial–Mendelson–Schechtman–Shraibman (2007) and Linial–Shraibman (STOC 2007 / *RSA* 2009, $\gamma_2$ lower bounds for randomized & quantum communication, Kraft bound $\gamma_2 \le 2^{c/2}$); Lee–Shraibman (*FnT TCS* 2009).
- **Pattern matrices & Disjointness:** Paturi (1992); Razborov (1992, corruption on $\mathrm{UDISJ}_r$; 2003, $Q_\varepsilon(\mathrm{DISJ}_r) = \Omega(\sqrt{r})$); Buhrman–Cleve–de Wolf–Zalka (FOCS 1999, small-error approximate degree of $\mathrm{OR}_n$); Sherstov (STOC 2008 / *SIAM J. Comput.* 2011, pattern matrix method for $\mathrm{DISJ}_r$; 2012, $\mathrm{XOR}_t \circ \mathrm{OR}_r$).
- **Unambiguous & nonnegative rectangle bounds:** Jain–Klauck (CCC 2010, smooth rectangle bound); Kol–Moran–Shpilka–Yehudayoff (ICALP 2014 / *CC* 2019, $\log \mathrm{rank}_+^\varepsilon \asymp \mathrm{srec}_\varepsilon$, quasipolynomial gap for $\mathrm{NDISJ}_r$); Göös–Pitassi–Watson (ITCS 2015 / *Algorithmica* 2016, $\mathrm{UAM}(\mathrm{Inter}_r) = \Theta(n)$).
- **Transformer communication lower bounds:** Sanford–Hsu–Telgarsky (NeurIPS 2023; ICML 2024); Alman–Song (NeurIPS 2023); Peng–Narayanan–Papadimitriou (2024); Chen–Peng–Wu (2024/2025). The combination of backwards multi-layer product-poset Möbius inversion over pair-local sparse attention with $\gamma_2$/Sherstov duals appears **novel** in the transformer lower-bound literature.
