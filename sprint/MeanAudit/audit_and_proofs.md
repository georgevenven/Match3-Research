# Adversarial Audit, Sharp Impossibility Bounds, Improvements, and Unrestricted-Decision Barriers

All proofs and counterexamples below are verified by exact finite checks in [verify_audit.py](verify_audit.py) (output in [verify_audit.txt](verify_audit.txt)).

---

## 1. Adversarial Audit of the Four Documents and Primary Sources

### 1.1 `sprint/mean_histories.md`
* **Lindemann–Weierstrass germ uniqueness (lines 13–17):** Sound. By Lindemann–Weierstrass (Baker 1975, *Transcendental Number Theory*, Ch. 1, Thm. 1.4), exponentials of distinct algebraic numbers are linearly independent over $\overline{\mathbb{Q}}$. For algebraic $s_j, v_j$, $y(1) = y'(1) \iff \sum_{j,k} (v_j - v'_k) e^{s_j + s'_k} = 0$ forces each grouped coefficient to vanish, hence $Y = A/B$ agrees in $\mathrm{Frac}(\overline{\mathbb{Q}}[\mathbb{R}])$ and $y(t) \equiv y'(t)$ for all real $t$.
* **Vandermonde separating order and derivative tree (lines 19–28):** Sound. Cross-multiplication yields at most $N^2$ distinct exponentials; since $B(0) = N > 0$ is a known constant, Leibniz's rule preserves the order of vanishing of $y(t) - y'(t)$ at $t = 0$, so a separating order $l \le N^2 - 1$ exists. Along any false branch, the first wrong split multiplies by $0$, and—crucially for equation (3)—even off-branch evaluations of equation (1) use valid branch derivatives $c_a^{(\text{branch})}$ obeying $|c_a^{(\text{branch})}| \le V (2U)^a a!$, so the per-source bound $|t_j| \le N^{-1} V (2U)^l l!$ holds globally on all inputs.
* **Final receiver bound (2) (lines 42–53):** Sound. The path bound $T(L-1) \le 2^{L-1}$ follows by induction from $s \le 2^{s-1}$ ($s \ge 1$). Masked inputs with guaranteed nonzero denominator keep $E(A) = 0 \iff y = y'$ with at most two genuine source states per summand.
* **Multi-layer bound (3) (lines 55–72):** The algebra of $N^{l+1} c_l \in \mathbb{Z}$, the induction bound $2^{-l}/l! + \sum_{i=1}^l 2^{-i}/i! \le 1/8 + e^{1/2} - 1 < 1$ for $l \ge 2$, the Lagrange factor bound $2V(2U)^l l! N^l = 2^{O(G)}$, and the telescoping exponent $\sum_{a=2}^D (L_a - 1)\prod_{b>a} L_b = K - 1$ are all sound.
* **Audited scope gaps in `mean_histories.md`:**
  1. **Receiver-only shift and commensurate scores (line 57):** The "common shift" subtracted from scores must depend only on the receiver node (never on the sources, e.g. $\max_j s_j$), otherwise $s_j - \sigma$ ceases to be pairwise. More importantly, line 57 restricts all scores at a node to integer multiples of a **single** nonzero algebraic scale $\lambda$ (ruling out incommensurable algebraic scores like $\{1, \sqrt{2}\}$). We remove this single-scale restriction unconditionally in **Theorem 3** (Section 3).
  2. **Interspersing `signed_profiles.md` queries (line 32):** Applies only to the unbounded-coefficient bullets (ordinary $h$-bit Layer 1 or conditional `comparison_wires.md`), **not** to equation (3), since arbitrary few-total real queries lack a $G$ bound.
  3. **Impossibility of removing $d_0 / G$ via local bounded-norm expansions:** Proved sharply in **Theorems 1–2** (Section 2).

### 1.2 `sprint/comparison_wires.md`
* **Elementary reduction (lines 17–37):** Completely sound over every field $\mathbb{F}$ (including small characteristic). Disjointness of the at most $n + 2$ blocky matrices for a weak comparison (and $n + 1$ for strict) guarantees $0/1$ sums with no modular cancellation; multiplying two comparisons for a monotone rounding cell preserves disjointness and gives at most $(n+2)^2$ blocky matrices; each scaled blocky matrix uses at most $2T$ wires in a depth-2 linear circuit, yielding at most $2T(1 + NB)^K$ wires.
* **Primary source audit (lines 9, 21):**
  * Blocky matrices and blocky rank: Hambardzumyan, Hatami, and Hatami (*Dimension-free bounds and structural results in communication complexity*) and Avraham–Yehudayoff (ECCC 2022/137; *Comput. Complex.* 2024).
  * Depth-2 linear circuit wire bound for $R_n$: Tomar ([Hexagon v4, Theorem 4.12(a)](https://hexagonmath.org/pdf/2612.00225v4#page=40)), **explicitly conditional on Hypothesis F** (2D Euclidean spectral prices over every field), referencing the recent OpenAI preprint (*Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Nov. 24, 2026). No unconditional $T^{1+\delta}$ depth-2 linear-circuit lower bound for $R_n$ is currently established in the classical literature; all unconditional bounds below avoid this dependency completely.

### 1.3 `sprint/zeros.md` (including the Subspace Section)
* **Weighted disjointness test (3) (lines 33–42):** Sound. For $U = \frac{1}{3}\bigl(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\bigr)$, $\mu = (2/3, 1/3)$, $W = \frac{1}{6}\bigl(\begin{smallmatrix}2&2\\2&-1\end{smallmatrix}\bigr)$, $M = D^{-1} W D^{-1}$ satisfies $M^2 = \frac{3}{4} I$, so $\|M\|_{\mathrm{op}} = \sqrt{3}/2$, and $\|D^{\otimes n} F D^{\otimes n}\|_* \le \gamma_2(F)$ by factoring and Cauchy–Schwarz. Related to de Wolf's nondeterministic rank method and Linial–Shraibman's $\gamma_2$ framework.
* **Coefficient energy (4) (lines 44–66):** Sound by Lindemann–Weierstrass.
* **Subspace section (5) (lines 68–84):** Sound, with two minor clarifications:
  1. Selecting an $\mathbb{R}$-basis of $\mathrm{span}_{\mathbb{R}}(S_{\text{acc}})$ from the accepted vectors themselves produces a subspace $V \subseteq W$ agreeing with $W$ on the finite disjointness family; rescaling each coordinate by its own receiver-dependent grid unit preserves linear-subspace membership, and multiplying all $D_0$ coordinates by a common nonzero input-dependent scalar ($\prod_{h=1}^{H_2} B_h$) preserves the row space. Expanding each $(a_0+1)\times(a_0+1)$ minor keeps rows $1,\dots,a_0$ constant, so each summand of $E(\det)$ depends on the receiver and at most $2q$ genuine sources, giving $\log_2 \gamma_2(F) = O((1+q)KJ + D_0(u + \log_2(2 P D_0)))$.
  2. **Scope clarification on line 84:** When absorbing an arbitrary real linear value projection $v_{h,c,j} = \sum_{r=1}^{d_{\text{state}}} M_{h,c,r} z_{j,r}$ into the subspace equations, the augmented feature count becomes $D_0 = 1 + H_2 d_{\text{state}}$ (charging the number of grid state coordinates $d_{\text{state}}$, not $m_2$).
  3. **Empty accepted set (line 76):** For ordinary linear subspace membership, $0 \in W$ automatically, so $S_{\text{acc}} = \emptyset$ already forces $\Phi(x) \neq 0$ on every input; the $1$-column minor sum $\sum_c E(\tilde{\Phi}_c(x))$ is then strictly positive everywhere without needing an extra constant coordinate.

### 1.4 `sprint/signed_profiles.md`
* **Dissociated-set argument (lines 25–47):** Sound. Uses Lev–Yuster (arXiv:1005.0155) for maximal dissociated subsets in $\mathbb{Z}^R$. The bound $2^d \le (d+1)^R \implies d \le 4R\log_2(2R)$ holds for all $R \ge 1$ because $\log_2(d+1)/d$ is strictly decreasing on $d \ge 1$ and $4R\log_2(2R) + 1 < 16R^4$. Equal Hamming weight and distance $\ge m/8$ force $\ge m/16$ active $(1,1)$ pairs per alternative.
* **Residues mod $p_0^{a_i}$ (lines 69–80):** Sound via $(1+z)^{p_0^{a_i}} = 1 + z^{p_0^{a_i}}$ over $\mathbb{F}_{p_0}$. Correctly notes that all residue layers must share one prime $p_0$, and cannot be mixed freely with real-field expansions across layers.

---

## 2. Sharp Impossibility of Removing $d_0 / G$ via Local Bounded-Norm Expansions

We prove that the $\Omega(d_0 g)$ dependence in `mean_histories.md` (3) is **not an artifact of Taylor differentiation at $t=0$**: **no** exact—or even $4^{-k-1}$-approximate—$k$-source real expansion of the branch indicator $\mathbf{1}[y(x) = y^{(1)}]$ can avoid coefficient magnitude $2^{\Omega(d_0 g)}$, even when there are only **$s = 2$** possible exact outputs and **$u = 0$** ($v_i \in \{-1, +1\}$). In particular, neither **character projections** nor **finite differences** can remove $d_0 / G$ from `mean_histories.md` (3).

### Theorem 1 (Sharp $k$-source coefficient lower bound for $s = 2$ normalized queries)
Fix integers $d \ge 1$, $k \ge 1$, and $M = 2^g \ge 4 d \cdot 2^d$. Set $m = 2k$ and $N = m \cdot 2^d = 2k \cdot 2^d$. Consider inputs $x = ((s_1, v_1), \dots, (s_N, v_N))$ with integer scores $s_i \in \{0, 1, \dots, M + 2^d - 1\}$ and values $v_i \in \{-1, +1\}$ ($u = 0$), promised to satisfy $y(x) \in \{y^{(0)}, y^{(1)}\}$ ($s = 2$), where
$$y^{(0)} = 0, \qquad y^{(1)} = \frac{\sum_{j=0}^{2^d - 1} (-1)^{\mathrm{popcount}(j)} e^j}{\sum_{j=0}^{2^d - 1} e^j}.$$
Let $F(x) = \sum_{S \subseteq [N],\, |S| \le k} g_S(z_S)$ be any real $k$-source sum with $B := \max_{|S| \le k} \|g_S\|_\infty$ such that $|F(x) - \mathbf{1}[y(x) = y^{(1)}]| \le \epsilon$ on all promised inputs, where $\epsilon = 0$ (exact) or $0 \le \epsilon \le \bigl(4 \binom{2k-1}{k}\bigr)^{-1}$ (in particular $\epsilon \le 4^{-k-1}$). Then:
$$\log_2 B \ge d g - d(k - 1) - \frac{d^2}{2} - d \log_2(4d) - k \log_2(8k) - O(1).$$
For $k \le g/4$ and $g \ge 2d$, this gives $\log_2 B = \Omega(d_0 g)$ (matching the $d_0 g$ term in `mean_histories.md` (3), since $d_0 = d$). Moreover, since $\sum_{|S| \le k} \gamma_2(g_S \circ Z_S) \ge \max_S \|g_S \circ Z_S\|_\infty$, any $\gamma_2$-norm proof summing $k$-source terms incurs $\log_2 \gamma_2 = \Omega(d_0 g)$ whenever the shifted copies are realized by Layer 1.

#### Proof
1. **Symmetrization:** Because the promise $y(x) \in \{y^{(0)}, y^{(1)}\}$ is $S_N$-invariant, averaging $\overline{F}(x) = \frac{1}{N!}\sum_{\pi \in S_N} F(\pi \cdot x)$ preserves $| \overline{F}(x) - \mathbf{1}[y(x)=y^{(1)}] | \le \epsilon$ and gives
   $$\overline{F}(x) = \sum_{r=0}^k \sum_{1 \le i_1 < \dots < i_r \le N} h_r(z_{i_1}, \dots, z_{i_r}), \qquad \|h_r\|_\infty \le B.$$

2. **Reduction to a degree-$\le k$ polynomial in $(n_s, d_s)$:** Let $\mathcal{S} = \{0, \dots, M + 2^d - 1\}$, $n_s = \#\{i : s_i = s\}$, and $d_s = \sum_{i : s_i = s} v_i$. Writing $\sum_{i_1 < \dots < i_r} h_r = \frac{1}{r!} \sum_{\text{distinct } \vec{i}} h_r$ and applying Möbius inversion on the partition lattice $\Pi_r$,
   $$\frac{1}{r!} \sum_{\text{distinct } i_1,\dots,i_r} h_r(z_{i_1},\dots,z_{i_r}) = \frac{1}{r!} \sum_{\pi \in \Pi_r} \mu(\hat{0}, \pi) \sum_{j_1,\dots,j_{|\pi|} \in [N]} \tilde{h}_\pi(z_{j_1},\dots,z_{j_{|\pi|}}).$$
   Since $|\mu(\hat{0}, \pi)| = \prod_{b \in \pi} (|b| - 1)!$ counts permutations with cycle partition $\pi$, we have $\frac{1}{r!} \sum_{\pi \in \Pi_r} |\mu(\hat{0}, \pi)| = 1$. Expanding $n_s^{(\pm 1)} = (n_s \pm d_s)/2$ in each factor yields
   $$\overline{F}(n, d) = \sum_{u + v \le k} \sum_{\vec{s} \in \mathcal{S}^u,\, \vec{t} \in \mathcal{S}^v} C_{u,v}(\vec{s}; \vec{t}) \prod_{a=1}^u d_{s_a} \prod_{b=1}^v n_{t_b}, \qquad \|C_{u,v}\|_\infty \le \binom{u+v}{u} (k + 1) B.$$

3. **Simplex-lattice Lagrange bound (exact and approximate):** Let $\Delta_M = \{x \in \mathbb{R}_{\ge 0}^{M+1} : \sum_{\delta=0}^M x_\delta = 1\}$. Any polynomial $R(x)$ of degree $\le k$ on $\Delta_M$ is uniquely determined by its values on the lattice $L_k = \{\alpha / k : \alpha \in \mathbb{Z}_{\ge 0}^{M+1},\, \sum \alpha_\delta = k\}$ via the Lagrange basis
   $$L_\alpha(x) = \prod_{\delta=0}^M \binom{k x_\delta}{\alpha_\delta}, \qquad R(x) = \sum_{\alpha \in L_k} L_\alpha(x) R(\alpha / k).$$
   (Indeed, for $\alpha \neq \beta \in L_k$ with $\sum \alpha = \sum \beta = k$, some coordinate has $\beta_\delta < \alpha_\delta$, making $\binom{\beta_\delta}{\alpha_\delta} = 0$, while $L_\alpha(\alpha/k) = 1$.) For all $y \ge 0$ and $a \in \mathbb{Z}_{\ge 0}$, $|y - j| \le y + j$, so $|\binom{y}{a}| \le \binom{y + a - 1}{a}$. By Chu–Vandermonde, the Lebesgue constant on $\Delta_M$ is independent of $M$:
   $$\sum_{|\alpha| = k} |L_\alpha(x)| \le \sum_{|\alpha| = k} \prod_{\delta=0}^M \binom{k x_\delta + \alpha_\delta - 1}{\alpha_\delta} = [t^k](1 - t)^{-k\sum x_\delta} = \binom{2k - 1}{k}.$$
   Hence if $|R| \le \epsilon$ on $L_k$, then $|R(x)| \le \binom{2k-1}{k} \epsilon$ for **all** $x \in \Delta_M$ (and $R \equiv 0$ when $\epsilon = 0$).

4. **Zero-mean inputs kill the pure-$n$ part:** For every $Z \in \mathbb{Z}_{\ge 0}^{|\mathcal{S}|}$ with $\sum_s Z_s = k$, the input having $2^d Z_s$ pairs of $(s, +1)$ and $(s, -1)$ has $N = 2k \cdot 2^d$ sources, $n = 2 \cdot 2^d Z$, and $d \equiv 0$, so $y(x) = 0$ and $|\overline{F}(n, 0)| \le \epsilon$. Applying Step 3 to $Z \mapsto \overline{F}(2 \cdot 2^d Z, 0)$ yields $|\overline{F}(n, 0)| \le \binom{2k-1}{k} \epsilon$ for **every** $n \in \mathbb{R}_{\ge 0}^{|\mathcal{S}|}$ with $\sum_s n_s = N$.

5. **Multi-copy shifted Thue–Morse inputs and dual convolution test vector:** Let $p_j = (-1)^{\mathrm{popcount}(j)}$ and $q_j = 1$ for $0 \le j < 2^d$. For any $\vec{\Delta} = (\Delta_1, \dots, \Delta_m) \in \{0, \dots, M\}^m$, let $x_{\vec{\Delta}}$ be the superposition of $m$ shifted Thue–Morse copies $(j + \Delta_a, p_j)$. The factor $\sum_{a=1}^m e^{\Delta_a}$ cancels in $y(x_{\vec{\Delta}})$, so $y(x_{\vec{\Delta}}) = y^{(1)}$ and $|\overline{F}(x_{\vec{\Delta}}) - 1| \le \epsilon$. Writing $X_\delta = \#\{a \in [m] : \Delta_a = \delta\}$, we have $n_s(X) = \sum_\delta X_\delta q_{s-\delta}$ and $d_s(X) = \sum_\delta X_\delta p_{s-\delta}$, so $P(X) := \overline{F}(n(X), d(X))$ is a degree-$\le k$ polynomial satisfying $|P(X) - 1| \le \epsilon$ on all integer $X \ge 0$ with $\sum X_\delta = m = 2k$ (which contains $2 L_k$). By Step 3, for **every** real vector $X \in \mathbb{R}_{\ge 0}^{M+1}$ with $\sum X_\delta = m$,
   $$|P(X) - 1| \le \binom{2k - 1}{k} \epsilon.$$
   Construct the nonnegative convolution $w = u_0 * u_1 * \dots * u_{d-1}$, where $u_a = \mathbf{1}_{[0, K_a 2^a - 1]}$ and $K_a = \lfloor M / (d \cdot 2^a) \rfloor \ge 4$. Then $\mathrm{supp}(w) \subseteq [0, M]$, $\|w\|_1 = \prod_{a=0}^{d-1} (K_a 2^a)$, and the adjoint $\mathcal{D}^* = \prod_{a=0}^{d-1} (I - T^{-2^a})$ satisfies
   $$\|\mathcal{D}^* w\|_1 \le \prod_{a=0}^{d-1} \|(I - T^{-2^a}) u_a\|_1 = \prod_{a=0}^{d-1} (2 \cdot 2^a) \implies \eta := \frac{\|\mathcal{D}^* w\|_1}{\|w\|_1} \le \prod_{a=0}^{d-1} \frac{2}{K_a} \le \left(\frac{4d}{M}\right)^d 2^{d(d-1)/2}.$$
   Set $\tilde{w} := m w / \|w\|_1$ (so $\sum \tilde{w}_\delta = m$). Then $\|d(\tilde{w})\|_1 = m \eta$, $\|n(\tilde{w})\|_1 = m \cdot 2^d = N$, and by Steps 4–5,
   $$\frac{1}{2} \le 1 - 2\binom{2k-1}{k}\epsilon \le |\overline{F}(n(\tilde{w}), d(\tilde{w})) - \overline{F}(n(\tilde{w}), 0)| \le \sum_{r=1}^k \sum_{u=1}^r \binom{r}{u}(k+1) B \cdot (m\eta)^u N^{r-u}.$$
   Since $m \eta \le N$, $\sum_{u=1}^r \binom{r}{u} (m\eta)^u N^{r-u} \le r m \eta (2N)^{r-1}$, giving
   $$\frac{1}{2} \le (k+1)^3 m \eta (2N)^{k-1} B \implies B \ge \frac{\eta^{-1}}{2 (k+1)^3 m (2N)^{k-1}}.$$
   Substituting $N = 2k \cdot 2^d$ and $\eta^{-1} \ge (M/(4d))^d 2^{-d(d-1)/2}$ yields the claimed lower bound. $\square$

### Why Character Projections and Finite Differences Fail
1. **Linear character projections:** For any unitary character $\chi : (\mathbb{R}, +) \to \mathbb{T}$, the cleared difference $F_{\alpha, \chi}(x) = \sum_{j=1}^N (v_j B_\alpha(\chi) - A_\alpha(\chi)) \chi(s_j)$ vanishes on $y = y^{(\alpha)}$, but equals $(y^{(\beta)}_\chi - y^{(\alpha)}_\chi) B(x)(\chi) B_\alpha(\chi)$ on $y = y^{(\beta)}$, retaining the input-dependent denominator $B(x)(\chi)$. Integrating against **any** kernel $K(\chi)$ yields $\int K(\chi) F_{\alpha,\chi}(x)\,d\mu(\chi) = \sum_j (v_j \widehat{K}(-s_j) - \widehat{K \cdot y^{(\alpha)}}(-s_j))$, which is a $1$-source function—hence directly subject to Theorem 1's $\Omega(d_0 g)$ lower bound!
2. **Quadratic character projections (Parseval = energy $E(A)$):** Integrating $|F_{\alpha,\chi}(x)|^2$ over the dual group $\widehat{\Gamma}$ recovers Parseval's identity $E(A) = \sum_\gamma (\sum_{s_j + s'_k = \gamma} (v_j - v'_k))^2$, eliminating $d_0$ and $g$. However, $E(A)$ has **input-dependent positive amplitude** ($m \cdot 2^d$ when shifts are separated vs. $m^2 \cdot 2^d$ when shifts coincide). As verified in `test_unnormalized_energy_composition_failure()` of [verify_audit.py](verify_audit.py), substituting unnormalized branch weights $W_{i, \beta} \in \{0\} \cup \mathbb{Z}_{\ge 1}$ into a signed Layer-3 zero test $A_3 = (+1)e^0 + (-1)e^0 = 0$ destroys cancellation: $(W_1 - W_2)^2 > 0$ on a YES input.
3. **Modular characters $\mathbb{Z}/P\mathbb{Z}$:** Over $\mathbb{C}$, $z^P - 1$ has only simple roots, destroying derivative multiplicity $> 1$ at $z = 1$; over $\mathbb{F}_P$, $z^{P^a} - 1 = (z - 1)^{P^a}$ preserves multiplicity, but loses the real $\gamma_2$ norm (reverting to `comparison_wires.md`).
4. **Finite differences:** Evaluating or differencing $y(t)$ at $t \neq 0$ has input-dependent denominator $B(t) = \sum e^{t s_j}$ (non-additive); near $t = 0$, separating order-$d_0$ differences still forces scaling by $t^{-d_0} \ge U^{d_0}$. Divided/Lagrange differences over the $s$ outputs give $\prod_{\beta \neq \alpha} \frac{A - y^{(\beta)} B}{y^{(\alpha)} - y^{(\beta)}} = \mathbf{1}[y = y^{(\alpha)}] B^{s-1}$, again multiplying by the input-dependent $B^{s-1}$ (which is exponential in $2^g$).

### Theorem 2 (Prouhet–Tarry–Escott amplification: $d_0 = \Omega(\sqrt{N/\log N})$ at $u = 0$)
Replacing Thue–Morse by a Prouhet–Tarry–Escott difference $\sum_{a \in A} [a] - \sum_{b \in B} [b] = (1 - [1])^{d_0} R([1])$ with $|A| = |B| = N_0 / 2$ and $A, B \subset \{0, \dots, U\}$ yields:
* By pigeonhole on $\{0, \dots, 2 N_0\}$, $\binom{2N_0}{N_0/2} > \prod_{l=1}^{d_0-1} (N_0 (2N_0)^l)$ gives $d_0 = \Omega(\sqrt{N_0 / \log N_0})$ even at $u = 0$ ($v_j \in \{\pm 1\}$) and $U = 2N_0$ (explicit ideal solutions verified in [verify_audit.py](verify_audit.py): $d_0 = 6$ at $N_0 = 12$ and $d_0 = 7$ at $N_0 = 14$, both already exceeding $\log_2 N_0$).
* Using the $d_0$-fold boxcar convolution $w = u^{*d_0}$ with $L = \lfloor M / d_0 \rfloor$, $\|\mathcal{D}^* w\|_1 / \|w\|_1 \le \|R\|_1 (2/L)^{d_0} \le N_0 (2 U d_0 / M)^{d_0}$. Thus even for **polynomial** shift range $M = 8 U d_0 \le \mathrm{poly}(N)$ (achievable by a $J = O(\log N)$ Layer 1!), every $k$-source indicator (for $k = O(1)$) must satisfy $\log_2 B = \Omega(d_0) = \Omega(\sqrt{N / \log N})$ (and $\Omega(\sqrt{N \log N})$ at $M = N^3$).

---

## 3. Unconditional Improvements (No Provisional Spectral Results)

### Theorem 3 (Removing the single-scale commensurate-score assumption in `mean_histories.md` (3))
In `mean_histories.md` (3), suppose at each query node (with fixed receiver state and prefix, and $s$ conditional exact answers) the scores lie in $\sigma + \sum_{a=1}^r \mathbb{Z} \lambda_a$ for arbitrary $\mathbb{Q}$-linearly independent real algebraic numbers $\lambda_1, \dots, \lambda_r$ (arbitrary rank $r \ge 1$) and receiver-dependent shift $\sigma$, with integer coordinates obeying $\sum_{a=1}^r |m_{j,a}| \le 2^g$ (value units as in `mean_histories.md` (3), bounded by $2^u$). If every split of the original real-score derivative tree uses order at most $d_0$, then `mean_histories.md` (3) holds **unconditionally** with **no dependence on the $\mathbb{Q}$-rank $r$** and with
$$G' = u + 1 + (d_0 + 1)\big(g + \log_2(2 N (d_0 + 1) s^2)\big), \qquad K(J + G') = \Omega(N).$$

#### Proof
Subtract the receiver-dependent shift $\sigma$ (canceling $e^\sigma$ in numerator and denominator). Let $\Gamma = \sum_{a=1}^r \mathbb{Z} \lambda_a \cong \mathbb{Z}^r$. For every pair of distinct conditional answers $1 \le \alpha < \beta \le s$, let $r_{\alpha,\beta}$ be the vector component separating them at their lowest common ancestor in the original derivative tree, at first separating order $l_{\alpha,\beta} \le d_0$. By Leibniz's rule and $B_\alpha(0) B_\beta(0) = N^2 > 0$, the cross-multiplied numerator $\Delta_{\alpha,\beta}(t) = \sum_{j,k} (v_j^{(\alpha)} - v_k^{(\beta)}) e^{\langle m_j^{(\alpha)} + m_k^{(\beta)}, \lambda \rangle t}$ in component $r_{\alpha,\beta}$ has nonvanishing $l_{\alpha,\beta}$-th derivative at $t = 0$. Therefore the homogeneous degree-$l_{\alpha,\beta}$ polynomial
$$P_{\alpha,\beta}(c_1, \dots, c_r) := \sum_{j,k} (v_j^{(\alpha)} - v_k^{(\beta)}) \langle m_j^{(\alpha)} + m_k^{(\beta)}, c \rangle^{l_{\alpha,\beta}}$$
is nonzero (since $P_{\alpha,\beta}(\lambda) \neq 0$). Draw $c \in \{1, \dots, Q\}^r$ uniformly with $Q = \binom{s}{2} d_0 + 1$. By DeMillo–Lipton–Schwartz–Zippel and a union bound,
$$\Pr\big[\exists \alpha < \beta : P_{\alpha,\beta}(c) = 0\big] \le \sum_{\alpha < \beta} \frac{l_{\alpha,\beta}}{Q} \le \frac{\binom{s}{2} d_0}{Q} < 1.$$
Fix such a $c$ and define the additive homomorphism $\phi : \Gamma \to \mathbb{Z}$ by $\phi(\sum m_a \lambda_a) = \langle m, c \rangle$.
1. Because $\phi_* : \mathbb{C}[\Gamma] \to \mathbb{C}[\mathbb{Z}]$ is a ring homomorphism and $\phi_*(B(x))(0) = N > 0$, every input $x$ with $y(x) = y^{(\alpha)}$ maps to the exact projected quotient $\tilde{y}(x) = \tilde{y}^{(\alpha)}$.
2. Because $P_{\alpha,\beta}(c) \neq 0$ for all $\alpha < \beta$, every pair of distinct projected answers disagrees at some derivative order $\le l_{\alpha,\beta} \le d_0$ (splitting earlier only lowers the order).
3. Every projected score is an integer of magnitude $|\phi(s_j)| \le \sum_{a=1}^r |m_{j,a}| \cdot Q \le Q \cdot 2^g$, increasing $g$ by at most $\log_2 Q \le \log_2(s^2 (d_0 + 1))$.
Applying `mean_histories.md` (3) to the projected integer scores proves $K(J + G') = \Omega(N)$. $\square$

### Corollary (Final-receiver query trees with arbitrary-precision subspace leaves)
In `mean_histories.md` (2), each rejecting leaf of the final receiver's exact-mean query tree can additionally terminate in a `zeros.md` (5) linear subspace test (with arbitrary real coefficients, $D_0$ features, $P$ terms, $q$ sources), simply by multiplying the path's energy product with the leaf's minor-energy sum. This retains $0$ on acceptance and $\ge 1$ on rejection with no $d_0$ or $g$ cost, giving $L(J + u + \log(2Nm_2)) + (1+q)J + D_0(u + \log(2PD_0)) = \Omega(N)$.

---

## 4. Exact Outputs vs. Rounded Outputs: Sharp Separations

1. **Bounded rounded outputs ($s_{\text{rounded}} = 2$) vs. maximal multilinear degree ($K = n$):**
   For $x \in \{0,1\}^n$ and $p \ge 1$, set $N = n + 1$ with uniform scores $s_j = 0$, $v_0 = 2^{-p}$, and $v_j = 2^{-p} - x_j \cdot 2^{-p-1}$ ($j = 1, \dots, n$). Then $y(x) = 2^{-p} - \frac{2^{-p-1}}{n+1}\sum_{j=1}^n x_j$.
   * Under **standard floor rounding** $\lfloor 2^p y(x) \rfloor$: $\lfloor 2^p y(x) \rfloor = \mathbf{1}[x = 0^n] = \prod_{j=1}^n (1 - x_j)$, which has **$s_{\text{rounded}} = 2$** outputs $\{0, 1\}$, yet **exact multilinear degree $n$** over every field (versus $s_{\text{exact}} - 1 = n$ since $s_{\text{exact}} = n + 1$).
2. **Exponentially many exact YES means inside ONE floor cell ($r_{\text{rounded}} = 1$ vs. $r_{\text{exact}} = 2^n - 1$):**
   With $s_0 = 0, v_0 = 0$ and $s_i = -100 i, v_i = -x_i$ ($i = 1, \dots, n$), $y(x) = 0$ iff $x = 0^n$, while all $2^n - 1$ nonzero $x$ give pairwise distinct exact means (by Lindemann–Weierstrass) in $(-1, 0)$, all mapping to the **single** floor value $\lfloor y(x) \rfloor = -1$. Counting rounded YES values would falsely assign $r = 1$ in `zeros.md` (1).
3. **Unique-Disjointness separation ($s_{\text{exact}} = 2$, $r = 1$, $d_0 = g = u = 0$):**
   Under a unique-hit promise $|a \cap b| \in \{0, 1\}$ on the single-target disjointness cube, the $H_1 = m_1 = p_1 = 1$ Layer 1 of Theorem B1 below produces $Z_i = a_i b_i$, and a **uniform** Layer 2 ($s_j \equiv 0$, $v_j = Z_j$) outputs $y \in \{0, 1/N\}$—achieving $s_{\text{exact}} = 2$, $r = 1$, $d_0 = g = u = 0$, $K = 2$, $J = O(\log N)$! Thus multi-hit inputs ($|a \cap b| \ge 2$) are strictly necessary in `zeros.md`, `mean_histories.md`, `signed_profiles.md`, and `comparison_wires.md`.

---

## 5. Genuine Attack and Structural Barriers for Unrestricted Decisions

We establish three sharp upper-bound barriers that pinpoint exactly where any genuine lower bound for unrestricted decisions (such as 1-bit monotone rounding / thresholds) must live.

### Theorem B1 (Exact 2-layer $O(1)$-width solver on the single-target Disjointness cube)
On the single-target Disjointness embedding used in `zeros.md`, `comparison_wires.md`, `mean_histories.md`, `signed_profiles.md`, `sparse_layers.md`, and `normalization.md` (with public positions—or even without positions, since $x_t$ and the matching residues $A_i^1 + B_i^1 \equiv -x_t \pmod M$ are fixed before $(a,b)$ are drawn), there is an **exact deterministic 2-layer Transformer** with:
* **Layer 1:** $H_1 = 1$, $m_1 = 1$, $p_1 = 1$ (threshold at $1/2$), integer scores in $\{0, L\}$ with $L = \lceil \ln(4N) \rceil + 1$, values in $\{0, 1\}$, stability margin $\eta_1 = 1/4$;
* **Layer 2:** $H_2 = 1$, $m_2 = 1$, $p_2 = 1$ (threshold at $1/2$), integer scores in $\{0, L\}$, values in $\{0, 1\}$, stability margin $\eta_2 = 1/4$,
that solves $R_n(a,b)$ **exactly on every $(a,b) \in \{0,1\}^{2n}$** (and similarly solves the $T$ disjoint blocks of `direct-product.md`).

*Proof:* In Layer 1, Alice row $i \in [n]$ assigns score $L$ to partner row $n+i$ (value $b_i$) and score $0$ elsewhere. Its exact mean is $\frac{b_i e^L + \sum_{j \neq i} b_j}{e^L + N - 1}$, which lies in $[0, 1/4)$ when $b_i = 0$ and $(3/4, 1]$ when $b_i = 1$. Rounding at $1/2$ ($\eta_1 = 1/4$) recovers $b_i$, and the local map sets $Z_i = a_i b_i \in \{0,1\}$. In Layer 2, target $t$ assigns score $L \cdot Z_j$ and value $Z_j$, giving mean $0$ if $a \cap b = \emptyset$ and $\ge \frac{e^L}{e^L + N - 1} > 3/4$ if $a \cap b \neq \emptyset$ ($\eta_2 = 1/4$). $\square$

**Consequence:** No proof restricting to the fixed-target Disjointness cube (or disjoint multi-block copies) can prove *any* $\omega(1)$ lower bound for unrestricted (even 1-bit rounded, $\eta = 1/4$-stable) Layer-2 decisions. (This does not contradict `normalization.md` because Layer 2's effective support $R = Z/W \approx |a \cap b|$ hits every intermediate scale $1, \dots, n$; nor `zeros.md`/`mean_histories.md`, because Layer 2 attains $n$ distinct exact YES means.)

### Theorem B2 (Exact 3-layer $O(\log N)$-width solver for arbitrary single-target Match3 over $\mathbb{Z}_{N^4}$)
For **arbitrary** inputs $x \in \mathbb{Z}_{N^4}^N$ and any public target index $t$ with **unknown** $x_t \in \mathbb{Z}_{N^4}$, an exact deterministic 3-layer Transformer with $H = m = 1$, $p_1 = \lceil \log_2(2 N^4) \rceil = O(\log N)$, $p_2 = p_3 = 1$ (and $\eta_2 = \eta_3 = 1/4$) solves single-target Match3:
* **Layer 1:** Every row attends to row $t$ with score $L_1 = \lceil \ln(4 N M) \rceil + 1$ and value $x_t / M$, recovering $x_t$ exactly in $p_1$ bits.
* **Layer 2:** Every row $r \neq t$ puts score $L_2 \cdot \mathbf{1}[x_r + x_k + x_t \equiv 0]$ (excluding $k \in \{r, t\}$ for distinct indices) and value $\mathbf{1}[\cdot]$, recovering $Z_r^{(2)} = \mathbf{1}[\exists k : x_r + x_k + x_t \equiv 0]$ with $\eta_2 = 1/4$.
* **Layer 3:** Target $t$ computes $\mathrm{OR}_r(Z_r^{(2)})$ with $p_3 = 1$, $\eta_3 = 1/4$.

**Consequence:** For $D \ge 3$ layers with unrestricted decisions, **no single-target formulation of any kind** can prove a lower bound above $O(\log N)$.

### Theorem B3 (Exact 2-layer $O(\log N)$-width DFT solver for all-target Match3 at small modulus $M = O(N)$)
When the modulus is $M = 2N$ (instead of $M = N^4$), **all-target distinct-index Match3** (all $N$ targets simultaneously, on distinct inputs $x \in \mathbb{Z}_{2N}^N$) is solved **exactly in $D = 2$ layers** with **uniform scores $s \equiv 0$**, $H_1 = 1$, $m_1 = O(1)$, $p_1 = O(\log N)$, and $H_2 = 1$, $m_2 = 1$, $p_2 = 1$:
* **Layer 1:** Row $r \in \{0,\dots,N-1\}$ computes the normalized Fourier modes $\frac{1}{N}\sum_{i=1}^N e^{2\pi i k x_i / M}$ for $k \in \{2r, 2r+1\}$ (plus $2k \bmod M$ to subtract $i = j$ diagonals), rounded to $p_1 = \lceil \log_2(64 M^2) \rceil + 2 = O(\log N)$ bits.
* **Layer 2:** Every target $t$ simultaneously recovers the exact ordered count of distinct-index solutions $(i,j)$ to $x_i + x_j + x_t \equiv 0 \pmod M$ via inverse DFT at uniform scores $s \equiv 0$ to additive error $< 1/4$, and thresholds at $1$.

### Single-Target Sign-Rank Ceiling and the Exact Open Frontier
For any 2-party partition $(A, B)$ of the $N$ rows and any single target $t$, clearing denominators in a single Layer-2 threshold head $\mathbf{1}[y_t > \theta]$ gives $\mathbf{1}[\sum_j g_j(Z_t, Z_j) > 0]$, whose matrix rank for an $h$-bit Layer 1 is at most $N \cdot 2^{2h}$. However, $\mathrm{Match3}_t(A, B)$ is always a set-intersection predicate over $\mathbb{Z}_M$ (plus internal hits), so its sign-rank is **always at most $M + 2 = N^4 + 2$**, capping any single-target sign-rank lower bound at $h = O(\log N)$.

Together, **Theorems B1–B3** and the sign-rank ceiling identify the exact minimal formulation required for any super-logarithmic lower bound on unrestricted decisions:
* **$M \gg N^2$** (so $N$ rows cannot compute an $M$-point DFT, ruling out Theorem B3), and
* **Simultaneous shared-row multi-target evaluation** ($T = \Omega(N)$ targets sharing the same $N$ rows, ruling out Theorem B1 at $D = 2$ and Theorem B2 at $D \ge 3$—or at $D = 2$ only, single-target Match3 with unknown $x_t \in \mathbb{Z}_{N^4}$), where the block-pair routing solver achieves $\widetilde{O}(\sqrt{N})$ width with $H_2 = m_2 = p_2 = 1, \eta_2 = 1/4$.
