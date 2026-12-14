# Scalar-Logit Bounded-Grid Transformer Lower Bound: Mathematical Audit & Improvements

## 1. Verdict

The proposed proof strategy is **mathematically sound** and establishes a genuine polynomial lower bound on the per-layer output width $r = Hm$ for fixed-depth, position-free transformers with exact exponential attention, scalar logits $|q_i k_j| \le a \ln N$, rational-grid parameters $(q, k, v, \theta)$ of magnitude and inverse step at most $N^a$, threshold-based per-output rounding, and arbitrary local maps, solving all-target $\mathrm{Match3} \bmod N^4$ on multiset (repeated-value) inputs.

Our audit identified **six subtle gaps/underspecifications** in the draft sketch (all cleanly fixable) and discovered **three major quantitative sharpenings** that quadratically reduce the exponential depth penalty from $4^D$ to $2^D$ and multiply the polynomial exponent by $5\times$ to $15\times+$ across small depths:

| Metric | Original Draft | Improved Proof |
|---|---|---|
| Target count $t$ | $N^{0.1}$ | $\lfloor \sqrt{N}/10 \rfloor$ |
| Exp-Vandermonde $\|E^{-1}\|_2$ ($n=(h+1)^2$) | $N^{O(a h^4)}$ (crude det + Hadamard) | $N^{O(a h^2)}$ (tight Schur–Cauchy–Binet) |
| Near-tie block extraction threshold | $h^3 + 2h^2 + 2h + 1 = O(h^3)$ | $2h(h+1) + 1 = O(h^2)$ (optimal within $4\times$) |
| Per-layer bit growth $s_\ell$ | $s_{\ell-1} + O(r a h_\ell^4 \log^2 N)$ | $s_{\ell-1} + O(r a h_\ell^2 \log^2 N)$ |
| Depth-$D$ lower bound on $r = Hm$ | $\widetilde{\Omega}_{D,a}\!\bigl(N^{0.3 / (4^D - 1)}\bigr)$ | $\Omega\!\bigl(N^{\frac{1}{2(2^D - 1)}} / (a^5 \log^6 N)\bigr)$ |
| $D = 1, 2, 3$ exponents | $0.100,\; 0.020,\; 0.0048$ | $\mathbf{0.500,\; 0.167,\; 0.0714}$ ($5\times, 8.3\times, 15\times$) |
| Non-trivial depth horizon | $D = O(1)$ | $D \le (1 - o(1))\log_2 \log_2 N$ |

All claims, adversarial edge cases, and tightness checks are verified in [`audit_scalar.py`](audit_scalar.py) with logged output in [`audit_scalar.log`](audit_scalar.log).

---

## 2. Gaps & Underspecifications Found (with Exact Fixes)

1. **Coarse Taylor grid-only ambiguity (Gap):** Testing $\tilde{A}_{i, L_0}(\theta) \ge 0$ only at grid points $\theta \in \mathcal{G}$ leaves *two* potentially ambiguous thresholds per open interval $(\theta_k, \theta_{k+1})$ whenever $y_i \in (\theta_k, \theta_{k+1})$.
   - *Fix:* Test the half-grid midpoints $m_k = (\theta_k + \theta_{k+1})/2$ (for both uniform grid $\Delta_\theta \ge N^{-a}$ and Farey rationals $\Delta_\theta \ge N^{-2a}$) with coarse degree $L_0 = \lceil 5 e a \ln N \rceil + 5$ (uniform) or $\lceil 6 e a \ln N \rceil + 5$ (Farey), ensuring error in $y_i$ is $< \Delta_\theta/4$ after accounting for $Z_i = \sum_j w_j e^{q_i k_j} \ge N^{1-a}$. Then the midpoint signs are monotone and isolate **at most one** ambiguous grid threshold $\theta^*(q_i)$, depending *only* on $q_i$ (so all receivers sharing $q_i$ are amended by one ternary sign even under receiver-dependent threshold sets $\Theta_i \subseteq \mathcal{G}$).

2. **Mode 1 ($< (h+1)^2$ active keys) & inactive twins (Gap):** On a fixed prior template $T$, the full $4t+1$ universe $\mathcal{U}$ (including inactive twins $A_z^{(1-X_z)}$) may contain $\ge (h+1)^2$ keys even when the $3t+1$ *actual* active symbols have $d < (h+1)^2$ distinct keys. Moreover, polynomial moments $(M_0, \dots, M_{d-1})$ do *not* determine $\sum_j w_j e^{q k_j}$ without knowing *which* $d$ keys are active (confirmed in Test 6).
   - *Fix:* Explicitly encode the active key subset $K_0 \subseteq \{k_j(T) : j \in \mathcal{U}\}$ of size $d < (h+1)^2$ ($\log_2 \sum_{d < (h+1)^2} \binom{4t+1}{d} = O(h^2 \log N)$ bits), and group directly by $K_0$ via $(V_u, W_u)_{u=1}^d \in \mathbb{R}^{2d}$, eliminating polynomial moments in Mode 1 altogether.

3. **Hypothetical inactive-twin reachability (Subtlety):** An inactive twin $A_z^{(1-X_z)}$ has its hypothetical layer-$\ell$ state evaluated against the actual multiset $w(X, c)$, which contains $0$ copies of $A_z^{(1-X_z)}$. If the grid and $|q k| \le a \ln N$ assumptions are stated only for reachable inputs, a hypothetical twin state might violate them.
   - *Fix:* Apply a public deterministic clamping rule inside the template transition: if any symbol's local map produces an out-of-grid parameter or violates $|q k| \le a \ln N$, clamp its parameters to dummy $\bot$ ($q=k=v=\theta=0$). This never fires on active symbols and adds $0$ bits.

4. **Exact ties & ternary hyperplane counts (Detail):** Exact ties $A_i(\theta_i) = 0$ require ternary sign vectors $\{-1, 0, +1\}^M$. By counting all faces of dimension $d - k$ ($0 \le k \le d$) of $M$ hyperplanes in $\mathbb{R}^d$, the number of realizable ternary sign vectors is at most
   $$\sum_{k=0}^d \binom{M}{k} \cdot 2 \sum_{j=0}^{d-k-1} \binom{M-k-1}{j} \le 2(2M+1)^d.$$
   Every exact tie satisfies $|A_i(\theta_i)| = 0 < \varepsilon$ and is captured cleanly by the amendment list.

5. **Multiset input scope & grid convention (Scope clarification):** Unlike `direct-product.md` (which uses distinct-value inputs), this multiplicity-noise argument requires correctness on **multiset (repeated-value)** inputs (as in `exact_alphabet.md`), with $N \ge 20$ (so $48 K = 192 N^2 < N^4/2$; in fact $N \ge 16$ already prevents wraparound on all $q$-triples). The proof holds identically for both uniform grid $N^{-a}\mathbb{Z} \cap [-N^a, N^a]$ ($\delta_\alpha = \delta_k = N^{-a}$) and all rationals of denominator $\le N^a$ ($\delta_k = N^{-2a}, \delta_\alpha = N^{-4a}$), losing only a factor of $3$ in the constant multiplying $a$.

6. **Rigorous minor extraction and pad rank-1 subtraction (Completeness):**
   - *Max-volume minor:* If an $(h+1) \times n$ matrix $A_I$ has $\sigma_{h+1}(A_I) > 0$, choosing the $(h+1) \times (h+1)$ submatrix $M$ maximizing $|\det(M)|$ satisfies $|(M^{-1} A_I)_{r,s}| \le 1$ by Cramer's rule, whence $M^{-1} = (M^{-1} A_I) A_I^+$ gives
     $$\|M^{-1}\|_2 \le \frac{\sqrt{(h+1)n}}{\sigma_{h+1}(A_I)} = \frac{(h+1)^{3/2}}{\sigma_{h+1}(A_I)}.$$
   - *Pad subtraction:* Write $B_{R,J} = [A_{i,j} - A_{i,0}]_{i \in R, j \in J}$.
     - If $0 \in J$: $B_{R, J \setminus \{0\}} = M \begin{pmatrix} -\mathbf{1}^T \\ I_h \end{pmatrix}$ gives $\sigma_h(B_{R, J \setminus \{0\}}) \ge \sigma_{h+1}(M)$ directly.
     - If $0 \notin J$: on $W = \ker(\mathbf{1}^T)$ ($\dim W = h$), $B_{R,J} x = (M - a_0 \mathbf{1}^T) x = M x$, so Courant–Fischer yields $\sigma_h(B_{R,J}) \ge \sigma_{h+1}(M)$ *independently of $\|a_0\|_2$*. Dropping the column $j^* \in J$ maximizing $|(v_{h+1})_{j^*}| \ge 1/\sqrt{h+1}$ (from the $(h+1)$-th right singular vector of $B_{R,J}$) gives $J' = J \setminus \{j^*\} \subseteq \{1,\dots,3t\}$ with
       $$\sigma_h(B_{R, J'}) \ge \frac{\sigma_h(B_{R,J})}{\sqrt{h+1}} \ge \frac{\sigma_{h+1}(M)}{\sqrt{h+1}}.$$
     - Keeping all $h+1$ rows (rather than dropping one), any two distinct integer vectors $c_{J'} \neq c'_{J'} \in \{0,\dots,b-1\}^h$ satisfy $\|B_{R,J'}(c_{J'} - c'_{J'})\|_\infty \ge \frac{\sigma_{h+1}(M)}{h+1}$. Taking $\varepsilon = \frac{1}{3(h+1)\kappa}$ (where $\kappa \ge \|M^{-1}\|_2$) gives uniqueness of $c_{J'}$ and exact probability $\le b^{-h}$ conditioned on $c_{\text{rest}}$.

---

## 3. Three Major Proof Improvements

### 3.1 Improvement 1: Tight $N^{O(a h^2)}$ Exponential Vandermonde Inverse Bound

Let $n = (h+1)^2$, $\alpha_1 < \dots < \alpha_n$, $k_1 < \dots < k_n$, with $|\alpha_u k_v| \le 2 a \ln N$, $\alpha_{u+1} - \alpha_u \ge \delta_\alpha$, and $k_{v+1} - k_v \ge \delta_k$. Bounding $|\det(E)| \ge N^{-O(a n^2)}$ and cofactors crudely by Hadamard loses an entire factor of $n$ in the exponent ($N^{O(a h^4)}$). Instead:

**Theorem (Schur–Cauchy–Binet Inverse Bound).** For $E_{u,v} = e^{\alpha_u k_v}$ with $n \ge 2$, $N \ge 16$, $a \ge 1$,
$$\|E^{-1}\|_2 \le \|E^{-1}\|_F \le n N^{6a} \left(1 + \left(\frac{C_0 a \ln N}{\delta_\alpha \delta_k}\right)^{n-1}\right) = N^{O(a n)} = N^{O(a h^2)},$$
with $C_0 = 192 e^2$ (valid for both uniform grid $\delta_\alpha \delta_k = N^{-2a}$ and Farey rationals $\delta_\alpha \delta_k = N^{-6a}$).

*Proof.*
1. Shift $\tilde{\alpha}_u = \alpha_u - \alpha_1 \ge 0$, $\tilde{k}_v = k_v - k_1 \ge 0$. Then $E = D_1 \widetilde{E} D_2$ with $(D_1)_{u,u} = e^{\tilde{\alpha}_u k_1} \in [N^{-4a}, N^{4a}]$, $(D_2)_{v,v} = e^{\alpha_1 k_v} \in [N^{-2a}, N^{2a}]$, and $\widetilde{E}_{u,v} = e^{\tilde{\alpha}_u \tilde{k}_v}$ with $0 \le \tilde{\alpha}_u \tilde{k}_v \le 8 a \ln N$. Thus $|(E^{-1})_{v,u}| \le N^{6a} |(\widetilde{E}^{-1})_{v,u}|$.
2. By Cauchy–Binet on the Taylor series of $e^{\tilde{\alpha}_u \tilde{k}_v}$ and Jacobi's alternant identity $\det(\tilde{\alpha}^e) = V(\tilde{\alpha}) s_{\lambda(e)}(\tilde{\alpha}) \ge 0$, every term is non-negative:
   $$\det(\widetilde{E}) = \sum_{0 \le e_1 < \dots < e_n} \frac{V(\tilde{\alpha}) V(\tilde{k})}{e_1! \cdots e_n!} s_{\lambda(e)}(\tilde{\alpha}) s_{\lambda(e)}(\tilde{k}) \ge \left(\prod_{r=0}^{n-1} r!\right) (\delta_\alpha \delta_k)^{\binom{n}{2}},$$
   where the lower bound keeps the $(0, 1, \dots, n-1)$ term and uses $\alpha_{u'}-\alpha_u \ge (u'-u)\delta_\alpha$, canceling one $\prod r!$ factor.
3. Let $\widetilde{E}_{\le M_0}$ truncate the Taylor series at degree $M_0 = \lceil 12 a n^2 \ln N \rceil$. The truncation error per entry is $\rho \le \left(\frac{8 e a \ln N}{M_0+1}\right)^{M_0+1} N^{8a} \le N^{-9.48 a n^2 + 8a}$. Telescoping $(n-1)$ columns with Hadamard gives
   $$\bigl|\det(\widetilde{E}_{\setminus u, \setminus v}) - \det((\widetilde{E}_{\le M_0})_{\setminus u, \setminus v})\bigr| \le (n-1)^{(n+1)/2} N^{8a(n-2)} \rho \le \det(\widetilde{E}).$$
4. For the truncated minor $\det((\widetilde{E}_{\le M_0})_{\setminus u, \setminus v})$, map each $(n-1)$-tuple $d = (d_1 < \dots < d_{n-1} \le M_0)$ injectively to $e = (0, d_1+1, \dots, d_{n-1}+1)$. Both yield the **exact same partition** $\mu_r = d_{n-r} - (n-1-r)$ (with $\lambda_n = 0$). Since $\tilde{\alpha}, \tilde{k} \ge 0$, semistandard Young tableau monotonicity gives
   $$0 \le s_\mu(\tilde{\alpha}_{\setminus u}) \le s_\mu(\tilde{\alpha}), \qquad 0 \le s_\mu(\tilde{k}_{\setminus v}) \le s_\mu(\tilde{k}).$$
   Meanwhile $\frac{e_1!\cdots e_n!}{d_1!\cdots d_{n-1}!} = \prod_{r=1}^{n-1}(d_r+1) \le (M_0+1)^{n-1}$, and $\frac{V(\tilde{\alpha}_{\setminus u}) V(\tilde{k}_{\setminus v})}{V(\tilde{\alpha}) V(\tilde{k})} \le \frac{1}{(\delta_\alpha \delta_k)^{n-1} (\lfloor\frac{n-1}{2}\rfloor! \lceil\frac{n-1}{2}\rceil!)^2}$.
5. Summing term-by-term and using $\lfloor m/2\rfloor!\lceil m/2\rceil! \ge (m/(2e))^m$ cancels $n^{2(n-1)}$ in $(M_0+1)^{n-1}$, leaving
   $$|(\widetilde{E}^{-1})_{v,u}| = \frac{\det(\widetilde{E}_{\setminus u, \setminus v})}{\det(\widetilde{E})} \le 1 + \left(\frac{192 e^2 a \ln N}{\delta_\alpha \delta_k}\right)^{n-1}. \quad \blacksquare$$

**Tightness:** For $\alpha_u = u N^{-a}, k_v = v N^{-a}$, Test 3 confirms $\log_N \|E^{-1}\|_F = 2a(n-1) + O(1)$, so $N^{O(a n)} = N^{O(a h^2)}$ is optimal in the exponent. Consequently, the fine Taylor degree drops from $O(a h^4 \log N)$ to $O(a h^2 \log N)$ (and even $O(a h^2 \log N / \log(h+2))$), cutting fine Taylor bits per output from $O(a h^4 \log^2 N)$ to $O(a h^2 \log^2 N)$.

### 3.2 Improvement 2: Optimal $2h(h+1)+1$ Two-Block Extraction

To match the $O(h^2)$ fine-Taylor cost, we also reduce the near-tie amendment threshold from $O(h^3)$ to $O(h^2)$:

**Lemma.** Let $S' = \{x_1 < \dots < x_M\} \subset \mathbb{R}$ with $M \ge 2h(h+1)+1$ and coloring $\theta : S' \to \mathcal{G}$ with every color class of size $\le h$. Then there exist $I, L \subseteq S'$ of size $h+1$ with $\theta(I) \cap \theta(L) = \emptyset$ and all $(h+1)^2$ cross-sums $I + L$ pairwise distinct.

*Proof.* Pick $I = \{x_{r^*}, \dots, x_{r^*+h}\}$ minimizing diameter $D = x_{r^*+h} - x_{r^*}$. Every closed interval $[y, y+D]$ contains $\le h+1$ points of $S'$ (else the first $h+1$ points in $[y, y+D]$ have diameter $< D$, contradiction). Delete all points with $\theta(x) \in \theta(I)$ (at most $h(h+1)$ points), leaving $S''$ of size $\ge h(h+1)+1$. Greedily pick $y_1 = \min S''$, delete $S'' \cap [y_1, y_1+D]$ ($\le h+1$ points), and repeat $h+1$ times to get $L = \{y_1 < \dots < y_{h+1}\} \subseteq S''$ with $y_{u+1} - y_u > D$. Then the $(h+1)$ intervals $I + y_u$ are strictly disjoint, so $|I+L| = (h+1)^2$. $\blacksquare$

Since an AP of size $M$ has $|I+L| \le 2M-1$, any valid threshold requires $M \ge \frac{1}{2}(h+1)^2$; thus $2h(h+1)+1$ is optimal within $4\times$. Amendments cost only $O(h^2 \log N)$ bits.

### 3.3 Improvement 3: Optimal Target Count $t = \lfloor \sqrt{N}/10 \rfloor$ & Unified Recurrence

Taking $t = \lfloor \sqrt{N}/10 \rfloor$ and $b = \lfloor N/(4t) \rfloor \ge 2.4\sqrt{N}$ ensures $3t \cdot b \le \frac{3}{4}N$ (so $w_{\text{pad}} \ge N/4$) and $(4t+1)/b \le 1/4$. In the layer-$\ell$ union bound (fixed $X$, over $T \in \mathcal{T}_{\ell-1}$, $u \in [r]$, $\vec{\theta} \in \Theta_{\text{coarse}}(T,u)$, and $R \in \mathcal{U}^{h+1}$):
$$r \cdot 2^{s_{\ell-1}} \cdot 2^{O(a^2 \log^2 N)} \cdot (4t+1) \cdot 4^{-h_\ell} \le \frac{1}{10D}$$
holds for $h_\ell = O(s_{\ell-1} + a^2 \log^2 N + \log(D r N))$. Combined with Improvements 1 & 2:
$$s_\ell = s_{\ell-1} + O(r a h_\ell^2 \log^2 N).$$
Solving the recurrence from $s_0 = 0$:
- $s_1 = O(r a^5 \log^6 N)$,
- $s_\ell = O\bigl((C r)^{2^\ell - 1} a^{3 \cdot 2^\ell - 1} (\log N)^{2^{\ell+2} - 2}\bigr)$.

For a randomized solver with worst-case success $\ge 2/3$, fixing coins yields a deterministic solver succeeding on $\ge 2/3$ of $(X, c)$. On the intersection with $\{\tau_D(X,c) \in \mathcal{T}_D\}$ (probability $\ge 2/3 - 1/10 > 1/2$), fixing a good $c^*$ injects $> 2^{t-1}$ strings $X$ into $\mathcal{T}_D$, forcing $s_D > t - 1 = \Omega(\sqrt{N})$. Taking $(2^D - 1)$-th roots gives the uniform bound
$$r = Hm = \Omega\!\left(\frac{N^{\frac{1}{2(2^D - 1)}}}{a^5 (\log N)^6}\right),$$
which remains non-trivial up to $D \le (1 - o(1))\log_2 \log_2 N$ (and $a^5, \log^6 N$ shrink toward $a^3, \log^4 N$ as $D$ grows).

---

## 4. Verification Summary

[`audit_scalar.py`](audit_scalar.py) (180-digit `Decimal` arithmetic, pure Python stdlib; output in [`audit_scalar.log`](audit_scalar.log)) verifies all 7 components:
1. **Match3 multiset embedding:** Exhaustively verified for $N \in [20, 10000]$ at both $t \approx N^{0.1}$ and $t \approx \sqrt{N}$; confirmed zero spurious triples under arbitrary repetitions.
2. **Coarse Taylor & half-grid locator:** Confirmed grid-only ambiguity gap; verified half-grid monotonicity and $\le 1$ ambiguous threshold over 500 adversarial trials for both uniform and Farey grids.
3. **Schur–Cauchy–Binet bound & tightness:** Verified exact tail bound ($M_0 = \lceil 12 a n^2 \ln N \rceil$) and entrywise inverse bound on tight clusters, mixed scales, signed symmetric, Farey, and $\pm N^a$-boundary matrices; confirmed tight clusters achieve $\log_N \|E^{-1}\|_F \approx 2a(n-1)$.
4. **Elimination + max-volume + pad subtraction + anti-concentration:** Verified adversarial rank-deficient $A_I$ forces well-conditioned $A_L$, max-volume $|(M^{-1}A)_{r,s}| \le 1$, pad Cases 1 & 2 (even with $\|a_0\| \sim 10^6$), and exact unique integer hit on $20^2$ multiplicity grid; confirmed necessity of disjoint $\theta$.
5. **Optimal $2h(h+1)+1$ block extraction:** 100% pass across 300 adversarial tests ($h \in \{1..8\}$, AP/lacunary/quadratic/clustered/random, adversarial colorings) + AP tightness check.
6. **Hyperplane ternary face count & Mode 1 key-subset gap:** Verified $2(2M+1)^d$ bound and constructed explicit moment collision proving $K_0$ must be encoded.
7. **Recurrence & uniform polylog cap:** Verified exponent table and $p_D/e_D \le 6$, $a_D/e_D \le 5$ across $D = 1..6$.
