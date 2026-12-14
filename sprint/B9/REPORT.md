# Sprint B9: NOF 3-Cylinder Decompositions, Nonlinear Softmax, `sprint/implicit.py`, Color Weak Factorization, Low-Multiplicity Join, and Coded Group Testing for Position-Free All-Target Match3 mod $N^4$

## 1. Executive Verdict & Problem Setup
- **Task**: Given $x : \mathrm{Fin}\, N \to \{0, \dots, M-1\}$ with $M = N^4$, output at every row $i \in \mathrm{Fin}\, N$ the Boolean $y_i = \mathbf{1}[\exists j, k \in \mathrm{Fin}\, N,\; x_i + x_j + x_k \equiv 0 \pmod M]$ (index reuse, exact $N$ position-free rows).
- **Models**: `work/PosFree.lean` (`outputGrid R` = `RealHead.head`, `fixed R` = `FullHead.head`) under finite stored scalar alphabet $|S| \le 2^p$ (`work/TraceWords.lean`, `Fits S P T n B`), arbitrary token-local nonlinear `act`, full-product cost $W = m p H D$, and exact integer polynomial-moment extraction via `sprint/implicit.py` ($\sum_j (q_i \cdot k_j)^t v_j$ for $t \le d$ at $m = O(r+w)$, $H = 2$, $p = O(d^2 \log(NU))$ on exact $N$ rows with no anchors).
- **Verdict**:
  1. **Constructive Positive Result (Theorem 1)**: All-target Match3 mod $N^4$ admits a **deterministic, disjoint, exact** carry-free Behrend 3-cylinder decomposition into $K = 2^{(3.561+o(1))\sqrt{\log_2 N}} = N^{o(1)}$ tripartite graphs $(F_c, G_c, H_c)$ where **every** edge matrix is an $O(\sqrt{\log N})$-dim dot-product equality executable as a single $O(\log N)$-width softmax head in both `fixed` and `outputGrid`. When 2-path sparsity $\max_{c,i}|\{k : (F_c G_c)_{i,k} > 0\}| \le S$, a 2-layer Prony/Vandermonde decoder solves Match3 in $W = O(S \cdot 2^{O(\sqrt{\log N})}) \ll N^{0.5}$ for $S \le N^{0.5-\varepsilon}$.
  2. **Worst-Case Obstructions (Theorems 2–5, Deterministic & Randomized)**: None of the five implicit Boolean join mechanisms—(i) 3-cylinder compressed sensing / 2-path sparse recovery, (ii) bilinear sketching, (iii) nonlinear softmax or `implicit.py` degree-$d$ moments on neighborhood sketches / Hadamard-power 3rd-edge compression, (iv) color weak factorization (exact, arbitrary-weight one-sided, approximate, mod-$p$, or randomized one-sided), or (v) coded group testing on pooled block-triples—breaks $W = N^{0.5}$ on worst-case inputs, **even in the low-multiplicity / unique-witness ($\le 1$ triple/row) regime**.

---

## 2. Theorem 1: Deterministic Behrend-Softmax 3-Cylinder Reduction & Sparse-2-Path Solver

### Theorem 1 (Carry-Free Base-$h$ Behrend-Softmax Decomposition)
Fix $M = N^4$, integer base $h \ge 2$, and $L = \lceil \log_h(3M) \rceil$. Write every $x \in [0, M)$ in base $h$ as $x = \sum_{\ell=0}^{L-1} x_\ell h^\ell$ ($0 \le x_\ell < h$). For each wrap $w \in \{0, M, 2M\}$ (digits $w_\ell$), each carry vector $\gamma = (\gamma_0, \dots, \gamma_{L-2}) \in \{0, 1, 2\}^{L-1}$ (with $\gamma_{-1} = \gamma_{L-1} = 0$), and each squared radius $R \in \{0, \dots, 9L(h-1)^2\}$, set $\tilde{w}_\ell = w_\ell + \gamma_\ell h - \gamma_{\ell-1}$ and define three $N \times N$ Boolean matrices:
$$F_R(i, j) = \mathbf{1}\!\left[\sum_{\ell=0}^{L-1} (2x_{i,\ell} + x_{j,\ell})^2 = R\right], \qquad
G_{w,\gamma,R}(j, k) = \mathbf{1}\!\left[\sum_{\ell=0}^{L-1} (2\tilde{w}_\ell - x_{j,\ell} - 2x_{k,\ell})^2 = R\right],$$
$$H_{w,\gamma,R}(i, k) = \mathbf{1}\!\left[\sum_{\ell=0}^{L-1} (\tilde{w}_\ell + x_{i,\ell} - x_{k,\ell})^2 = R\right].$$
Then:
1. **Exact Disjoint 3-Cylinder Partition**: For every $(i, j, k) \in (\mathrm{Fin}\, N)^3$,
   $$\mathbf{1}[x_i + x_j + x_k \equiv 0 \pmod M] = \sum_{w \in \{0, M, 2M\}} \sum_{\gamma \in \{0,1,2\}^{L-1}} \sum_{R=0}^{9L(h-1)^2} F_R(i, j)\, G_{w,\gamma,R}(j, k)\, H_{w,\gamma,R}(i, k).$$
   Choosing $\log_2 h = \Theta(\sqrt{\log_2 N})$ yields $K = 3 \cdot 3^{L-1} (9L(h-1)^2 + 1) = 2^{(2\sqrt{2\log_2 3}+o(1))\sqrt{\log_2 N}} = 2^{(3.561+o(1))\sqrt{\log_2 N}} = N^{o(1)}$ colors.
2. **Single-Head `PosFree.lean` Realizability**: Each quadratic residual $s(i, j) - R = \langle \phi(x_i), \psi(x_j) \rangle$ has bilinear dimension $L + 2 = O(\sqrt{\log N})$, so its negative square $-\beta(s(i,j) - R)^2$ is a dot product of dimension $\binom{L+3}{2} = O(\log N)$ with $\beta = O(\log N)$ and $|S| \le 2^{O(\log N)}$, realizing $F_R, G_{w,\gamma,R}, H_{w,\gamma,R}$ as single softmax heads in both `fixed R` and `outputGrid R` under `TraceWords.Fits`.
3. **Corollary 1A (Positive Sub-$N^{0.5}$ Sparse-2-Path Solver)**: If $\max_{c, i} |\{k : (F_c G_c)_{i,k} > 0\}| \le S$, then Layer 1 computes $2S$ Vandermonde power sums $\sum_k G_c(j,k) x_k^t \bmod Q$ ($Q > M$ prime), Layer 2 aggregates via $F_c(i,j)$ to recover $\sum_k (F_c G_c)_{i,k} x_k^t \bmod Q$, and local `act` runs Prony/Hankel decoding to recover $\operatorname{supp}((F_c G_c)_{i,\cdot})$ and check $H_c(i, k)$ locally, achieving $D = 2$, $W = O(S \cdot 2^{O(\sqrt{\log N})})$.

*Proof of (1)*: Since $0 \le x_i + x_j + x_k < 3M \le h^L$, modular vanishing is disjointly equivalent to $x_i + x_j + x_k = w$ for a unique $w \in \{0, M, 2M\}$. Base-$h$ addition has carries $\gamma_\ell \in \{0, 1, 2\}$ and $\gamma_{L-1} = 0$, so $x_i + x_j + x_k = w$ iff there is a unique $\gamma \in \{0,1,2\}^{L-1}$ with $x_{i,\ell} + x_{j,\ell} + x_{k,\ell} = \tilde{w}_\ell$ for every $\ell$. Setting $a_\ell = 2x_{i,\ell} + x_{j,\ell}$, $b_\ell = 2\tilde{w}_\ell - x_{j,\ell} - 2x_{k,\ell}$, $c_\ell = \tilde{w}_\ell + x_{i,\ell} - x_{k,\ell}$, we have $a_\ell + b_\ell = 2c_\ell$ identically, and the parallelogram law gives $\sum_\ell (a_\ell - b_\ell)^2 = 2\sum a_\ell^2 + 2\sum b_\ell^2 - 4\sum c_\ell^2$. Hence $\sum a_\ell^2 = \sum b_\ell^2 = \sum c_\ell^2 = R$ iff $a_\ell = b_\ell = c_\ell$ for all $\ell$, iff $x_{i,\ell} + x_{j,\ell} + x_{k,\ell} = \tilde{w}_\ell$ for all $\ell$, iff $x_i + x_j + x_k = w$. $\blacksquare$

*Tightness remark*: By the breakthrough quasipolynomial corners theorem of Jaber, Liu, Lovett, Ostuni, and Sawhney (`arXiv:2504.07006`, 2025), any 3-cylinder cover of $T_M$ (i.e. nondeterministic 3-party NOF Exactly-$M$) requires $K \ge 2^{\Omega((\log N)^c)}$, so $K$ cannot be $\operatorname{polylog} N$ (and Bloom-Sisask 2023 gives $K \ge 2^{\Omega((\log N)^{1/9})}$ for 3-AP-free colorings).

---

## 3. Theorem 2: Universal 2-Path Sparsity Conservation & Low-Multiplicity Explosion

Let $(F_c, G_c, H_c)_{c=1}^K$ be **any** data-oblivious 3-cylinder cover of $T_M(x, y, z) = \mathbf{1}[x+y+z \equiv 0 \pmod M]$ (deterministic or randomized, arbitrary asymmetric densities), satisfying $F_c(x,y) G_c(y,z) H_c(x,z) \le T_M(x,y,z)$ and $\sum_{c=1}^K M_c \ge M^2$ where $M_c = \sum_{x,y,z} F_c(x,y) G_c(y,z) H_c(x,z)$.

### Theorem 2A (Exact-$N$ Subgroup Sparsity Conservation — Deterministic)
On the valid $N$-row input $X = N^3 \mathbb{Z}_N \subset \mathbb{Z}_{N^4}$ (which embeds $T_N$ exactly), let $s_c = \frac{1}{N} \|F_c[X,X] G_c[X,X]\|_0$ be the average row sparsity of the 2-path matrix $F_c G_c$. Then:
$$\sum_{c=1}^{K} s_c \ge N.$$
*Proof*: Each $(x, y, z) \in T_N$ is covered by some color $c$ with $(F_c G_c)(x, z) \ge 1$. Since $(x, z)$ uniquely determines $y = (-x-z) \bmod N$, $\|F_c[X,X] G_c[X,X]\|_0 \ge |C_c \cap X^3|$. Summing over $c$ gives $\sum_c \|F_c G_c\|_0 \ge N^2$. $\blacksquare$

Thus any coded group testing / compressed sensing / Prony decoder recovering $\operatorname{supp}((F_c G_c)_{i,\cdot})$ prior to intersecting with $H_c$ requires total measurement width $\sum_c r_c = \Omega(N)$ (and product $K \cdot r \ge N$).

### Theorem 2B (Random NO-Instance & Low-Multiplicity 1-Witness 2-Path Explosion)
For every color $c$, let $P_c = \sum_{x,y,z \in \mathbb{Z}_M} F_c(x, y) G_c(y, z)$. Then:
$$P_c \ge \frac{M_c^2}{M}, \qquad \sum_{c=1}^K P_c \ge \frac{M^3}{K}.$$
Consequently, on a uniform random $N$-element subset $X \subset \mathbb{Z}_M$ (which has **zero** Match3 triples whp, or $\le 1$ planted witness/row after planting $N/3$ disjoint triples—the low-multiplicity / tricolored induced matching regime):
$$\mathbb{E}_X\!\left[\sum_{c=1}^K \mathbf{1}^T F_c[X,X] G_c[X,X] \mathbf{1}\right] \ge \frac{N(N-1)(N-2)}{K}, \qquad \mathbb{E}_X\!\left[\sum_{c=1}^K \|F_c[X,X] G_c[X,X]\|_0\right] \ge \frac{N(N-1)}{2K}$$
(and $\ge \frac{N^3}{2K}$ whenever $q_c(x, z) = \frac{1}{M}\sum_y F_c(x,y)G_c(y,z) \le 1/N$, as in Behrend).
*Proof*: For each $y \in \mathbb{Z}_M$, since $x + y + z = 0$ uniquely pairs $x$ and $z$, the slice $C_c(\cdot, y, \cdot)$ has at most $\min(\deg_{F_c}(y), \deg_{G_c}(y))$ triples. By Cauchy-Schwarz:
$$P_c = \sum_{y \in \mathbb{Z}_M} \deg_{F_c}(y)\deg_{G_c}(y) \ge \sum_y \big(\min(\deg_{F_c}(y), \deg_{G_c}(y))\big)^2 \ge \frac{1}{M}\left(\sum_y \min(\deg_{F_c}(y), \deg_{G_c}(y))\right)^2 \ge \frac{M_c^2}{M}.$$
Summing over $c$ via Cauchy-Schwarz gives $\sum_c P_c \ge \frac{1}{MK}(\sum_c M_c)^2 \ge M^3/K$. For distinct $i, j, k \in [N]$, $(x_i, x_j, x_k)$ is uniform in $\mathbb{Z}_M^3$, giving the 2-path expectation. For support size, $\Pr_j[\exists j : F_c(x_i,x_j)G_c(x_j,x_k)=1] \ge \frac{1}{2}\min(1, (N-2)q_c(x_i,x_k)) \ge \frac{1}{2}q_c(x_i,x_k)$, whose expectation is $\frac{P_c}{2M^3} \ge \frac{M_c^2}{2M^4}$. $\blacksquare$

### Theorem 2C (Universal Bilinear / Hutchinson Sketching Variance Barrier — Randomized)
For unbiased 2-layer sketching $\hat{\Delta}_c(i) = \frac{1}{R}\sum_{r=1}^R (F_c G_c g^{(r)})_i (H_c g^{(r)})_i$ ($g^{(r)} \in \{-1, +1\}^N$ Rademacher), the single-sketch variance is $\|p\|_2^2 \|q\|_2^2 + \langle p, q\rangle^2 - 2\sum_k p_k^2 q_k^2$, where $p_k = (F_c G_c)_{i,k}$ and $q_k = H_c(i,k)$. By Theorem 2B and $|H_c| \ge M_c$, on typical colors ($M_c \approx M^2/K$) we have $\mathbb{E}[\|p\|_2^2] \ge \Omega(\max(N^2/K^2, N^3/K^4))$ and $\mathbb{E}[\|q\|_2^2] \ge \Omega(N/K)$, forcing
$$\operatorname{Var}_c = \Omega\!\left(\max\!\left(\frac{N^3}{K^3},\; \frac{N^4}{K^5}\right)\right) \implies \max(K, R) = \Omega(N^{3/4}), \quad K \cdot R = \Omega(N).$$

---

## 4. Theorem 3: Nonlinear Softmax & `sprint/implicit.py` Barriers on 3-Cylinders

### Theorem 3A (Chi-Squared / Fisher-Information Barrier for Arbitrary Nonlinearities on Neighborhood Sketches — Randomized)
Suppose Layer 1 forms $m$-dimensional Rademacher/sub-Gaussian neighborhood sketches $Q_i = \frac{1}{\sqrt{m}}\sum_{k \in N_H(i)} g_k$ and $K_j = \frac{1}{\sqrt{m}}\sum_{k \in N_G(j)} g_k$, and Layer 2 applies **any** nonlinear function $f(Q_i \cdot K_j)$ (sharp softmax $\exp(\beta Z)$, threshold, or arbitrary degree-$d$ `sprint/implicit.py` moments $Z^d$) across $L = |N_F(i)|$ neighbors to distinguish a single planted triangle ($|N_H(i) \cap N_G(j^*)| = 1$) from zero triangles. Under the Gaussianized inner-product model $Z_j = \mu_j + \sigma \xi_j$ ($\xi_j \stackrel{\text{iid}}{\sim} \mathcal{N}(0, 1)$, $\sigma^2 = |N_H(i)||N_G(j)|/m$, testing $\mu = e_{j^*}$ for uniform $j^* \in [L]$ vs $\mu = 0$):
$$\chi^2\!\left(\frac{1}{L}\sum_{j^*=1}^L P_{j^*} \;\middle\|\; P_0\right) = \frac{1}{L}\big(e^{1/\sigma^2} - 1\big).$$
Hence $\mathrm{TV} \le \frac{1}{2}\sqrt{\chi^2} = o(1)$ unless $\sigma^2 \le (\ln L + O(1))^{-1}$, forcing $m = \Omega(|N_H(i)||N_G(j)| \log L)$. On any 3-cylinder cover ($|N_H|, |N_G| = \Theta(N/K)$), $\max(K, m) = \Omega(N^{2/3} \log^{1/3} N)$ and $K \cdot m = \Omega(N^{4/3})$.

### Theorem 3B (Symmetric-Tensor Collapse Obstruction for `sprint/implicit.py` 3rd-Edge Compression)
In `sprint/implicit.py`, a single softmax head with $q_i, k_j \in [-U, U]^r$ computes $\sum_{j=1}^N (q_i \cdot k_j)^d v_j = \langle q_i^{\otimes d},\; \sum_j k_j^{\otimes d} v_j\rangle$—compressing a **2-way** kernel of rank $\binom{r+d-1}{d}$ into width $m = O(r)$ and precision $p = O(d^2 \log(NU))$. However, enforcing a **3rd edge** $H(i, k) = (u_i \cdot v_k)^d$ inside $\Delta(i) = \sum_{j,k} F(i,j) G(j,k) H(i,k)$ gives
$$\Delta(i) = \left\langle u_i^{\otimes d},\; \sum_{j=1}^N F(i, j)\, T_j \right\rangle, \qquad T_j := \sum_{k \in N_G(j)} v_k^{\otimes d} \in \operatorname{Sym}^d(\mathbb{R}^r).$$
For generic $v_k \in \mathbb{R}^r$ and $|N_G(j)| \ge \binom{r+d-1}{d}$, the sums $\{T_j\}$ span the full space $\operatorname{Sym}^d(\mathbb{R}^r)$ of dimension $\binom{r+d-1}{d}$ and do not collapse to rank-1 symmetric tensors $k_j^{\otimes d}$, forcing $H \cdot m = \Omega(\min(|N_G(j)|, \binom{r+d-1}{d}))$. Moreover, replacing width-$B$ Prony coordinates by degree-$2B$ `implicit.py` extraction degrades $mp$ from $O(B \log N)$ to $O(B^2 \log N)$ due to `implicit.py`'s $O(d^2 \log N)$ precision scaling.

---

## 5. Theorem 4: Color Weak Factorization Barriers on the 3rd Edge $H_c$

Suppose we replace the 3rd edge $H_c(x, z)$ in a $K$-color 3-cylinder cover of $T_N$ (embedded in $\mathbb{Z}_{N^4}$ via $X = N^3\mathbb{Z}_N$) by any rank-$r_c$ matrix $\tilde{H}_c$ over a field $\mathbb{F}$, while keeping arbitrary nonlinear functions $F_c(x, y), G_c(y, z)$ and allowing arbitrary signed cancellation:
$$\tilde{T}(x, y, z) = \sum_{c=1}^K F_c(x, y)\, G_c(y, z)\, \tilde{H}_c(x, z).$$
For any fixed middle slice $y \in \mathbb{Z}_N$, the matrix $\tilde{M}_y(x, z) = \sum_{c=1}^K \operatorname{diag}(F_c(\cdot, y))\, \tilde{H}_c\, \operatorname{diag}(G_c(y, \cdot))$ satisfies $\operatorname{rank}_{\mathbb{F}}(\tilde{M}_y) \le \sum_{c=1}^K r_c =: R$.

1. **Exact & One-Sided Arbitrary-Weight Color Weak Factorization (Deterministic)**: If $\tilde{T}(x,y,z) = 0$ whenever $x+y+z \not\equiv 0$ and $\tilde{T}(x,y,z) = d(x,y,z) \ne 0$ (arbitrary nonzero weights!) whenever $x+y+z \equiv 0$, then $\tilde{M}_y = \operatorname{diag}(d(\cdot, y)) P_y$ is a scaled permutation matrix of exact rank $N$ over **every** field $\mathbb{F}$ ($\mathbb{R}, \mathbb{C}, \mathbb{F}_p$), forcing $\sum_{c=1}^K r_c \ge N$.
2. **Approximate Additive Factorization**: By Eckart-Young on the permutation matrix $P_y$ (all $N$ singular values $= 1$), any entrywise $\varepsilon$-approximation $\|\tilde{M}_y - P_y\|_\infty \le \varepsilon$ satisfies $N - R \le \|\tilde{M}_y - P_y\|_F^2 \le N^2 \varepsilon^2 \implies \sum_{c=1}^K r_c \ge N - N^2 \varepsilon^2$ (hence $\ge \frac{3}{4}N$ for $\varepsilon \le 1/(2\sqrt{N})$, and $N$ for sum-safe $\varepsilon < 1/(2N^2)$).
3. **Randomized One-Sided Color Weak Factorization & Mod-$p$ Behrend Filter**: If true triples are nonzero and non-triples are nonzero with per-entry false-positive rate $\delta$, then slice $y$ has nonzero diagonal (after permuting by $P_y^T$) and average $s = \delta N$ off-diagonal nonzeros per row. By the Turán/Alon rank bound, $\sum_{c=1}^K r_c \ge \Omega(\min(N, 1/\delta))$; avoiding false-positive flooding in $\sum_{j,k}$ requires $\delta = O(1/N^2)$ (or $O(1/N)$ per slice), forcing $\sum_{c=1}^K r_c = \Omega(N)$. In particular, replacing Behrend's $\mathbf{1}[s(i,k)=0]$ by $\mathbf{1}[s(i,k) \equiv 0 \pmod p]$ lowers rank to $\le p^L = N^{o(1)}$ for $p = O(\sqrt{\log N})$ only at $\sim 1/p$ false-positive rate; suppressing false positives below $1$ per row needs modulus $P \ge N^2 / K^2$, where $P^L \gg N$.
4. **Sign-Rank Polarity Gap**: While slice sign-rank is $3$ (`B6`), summing $\sum_{j,k}$ prior to thresholding swamps $+1$ with $N^2 - 1$ negative entries.

---

## 6. Theorem 5: Coded Group Testing & Pooled Block-Testing Conservation

Consider worst-case Conv-3SUM ($N$ elements in $K$ blocks $B_0, \dots, B_{K-1}$ of size $B = N/K$ with $K^2$ active block-triples $(u, v, (-u-v)\bmod K)$), even in the **low-multiplicity / 0-or-1 witness** regime. Suppose $N$ workers pool $G_r$ blocks each into an $m$-word representation to test $G_r^2$ block-pairs per worker:
1. **Coverage Conservation**: Covering $\Omega(K^2)$ active block-triples across $N$ workers requires $\sum_{r=1}^N G_r^2 \ge \Omega(K^2) \implies \max_r G_r \ge \Omega(K/\sqrt{N}) \implies \max_r (G_r B) \ge \Omega(\sqrt{N})$.
2. **Lossless Pooling**: Storing $G_r B$ distinct integers in worker $r$ forces $m \ge \Omega(G_r B) = \Omega(\sqrt{N})$.
3. **Lossy Coded Group Testing / Linear-Hash / Bloom Pooling**: Compressing $G_r$ blocks into a $P$-bin linear/homomorphic group-testing sketch ($P \le m$) creates $(G_r B)^2 \ge \Omega(N)$ candidate pairs per single target (and $G_r^2 B^3 \ge \Omega(NB)$ candidate triples per pool). On a zero-triple (or $\le 1$-witness) instance, a single false-positive collision $h(x) + h(y) + h(z) \equiv 0 \pmod P$ flips a negative pool test to positive with probability $1 - \exp(-\Omega(N/P))$ (single target) and $1 - \exp(-\Omega(NB/P))$ (full pool), causing near-100% negative-test collapse unless $P = \Omega(N) \gg \sqrt{N}$.

---

## 7. Literature Mapping & Honest Gaps
- **Literature**: Chandra-Furst-Lipton (1983) & Behrend (1946) on 3-party NOF Exactly-$N$ and 3-AP-free sets; Ruzsa-Szemerédi (1978) on locally linear dense triangle graphs; Kelley-Meka (2023) & Bloom-Sisask (`arXiv:2309.02353`, 2023) on 3-AP-free density $\exp(-c(\log N)^{1/9})$; Kelley-Lovett-Meka (2023/2024) & **Jaber-Liu-Lovett-Ostuni-Sawhney (`arXiv:2504.07006`, 2025)** on quasipolynomial corners bounds implying $K \ge 2^{\Omega((\log N)^c)}$ for every 3-cylinder cover of $T_M$; Assadi-Khanna-Kiss (SODA 2025) on ordered Ruzsa-Szemerédi graphs; Iwen-Spencer (2009) & Pagh (2013) on output-sparse BMM via compressed sensing/group testing; Alon (2003) on perturbed identity rank; Sanford-Hsu-Telgarsky (NeurIPS 2023, ICML 2024).
- **Honest Gaps**:
  1. **General unconstrained $D \ge 2$ `PosFree.lean` lower bound remains open**: Theorems 2–5 rule out data-oblivious 3-cylinder sparse recovery/sketching, neighborhood-sketch nonlinear softmax, `implicit.py` Hadamard-power 3rd-edge compression, color weak factorization, and coded block pooling below $N^{0.5}$, but do **not** rule out an arbitrary data-adaptive $D \ge 2$ `PosFree.lean` network with $W = N^{0.5-\varepsilon}$ that neither factors through a 3-cylinder cover nor pools blocks (total cross-row bandwidth $Nm = N^{1.5-\varepsilon} \gg 4N\log N$ exceeds input entropy, matching the open sublinear-memory MPC barrier for 3SUM).
  2. **Sparse-2-path positive regime**: Corollary 1A beats $N^{0.5}$ when 2-path sparsity $S \le N^{0.5-\varepsilon}$ across Behrend colors, leaving open whether data-adaptive non-Behrend 3-cylinders can sparsify $F_c G_c$ on structured (non-subgroup, non-random) inputs.

---

## 8. Independent Verification Artifacts
- [`sprint/B9/verify_b9.py`](verify_b9.py): Pure Python 3 verification and adversarial test suite (exact base-$h$ Behrend 3-cylinder partition across all $N^3$ triples, faithful `FullHead`/`RealHead` execution, 2-layer Prony decoding, exact-$N$ subgroup & random NO-instance 2-path explosion, direct `sprint/implicit.py` integration, chi-squared nonlinear softmax Monte Carlo, exact $\mathbb{F}_p$ symmetric-tensor collapse & Turán/mod-$p$/one-sided slice ranks, and prime-modulus Conv-3SUM coded pool saturation).
- [`sprint/B9/tests.txt`](tests.txt): Recorded execution log of `python3 sprint/B9/verify_b9.py`.
