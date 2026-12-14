# Sprint A10: Nonmonotone Fragment Packing, 2026 Subquadratic 3SUM Circuit Obstructions, and Constructive Sub-$\sqrt{N}$ Position-Free Advances

## 1. Executive Summary & Verdict

We investigate whether **unrestricted all-target Match3 mod $M = N^4$** (index reuse, exact $N$ position-free rows in `work/PosFree.lean`, cost $W = m p H D$) can beat exponent $0.5$ by packing a 2026 subquadratic 3SUM circuit into $N$ fragments per stage of interface size $m < N^{0.5}$ with **unlimited row-local arithmetic volume**, **arbitrary recomputation**, and **$L = \operatorname{polylog}(N)$ stages**.

- **Verdict on unrestricted all-target Match3 mod $N^4$**: **Every** 2026 subquadratic 3SUM paradigm—selected-entry thin matrix multiplication (Alman–Vassilevska Williams `arXiv:2610.06783`, Karingula–Lovett `arXiv:2610.15663`, Majdoddin `arXiv:2610.17420`) and trimmed/selected-entries subset convolution over any alphabet or base $r \ge 2$ (Chan–Itakura–Ma–Yu `arXiv:2610.42012`, Carmel `arXiv:2612.10907`)—hits an unconditional **$m = \tilde{\Omega}(\sqrt{N}/L)$ wall** under **all** $L$-stage nonmonotone bilinear $(N, m, L)$-fragment packings with unlimited local arithmetic volume and arbitrary recomputation (Theorems 1–3).
- **Sharpest bottleneck isolated**: The barrier is **not** arithmetic volume or monotonicity—nonmonotone FMM fragment packing **does** constructively beat $0.5$ in `PosFree.lean` on Unweighted Triangle ($W = O(N^{0.4899} \log^2 N)$, Theorem 5). Rather, every 2026 subquadratic 3SUM reduction enforces a **Rank $\times$ Query-Volume Conservation Law** ($\operatorname{Rank} \cdot |Q| \ge \Omega(N^3)$ and $|Q| \cdot R_Z \ge \Omega(N^2)$) driven by false-positive isolation. The only remaining unclosed avenue for unrestricted $M = N^4$ all-target Match3 is non-bilinear $D \ge 2$ smooth `softmax(Q K^T) V` + nonlinear `act` (Theorem 4).
- **Constructive sub-$0.5$ advances in `PosFree.lean`** (verified end-to-end under both `FullHead` and `RealHead` + direct quadratic scores in `sprint/A10/verify_a10.py`):
  1. **Nonmonotone Block-Tensor Packing (Theorem 5)**: Explicit $O(\log N)$-layer, $O(1)$-head position-free FMM/Strassen packing achieving $W = O(N^{4/3 - 2/\omega}\log^2 N) = O(N^{0.4899}\log^2 N) \ll N^{0.5}$ for All-Vertices Unweighted Triangle (and small-weight Exact Triangle up to $W_{\mathrm{wt}} < N^{1 - 5\omega/12}$).
  2. **Deterministic $K$-Target Exact-Count Match3 mod $N^4$ (Theorem 6)**: Explicit $O(\log N)$-layer, $O(1)$-head position-free exact-count network (reuse & strict, arbitrary multiplicities) achieving **$W = O((K + \log N)\log^2 N)$**, strictly beating $N^{0.5}$ for all $K \le N^{0.5 - \varepsilon}$ via distinct-rank equal-size blocking ($B = 2K$) and symmetric two-sided parallel interval-merge binary search (zero global broadcast of $G = N/(2K)$ block maxima/populations).

---

## 2. Formal Model: $(N, m, L)$-Fragment Packing with Unlimited Local Volume & Recomputation

An **$(N, m, L)$-Fragment Packing** of a computation DAG $G = (V, E)$ (or bilinear map $B : \mathbb{F}^{n_A} \times \mathbb{F}^{n_B} \to \mathbb{F}^{|Q|}$) runs in $L$ stages with $N$ fragments $F_{\ell, 1}, \dots, F_{\ell, N}$ per stage. Fragment $F_{\ell, i}$ reads an input interface $I_{\ell, i}$ of $\le m$ previously produced words, performs **arbitrary unbounded local computation** (including arbitrary recomputation of internal DAG vertices and unbounded internal register space), and exports $\le m$ output words $O_{\ell, i}$ to stages $> \ell$.

### Theorem 1 ($m$-Boundary Dominator Span with Recomputation)
For any fixed minimal DAG $G = (V, E)$ and any critical vertex set $W \subseteq V$, every $(N, m, L)$-fragment packing of $G$ (even with unlimited internal workspace and arbitrary recomputation) satisfies
$$L \cdot N \cdot \sigma_{\mathrm{bdry}}(G, m; W) \ge |W|, \qquad \sigma_{\mathrm{bdry}}(G, m; W) := \max_{\substack{C \subseteq V \\ \exists I,\, |I| \le m,\, I \text{ dominates } C}} |C \cap W|.$$
*Proof*: Every vertex $w \in W$ must be evaluated in at least one fragment $F_{\ell, i}$ (recomputation only increases multiplicity $\ge 1$). Since $F_{\ell, i}$ has no external inputs outside $I_{\ell, i}$, every path from any input of $G$ to the sub-DAG $C_{\ell, i}$ evaluated in $F_{\ell, i}$ passes through $I_{\ell, i}$, so $I_{\ell, i}$ is a dominator set of $C_{\ell, i}$ of size $\le m$. Hence $|C_{\ell, i} \cap W| \le \sigma_{\mathrm{bdry}}(G, m; W)$, and summing over all $L N$ fragments yields the bound. $\square$

For a **nonmonotone bilinear** $(N, m, L)$-fragment packing computing bilinear forms of $(X, Y)$: each fragment $F_{\ell, i}$ receives $m_A^{(\ell,i)}$ pure-$X$ linear forms ($V_A^{(\ell,i)}$), $m_B^{(\ell,i)}$ pure-$Y$ linear forms ($V_B^{(\ell,i)}$), and $m_P^{(\ell,i)}$ previously exported bilinear forms ($P^{(\ell,i)}$), with $m_A + m_B + m_P \le m$.

#### Lemma 1A (Multi-Stage Nonmonotone Bilinear Rank Bound)
For any linear combination $T(\alpha) = \sum_{q \in Q} \alpha_q B_q(X, Y)$ of the outputs of an $L$-stage nonmonotone bilinear $(N, m, L)$-fragment packing,
$$\operatorname{rank}(T(\alpha)) \le \sum_{\ell=1}^{L} \sum_{i=1}^{N} \min\!\big(m_A^{(\ell,i)},\; m_B^{(\ell,i)}\big) \le \frac{L \cdot N \cdot m}{2}.$$
*Proof*: By induction on $\ell$, every bilinear form exported by stage $\ell$ is a linear combination of forms from stages $< \ell$ plus an element of $V_A^{(\ell,i)} \otimes V_B^{(\ell,i)}$. Thus the total contribution of fragment $F_{\ell,i}$ to $T(\alpha)$ (summed across all $m$ of its exported scalars) is a single tensor in $V_A^{(\ell,i)} \otimes V_B^{(\ell,i)}$, whose matrix rank is at most $\min(m_A^{(\ell,i)}, m_B^{(\ell,i)}) \le m/2$. Subadditivity of matrix rank over all $LN$ fragments completes the proof. $\square$

---

## 3. Theorem 2: Nonmonotone Block-Tensor & Output-Pruned Thin MM Obstructions (`2610.06783`, `2610.15663`, `2610.17420`)

In the 2026 subquadratic 3SUM reductions via selected-entry thin matrix multiplication (Alman–VW `2610.06783`, Karingula–Lovett `2610.15663`, Majdoddin `2610.17420`, built on Schönhage's 10-term $\langle 3,1,3\rangle \oplus \langle 1,4,1\rangle$ and 5-term partial border-rank identities):
- Partition $A, B$ into $g = N / s$ sorted blocks of size $s = \sqrt{D}$, hash mod $D$, form shifted incidence matrices $X \in \mathbb{F}^{N \times D}$ and $Y \in \mathbb{F}^{D \times N}$ ($N_{\mathrm{mat}} = g \sqrt{D} = N$), and request $|Q| = 2 N g = \frac{2 N^2}{\sqrt{D}}$ prescribed entries $(X Y)_{i,j}$ (with $\mathbb{E}[\text{FP}] = 2 N^2/\sqrt{D}$).

### Theorem 2A (Black-Box Selected-Entry Thin MM Obstruction)
Every $L$-stage nonmonotone bilinear $(N, m, L)$-fragment packing computing $\{(XY)_{i,j} : (i,j) \in Q\}$ on arbitrary $X \in \mathbb{F}^{N \times D}, Y \in \mathbb{F}^{D \times N}$ (with $Q$ containing a matching of size $N$, automatic in 3SUM) satisfies, for **every** $D \ge 1$:
$$m \ge \max\!\left(\frac{2 D}{L},\; \min\!\left(\frac{N}{L\sqrt{D}},\; \frac{2 N^{1/2} D^{3/4}}{\sqrt{L}}\right)\right) \ge \Omega\!\left(\frac{\sqrt{N}}{L}\right).$$
*Proof*:
1. **Multi-stage rank bound**: For $\alpha$ supported on a size-$N$ matching in $Q$, $T(\alpha) = \sum_{k=1}^N \sum_{d=1}^D X_{i_k, d} Y_{d, j_k}$ is a block-diagonal permutation matrix of rank $N D$. Lemma 1A gives $\frac{L N m}{2} \ge N D \implies m \ge 2 D / L$.
2. **Final-stage bilinear-interface capacity**: Suppose fragment $F$ computes outputs $S_F \subseteq Q$ inside $V_A \otimes V_B + P$. The subspace $U = \{\alpha \in \mathbb{F}^{S_F} : T(\alpha) \in V_A \otimes V_B\}$ has $\dim U \ge |S_F| - m_P$. For every $\alpha \in U$, $T(\alpha) = A(\alpha) \otimes I_D$ has column space inside $V_A$ and row space inside $V_B$. Letting $r_U = \dim\operatorname{span}\{\text{cols of } A(\alpha) : \alpha \in U\}$ and $c_U = \dim\operatorname{span}\{\text{rows of } A(\alpha) : \alpha \in U\}$, the Kronecker product with $I_D$ enforces $D r_U \le m_A$ and $D c_U \le m_B$, so $\dim U \le r_U c_U \le \frac{m_A m_B}{D^2}$. Thus $|S_F| \le \frac{m^2}{4 D^2} + m$. Summing over $LN$ fragments gives $LN(\frac{m^2}{4D^2} + m) \ge \frac{2N^2}{\sqrt{D}}$, yielding $m \ge \min(\frac{N}{L\sqrt{D}}, \frac{2 N^{1/2} D^{3/4}}{\sqrt{L}})$.
Combining (1) for $D \ge N^{1/2}$ and (2) for $1 \le D \le N^{1/2}$ yields $m \ge \Omega(\sqrt{N}/L)$ for all $D \ge 1$ (specifically $m \ge \tilde{\Omega}(N^{0.5903})$ for Alman–VW $D = N^{0.1204}$ and $m \ge \tilde{\Omega}(N^{0.6290})$ for Majdoddin $D = N^{0.172}$). $\square$

### Theorem 2B (Shift-Exploiting Block-Convolution Chebotarev Obstruction)
Even if the algorithm exploits the block-shift structure of $X, Y$ directly as bilinear maps $Z_{i,j,r}(a, b) = (a_i *_D b_j)[r]$ on $a, b \in (\mathbb{F}^D)^g$ ($g = N/s$, prime $D \ge 4s^2$ to cap false positives per query at $\le 1/4$), on worst-case Conv-3SUM (where each active $(i, j)$ has $k_{i,j} \le 2s$ target queries $r$), every $L$-stage nonmonotone bilinear $(N, m, L)$-fragment packing satisfies **$m \ge \Omega(\sqrt{N}/L)$** for every $s \ge 1$.
*Proof*:
1. **Multi-stage Fourier-block rank**: In the DFT basis on $\mathbb{Z}_D$, $T(\alpha) = \bigoplus_{f=0}^{D-1} \hat{A}_f(\alpha)$ with generic rank $D \cdot g$. Lemma 1A gives $\frac{LNm}{2} \ge D g \implies m \ge \frac{2 D}{L s} \ge \frac{8 s}{L}$ (already $\Omega(\sqrt{N}/L)$ if $s \ge \sqrt{N}$).
2. **Chebotarev output capacity**: Let $U \subseteq \mathbb{F}^{S_F}$ ($\dim U \ge |S_F| - m_P$) map into $V_A \otimes V_B$. Projecting onto each Fourier frequency $f \in [D]$ gives spaces $V_{A,f}, V_{B,f}$ with $\sum_f d_{A,f} \le m_A$ and $\sum_f d_{B,f} \le m_B$. By Markov, $F_{\mathrm{small}} = \{f : d_{A,f} \le 4m_A/D \text{ and } d_{B,f} \le 4m_B/D\}$ has $|F_{\mathrm{small}}| \ge D/2 \ge 2s^2 \ge 2s$. Pick any $F_0 \subseteq F_{\mathrm{small}}$ of size $2s$. By **Chebotarev's Theorem** (every minor of the prime-$D$ DFT matrix is nonsingular), since each $(i, j)$ has $k_{i,j} \le 2s$ queries, $\alpha \mapsto (\hat{A}_f(\alpha))_{f \in F_0}$ is injective on $U$. Hence
   $$\dim U \le \sum_{f \in F_0} d_{A,f} d_{B,f} \le 2s \cdot \frac{16 m_A m_B}{D^2} \le \frac{8 s m^2}{D^2} \le \frac{m^2}{2 s^3}.$$
   Thus $|S_F| \le \frac{m^2}{2 s^3} + m$. Summing over $LN$ fragments against $|Q| = 2N^2/s$ gives $m \ge \min(\frac{N}{Ls}, \frac{\sqrt{2} s \sqrt{N}}{\sqrt{L}})$, which is $\ge \Omega(\sqrt{N}/L)$ for all $1 \le s \le \sqrt{N}$. $\square$

---

## 4. Theorem 3: Master 6-Line Disjoint-Support Packing Lemma & Complete Closure of 2026 Subset Convolution (`2610.42012`, `2612.10907`)

### Lemma 3A (Master 6-Line Disjoint-Support Permutation Packing Lemma)
Let $M_1, \dots, M_s \in \{0, 1\}^{n_X \times n_Y}$ have **pairwise disjoint supports**, where each $M_t$ is a $0/1$ partial permutation matrix with $R_Z$ ones (at most one $1$ per row and per column). Suppose $\operatorname{span}(M_1, \dots, M_s) \subseteq V_A \otimes V_B + P$ over $\mathbb{R}$ or $\mathbb{C}$, with $\dim V_A = m_A$, $\dim V_B = m_B$, $\dim P = m_P$. Then
$$s \le 2 m_P + \frac{m_A \cdot m_B}{R_Z}.$$
*Proof (6 lines)*:
1. Let $P_A, P_B$ be orthogonal projections onto $V_A, V_B$, and $\Phi(\alpha) := M(\alpha) - P_A M(\alpha) P_B$ on $\mathbb{R}^s$, where $M(\alpha) = \sum_{t=1}^s \alpha_t M_t$. Since $\Phi(V_A \otimes V_B) = 0$ and $\Phi(\operatorname{span}(M_t)) \subseteq \Phi(P)$, $U := \ker\Phi$ has dimension $k \ge s - m_P$.
2. Extend an orthonormal basis $u^{(1)}, \dots, u^{(k)}$ of $U$ to an orthonormal basis $u^{(1)}, \dots, u^{(s)}$ of $\mathbb{R}^s$. For $r \le k$, $P_A M(u^{(r)}) P_B = M(u^{(r)})$, and since $\{M_t\}$ are pairwise Frobenius-orthogonal with $\|M_t\|_F^2 = R_Z$, $\|M(u^{(r)})\|_F^2 = R_Z$.
3. By unitary invariance of $\sum_{r=1}^s \|P_A M(u^{(r)}) P_B\|_F^2$:
   $$(s - m_P) R_Z \le k R_Z \le \sum_{r=1}^{s} \|P_A M(u^{(r)}) P_B\|_F^2 = \sum_{t=1}^{s} \|P_A M_t P_B\|_F^2.$$
4. Let $a_i := (P_A)_{i,i} \in [0, 1]$ ($\sum_i a_i = m_A$) and $b_j := (P_B)_{j,j} \in [0, 1]$ ($\sum_j b_j = m_B$). Because $M_t$ is a $0/1$ partial permutation matrix, $\|P_A M_t P_B\|_F^2 \le \|P_A M_t\|_F^2 = \operatorname{tr}(P_A M_t M_t^T) = \sum_{(i,j)\in\operatorname{supp}(M_t)} a_i$, and symmetrically $\|P_A M_t P_B\|_F^2 \le \sum_{(i,j)\in\operatorname{supp}(M_t)} b_j$.
5. Using the elementary identity $a_i + b_j - 1 \le a_i b_j$ for all $a_i, b_j \in [0, 1]$, sum over all $t \in [s]$ and $(i, j) \in \operatorname{supp}(M_t)$:
   $$(s - 2 m_P) R_Z \le \sum_{t=1}^{s} \sum_{(i,j)\in\operatorname{supp}(M_t)} (a_i + b_j - 1) \le \sum_{t=1}^{s} \sum_{(i,j)\in\operatorname{supp}(M_t)} a_i b_j.$$
6. Because $\operatorname{supp}(M_1), \dots, \operatorname{supp}(M_s)$ are pairwise disjoint, the right-hand side is at most $\sum_{i,j} a_i b_j = m_A m_B$, giving $(s - 2m_P) R_Z \le m_A m_B$. $\square$

*Tightness*: Exact ($s = m_A m_B / R_Z$) when $m_P = 0$; tight within factor $5/4$ on tensor-product circulants $M_{a,b,c} = P^a \otimes E_{b,c}$ at $d = R_Z/2$ ($s = R_Z K^2$, $m_P = \frac{1}{2} R_Z K^2$, $m_A = m_B = \frac{1}{2} R_Z K$).

### Theorem 3B (Universal Closure of All Quasigroup / Base-$r$ / Asymmetric 2026 Subset Convolutions)
Let $\phi : \mathcal{P} \to \mathcal{Z}$ ($\mathcal{P} \subseteq \mathcal{X} \times \mathcal{Y}$, $|\mathcal{X}| = n_X, |\mathcal{Y}| = n_Y, |\mathcal{Z}| = n_Z, |\mathcal{P}| = n_{XY}$) be any regular partial-addition map where $(X, Z) \mapsto Y$ and $(Y, Z) \mapsto X$ are unique (covering Carmel `2612.10907` base-2, Chan et al. `2610.42012` arbitrary base-$r$, and arbitrary asymmetric types), with hash prime $P$ achieving $\Omega(1)$ hit probability per true triple ($P \le \min(n_X, n_Y, n_Z, \sqrt{n_{XY}})$) and $O(1)$ expected false positives per query $Z$ ($n_Z \ge N^2$). Then:
1. **Nonmonotone bilinear $(N, m, L)$-fragment packing (unlimited local volume & recomputation)** satisfies **$m = \tilde{\Omega}(\sqrt{N} / L)$**.
2. **Thick-vs-sparse level saturation (base 2)**: The exact support-saturation ratio $\theta_{\mathrm{sat}}/\rho = c^* := \frac{1}{2 x^*} \approx 0.646909$ (where $H(x^*) = x^* \approx 0.772906$) is independent of $\rho$, forcing $\min_{\rho \in (0, x^*)} \max\big(|Q|, \binom{U}{\theta_{\mathrm{sat}} U}\big) = N^{1.6378} \gg N^{1.5}$.
3. **Monotone cover (any alphabet/base)**: $\sum_{v=1}^N |S_v||T_v| \ge |\mathcal{P}|(N/P)^2 = \Omega(N^2) \implies m = \Omega(\sqrt{N})$.

*Proof of (1)*: Each query $Z \in Q$ ($|Q| = N n_Z / P$) has $0/1$ partial permutation matrix $M_Z$ of rank $R_Z = n_{XY}/n_Z$ with pairwise disjoint supports. Applying Lemma 3A to each fragment yields $L N (2 m + \frac{m^2}{4 R_Z}) \ge |Q|$, so $m \ge \min(\frac{|Q|}{4 L N}, \sqrt{\frac{2 |Q| R_Z}{L N}})$. For the quadratic term, $|Q| R_Z = N \frac{n_{XY}}{P} \ge N \sqrt{n_{XY}} \ge N \sqrt{n_Z} \ge N^2$, so $\sqrt{\frac{2 |Q| R_Z}{L N}} \ge \sqrt{\frac{2 N}{L}}$. For the linear term, by Lemma 1A and greedy matching on the random $Q$-incidence graph ($E = |Q| R_Z \ge N^2$ edges, WHP max degree $\Delta = \tilde{O}(\max(1, E/n_X, E/n_Y))$), $m \ge \tilde{\Omega}(\min(n_X, n_Y, E)/(LN))$. If $E$ is minimal, $m \ge \tilde{\Omega}(N/L) \gg \sqrt{N}$; otherwise the product of $\frac{\min(n_X, n_Y)}{L N}$ and $\frac{|Q|}{4 L N} = \frac{n_Z}{4 L P}$ is $\frac{n_Z}{4 L^2 N} \cdot \frac{\min(n_X, n_Y)}{P} \ge \frac{N}{4 L^2}$, forcing $m = \tilde{\Omega}(\sqrt{N}/L)$. $\square$

---

## 5. Theorem 4: Implicit Nonlinear Softmax Scores & Self-Reductions

- **Direct Softmax Zeta-Möbius**: Although 1 softmax head of width $U = O(\log N)$ computes an exact rank-$N$ Zeta transform (`sprint/A3`), each row holds $K = n_0/N$ keys and $Q_Z = |Q|/N$ queries. Computing level $s = \theta U$ and inverting requires $H \ge Q_S \cdot Q_Z = N^{\frac{2 H(\theta)}{H(\rho)} - 1} \cdot N^{1 - \frac{\rho}{H(\rho)}} \ge N^{\frac{2 H(\rho/2) - \rho}{H(\rho)}} > N^{1.0}$ for all $\rho \in (0, x^*)$ (strictly $> 1$ by convexity of $t\log t$).
- **$d$-Root Implicit Set-Membership Kernels**: Testing $x \in \{r_1, \dots, r_d\}$ via $F(x) = \prod_{t=1}^d (1 - \cos(2\pi(x-r_t)/M))$ has width $2d+1$, but attains nonzero minimum $(4/M)^{2d}$ ($p = \Omega(d \log(M/d))$ bits), so $mp = \Omega(d^2 \log N)$; testing pair sums $A_j + B_j$ ($d = s^2$) forces $m \ge 2s^2$ and $N s^2 \ge N^2 \implies m = \Omega(N)$.
- **Self-Reduction Scale Invariance**: Partitioning Match3($N$) into $g^2$ sub-instances of size $s = N/g$ gives $P_{\mathrm{sub}} = N/g^2$ rows per sub-instance, leaving $\kappa_{\mathrm{sub}} = s^2 / P_{\mathrm{sub}} = N$ identically invariant; modular reduction $M \to M'$ satisfies $m_{\mathrm{FFT}} \cdot (\text{FP}/N) = (M'/N)(N^2/M') = N \implies \max \ge \sqrt{N}$.

---

## 6. Constructive Positive Advances Beating Exponent $0.5$ in `PosFree.lean`

### Theorem 5 (Constructive Nonmonotone FMM/Strassen Packing at $W = O(N^{0.4899}\log^2 N) \ll N^{0.5}$)
Packing an $L$-level recursive bilinear FMM tensor of rank $R$ for $\langle b_0, b_0, b_0 \rangle$ ($\omega = \log_{b_0} R$) into $N = R^L$ position-free rows with base-block size $\sqrt{m} \times \sqrt{m}$ (interface $m$, unlimited local `act`) uses $L$ encoder layers and $L$ decoder layers, $H = O(1)$ constant heads per layer, width $m = O(n_V^2 / N^{2/\omega})$, and precision $p = O(\log N)$. On All-Vertices Unweighted Triangle ($n_V = N^{2/3}$, $\omega = 2.371339$), this yields
$$W = m p H D = O\!\left(N^{\frac{4}{3} - \frac{2}{\omega}} \log^2 N\right) = O(N^{0.48993} \log^2 N) \ll N^{0.5},$$
and extends via $2 W_{\mathrm{wt}}$ parallel polynomial evaluations to Small-Weight Exact Triangle whenever $W_{\mathrm{wt}} < N^{1 - \frac{5}{12}\omega} \approx N^{0.01194}$ ($N^{1/6}$ if $\omega = 2$). End-to-end verified in `verify_a10.py` for exact Strassen ($7^L < 8^L$ leaves, $L = 1, 2$) under `sliding.Layer` (`FullHead` + `RealHead` + direct quadratic scores).

### Theorem 6 (Deterministic $O(\log N)$-Layer Position-Free $K$-Target Exact-Count Match3 mod $N^4$ at $W = O((K + \log N)\log^2 N)$)
For any multiset $x : \operatorname{Fin} N \to [0, N^4 - 1]$ and any $K \le \sqrt{N}$ designated target rows, there is an explicit **deterministic** position-free `PosFree.lean` network (both `FullHead` and `RealHead`, exact ordered counts for both reuse and strict distinct indices) with depth $D = O(\log N)$, constant heads $H \le 8$, width $m = O(K + \log N)$, precision $p = O(\log N)$, and total cost
$$W = m p H D = O\big((K + \log N)\log^2 N\big),$$
strictly beating $N^{0.5}$ for every $K \le N^{0.5 - \varepsilon}$ and interpolating smoothly from $O(\log^3 N)$ at $K=1$ to $O(\sqrt{N}\log^2 N)$ at $K = \sqrt{N}$.
*Construction*:
1. **Binary-trie physical & distinct rank** ($O(\log N)$ layers, $H = 2$, width $O(\log N)$): recovers multiplicity $s_v$, distinct rank $r_v \in [d]$, diversity $d$, and target rank $r_t \in [K]$; broadcasts the $K$ target values in 1 uniform head (width $K$). If $d \le 4K$, 1 uniform head (width $2d$) solves directly.
2. **Equal-size distinct blocking** ($d > 4K$): set $B = 2K$, $G = \lceil d / B \rceil$, so $K G \le d$ unconditionally. Assign worker rank $r \in [KG]$ to $(t_{\mathrm{idx}}, q) = \operatorname{divmod}(r, G)$.
3. **Symmetric two-sided parallel interval-merge binary search** ($\lceil \log_2 G \rceil$ layers, $H = 7$, width $O(1)$): For each wrap $w \in \{0,1,2\}$ and $S = wM - t$, every intersecting pair of strictly monotone block intervals $I_u = [a_u, b_u]$ and $J_v = [S - b_v, S - a_v]$ partitions disjointly into **Case 1** ($a_u \in J_v$, unique $v_1(u)$ found by binary search on `max_keys`) and **Case 2** ($S - b_v \in (a_u, b_u]$, unique $u_2(v)$ found by binary search on `min_keys`). Because all copies in an endpoint class share the identical value, `mean_int` recovers $a_{\mathrm{mid}}, b_{\mathrm{mid}}$ directly without population counts or broadcasting $G$ endpoints.
4. **Local ratio-decoded block fetch & aggregation** ($2$ layers, $H \le 8$, width $O(K)$): Each block's `off == 0` class appends `(1, s_0)` in two channels; workers recover exact $s_0$ and $\mathrm{pop}[u]$ locally by exact integer rounding of channel ratios (verified for both `FullHead` and `RealHead`), compute exact reuse/strict counts locally in `act`, and send $T$-discounted counts ($T = N+1$) to a single final uniform head of width $2K$.

---

## 7. Randomized vs. Exact Separation & Honest Remaining Frontier

| Setting | Exact / Deterministic (`PosFree.lean`) | Randomized (`PosFree.lean`) |
|---|---|---|
| All-target Match3 mod $N^4$ | $D = 4$, $W = O(\sqrt{N}\log N)$ (`four_pass.py`) | $D = 2$, $W = \tilde{O}(\sqrt{N})$ zero-false-commit (`two_pass.py`) |
| Nonmonotone bilinear packing of 2026 3SUM circuits | $m = \tilde{\Omega}(\sqrt{N}/L)$ (Thms 2–3) | $m = \tilde{\Omega}(\sqrt{N}/L)$ (Thms 2–3; holds even for randomized hash reductions) |
| All-vertices Unweighted Triangle ($V = N^{2/3}$) | $D = O(\log N)$, $W = O(N^{0.4899}\log^2 N)$ (Thm 5) | Same |
| $K$-target Match3 mod $N^4$ ($K \le \sqrt{N}$) | $D = O(\log N)$, $W = O((K+\log N)\log^2 N)$ (Thm 6) | Same |

**Honest gap**: Theorems 2–3 close **all** $L$-stage nonmonotone bilinear fragment packings (with unlimited local volume and recomputation) of the 2026 Thin-MM and Subset-Convolution 3SUM circuits, and Theorem 4 rules out Direct Softmax Zeta-Möbius and $d$-root kernels. An unconditional $W = \Omega(\sqrt{N})$ lower bound for *arbitrary* $D \ge 2$ smooth nonlinear `PosFree.lean` networks (using non-bilinear $\exp(Q K^T)$ interactions + arbitrary `act`) remains open.

---

## 8. Verification Summary

Executed `python3 -B sprint/A10/verify_a10.py` (transcript saved to `sprint/A10/tests.txt`):
- **PASS 1**: Schönhage 10-term ($\langle 3,1,3\rangle \oplus \langle 1,4,1\rangle$) & 5-term partial identities exact over $\mathbb{Q}[\varepsilon]/(\varepsilon^3)$; Black-Box Thin MM min exponent $= 0.5000$ (AVW $\ge 0.5903$, Majdoddin $\ge 0.6290$); Chebotarev prime-$11$ DFT ($1250$ minors nonsingular, $\min|\det|=0.3433$), shift-exploiting min exponent $= 0.5000$.
- **PASS 2**: Master 6-line lemma verified across random subspaces on Carmel $U=6, r=2$ ($\max s/\text{rhs} = 0.4891 \le 1$) and tight circulant family ($1.0000$); Base-2 & Base-3 asymmetric conservation $\ge 0.5000$; saturation crossing $c^* = 0.646908$, $\min \max(|Q|, U_{\mathrm{sat}}) = N^{1.6378}$.
- **PASS 3**: Direct Softmax Zeta-Möbius min heads $= N^{1.1384} > N^1$; trig $d$-root gap $2^{-114.7}$ bits ($d=6, M=10^4$); self-reduction $\kappa_{\mathrm{sub}} = N$ exact.
- **PASS 4**: End-to-end `PosFree` Strassen packing verified ($L=1$: $7<8$ leaves; $L=2$: $49<64$ leaves; exact `FullHead`/`RealHead` + direct quadratic scores); FMM exponent $4/3 - 2/\omega = 0.48993 < 0.5$.
- **PASS 5**: End-to-end deterministic $O(\log N)$-layer `PosFree` $K$-target exact-count Match3 verified on 75 adversarial instances (47 in sub-$\sqrt{N}$ block-bsearch mode with $B = 2K < \sqrt{N}$ at $N = 100, K = 3..4$; exact `FullHead`/`RealHead` + direct scores; 4,623 head batches, 44,030 direct score entries, 116,493 verified channels).
