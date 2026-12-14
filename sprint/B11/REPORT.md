# Sprint B11: Dual of `sprint/one_hit.md` — Two-Sketch Pair Verification, Additive Abelian Share Codes, Whitened Bilinear Softmax SNR, Sub-Sqrt Modular Convolution vs CRT List-Decoding, 2-Server PIR, and Ruzsa–Szemerédi Induced Matchings

## 1. Executive Verdict & Problem Setup

- **Task**: Given exact $N$ position-free rows $x : \mathrm{Fin}\, N \to \{0, \dots, M-1\}$ with $M = N^4$, output at every row $i$ the Boolean $y_i = \mathbf{1}[\exists j, k \in \mathrm{Fin}\, N,\; x_i + x_j + x_k \equiv 0 \pmod M]$ (index reuse) in `work/PosFree.lean` (`outputGrid R` = `RealHead.head`, `fixed R` = `FullHead.head`) with finite stored scalar alphabet $|S| \le 2^p$ (`work/TraceWords.lean`), arbitrary shared token-local nonlinear `act`, and cost $W = m p H D$.
- **Dual of `sprint/one_hit.md`**: `one_hit.md` proves $h = \Omega(\sqrt{N})$ whenever a **single** first-layer state $z_w$ plus a raw target $x_i$ certifies a match, explicitly leaving open a **dense second layer** combining **two** (or all $N$) complementary data-dependent first-layer sketches $(z_i, z_w)$.
- **Verdict**:
  1. **Constructive Positive Gains**:
     - **Exact Sub-Sqrt All-Target Modular Convolution (Theorem 3A)**: On **worst-case maximal-sumset** inputs ($|X+X| = \binom{N+1}{2}$), exact-$N$-row position-free `PosFree.lean` (binary-trie rank sort + $\log_2 N$-layer distributed Butterfly NTT over $\mathbb{F}_q$) computes exact all-target counts $c_P(-x_i) = |\{(j, k) : x_j + x_k \equiv -x_i \pmod P\}|$ for any power-of-2 modulus $P = N^{1+\alpha}$ ($\alpha \in (0, 0.5)$) in $W = \widetilde{O}(N^\alpha) \ll N^{0.5}$.
     - **Unbounded-Cancellation & Two-Sketch Separation on EQ-Batch (Theorem 5B.1)**: `late-queries.md`'s EQ-Batch is solved with zero error by a $b=1$-bit $\mathbb{F}_2$ additive share code, a $b=1$-bit non-monotone 1-head `RealHead` ($|\mu|>1/2$), and a 1-layer 2-head parabolic-Voronoi `PosFree.lean` network ($m=6, H=2, D=1, W=O(\log N)$).
  2. **New Barriers Against Sub-$N^{0.5}$ Dense 2nd-Layer / Two-Sketch Schemes (Theorems 1–5)**:
     - **Theorem 1**: Any pair-membership encoding $P(z_i, z_j) = \mathbf{1}[-(x_i+x_j)\in X]$ (CRT two-message, 2-share, or nonlinear verifier) requires **$b = \Omega(\sqrt{N})$ unconditionally — even with an omniscient Layer 1**.
     - **Theorem 2A–2B**: Under `one_hit.md`'s 3-way partition, combining two Layer-1 additive sketches via abelian differencing obeys exact signal-noise coupling $\sigma \le 3\delta$ ($\le 2\delta$ symmetric) and $\mathbb{E}\|\Delta_{\text{sig}}\|^2 \le 2\mathbb{E}\|\Delta_{\text{noise}}\|^2$ ($H = \Omega(N)$); bilinear softmax logits $\langle S_1(x; X_3), S_2(y; X_3)\rangle$ obey a scale-invariant whitened bound $\mathbb{E}_{x,y}[|\mu_{\text{sig}}|/\sqrt{\operatorname{Var}_P}] \le m/\sqrt{c n(n-1)}$ forcing $m = \Omega(N)$.
     - **Theorem 3B**: Lifting sub-sqrt mod-$P$ convolution to exact Match3 mod $N^4$ via $L$-prime CRT list-decoding / Bloom filtering obeys the exact conservation law $\max(W_{\text{conv}}, W_{\text{mem}}) \ge \Omega(\sqrt{N/\delta}\log N) \ge \Omega(\sqrt{N}\log N)$.
     - **Theorem 4A–4B**: Homomorphic Matching-Vector maps for 2-server PIR collapse ($\ge M/m$ collisions); non-homomorphic MV kernels have rank $\Omega(K)$; both Fiat–Naor ($TS^3 = N^6$) and **Dinur–Golovnev (`arXiv:2512.04258`, $TS = N^{2.5}$)** yield $W \ge mT \ge N^{1.5}$ in `PosFree.lean`.
     - **Theorem 5A–5B**: Behrend-RS induced matchings cannot be isolated by linear Match3 alone without quadratic filtering; for unbounded-cancellation 2-sketch additive $\mathbb{F}_2$-share codes of AND-Batch ($A B^T \in \mathbb{F}_2^{r\times r}$), a new Corrádi + rank-2 decomposition proof yields $\log_2 D \ge \frac{4}{3}r - 1.25$ (super-entropy barrier vs block-split upper bound $\frac{3}{2}r$).

---

## 2. Theorem 1: Unconditional Pair-Membership Barrier (Even with Omniscient Layer 1)

**Theorem 1.** *Suppose an arbitrary (possibly omniscient, randomized, public-coin) Layer-1 encoder maps $X \in \mathbb{Z}_{N^4}^N$ to $b$-bit messages $z_1, \dots, z_N \in \{0, 1\}^b$, and a fixed pair-verifier $P(z_i, z_j; \omega) \in \{0, 1\}$ tests pair membership $-(x_i + x_j) \in X$ on input pairs $(x_i, x_j)$:*
1. *(Two-sided per-pair error $\le \epsilon < 1/2$)*: $b \ge \frac{1 - H_2(\epsilon)}{2\sqrt{3}}\sqrt{N} - O(1)$ (exact zero-error: $b \ge \frac{1}{2}\lfloor\sqrt{N/3}\rfloor$).
2. *(One-sided sound, zero false positives, recall $\gamma \in (0, 1]$)*: $b \ge \frac{H_2(\gamma/2) - \frac{1}{2}H_2(\gamma)}{2\sqrt{3}}\sqrt{N} - O(1) \ge \frac{\gamma}{4\sqrt{3}}\sqrt{N} - O(1)$.

*Proof.* Set $k = \lfloor \sqrt{N/3} \rfloor$ and $h = 4k^2 + 10$. For any uniform random $k \times k$ Boolean matrix $M \in \{0, 1\}^{k \times k}$, construct the distinct $N$-element Match3 mod $N^4$ input $X_M = A \cup B \cup S_M \cup D$ with
$$A = \{h + i : 0 \le i < k\}, \quad B = \{4h + kj : 0 \le j < k\}, \quad S_M = \{-5h - i - kj \bmod N^4 : M_{i,j} = 1\},$$
padded to exact size $N$ with dummies $D \subset [17h, 18h)$. Range disjointness ensures $-(a_i + b_j) \bmod N^4 \in X_M \iff M_{i,j} = 1$, with zero unintended triples. Conditioned on public coins $\omega$, the $2k$ messages $Z_{AB} = (\{z_a : a \in A\}, \{z_b : b \in B\})$ have entropy $H(Z_{AB} \mid \omega) \le 2kb$, yet $P(z_{a_i}, z_{b_j}; \omega)$ yields $k^2$ independent observations of $M_{i,j}$ through a binary symmetric channel of error $\le \epsilon$ (capacity $1 - H_2(\epsilon)$) or a Z-channel of recall $\gamma$ (mutual information $H_2(\gamma/2) - \frac{1}{2}H_2(\gamma) \ge \gamma/2$). By Fano/data-processing, $2kb \ge I(M; Z_{AB} \mid \omega) \ge k^2 C_{\text{ch}}$, yielding $b \ge \frac{k}{2} C_{\text{ch}}$. $\blacksquare$

*Sharpness & Boolean Match3 separation.* On $X_M$, $b = k$ achieves exact pair-membership, while Boolean Match3 ($\exists w : P(z_i, z_w)=1$) is solved in $b = 2\lceil\log_2 k\rceil$ bits by having each $s \in S_M$ store $(i, j)$ and witness for $a_i$ and $b_j$. Moreover, across all subsets $U \subseteq X$ of size $r$, subset entropy is bounded by $\min(r^2/2, 4N\log_2 N)/r$, peaking at $r = \Theta(\sqrt{N})$.

---

## 3. Theorem 2: Additive Abelian Share Coupling & Whitened Bilinear Softmax Logit SNR

Consider `one_hit.md`'s balanced 3-way partition $(I_1, I_2, I_3)$ ($n = \lfloor N/3\rfloor$) with planted triple $(i^*, j^*, k^*) \in I_1 \times I_2 \times I_3$ ($x_{k^*} = -x_{i^*} - x_{j^*}$ under $Q$ vs iid uniform under $P$). In Layer 1 of `fixed R` / additive softmax, Charlie's ($I_3$) contributions to rows $i^*$ and $j^*$ are additive sums $S_1(x; X_3) = \sum_{r \in I_3} \psi_1(x, x_r)$ and $S_2(y; X_3) = \sum_{r \in I_3} \psi_2(y, x_r)$, where $\psi_1, \psi_2$ are arbitrary nonlinear maps independent of the partner's value.

### Theorem 2A (Exact Signal–Noise Coupling for Two-Sketch Abelian Share Differencing)
1. *(Arbitrary group/set $G$)*: For every set $G$ and arbitrary $\psi_1, \psi_2 : \mathbb{Z}_M^2 \to G$,
   $$\sigma := \Pr_{x, y}\big[\psi_1(x, -x-y) \ne \psi_2(y, -x-y)\big] \le 3\,\Pr_{x, y, z}\big[\psi_1(x, z) \ne \psi_2(y, z)\big] =: 3\delta$$
   (with sharp constant $2$ when $\psi_1 = \psi_2$).
2. *(Arbitrary $\mathbb{R}^d$ vector kernels, centered $\mathbb{E}_z[\psi_1(x, z)] = \mathbb{E}_z[\psi_2(y, z)] = 0$)*:
   $$\mathbb{E}_{x, y}\big[\|\psi_1(x, -x-y) - \psi_2(y, -x-y)\|_2^2\big] \le 2\,\mathbb{E}_{x, y, z}\big[\|\psi_1(x, z) - \psi_2(y, z)\|_2^2\big].$$

*Proof.* (1) Fix $z \in \mathbb{Z}_M$, write $f_z(x) = \psi_1(x, z), g_z(y) = \psi_2(y, z)$, let $c_z$ be the mode of $g_z$, and set $q_z = \Pr_y[g_z(y) \ne c_z]$, $p_z = \Pr_x[f_z(x) \ne c_z]$. Along the bijection $y = -z - x$, union bound gives $\sigma_z := \Pr_x[f_z(x) \ne g_z(-z-x)] \le p_z + q_z$. Meanwhile, for every $x$, $\Pr_y[g_z(y) = f_z(x)] \le 1 - q_z$, so $\delta_z := \Pr_{x,y}[f_z(x) \ne g_z(y)] \ge q_z$; and for every $x$ with $f_z(x) \ne c_z$, $\Pr_y[g_z(y) = f_z(x)] \le \min(1-q_z, q_z) \le 1/2$, so $\delta_z \ge \frac{1}{2} p_z$. Hence $\sigma_z \le p_z + q_z \le 3\delta_z$. When $\psi_1 = \psi_2$, $\sigma_z \le 2\min(p_z, 1-p_z) \le 4p_z(1-p_z) \le 2\delta_z$. Averaging over $z$ yields (1).
(2) Fix $z$, let $\mu_1(z) = \mathbb{E}_x[\psi_1(x, z)]$, $\mu_2(z) = \mathbb{E}_y[\psi_2(y, z)]$, $v_1(z) = \mathbb{E}_x\|\psi_1 - \mu_1\|^2$, $v_2(z) = \mathbb{E}_y\|\psi_2 - \mu_2\|^2$. Expanding $\mathbb{E}_x\|(\psi_1(x, z) - \mu_1) - (\psi_2(-z-x, z) - \mu_2) + (\mu_1 - \mu_2)\|^2$ cancels the cross terms with $(\mu_1 - \mu_2)$ identically, leaving $v_1 + v_2 + \|\mu_1 - \mu_2\|^2 - 2\mathbb{E}_x\langle \psi_1 - \mu_1, \psi_2 - \mu_2\rangle \le 2(v_1 + v_2) + \|\mu_1 - \mu_2\|^2 \le 2\,\mathbb{E}_{x, y}\|\psi_1(x, z) - \psi_2(y, z)\|^2$. $\blacksquare$

*Consequence.* Preventing background noise flooding in $S_1(x; X_3) - S_2(y; X_3) = \sum_{r \in I_3} (\psi_1(x, x_r) - \psi_2(y, x_r))$ requires $\delta = O(1/n)$, which forces signal activation $\sigma \le 3\delta = O(1/n)$ ($H = \Omega(N)$ heads), and $L_2$ SNR $\le 2/(n-1)$ regardless of $d$. Both constants ($2$ for symmetric discrete and $2$ for $L_2$) are tight (`verify_b11.py` Test 2 achieves $1.933 \to 2.0$ and $2.000000$).

### Theorem 2B (Whitened Bilinear Softmax Logit SNR Barrier)
Let Layer 2 form the bilinear attention logit $B(x, y; X_3) = \langle S_1(x; X_3), S_2(y; X_3)\rangle$ with centered $\psi_1, \psi_2 : \mathbb{Z}_M^2 \to \mathbb{R}^m$, covariances $\Sigma_1(x) = \mathbb{E}_z[\psi_1\psi_1^T]$, $\Sigma_2(y) = \mathbb{E}_z[\psi_2\psi_2^T]$, and cross-covariance $K(x, y) = \mathbb{E}_z[\psi_1(x, z)\psi_2(y, z)^T]$. Under $P$, the $r \ne r'$ cross-terms contribute variance $\operatorname{Var}_P(B) \ge n(n-1)(\operatorname{Tr}(\Sigma_1(x)\Sigma_2(y)) + \operatorname{Tr}(K(x, y)^2))$. Whenever $\operatorname{Tr}(K(x, y)^2) \ge -(1-c)\operatorname{Tr}(\Sigma_1(x)\Sigma_2(y))$ for $c > 0$ (e.g., $c=1$ for disjoint-part bilinear products or $\operatorname{Tr}(K^2) \ge 0$), the planted signal $\mu_{\text{sig}}(x, y) = \langle \psi_1(x, -x-y), \psi_2(y, -x-y)\rangle$ satisfies the scale-invariant per-pair bound:
$$\mathbb{E}_{x, y}\!\left[\frac{|\mu_{\text{sig}}(x, y)|}{\sqrt{\operatorname{Var}_P(B(x, y; X_3))}}\right] \le \frac{m}{\sqrt{c\, n(n-1)}}.$$
*Proof.* Whiten $\psi_1(x, z) = \Sigma_1(x)^{1/2}\phi_1(x, z)$ and $\psi_2(y, z) = \Sigma_2(y)^{1/2}\phi_2(y, z)$ so $\mathbb{E}_z[\phi_1\phi_1^T] = P_1(x) \preceq I_m$ and $\mathbb{E}_z[\phi_2\phi_2^T] = P_2(y) \preceq I_m$. For every $(x, y, z)$,
$$|\langle \psi_1(x, z), \psi_2(y, z)\rangle| = |\phi_1(x, z)^T \Sigma_1(x)^{1/2}\Sigma_2(y)^{1/2}\phi_2(y, z)| \le \|\phi_1(x, z)\|_2 \|\phi_2(y, z)\|_2 \sqrt{\operatorname{Tr}(\Sigma_1(x)\Sigma_2(y))}.$$
Dividing by $\sqrt{c\, n(n-1)\operatorname{Tr}(\Sigma_1(x)\Sigma_2(y))}$, taking $\mathbb{E}_{x, y}$ at $z = -x-y$, applying Cauchy–Schwarz, and using that $(x, -x-y)$ and $(y, -x-y)$ are each uniform on $\mathbb{Z}_M^2$ yields $\frac{1}{\sqrt{c n(n-1)}}\sqrt{\mathbb{E}_x[\operatorname{Tr} P_1(x)]}\sqrt{\mathbb{E}_y[\operatorname{Tr} P_2(y)]} \le \frac{m}{\sqrt{c n(n-1)}}$. $\blacksquare$

*Anti-symmetric cancellation check.* Exact anti-symmetry $C_{r,r'}+C_{r',r} \equiv 0$ annihilates the diagonal signal $S(z, z) \equiv 0$; near-antisymmetric perturbations $\psi_1 = (u(z), \epsilon a(x, z))$, $\psi_2 = (-\epsilon b(y, z), u(z))$ cancel $\epsilon$ from numerator and denominator and reduce directly to Theorem 2A. By Markov's inequality, constant recall at $\operatorname{SNR} \ge \tau$ requires $m = \Omega(\tau \sqrt{c}\, N)$ (and $\Omega(N\sqrt{\log N})$ to beat $N-1$ bystander workers).

---

## 4. Theorem 3: Sub-Sqrt PosFree Modular Convolution vs CRT List-Decoding Conservation

### Theorem 3A (Positive: Exact-$N$-Row Sub-Sqrt Modular Convolution on Maximal Sumsets)
For any distinct $X \in \mathbb{Z}_{N^4}^N$ (even maximal $|X+X| = \binom{N+1}{2}$) and any power-of-2 modulus $P = N \cdot B$ with $B = N^\alpha$ ($\alpha \in (0, 0.5)$), a position-free `PosFree.lean` model (`outputGrid R`) on exact $N$ rows computes the exact all-target modular convolution counts $c_P(-x_i) = |\{(j, k) : x_j + x_k \equiv -x_i \pmod P\}|$ in $m = O(B)$, $H = O(\log N)$, $D = O(\log N)$, $p = O(\log N)$, hence total cost $W = \widetilde{O}(N^\alpha) \ll N^{0.5}$.
*Construction.* (0) Compute exact sorted rank $r_i \in [0, N)$ via $O(\log M)$ binary-trie `RealHead` prefix-fraction heads. (1) Assign row $r$ the $B$ residue slots $[rB, (r+1)B)$. (2) Execute $\log_2 N$ inter-row DIF Butterfly NTT layers over $\mathbb{F}_q$ ($q = kP + 1 > N^2$): in stage $s$, row $r$ fetches its single partner row $r \oplus (N/2^{s+1})$ via 1 parabolic-Voronoi `RealHead` of width $B$. (3) Intra-row length-$B$ NTT, pointwise squaring, and inverse length-$B$ NTT run locally inside `act`, followed by $\log_2 N$ inter-row DIT inverse NTT layers and 1 final Voronoi lookup for slot $(-x_i \bmod P) // B$. Verified to 100% exactness in `verify_b11.py` Test 3.

### Theorem 3B (Universal CRT List-Decoding / Multi-Prime Bloom Conservation Law)
To filter out the $K_\ell \approx N^2 / p_\ell$ false pairs per target in $S_\ell(t_i \bmod p_\ell)$ across $L$ moduli $p_1, \dots, p_L \approx p$ using per-bucket membership sketches / Bloom filters / list-decoders of false-positive rate $1 - \delta$ (requiring $L = \Omega(\delta^{-1}\log N)$ independent moduli for joint false-positive rate $o(1/N)$):
1. Distributed full-$p$ convolution across $L$ moduli requires width $W_{\text{conv}} = \Omega(L \cdot p/N) = \Omega(\frac{p}{\delta N}\log N)$.
2. By the Carter–Floyd–Gill–Markowsky–Wegman (1978) set-membership lower bound ($\ge K_\ell \log_2(1/(1-\delta)) = \Omega(\delta K_\ell)$ bits per queried bucket per modulus), storing membership across $L$ moduli requires $W_{\text{mem}} = \Omega(L \cdot \delta \cdot N^2 / p) = \Omega(\frac{N^2}{p}\log N)$.
3. Hence, for **every** choice of $p$ and $\delta \in (0, 1)$,
   $$\max(W_{\text{conv}}, W_{\text{mem}}) \ge \sqrt{W_{\text{conv}} W_{\text{mem}}} = \Omega\!\left(\sqrt{\frac{N}{\delta}}\log N\right) = \Omega(\sqrt{N}\log N).$$

---

## 5. Theorem 4: 2-Server PIR / Matching Vectors & Dinur–Golovnev (2025/2026) Audit

1. **Theorem 4A (Homomorphic Matching-Vector Collapse)**: Attempting to compute Dvir–Gopi / Efremenko 2-server PIR server replies $\sum_{x, y \in X} \gamma^{\langle u(x+y), q\rangle}$ in Layer 1 by making $u : \mathbb{Z}_M \to \mathbb{Z}_m^d$ a group homomorphism ($u(x+y) = u(x)+u(y)$) forces $\operatorname{im}(u) = \langle u(1)\rangle$ of order $\le m$, so $|\ker(\langle u(\cdot), v\rangle)| \ge M/m$ for every $v \in \mathbb{Z}_m^d$, destroying the MV zero-isolation property. Conversely, non-homomorphic $\mathbb{Z}_6^d$ MV families produce near-full-rank 2-way matrices $A_{x,y} = \omega^{\langle u(x+y), q\rangle}$ (`verify_b11.py` Test 4: rank $35/36$ over $\mathbb{F}_7$), blocking Layer-1 factorization.
2. **Theorem 4B (Static 2-Server / 3SUM-Indexing Exponent Audit)**: Any 2-server PIR / 2-query batch code on $N$ cells of $b$ bits is strictly subsumed by `probes.md` ($b = \Omega(\sqrt{N})$). Compiling static 3SUM-Indexing with total space $S = Nm$ ($m = N^a$) and query probes $T$ into `PosFree.lean` ($W \ge mT$) yields:
   - Fiat–Naor / Kopelowitz–Porat / GGHPV (2020) ($TS^3 = \tilde{O}(N^6)$): $T = N^{3-3a} \implies W \ge N^{3-2a} \ge N^{1.0}$.
   - **Dinur–Golovnev (`arXiv:2512.04258`, Dec 2025 / Apr 2026)** ($TS = \tilde{O}(N^{2.5})$): $T = N^{1.5-a} \implies W \ge mT = N^{1.5}$ across the entire range $0 \le a \le 1$.

---

## 6. Theorem 5: Behrend-RS Induced Matchings & Exact $\frac{4}{3}r$ Additive $\mathbb{F}_2$-Share Code Barrier

### Theorem 5A (Behrend-RS Induced Matchings vs Linear Match3)
For a Behrend 3-AP-free set $B \subset [m]$ ($|B| = m \cdot 2^{-O(\sqrt{\log m})}$), the tripartite graph $U = [m], V = [2m], W = [3m]$ with $E_{UV} = \{(u, v) : v - u \in B\}$ decomposes into $3m$ edge-disjoint **induced matchings** $M_w = \{(w-2b, w-b) : b \in B\}$ of size $N^{1-o(1)}$ (verified exhaustively in Test 5 for $m=125, |B|=6$, $0$ cross-edges). However, embedding $u + w - 2v = 0$ purely linearly into Match3 admits all $v - u \notin B$ cross-edges ($23438$ linear triples vs $750$ RS triples at $m=125$), while restricting $U = V = B, W = -2B$ collapses to the $|B|$ trivial diagonal triples; isolating dense RS matchings inside Match3 requires quadratic/Behrend filtering (`sprint/B9`).

### Theorem 5B (Unbounded-Cancellation Additive $\mathbb{F}_2$-Share Codes: EQ-Batch Separation & Exact $\frac{4}{3}r$ Barrier for AND-Batch)
1. *(EQ-Batch evasion)*: On `late-queries.md`'s EQ-Batch, unbounded cancellation ($C=N$) evades `late-queries.md`'s $C^3$ bound: $b=1$-bit $\mathbb{F}_2$-XOR, $b=1$-bit non-monotone 1-head `RealHead` ($|\mu|>1/2$), and 2-head parabolic-Voronoi `PosFree.lean` ($m=6, H=2, D=1$) all achieve zero error (Test 5).
2. *(Exact $\frac{4}{3}r$ Super-Entropy Barrier for 2-Sketch Additive $\mathbb{F}_2$-Share Codes of AND-Batch)*: Embed AND-Batch $C_{i,j} = A_i B_j$ ($A, B \in \mathbb{F}_2^r$, $r = \lfloor N/4\rfloor$) into Match3 mod $N^4$ via $a_i = 2h + i + h(1-A_i)$, $b_j = 8h + rj + h(1-B_j)$, $q_{ij} = -10h - i - rj$. Suppose two arbitrary dictionaries $\mathcal{D}_1, \mathcal{D}_2 \subset \mathbb{F}_2^{r \times r}$ of size $|\mathcal{D}_1|, |\mathcal{D}_2| \le D$ cover a $\gamma$-fraction of all nonzero rank-1 matrices $\mathcal{R}_1 = \{A B^T : A, B \in \mathbb{F}_2^r \setminus \{0\}\}$ via exact XOR ($\mathcal{D}_1 + \mathcal{D}_2$ covers $\gamma(2^r-1)^2$ elements of $\mathcal{R}_1$). Then:
   $$D \ge c^*(\gamma) \cdot 2^{\frac{4}{3}r}, \qquad \text{for } \gamma = 1:\; c^* = 0.422158 \implies \log_2 D \ge \frac{4}{3}r - 1.25$$
   (strictly beating the trivial $r$-bit entropy floor by $+\frac{1}{3}r$, vs the block-split upper bound $\frac{3}{2}r$).

*Proof.* Fix one representation $(M_1(R), M_2(R)) \in \mathcal{D}_1 \times \mathcal{D}_2$ per covered $R \in \mathcal{R}_1$, forming a bipartite graph $\mathcal{E}$ with $E = \gamma(2^r-1)^2$ edges. Counting ordered wedges $(M_1, M_2, M_1')$ ($M_1 \ne M_1'$) by Cauchy–Schwarz gives $W = \sum_{M_2} \deg(M_2)(\deg(M_2)-1) \ge E^2/D - E$. Since $M_1 + M_1' = R_1 + R_2$ has $\mathbb{F}_2$-rank $\rho \in \{1, 2\}$:
- **Rank $\rho = 2$**: Any rank-2 matrix $T \in \mathbb{F}_2^{r \times r}$ reduces via invertible row/col basis change to $\mathrm{diag}(I_2, 0)$, whose rank-1 decompositions $R_1 + R_2 = T$ live in the top-left $2\times 2$ block and satisfy $\det(I_2 + uv^T) = 1 + v^Tu = 0 \pmod 2$, giving **exact count $6$** ordered pairs $(R_1, R_2)$ per $T$ (verified exhaustively in Test 5). Thus $W_2 \le 6D^2$.
- **Rank $\rho = 1$**: $A B^T + A' B'^T$ has rank $1$ iff $A = A'$ or $B = B'$. Let $C(M_2, B) = |\{A : (M_2 + AB^T, M_2) \in \mathcal{E}\}|$ and $R(M_2, A) = |\{B : (M_2 + AB^T, M_2) \in \mathcal{E}\}|$. For each $B \ne 0$, pick $M_2^*(B) \in \arg\max_{M_2} C(M_2, B)$ and let $U_B = \{M_1 \in \mathcal{D}_1 : (M_1, M_2^*(B)) \in \mathcal{E},\; M_1 + M_2^*(B) = AB^T\}$. If $M_1 \ne \tilde{M}_1 \in U_B \cap U_{B'}$, then $(A_1 + \tilde{A}_1)B^T = M_1 + \tilde{M}_1 = (A_2 + \tilde{A}_2)B'^T \ne 0 \implies B = B'$; hence $|U_B \cap U_{B'}| \le 1$ for all $B \ne B'$. By Corrádi's inequality on $S = \sum_B |U_B|$ inside $\mathcal{D}_1$, $S^2/D - S \le \sum_{B \ne B'} |U_B \cap U_{B'}| < 2^{2r} \implies S \le D + 2^r\sqrt{D}$. Since $\sum_{M_2} C(M_2, B) \le 2^r - 1$, $\sum_{M_2, B} C(M_2, B)^2 \le 2^r S \le 2^r D + 2^{2r}\sqrt{D}$, and symmetrically for $R(M_2, A)$.
Combining gives $\frac{E^2}{D} - E \le 2(2^r D + 2^{2r}\sqrt{D}) + 6D^2$. At $\gamma = 1$, $D = c \cdot 2^{\frac{4}{3}r}$ yields $6c^3 + 2c^{3/2} - 1 \ge 0 \implies c \ge 0.422158$. $\blacksquare$

---

## 7. Literature Mapping & Honest Gaps

- **Literature**: Carter–Floyd–Gill–Markowsky–Wegman (1978, Bloom/set-membership lower bound); Behrend (1946) & Ruzsa–Szemerédi (1978); Grolmusz (2000), Efremenko (2009), Dvir–Gopi (2016) on Matching Vector 2-server PIR; Kopelowitz–Porat (2019), Golovnev–Guo–Horel–Park–Vaikuntanathan (STOC 2020), Chung–Larsen (2022), and **Dinur–Golovnev (`arXiv:2512.04258`, Dec 2025 / Apr 2026)** on 3SUM-Indexing ($TS = \tilde{O}(N^{2.5})$); Akmal–Chen–Jin–Raj–Williams (ITCS 2022) on $\tilde{O}(N)$ MA proofs for 3SUM.
- **Honest Open Gaps**:
  1. **Unrestricted 2-layer Boolean Match3 with general $\exists w : P(z_i, z_w)=1$**: Theorem 1 rules out exact/approximate pair-membership $P(z_i, z_j) = \mathbf{1}[-(x_i+x_j)\in X]$, and Theorems 2A–2B rule out additive-share differencing and non-anti-canceling bilinear softmax logits, but an arbitrary nonlinear `act` combining two 1-layer states $(z_i, z_w)$ for Boolean existence (without verifying all $k^2$ pairs) remains open—as does ruling out arbitrary $G = N$ unbounded-cancellation $\mathbb{F}_2$-share codes below $b = O(\sqrt{N})$.
  2. **$r \ge 3$ Static Probes**: `probes.md` only forces $b = \Omega(N^{1/3})$ for $r = 3$ probes, leaving an open gap between `probes.md` ($N^{4/3}$ total bits) and 3SUM-Indexing upper bounds ($N^{2.5}$).

## 8. Independent Verification Artifacts

- [`sprint/B11/verify_b11.py`](verify_b11.py): Zero-dependency Python 3 verification suite testing Theorems 1–5 (exact $k \times k$ bipartite clique, Z-channel MI, exact saturating discrete/$L_2$ signal-noise coupling, Monte Carlo whitened bilinear SNR, faithful `RealHead` binary-trie rank sort + distributed Butterfly NTT mod $P$ on maximal sumsets, multi-prime Bloom saturation, homomorphic MV collapse & $\mathbb{F}_7$ MV kernel rank, Behrend-RS induced matchings, exact $\mathbb{F}_2$ rank-2 decomposition count $= 6$, $c^* = 0.422158$, and $b=1$ / 2-head Voronoi EQ-Batch).
- [`sprint/B11/tests.txt`](tests.txt): Full execution log (`ALL SPRINT B11 VERIFICATION AND ADVERSARIAL TESTS PASSED.`).
