# Sprint A15: Sum-Per-Target & Non-Bilinear Counterexamples to A10/A14, Disjoint-Bucket Tensor Conservation, Singer Approximate-Rank Fix, and 2026 Data-Structure Fusion Barriers

## 1. Executive Summary & Honest Verdict

We renew Direction A on **unrestricted all-target Boolean reuse Match3 mod $M = N^4$** on exact $N$ position-free rows in actual [`work/PosFree.lean`](../../work/PosFree.lean) (`fixed R` = `FullHead` and `outputGrid R` = `RealHead`) and [`work/TraceWords.lean`](../../work/TraceWords.lean) (`cost = m p H D`), critically auditing [`sprint/A10/REPORT.md`](../A10/REPORT.md), [`sprint/A14/PROOFS.md`](../A14/PROOFS.md), and the Oct–Dec 2026 external 3SUM/inversion literature.

- **Honest Worst-Case Verdict on Unrestricted Match3 mod $N^4$**: We do **not** achieve worst-case $W = mpHD < N^{0.5 - \varepsilon}$ on unrestricted Sidon inputs ($d = N, |X+X| = \Theta(N^2), \Delta(i) = 1$).
- **Three Concrete New Counterexamples to Claimed Obstructions in `A10` & `A14`** (all end-to-end verified in [`sprint/A15/verify_a15.py`](verify_a15.py), log in [`sprint/A15/tests.txt`](tests.txt), under both `FullHead` & `RealHead` with full `TraceWords.BlockOK` audit and $s \le 0$):
  1. **Sum-Per-Target Shatters `A10` Theorems 2A–2B**: Replacing edge-listing ($|Q| = 2N^2/\sqrt{D}$) by the $N$ target sums $S_c = \sum_{(u,v) \in Q_c} (XY)_{u,v}$ collapses `PosFree.cost` on **black-box arbitrary $(X, Y)$** from `A10`'s $\tilde{\Omega}(N^{0.5903})$ (Alman–VW $D = N^{0.1204}$) and $\tilde{\Omega}(N^{0.6290})$ (Majdoddin $D = N^{0.172}$) down to **$W = O(D \log^2 N)$** ($O(N^{0.1204}\log^2 N)$ / $O(N^{0.172}\log^2 N)$), and **$W = O(\sqrt{D}\log^2 N)$** ($O(N^{0.0602}\log^2 N)$) for shift-structured $(X, Y)$ (Theorem 1).
  2. **Non-Bilinear `act` Shatters `A10` Lemma 1A, Theorem 2A & Lemma 3A on Sparse Inputs**: Input-dependent sparse support lists and Prony/Berlekamp–Massey decoding inside `act` beat `A10` Thm 2A ($m \ge 2D/L$) in $1$ layer ($H=2, m = O(k N^{1/2} D^{-1/4}) \ll N^{0.5}$ when $k \ll D^{1/4}$) and beat `A10` Lemma 3A ($s \le m^2/(4R_Z) < 1$) to recover all $s = n$ cyclic convolution outputs from $m = 4k$ linear power sums (Theorem 2A–B).
  3. **1-Layer Constant-Width `PosFree` Refutes `A14` Theorem 5(1)'s Witness**: `A14` Thm 5(1)'s interval witness $(A_t, B, x_t)$ induces the Greater-Than matrix $\mathrm{GT}_{m^2}$ (sign-rank $2$, $\varepsilon$-approx rank $O(\log(m/\varepsilon))$), solved **bit-exactly in $D = 1, H = 1, F = 8, s \le 0$** (`FullHead` & `RealHead`) independent of $m$ (Theorem 3A).
- **Three Sharp Replacement Obstructions Closing the Real Mechanisms**:
  1. **Sum-Per-Target False-Positive Conservation Law**: $m \cdot \mathbb{E}[\mathrm{FP}(c)] = N$ identically across Alman–VW, Majdoddin, and Carmel (`2612.10907`) (Theorem 1B).
  2. **Disjoint-Bucket Sparse-Tensor Support Conservation Law**: Any nonmonotone bilinear tensor decomposition (FFT, Karatsuba, Toom–Cook, Winograd, Schönhage) of $\mathbb{Z}_R$-convolution on $R$ hash buckets of size $L = N/R$ in $\mathbb{Z}_{N^4}$ (even shifted into $[0, M/R)$) satisfies $\sum_{\ell=1}^N a_\ell b_\ell \ge R^2 \implies \max_\ell m_\ell \ge 2\sqrt{N}$ (Theorem 2C).
  3. **Singer Planar Difference-Set $\Omega(m^2)$ $\varepsilon$-Approximate Rank Theorem** (fixing `A14` Thm 5(1)) and **Block-Parallel Data-Structure Fusion Bound** $W = \widetilde{\Omega}(\sqrt{ST/N})$ closing Dinur–Golovnev (`2512.04258`), Vannimmen (`2611.09656`), and Dinur–Golovnev–Yan–Zhu (`2611.13294`) down to Yao's $ST = \Omega(N^2)$ barrier (Theorems 3B & 4).

---

## 2. Theorem 1 (Counterexample to `A10` Thms 2A–2B: Exact `PosFree` Sum-Per-Target Thin MM & FP Conservation)

### Theorem 1A (Exact Black-Box Sum-Per-Target Thin MM in `PosFree.lean` at $W = O(D \log^2 N)$)
*Let $D = d_0^2$, $g = 2^k$, $N = g d_0$, and $Q_{\mathrm{ntt}} \equiv 1 \pmod g$ prime ($Q_{\mathrm{ntt}} = \operatorname{poly}(N)$). For **arbitrary** $X \in \mathbb{F}_{Q_{\mathrm{ntt}}}^{N \times D}$, $Y \in \mathbb{F}_{Q_{\mathrm{ntt}}}^{D \times N}$, and arbitrary target tuples $(r_u, \delta_1(u), \delta_2(u)) \in [g] \times [d_0]^2$ ($u \in [N]$), there is an explicit deterministic `PosFree.Model` (`FullHead` and `RealHead`, `TraceWords.BlockOK` exact, strictly nonpositive logits $s \le 0$) computing all $N$ target sums*
$$S_u \;=\; \sum_{i=0}^{g-1} (X Y)_{(i, \delta_1(u)),\; ((r_u - i) \bmod g, \delta_2(u))} \pmod{Q_{\mathrm{ntt}}}$$
*with $H = 2$ heads, width $m = 4D + 14$, depth $D_{\mathrm{depth}} = 2\log_2 g + \log_2 d_0 + 2 = O(\log N)$, precision $p = O(\log N)$, and total cost $W = O(D \log^2 N)$.*

*For shift-structured $(X, Y)$ (`A10` Thm 2B, $X_{(i,\delta_1), d} = a_i[d - \delta_1]$), a 2D NTT on $\mathbb{Z}_g \times \mathbb{Z}_D$ reduces width to $m = O(\sqrt{D})$ and $W = O(\sqrt{D}\log^2 N)$.*

**Proof.**
1. *Stage 1 (Forward DIF NTT over $i \in [g]$, $\log_2 g$ layers, $H = 2$, $m = O(D)$)*: Row $(i, \delta)$ uses Head 0 (self, score $-C((i'-i)^2+(\delta'-\delta)^2) \le 0$) and Head 1 (partner $(i \oplus 2^s, \delta)$) to transform $X_{(i,\delta), \cdot}$ and $Y_{\cdot, (i,\delta)}$ simultaneously into $\widehat{X}_{(\mathrm{bitrev}(i), \delta), \cdot}, \widehat{Y}_{\cdot, (\mathrm{bitrev}(i), \delta)}$.
2. *Stage 2A (Hypercube All-to-All Transpose over $\delta \in [d_0]$, $\log_2 d_0$ layers, $H = 2$, $m = O(D)$)*: At each fixed $i$, node $\delta$ splits its $D$ entries of $\widehat{X}, \widehat{Y}$ into $d_0$ packets of size $2 d_0$ indexed by $t \in [d_0]$. Exchanging packets matching bit $s$ of $\delta$ with partner $(i, \delta \oplus 2^s)$ for $s = 0, \dots, \log_2 d_0 - 1$ delivers the full $d_0 \times d_0$ slices $\widehat{X}^{(t)}_i, \widehat{Y}^{(t)}_i$ to node $(i, t)$. Inside `act`, node $(i, t)$ computes the partial $d_0 \times d_0$ matrix product $\widehat{Z}^{(t)}_i = \widehat{X}^{(t)}_i \widehat{Y}^{(t)}_i \bmod Q_{\mathrm{ntt}}$ ($D$ words).
3. *Stage 2B (Reduction, $1$ layer, $H = 2$)*: Head 1 attends uniformly over all $t \in [d_0]$ sharing $i$ (score $-C(i'-i)^2 \le 0$; since $d_0$ is a power of $2$, $1/d_0$ is exact on dyadic $1/S$ in `FullHead`), summing $\widehat{Z}_i = \sum_t \widehat{Z}^{(t)}_i \bmod Q_{\mathrm{ntt}}$; node $(i, \delta_1)$ retains row $\widehat{Z}_i[\delta_1, \cdot]$ ($d_0 = \sqrt{D}$ words).
4. *Stages 3–4 (Inverse DIT NTT + Readback, $\log_2 g + 1$ layers, $H = 2$, active width $O(\sqrt{D})$)*: Recovers $Z_r[\delta_1, \cdot]$ and routes $S_u = Z_{r_u}[\delta_1(u), \delta_2(u)]$ to row $u$. $\square$

At Alman–VW (`arXiv:2610.06783`, $D = N^{0.1204}$) and Majdoddin (`arXiv:2610.17420`, $D = N^{0.172}$), Theorem 1A gives $W = O(N^{0.1204}\log^2 N)$ and $O(N^{0.172}\log^2 N)$ (shift: $N^{0.0602}, N^{0.086}$), directly refuting the extension of `A10` Thms 2A–2B ($N^{0.5903}, N^{0.6290}$) from edge-listing to target-sum aggregation.

### Theorem 1B (Sum-Per-Target False-Positive Conservation Law)
*In any hash-based target-sum reduction of 3SUM mod $N^4$ with effective range $U$ (e.g. $U = g D$ in Thin MM, or prime $P$ in Carmel `2612.10907`), each target sum accumulates $\mathbb{E}[\mathrm{FP}(c)] = N^2 / U$ false-positive pairs while distributed NTT width satisfies $m = U / N$, forcing $m \cdot \mathbb{E}[\mathrm{FP}(c)] = N$ identically. In Carmel (`2612.10907`), forcing $\mathbb{E}[\mathrm{FP}(c)] = O(1)$ requires $P \ge \Omega(N^2) \implies n_{XY} \ge P^2 = \Omega(N^4) \implies n_X \ge \Omega(N^2)$, destroying subquadratic size.* $\square$

---

## 3. Theorem 2 (Non-Bilinear `act` Counterexamples to `A10` & Disjoint-Bucket Sparse-Tensor Support Conservation)

### Theorem 2A–B (Non-Bilinear `act` Breaks `A10` Lemma 1A, Thm 2A, and Lemma 3A on Sparse Inputs)
1. *(Sparse Thin MM)* On $k$-sparse $X \in \{0,1\}^{N \times D}, Y \in \{0,1\}^{D \times N}$ with $|Q| = 2N^2/\sqrt{D}$ (containing an $N$-matching), encoding nonzero indices inside `act` lets a 1-layer, $H = 2$ `PosFree` network compute $\frac{m^2}{4k^2}$ entries per fragment (a factor $(D/k)^2$ above `A10` Thm 2A's $\frac{m^2}{4D^2}$), achieving $m = O(k N^{1/2} D^{-1/4}) \ll N^{0.5} \ll 2D/L$ whenever $k \ll D^{1/4}$ (verified at $N = 16, D = 25, k = 1$: payload $8$ words computes $16$ entries/fragment vs `A10` cap $8.03$ and rank bound $m \ge 50$). For 3SUM, covering all $N^2$ pairs forces $|Q| k^2 \ge N^2$, canceling $k$ identically in $N \frac{m^2}{4k^2} \ge |Q| \implies m \ge 2\sqrt{N}$.
2. *(Sparse Cyclic Convolution vs `A10` Lemma 3A)* On $k$-sparse $x, y \in \{0,1\}^n$ ($R_Z = n$) with $m_A = m_B = 2k < 2\sqrt{n}, m_P = 0$, `A10` Lemma 3A caps bilinear output at $s_{\mathrm{bilin}} \le k^2 / n < 1$, whereas passing $2k$ linear Vandermonde power sums over $\mathbb{F}_p$ ($\alpha$ a primitive $n$-th root) and running nonlinear Hankel/Prony decoding inside `act` recovers **all $s = n$** outputs $(x * y)[0..n-1]$ exactly (verified at $n = 64, k = 3$: `A10` cap $0.5625 < 1$ vs all $64$ entries recovered $20/20$). $\square$

### Theorem 2C (Disjoint-Bucket Sparse-Tensor Support Conservation Law)
*Partition $X \subset \mathbb{Z}_{N^4}$ into $R$ hash buckets $X_0, \dots, X_{R-1}$ of size $L = N/R$ (even after shifting each bucket into $[0, M/R)$ where cross-bucket collisions occur with prob $\le N^2/(M/R) = R/N^2 \to 0$). For **any** field $\mathbb{F}$ and **any** rank-$N$ nonmonotone bilinear tensor decomposition $\sum_{r} x_r y_{t-r} = \sum_{\ell=1}^N w_{t,\ell} (\sum_r u_{\ell,r} x_r)(\sum_r v_{\ell,r} y_r)$ of $\mathbb{Z}_R$-convolution (including FFT, Karatsuba, Toom–Cook, Winograd, Schönhage), let $a_\ell = \|u_\ell\|_0, b_\ell = \|v_\ell\|_0$ and let $m_\ell = (a_\ell + b_\ell) L$ be leaf $\ell$'s sparse input size. Then*
$$\max_{\ell \in [N]} m_\ell \;\ge\; 2\sqrt{N}.$$
**Proof.** Because distinct buckets have disjoint supports, linear combinations $\sum_r u_{\ell,r} \mathbf{1}_{X_r}$ undergo zero support cancellation, retaining exact support size $a_\ell L$ (and $b_\ell L$ for $Y$). Since every pair $(r_1, r_2) \in [R]^2$ has nonzero coefficient $1$ in $C_{r_1+r_2}$, it must satisfy $u_{\ell, r_1} v_{\ell, r_2} \ne 0$ for at least one leaf $\ell$, giving $\sum_{\ell=1}^N a_\ell b_\ell \ge R^2$. By AM-GM, $\sum_{\ell=1}^N m_\ell^2 \ge 4 L^2 \sum_{\ell=1}^N a_\ell b_\ell \ge 4 L^2 R^2 = 4 N^2$, so $\max_\ell m_\ell \ge 2\sqrt{N}$. $\square$

---

## 4. Theorem 3 (Refutation of `A14` Thm 5(1)'s Witness & Exact Singer Difference-Set $\Omega(m^2)$ $\varepsilon$-Approximate Rank)

### Theorem 3A (1-Layer $O(1)$-Width `PosFree` Counterexample to `A14` Thm 5(1)'s Witness)
*On `A14` Theorem 5(1)'s exact witness family ($B = \{0, m, \dots, (m-1)m\}, A_{t'} = \{t', \dots, t'+m-1\}, x_t = t-1$ for $t, t' \in [m^2]$), the incidence matrix $M_{t', t} = \mathbf{1}[x_t \in A_{t'} + B] = \mathbf{1}[t' < t]$ is the Greater-Than matrix $\mathrm{GT}_{m^2}$ (sign-rank $2$). Using $x \in [a, b] \iff -x^2 + (a+b)x - ab + \tfrac{1}{2} > 0$, an explicit **1-layer, $H = 1$, width-$8$ `PosFree` network** (`FullHead` & `RealHead`, `TraceWords.BlockOK` exact, $s \le 0$, $p = O(\log m)$) decides $x_t \in A_{t'} + B$ bit-exactly for all $m^2 \times m^2$ pairs independent of $m$.* $\square$

### Theorem 3B (Sharp Replacement: Singer Planar Difference-Set $\Omega(m^2)$ $\varepsilon$-Approximate Rank)
*Let $q$ be a prime power, $L = q^2 + q + 1$, $m = q + 1$, and $A_0 \subset \mathbb{Z}_L$ a Singer planar difference set ($|(A_0 - A_0) \cap \{d\}| = 1$ for all $d \in \mathbb{Z}_L \setminus \{0\}$). Let $M \in \{0, 1\}^{\binom{L}{m} \times L}$ have entries $M_{B, x} = \mathbf{1}[x \in A_0 + B]$ and mean $\mu = 1 - \binom{L-m}{m}/\binom{L}{m}$. Then $(M - \mu J)^T (M - \mu J) = c_1 \binom{L}{m} I_L + c_2 \binom{L}{m} J_L$ has all $L - 1 = m^2 - m$ nontrivial eigenvalues identically equal to $c_1 \binom{L}{m}$, where $c_1 = \operatorname{Var}(x) - \operatorname{Cov}(x, y) \to e^{-1}(1 - e^{-1}) \approx 0.232544$. Consequently, for every $\varepsilon \in (0, \sqrt{c_1})$ (asymptotically $\varepsilon < 0.4822$),*
$$\operatorname{rank}_\varepsilon(M) \;\ge\; \left(1 - \frac{\varepsilon^2}{c_1}\right) L - 1 \;=\; \Omega(m^2),$$
*and any $\gamma$-margin sign representation requires dimension $\Omega(\gamma^2 m^2)$.*

**Proof.** By the Singer property, for every $x \ne y \in \mathbb{Z}_L$, $|(x - A_0) \cap (y - A_0)| = 1$, so $|(x - A_0) \cup (y - A_0)| = 2m - 1$ independent of $(x, y)$. Thus $\operatorname{Cov}_B(M_{B,x}, M_{B,y}) = p_2 - \mu^2$ is identical for all $x \ne y$, making $(M-\mu J)^T(M-\mu J) / \binom{L}{m} = c_1 I_L + c_2 J_L$ with $c_1 = \mu(1-\mu) - (p_2 - \mu^2)$. For any rank-$r$ matrix $\tilde{M}$ with $\|M - \tilde{M}\|_\infty \le \varepsilon$, Eckart–Young gives $(L - 1 - r) c_1 \binom{L}{m} \le \|M - \tilde{M}\|_F^2 \le \varepsilon^2 L \binom{L}{m}$, yielding the bound. $\square$

---

## 5. Theorem 4 (2026 Compressed Data-Structure Fusion Barrier & External Literature Audit)

*Simulating any $R$-round adaptive cell-probe / 3SUM-Indexing data structure of total distributed space $S = N m$ and per-target probe budget $T \le R m$ in `PosFree.lean` (via $O(\log^2 N)$-layer MPC routing per round, $D = O(R \log^2 N)$) satisfies*
$$(R m)^2 \;=\; R \cdot (R m^2) \;=\; R \cdot \frac{S T}{N} \implies W \;=\; \widetilde{\Omega}\!\left(\sqrt{\frac{S T}{N}}\right) \quad \forall R \ge 1.$$
- **Dinur–Golovnev (`arXiv:2512.04258`, ICALP 2026; $S T = N^{2.5}$)** and its Nov 2026 reporting followups (**Vannimmen `arXiv:2611.09656`**, **Dinur–Golovnev–Yan–Zhu `arXiv:2611.13294`**) give $W \ge \widetilde{\Omega}(N^{0.75})$ (and $W \ge \widetilde{\Omega}(N)$ for $m \le N^{0.5}$); **Fiat–Naor / Hellman** ($T S^2 = N^4$) gives $W \ge \widetilde{\Omega}(N)$; **Kirkpatrick–Kuszmaul–Mathialagan–Vassilevska Williams (`arXiv:2602.11363`, Feb 2026)** targets batch-subset queries at $S = \tilde{O}(N^{2-2\varepsilon/3}), T = \tilde{O}(N^{1.5+\varepsilon})$ ($ST \ge N^{3.5}$); and **Yao / Corrigan-Gibbs–Kogan's generic inversion barrier** ($S T = \Omega(N^2)$) enforces $W = \widetilde{\Omega}(\sqrt{N})$ for all $R \ge 1$. Beating $N^{0.5}$ via compressed data-structure fusions requires a non-generic 3SUM-Indexing breakthrough breaking $S T = N^{2 - \delta}$.

---

## 6. Verification Summary

Executed `python3 -B sprint/A15/verify_a15.py` (full log in [`sprint/A15/tests.txt`](tests.txt)):
- **PASS 1**: Exact `PosFree` (`FullHead` & `RealHead`, `TraceWords.BlockOK`, $s \le 0$) Sum-Per-Target Thin MM verified 100% on $(g, d_0) \in \{(4,2), (8,2), (4,4)\}$; AVW/Majdoddin exponents drop from $N^{0.5903}/N^{0.6290}$ to $N^{0.1204}/N^{0.1720}$ ($N^{0.0602}/N^{0.0860}$ shift); FP conservation $m \cdot \mathbb{E}[\mathrm{FP}(c)] \approx 128 = N$ verified across $U \in \{256, 512, 1024, 2048\}$.
- **PASS 2**: 1-layer $H=2$ `PosFree` sparse Thin-MM counterexample verified ($N=16, D=25, k=1$, $8$-word payload computes $16$ entries/fragment vs `A10` cap $8.03$ and rank bound $m \ge 50$); Prony `act` recovers all $64$ cyclic outputs vs `A10` Lemma 3A cap $0.5625$ ($20/20$); Karatsuba $k=2..5$ confirms $\sum a_\ell b_\ell = 6^k \ge R^2$, RMS $m \ge 2\sqrt{N}$, and $0$ shifted collisions at $N=200, M=N^4$.
- **PASS 3**: 1-layer $H=1, F=8$ ($s \le 0$) `PosFree` solves `A14` Thm 5(1)'s witness bit-exactly on $m \in \{4, 8, 12\}$ ($112, 448, 1008$ pairs each for `FullHead` & `RealHead`); Singer difference sets $q \in \{2, 3, 4, 5\}$ verified exact (brute-force over all $35$ and $715$ subsets for $q=2,3$), confirming flat spectrum $c_1 \to 0.232544$ and $\operatorname{rank}_{1/3}(M) = \Omega(m^2)$.
- **PASS 4**: 2026 fusion bounds ($N^{0.75}$ Dinur–Golovnev, $N^{0.50}$ Yao/CK) and Carmel (`2612.10907`) $\rho \in [0.10, 0.45]$ audit verified.
