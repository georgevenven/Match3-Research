# Dissociated-Generator Freezing: Direct-Product Subcubes, Adaptive Layer-2 Lower Bounds, and Sharp Obstacles

**Track A (Freeze).** Two-layer position-free attention ([work/PosFree.lean](../../../work/PosFree.lean)), focusing on `PosFree.fixed` ([work/FullHead.lean](../../../work/FullHead.lean)) with exact-real credentials for `PosFree.outputGrid` ([work/RealHead.lean](../../../work/RealHead.lean)). Boolean all-output Match3 modulo $M = N^4$ with $N$ rows, arbitrary learned embeddings, arbitrary local maps `act` and `read`, and precision $p = O(\log N)$.

---

## 0. Executive Verdict

* **No unconditional polynomial lower bound for unrestricted two-layer Match3 is obtained.** Five explicit barriers (Obstacles 1–5) pinpoint exactly why receiver freezing alone cannot rule out content-addressed rank-$t$ Layer 2 or rank-1 floor-escaping `PosFree.fixed` Layer 2.
* **Can we freeze selected first-layer public receivers simultaneously on a large direct product of free DISJ bits?**
  * **Naive single pair of dissociated lists: NO (Obstacle 1).** Reusing one pair of maximal dissociated generator lists $(G_A, G_B)$ of size $O(J\log N)$ fails on $v_z \equiv 1$ ($|G_A|=1$, while any compensator set $C_A$ freezing a $k$-cube needs $|\Sigma(C_A)|\ge k+1 \implies |C_A|\ge k$) and hits basepoint sign conflicts even on 1-bit toggles.
  * **Iterated disjoint-compensator packing: YES (Theorems 1–2).** Packing pairwise disjoint compensated circuits across Alice and Bob freezes $r$ public receivers **exactly** (all denominators and all denominator-dependent internal product floors of `PosFree.fixed`) across a genuine direct product $(\{0,1\}^{k_2} \times \{0,1\}^{k_2})^t$ of $t$ independent $\mathrm{DISJ}_{k_2}$ blocks, with zero cross-intersections on all compensator/unused slots:
    * Unconditional full dissociation: $k_2 \ge \left\lfloor \frac{\lfloor n/(2g_1+1)\rfloor}{2g_2+1}\right\rfloor = \Omega\!\left(\frac{n}{r^2 H_1^2 m_1 (p_1+\log N)^2}\right)$, where $g_{\max}(B,J) < 2J\log_2(4JB)$.
    * Sharp $s$-dissociation (when $n \ge C(c^2/\delta^2) r^2 H_1^2 m_1 N^{\delta/4}$ and $B_E, B_P \le N^c$): removes **both** $\log N$ factors to give $k_2 = \Omega\!\left(\frac{\delta^2 n}{c^2 r^2 H_1^2 m_1}\right)$. For 1-stage packing, random vectors in $[-B,B]^J$ match our $s$-dissociation rate up to a constant factor.
  * **Why subcube freezing strictly beats rectangle freezing & Pigeonhole for $r=t$ (Proposition 3).** Conditioning on $(D_A,D_B,P_A,P_B)$ yields a rectangle of density $2^{-O(t W_1)} \ll 2^{-\alpha t}$, which destroys Klauck's direct product and fails one-sided Pigeonhole ($2^{M+t-O(t W_1)} \ll 2^M$). Two-stage subcube freezing incurs **zero** entropy/correlation loss across all $t$ blocks.
* **New lower bound beyond `A4`, `Columns`, and `paired_cells` (Theorem 5 & Corollaries 5A–5B).**
  For **deterministic `PosFree.fixed` Layer 1** (bounded integer ticks $B_E, B_P \le 2^{p_1}$, arbitrary embeddings/scores/`act_1`) and **adaptive Layer 2** (even randomized, marginal $2/3$-correct per target) where on each input, given the $t$ target states $(Z_{T_0},\dots,Z_{T_{t-1}})$ and at most $R$ **L1-adaptive anchor rows** $(a_s, Z_{a_s})_{s=1}^R$, the realizable target answer vectors lie in a class of **VC-dimension $\le V$** (allowing **arbitrary unquantized thresholds** $\theta(Z_{T_i})$, **$p_2 = \infty$**, and **non-additive / nonlinear** global summaries such as LayerNorm, max-pooling, or MLP/Pfaffian decoders):
  $$60\, t^3\, H_1^2 m_1 \big(p_1 + \log_2(2N)\big)^2 > N, \qquad t = \max\big(10 V,\ 2 R(W_{\mathrm{st}} + \lceil\log_2 N\rceil) + 2\big)$$
  (explicit non-asymptotic constant for deterministic exact solvers; same exponent for randomized joint-$2/3$ and marginal-$2/3$ Layer 2 with $b=47$, and **zero** reliance on Klauck's direct product or planted-XOR). For unquantized rank-$r_2$ softmax + arbitrary degree-$\Delta$ L1-adaptive threshold ($R=0, p_2=\infty$), this yields $W \ge \widetilde\Omega((N/r_2^3)^{1/6})$; under `PosFree.outputGrid` Layer 1 with target basepoint margin $\eta$ and arbitrary score spread, 1-stage $\varepsilon$-DCFL sharpens this to $t^2 H_1(m_1+1)\log(2NV/\eta) = \Omega(N)$, i.e. $W \ge \widetilde\Omega((N/r_2^2)^{1/3})$ at $R=0, p_2=\infty$.
* **New sharp counterexample (Obstacle 4).** In `PosFree.outputGrid`, additive Layer-2 scores $s_2(z,z')=\alpha(z)+\beta(z')$ (target-linear rank $r_2=1$) force $W \ge \widetilde\Omega(N^{1/2})$ ([sprint/Columns/actual.md](../../Columns/actual.md) Eq. (2), [sprint/AB/A4/REPORT.md](../A4/REPORT.md) Cor. (b)). In **`PosFree.fixed`** (`FullHead.head`), we construct an explicit all-row Match3 solver with $H_1=H_2=3$, $m=O(1)$, $p=O(\log N)$, **frozen target Layer-1 states**, **exact target-linear rank $1$ on every Layer-2 head**, and **all data-row ticks $E_{i,j} \in \{0,1\}$**. The internal floor $\lfloor S e^{\alpha_i+\beta_j}\rfloor$ turns a rank-1 exponential matrix into a full-rank $t\times t$ upper-triangular suffix-sum matrix.

### Comparison with Existing Results

| Method / Paper | L1 Primitive | L1 Targets | L2 Precision $p_2$ | Non-Additive L2 / Adaptive Anchors | External Theorems Used | Best Exponent (e.g. $r_2=1$) |
|---|---|---|---|---|---|---|
| [A4/REPORT.md](../A4/REPORT.md) | `outputGrid` | Varying ($|\mathcal S_T|\le 2^{W_1}$) | Must be bounded | Rank-$r_2$ bilinear softmax only | Planted-XOR (12) | $W \ge \widetilde\Omega(N^{1/9})$ |
| [Columns/actual.md](../../Columns/actual.md) | `outputGrid` or `fixed` | Varying (simulated, $O(tW_1)$) | Must be bounded | $R$ additive sender columns | Klauck Thm 3 | $W \ge \widetilde\Omega(N^{1/2})$ |
| [paired_cells.md](../../paired_cells.md) | `outputGrid` **only** (fails `fixed`) | Varying (private target) | Arbitrary OR / bounded $C$ | Fails unbounded cancellation | Correlation + packing | $W \ge \widetilde\Omega(N^{1/2})$ (OR), $N^{1/3}$ ($C$) |
| **Freeze (Thm 5, `fixed`)** | **`fixed` (deterministic)** | **Frozen constant $Z_{T_i}^*$** | **$p_2 = \infty$ allowed** | **$R$ L1-adaptive anchors + arbitrary VC-$V$ / threshold** | **None (self-contained)** | **$W \ge \widetilde\Omega(N^{1/6})$ ($p_2=\infty$)** |
| **Freeze (Cor 5B, `outputGrid`+$\eta$)** | **`outputGrid` ($\eta$-margin, any spread)** | **Frozen constant $Z_{T_i}^*$** | **$p_2 = \infty$ allowed** | **Same ($R$ anchors + VC-$V$)** | **None (self-contained)** | **$W \ge \widetilde\Omega(N^{1/3})$ ($p_2=\infty$)** |

---

## 1. Model, Arithmetic Conventions, and Direct-Product Encoding

We follow [work/PosFree.lean](../../../work/PosFree.lean) verbatim: $N$ rows, modulus $M = N^4$, index reuse, arbitrary `embed : ℕ → Row F`, bilinear `score A h u v = ∑ a, project u (A.Q h a) * project v (A.K h a)`, linear sender values `project (X j) (A.V h o)`, `raw = ∑ h, coord`, no residual (`step = A.act (raw ...)`), and `read`.

* **`PosFree.fixed` (`FullHead.head`, [work/FullHead.lean](../../../work/FullHead.lean)).** On grid scale $S = R^{192} \in \mathbb Z_{>0}$ (with `Grid.q R x = ⌊x·S⌋ / S`), each head coordinate computes:
  $$E_{(i,h),j} = \lfloor S e^{s_{ihj}}\rfloor \in \mathbb Z_{\ge 0}, \qquad D_{ih} = \sum_{j=1}^N E_{(i,h),j}, \qquad A_{(i,h),j} = \left\lfloor \frac{S E_{(i,h),j}}{D_{ih}} \right\rfloor, \qquad P_{(i,h,o),j} = \lfloor A_{(i,h),j} v_{h,o,j}\rfloor,$$
  returning $\frac{1}{S}\sum_{j=1}^N P_{(i,h,o),j}$ (and $0$ when $D_{ih}=0$). As in [Columns/actual.md](../../Columns/actual.md) §5 and [direct-product.md](../../direct-product.md), we track explicit internal tick bounds $0 \le E_{(i,h),j} \le B_E$ and $|P_{(i,h,o),j}| \le B_P$ (in the log-precision regime, $B_E, B_P \le 2^{p_1} = N^{O(1)}$; stored alphabet size alone in `TraceWords.Fits` does not bound intermediate ticks without a magnitude bound).
* **`PosFree.outputGrid` (`RealHead.head`, [work/RealHead.lean](../../../work/RealHead.lean)).** Returns `q R ( (∑ e^{s_{ihj}} v_{h,o,j}) / (∑ e^{s_{ihj}}) )` (monotone quantization with at most $2^{p_1}$ cuts).
* **Direct-product Match3 restriction ([direct-product.md](../../direct-product.md), [Columns/actual.md](../../Columns/actual.md) §2).** For $N \ge 16$ and $t, n \ge 1$ with $P = tn$ and $2P + t \le N$, set $K = 4N^2$:
  $$A_z = (1\text{ if }x_z\text{ else }7)K + z,\quad B_z = (3\text{ if }y_z\text{ else }10)K + P\lfloor z/n\rfloor + P - 1 - z,\quad T_i = -4K - Pi - P + 1,$$
  with distinct pads $16K + j$, reduced mod $N^4$. All $N$ rows are distinct, no triple sum crosses $N^4$, and the zero-sum triples with reuse are **precisely** $\{A_z, B_z, T_{\lfloor z/n\rfloor}\}$ with $x_z = y_z = 1$. Thus the $t$ public targets $T_0,\dots,T_{t-1}$ compute $t$ independent $\mathrm{DISJ}_n$ instances.

---

## 2. Obstacle 1 — Why a Single Pair of Dissociated Generator Lists Fails

Let $U = \{0,\dots,P-1\}$ index $P$ coordinates with integer difference vectors $v_z \in [-B,B]^J$ (Alice) and $w_z \in [-B,B]^J$ (Bob). A set $G \subseteq U$ is **dissociated** for $v$ if all $2^{|G|}$ subset sums $\sum_{u\in S} v_u$ ($S \subseteq G$) are distinct (equivalently, no nonzero $\varepsilon \in \{-1,0,1\}^G$ satisfies $\sum \varepsilon_u v_u = 0$).

**Proposition 1 (Single-Generator-List Collision & Basepoint Obstruction).**
1. *Cardinality/collision barrier for simultaneous toggles:* Take $J = 1$ and $v_z = 1$ for all $z \in U$ (realized by uniform attention counting active Alice rows). Every maximal dissociated set $G_A$ has $|G_A| = 1$. For **any** disjoint free set $F$ of size $k$ and **any** compensator set $C_A$ (even allowing arbitrary nonlinear maps $g_A : \{0,1\}^F \to \{0,1\}^{C_A}$), keeping $\sum_{z\in F} b_z v_z + \sum_{u\in C_A} g_A(b)_u v_u$ constant over $\{0,1\}^F$ requires $|\Sigma(C_A)| \ge |\Sigma(F)| = k+1$, hence $|C_A| \ge k$. Thus a single dissociated list of size $O(J\log N)$ cannot freeze a direct product of $k > |G_A|$ bits.
2. *Basepoint sign conflict even for 1-bit toggles:* Even with $G_A = \{0,1\}$ ($v_0=1, v_1=2$), two remaining coordinates $z_1$ ($v_{z_1}=1$, requiring $v_{z_1} - v_0 = 0 \implies x_0^{(0)}=1$) and $z_2$ ($v_{z_2}=-1$, requiring $v_{z_2} + v_0 = 0 \implies x_0^{(0)}=0$) demand opposite basepoint bits at the same generator $u=0$, so they cannot even share a single basepoint.

Verified in T1 of [verify_freeze.py](verify_freeze.py).

---

## 3. Theorem 1 — Iterated Disjoint-Compensator Freezing Lemma (DCFL)

To obtain a **simultaneous direct product** $\{0,1\}^k \times \{0,1\}^k$ with zero cross-intersections, we pack **pairwise disjoint** compensated circuits instead of reusing one generator list.

**Theorem 1 (DCFL — Full Dissociation, $s$-Dissociation, and Tightness).**
Let $|U| = P$, $J \ge 1$, $B \ge 1$, and $v_u, w_u \in [-B, B]^J$ for $u \in U$.

**(a) Full-dissociation packing (unconditional).** Let $g_{\max} = g_{\max}(P,B,J)$ be the largest integer $g \le P$ with $2^g \le (gB+1)^J$. Then
$$g_{\max} \le \min\!\Big(\lfloor J\log_2(PB+1)\rfloor,\ \lfloor 2J\log_2(4JB)\rfloor\Big),$$
and there exist $k \ge \lfloor P / (2g_{\max} + 1) \rfloor$ free indices $F = \{z_1,\dots,z_k\} \subseteq U$ together with disjoint subsets $S_q^+, S_q^-, T_q^+, T_q^- \subseteq U$ such that all $5k$ sets $\{z_q\}, S_q^+, S_q^-, T_q^+, T_q^-$ are **pairwise disjoint** and for every $q \in \{1,\dots,k\}$:
$$v_{z_q} + \sum_{u\in S_q^+} v_u - \sum_{u\in S_q^-} v_u = 0, \qquad w_{z_q} + \sum_{u\in T_q^+} w_u - \sum_{u\in T_q^-} w_u = 0.$$
Define $\Phi_A : \{0,1\}^k \to \{0,1\}^U$ by $\Phi_A(b_A)_{z_q} = b_{A,q}$, $\Phi_A(b_A)_u = b_{A,q}$ on $S_q^+$, $\Phi_A(b_A)_u = 1 - b_{A,q}$ on $S_q^-$, and $0$ elsewhere; define $\Phi_B : \{0,1\}^k \to \{0,1\}^U$ analogously using $(T_q^+, T_q^-)$. Then on the entire $k$-dimensional product subcube $\{0,1\}^k \times \{0,1\}^k$:
1. $\sum_{u\in U} \Phi_A(b_A)_u v_u \equiv \sum_{q=1}^k \sum_{u\in S_q^-} v_u$ and $\sum_{u\in U} \Phi_B(b_B)_u w_u \equiv \sum_{q=1}^k \sum_{u\in T_q^-} w_u$ are **identically constant**;
2. $\Phi_A(b_A)_u \cdot \Phi_B(b_B)_u = 0$ identically for every $u \in U \setminus F$, while $\Phi_A(b_A)_{z_q} \Phi_B(b_B)_{z_q} = b_{A,q} b_{B,q}$.

**(b) Sharp $s$-dissociation packing (removes $\log N$ at polynomial $P$).** Call $G \subseteq U$ **$s$-subset-distinct** ($s \ge 1$) if all subsets $X \subseteq G$ with $|X| \le s$ have distinct sums $\sum_{u\in X} v_u$. Every $s$-subset-distinct set satisfies $|G| \le M(s,B,J) := \lfloor s(2sB+1)^{J/s}\rfloor$. Whenever $P \ge 2 M(s,B,J) + 1$, the same disjoint-circuit embedding exists with
$$k \ge \left\lceil \frac{P - 2M(s,B,J)}{4s - 1} \right\rceil.$$
In particular, if $B \le N^c$ ($c \ge 1, N \ge 3$) and $P \ge \frac{16(c+2)}{\delta} J N^{\delta/2}$ ($\delta \in (0,1]$), setting $s = \lceil \frac{2(c+2)}{\delta} J \rceil$ gives $2M \le P/2$ and
$$k \ge \frac{\delta P}{16(c+2) J}.$$

**(c) Matching tightness lower bound.** For $v_1,\dots,v_P \stackrel{\mathrm{iid}}{\sim} \mathrm{Unif}([-B,B]^J)$ and $w_0 = \lfloor \frac{J\log_2(2B+1)}{2\log_2(2eP)} \rfloor \ge 1$, with probability at least $1 - (2B+1)^{-J/2} > 1/2$ there is **no** nonzero $\varepsilon \in \{-1,0,1\}^P$ of Hamming weight $\le w_0$ with $\sum \varepsilon_u v_u = 0$. On every such instance, any disjoint-compensator packing must satisfy
$$k \le \frac{P}{2w_0 + 1} = O\!\left(\frac{P\log(2eP)}{J\log(2B+1)}\right).$$

*Proof.*
**(a)** For any dissociated $G$ and coordinate $j \in [J]$, set $P_j = \sum_{u\in G: v_{u,j}>0} v_{u,j}$ and $N_j = \sum_{u\in G: v_{u,j}<0}(-v_{u,j})$. Then $P_j + N_j = \sum_{u\in G}|v_{u,j}| \le |G|B$, and every subset sum lies in $\prod_{j=1}^J ([-N_j, P_j]\cap\mathbb Z)$ of size $\le (|G|B+1)^J$, giving $2^{|G|} \le (|G|B+1)^J$. Since $|G| \le P$, $|G| \le J\log_2(PB+1)$. Also let $x = 4JB \ge 4$ and $g_0 = 2J\log_2 x \ge 4J$. Since $\log_2 x \le x/2$ on $[4,\infty)$, $g_0 B + 1 = \frac{x}{2}\log_2 x + 1 \le \frac{x^2}{4}+1 < x^2$, so $h(g) := g - J\log_2(gB+1)$ satisfies $h(g_0) > 0$. For $g \ge g_0$, $h'(g) = 1 - \frac{JB}{(gB+1)\ln 2} > 1 - \frac{1}{4\ln 2} > 0$, hence $g_{\max} < g_0$.

Now iterate on $U_{\mathrm{rem}}$ (initially $U$): while $|U_{\mathrm{rem}}| \ge 2g_{\max}+1$, choose a maximal $v$-dissociated $G_A \subseteq U_{\mathrm{rem}}$ ($|G_A| \le g_{\max}$), then a maximal $w$-dissociated $G_B \subseteq U_{\mathrm{rem}}\setminus G_A$ ($|G_B| \le g_{\max}$). Pick any $z \in U_{\mathrm{rem}}\setminus(G_A\cup G_B)$. Since $G_A\cup\{z\}$ is not $v$-dissociated, two distinct subsets $X, Y \subseteq G_A\cup\{z\}$ share a sum; cancelling $X\cap Y$ leaves disjoint $X', Y'$ with equal sums. Dissociation of $G_A$ forces $z \in X'\cup Y'$; wlog $z\in X'$, giving $S^+ = X'\setminus\{z\}$ and $S^- = Y'$ in $G_A$. Repeat for Bob in $G_B$ to get $T^+, T^- \subseteq G_B$. Remove $\{z\}\cup S^+\cup S^-\cup T^+\cup T^-$ (at most $2g_{\max}+1$ elements). Stopping at $|U_{\mathrm{rem}}| \le 2g_{\max}$ yields $P - k(2g_{\max}+1) \le 2g_{\max}$, i.e. $k \ge \lfloor P/(2g_{\max}+1)\rfloor$. Invariance and zero cross-intersection follow directly from pairwise disjointness and $b_{A,q} v_{z_q} + b_{A,q}\sum_{S_q^+} v_u + (1-b_{A,q})\sum_{S_q^-} v_u = \sum_{S_q^-} v_u$.

**(b)** If $G$ is $s$-subset-distinct and $|G| \ge s$, then $(|G|/s)^s \le \binom{|G|}{s} \le (2sB+1)^J$, so $|G| \le s(2sB+1)^{J/s} = M(s,B,J)$ (also trivial when $|G|<s$). If $z \notin G$ breaks $s$-subset-distinctness, the cancelled subsets $X', Y'$ have $|X'|, |Y'| \le s$ and $z \in X'\cup Y'$, so $|S^+|+|S^-| \le 2s-1$. Each iteration removes at most $1 + 2(2s-1) = 4s-1$ elements while $|U_{\mathrm{rem}}| \ge 2M+1$, giving $k \ge \lceil (P-2M)/(4s-1)\rceil$. For $B \le N^c$ and $s \le P \le N$ ($N\ge 3$), $2sB+1 \le N^{c+2}$, so $s = \lceil \frac{2(c+2)}{\delta}J\rceil$ yields $(2sB+1)^{J/s} \le N^{\delta/2}$ and $2M \le 2s N^{\delta/2} \le P/2$.

**(c)** For any fixed nonzero $\varepsilon \in \{-1,0,1\}^P$ with $\varepsilon_{u^*}\neq 0$, conditioning on all $u \neq u^*$ forces $v_{u^*}$ to one value, probability $\le (2B+1)^{-J}$. Summing over weight $1 \le w \le w_0$: $\sum_{w=1}^{w_0}\binom{P}{w} 2^w (2B+1)^{-J} \le (2eP)^{w_0}(2B+1)^{-J} \le (2B+1)^{-J/2}$. $\square$

Verified in T2 of [verify_freeze.py](verify_freeze.py).

---

## 4. Theorem 2 & Proposition 3 — Two-Stage Freezing for `PosFree.fixed` vs. Rectangles

In `PosFree.fixed` (`FullHead.head`), the product summand $P_{(i,h,o),j} = \lfloor \lfloor S E_{(i,h),j}/D_{ih}\rfloor v_{h,o,j}\rfloor$ depends nonlinearly on the denominator $D_{ih}$. Composing Theorem 1 in **two stages** resolves this exactly without any approximation or margin.

**Theorem 2 (Two-Stage Disjoint-Compensator Direct-Product Freezing for `PosFree.fixed`).**
Consider the $t$-block Match3 restriction ($P=tn$, $2P+t \le N$) and any deterministic `PosFree.fixed` Layer 1 with $H_1$ heads, width $m_1$, and internal tick bounds $E \in [0, B_E]$, $P \in [-B_P, B_P]$. Fix any set $R_{\mathrm{pub}}$ of $r = |R_{\mathrm{pub}}|$ public receivers (e.g., all $t$ targets $T_0,\dots,T_{t-1}$, so $r=t$).

There exists an explicit direct-product embedding $\Phi = (\Phi_A, \Phi_B) : (\{0,1\}^{k_2})^t \times (\{0,1\}^{k_2})^t \to \{0,1\}^{tn}\times\{0,1\}^{tn}$ such that:
1. For every block $\ell \in [t]$, target $T_\ell$'s exact Match3 answer mod $N^4$ equals $\mathrm{DISJ}_{k_2}(b_{A,\ell}, b_{B,\ell})$ identically;
2. Every receiver $i \in R_{\mathrm{pub}}$ has **all** denominators $D_{ih}$, **all** product sums $\sum_j P_{(i,h,o),j}$, and hence its **entire** Layer-1 state $Z_i = \mathrm{act}_1(\mathrm{raw}_1(i))$ identically constant across $(\{0,1\}^{k_2}\times\{0,1\}^{k_2})^t$;
3. *(Unconditional full-dissociation size)* Setting $g_1 := \lfloor r H_1 \log_2(n B_E + 1)\rfloor$ and $g_2 := \lfloor r H_1 m_1 \log_2(N^2 B_P + 1)\rfloor$,
   $$k_2 \ge \left\lfloor \frac{\lfloor n / (2g_1 + 1) \rfloor}{2g_2 + 1} \right\rfloor.$$
   In particular, **$k_2 \ge 1$ whenever $n \ge (2g_1+1)(2g_2+1)$**.
4. *(Sharp $s$-dissociation size for large $k_2$)* If $B_E, B_P \le N^c$ ($c\ge 1, N\ge 3$) and $n \ge \frac{512(c+2)(c+3)}{\delta^2} r^2 H_1^2 m_1 N^{\delta/4}$ ($\delta \in (0,1]$), then
   $$k_2 = \Omega\!\left(\frac{\delta^2 n}{c^2 r^2 H_1^2 m_1}\right).$$

*Proof.*
**Stage 1 (Freeze denominators).** Stack the exponential tick differences $\Delta_E^{(A)}(z), \Delta_E^{(B)}(z) \in [-B_E, B_E]^{J_1}$ over all $(i,h) \in R_{\mathrm{pub}} \times [H_1]$ ($J_1 = r H_1$). Apply Theorem 1 separately inside each block $U_\ell$ of size $n$. We obtain $k_1 \ge \lfloor n / (2g_1+1)\rfloor$ meta-coordinates per block, with pairwise disjoint circuits $\{z_{\ell,q}\} \cup A_{\ell,q} \cup B_{\ell,q} \subseteq U_\ell$. Across the entire Stage-1 direct product $(\{0,1\}^{k_1} \times \{0,1\}^{k_1})^t$, every denominator $D_{ih}$ equals a fixed constant $D^*_{ih}$ (its value at $b_A=b_B=0$).

**Stage 2 (Freeze product sums).** Because $D^*_{ih}$ is now constant on the Stage-1 direct product, each sender's quantized product tick $P^{(D^*)}_{(i,h,o),j} \in [-B_P, B_P]$ depends only on sender $j$'s own symbol, so its toggle difference $\Delta_P(u) \in [-2B_P, 2B_P]^{J_2}$ ($J_2 = r H_1 m_1$) is fixed. Because Stage-1 circuits are **pairwise disjoint**, toggling meta-bit $b_{A,\ell,q}$ changes the total product vector by the fixed **affine** meta-vector
$$\widetilde\Delta_P^{(A)}(\ell, q) = \Delta_P^{(A)}(z_{\ell,q}) + \sum_{u\in S_{\ell,q}^+} \Delta_P^{(A)}(u) - \sum_{u\in S_{\ell,q}^-} \Delta_P^{(A)}(u) \in [-\widetilde B_P, \widetilde B_P]^{J_2},$$
with $\widetilde B_P \le 2(g_1+1)B_P \le 2n B_P \le N B_P$, and similarly for Bob. Applying Theorem 1 a second time inside each block to the $k_1$ meta-coordinates extracts $k_2 \ge \lfloor k_1 / (2g_2+1)\rfloor$ free bits per block (using $k_1 \widetilde B_P + 1 \le N^2 B_P + 1$). Every Stage-2 subcube input lies inside the Stage-1 subcube (so $D_{ih} \equiv D^*_{ih}$), holds every $\sum_j P_{(i,h,o),j}$ identically constant, and has $x_u y_u = 0$ on every non-free coordinate $u$ (for Stage-1 compensator slots $A_{\ell,q}$ / $B_{\ell,q}$, the opposite party is fixed to $0$; for Stage-2 meta-compensator slots $z_{\ell,q}$, the opposite party fixes its meta-bit $b_{\cdot,\ell,q}=0 \implies$ that physical slot is $0$, while its Stage-1 compensators live in the disjoint set $B_{\ell,q}$ / $A_{\ell,q}$). Part 4 applies Theorem 1(b) with $s_1 = \lceil \frac{4(c+2)}{\delta} J_1\rceil$ and $s_2 = \lceil \frac{4(c+3)}{\delta} J_2\rceil$. $\square$

**Remark (Why shared nonlinear Stage-1 compensators cannot compose into Stage 2).** If Stage 1 replaced disjoint compensators by a shared nonlinear pool $g_A : \{0,1\}^{k_1} \to \{0,1\}^{C_A}$ keeping $\sum E$ fixed, the Stage-2 sum $\sum_{u\in C_A} g_A(b)_u \Delta_P(u)$ becomes nonlinear in $b$ (T3 exhibits an explicit 2-bit witness with mixed second difference $P(1,1)-P(1,0)-P(0,1)+P(0,0)=9 \neq 0$), destroying Stage 2.

**Proposition 3 (Two-Stage Rectangle Freezing vs. Direct-Product Entropy Barrier).**
In `PosFree.fixed`, partitioning $\{0,1\}^P \times \{0,1\}^P$ by $(D_A(x), D_B(y))$ and then inside each fiber by $(P_A^{(D^*)}(x), P_B^{(D^*)}(y))$ partitions the full input space into at most
$$M_{\mathrm{rect}} \le (P B_E + 1)^{2 r H_1} (2 P B_P + 1)^{2 r H_1 m_1} = 2^{O(r H_1(m_1+1)(p_1+\log N))}$$
disjoint combinatorial rectangles $\mathcal R = \mathcal A \times \mathcal B$ on each of which all $r$ public receivers are completely frozen. For any joint distribution $\mu$ (including Razborov's $\mu_0$ or Klauck's $\nu_k$), some rectangle has $\mu(\mathcal R) \ge 1/M_{\mathrm{rect}}$ (linear in $r$, vs. $r^2$ in Theorem 2).

*Sharp separation:* When $r = t$ (freezing all $t$ targets simultaneously), rectangle freezing loses density $2^{-O(t W_1)} \ll 2^{-\alpha t}$, which both breaks Klauck's strong direct product (exponent $2^{-\alpha t}$) and fails one-sided Pigeonhole over $M$ compensator bits ($2^{M+t-O(t W_1)} \ll 2^M$ for $W_1 \ge 1$, unable to put even two distinct $b_B \in \{0,1\}^t$ in the same fiber). Theorem 2 instead freezes all $t$ targets across **all** $2^{2tk_2}$ points of an independent direct product with zero entropy deficit.

---

## 5. Theorem 4 & Proposition 5 — Exact-Real Credentials for `PosFree.outputGrid`

In `PosFree.outputGrid`, there are no internal denominator floors: every head coordinate is $q_R(N_{iho}/D_{ih})$ with both $N_{iho}$ and $D_{ih}$ affine in $(x,y)$.

**Theorem 4 (Exact-Real Subcube Freezing for `PosFree.outputGrid`).**
**(a) 1-Stage $\varepsilon$-Rounded DCFL under Target Margin $\eta$ (Arbitrary Score Spread).**
Fix $r$ public receivers $R_{\mathrm{pub}}$ in a deterministic `PosFree.outputGrid` Layer 1 with $H_1$ heads, width $m_1$, values in $[-V,V]$ ($V>0$), and **completely arbitrary real score spread**. For each $(i,h) \in R_{\mathrm{pub}}\times[H_1]$, shift scores by $M_{ih} = \max_j s_1(i,h,j)$ so normalized weights $\tilde w_{ih}(j) = e^{s_1(i,h,j)-M_{ih}} \in (0,1]$; fix at most $r H_1$ denominator-anchor slots (putting any data-slot maximizer active and its opposite bit to $0$) so $D_{ih}(x,y) \ge 1$ everywhere. On the remaining coordinates, round $(\Delta_{\tilde w}, \Delta_{\tilde w v}/V)$ to nearest integers at scale $B = \lceil 2NV/\eta\rceil$ and apply **one** stage of Theorem 1 ($J = r H_1(m_1+1)$, entry bound $2B$). On the resulting direct product $(\{0,1\}^{k_1}\times\{0,1\}^{k_1})^t$ with
$$k_1 \ge \left\lfloor \frac{n - r H_1}{2 g + 1} \right\rfloor, \qquad g \le r H_1(m_1+1)\log_2(2n B + 1) = O\!\left(r H_1(m_1+1)\log\frac{NV}{\eta}\right),$$
every exact real mean satisfies $|\mu_{iho}(x,y) - \mu^*_{iho}| \le \frac{NV}{B} \le \frac{\eta}{2} < \eta$ (since pairwise disjointness gives $|D - D^*| \le \frac{N}{2B}$, $|N - N^*| \le \frac{NV}{2B}$, and $D \ge 1, |\mu^*| \le V$). Hence whenever all target means have distance $\ge \eta$ from the quantization cuts, **every receiver in $R_{\mathrm{pub}}$ is frozen bit-exactly in one stage** (linear in $r$, saving a full factor of $r H_1$ over Theorem 2).

**(b) Zero-Margin Exact-Real Quadrant-Sort Lemma (Exact Ties, Arbitrary Spread).**
For any single real affine threshold $L(x,y) = c + \sum_{z=1}^P (a_z x_z + b_z y_z) \ge 0$ ($a_z, b_z, c \in \mathbb R$ arbitrary, zero margin, exact ties), there exists $F \subseteq [P]$ of size $|F| \ge \lfloor P/16 \rfloor$ and fixed $(x_u, y_u) \in \{00,01,10\}$ for $u \notin F$ such that $\mathbf 1[L(x,y)\ge 0]$ is identically constant on $\{0,1\}^F\times\{0,1\}^F$. Iterating freezes any $M$ adaptive exact-real comparisons on a literal subcube of size $\ge \lfloor P / 16^M \rfloor$ (nontrivial for $M = O(\log N)$).

*Proof of (b).* Pick the largest sign quadrant $Q \in \{S_{++}, S_{--}, S_{+-}, S_{-+}\}$ ($|Q|\ge P/4$), sort $Q$ descending by $w_z = |a_z|+|b_z|$, and take four equal blocks $H_1,H_2,H_3,H_4$ of size $m = \lfloor |Q|/4\rfloor \ge \lfloor P/16\rfloor$. Set $F = H_4$ and $H_{\mathrm{top}} = H_1\cup H_2\cup H_3$. On $H_{\mathrm{top}}$, a positive-push sets each slot to $(1,0)$ if $a_u \ge b_u, a_u>0$ or $(0,1)$ if $b_u>a_u, b_u>0$ (adding $P_+ := \sum_{H_{\mathrm{top}}}\max(a_u,b_u,0)$); a negative-push adds $-P_- := \sum_{H_{\mathrm{top}}}\min(a_u,b_u,0)$ (both keeping $x_u y_u=0$). Writing $F_+ = \sum_F (a_z)_+ + (b_z)_+$ and $F_- = \sum_F (a_z)_- + (b_z)_-$, if $F_+ + F_- = 0$ then $L$ is already constant on $F$; otherwise, in every quadrant $P_+ + P_- \ge \frac{1}{2}\sum_{H_{\mathrm{top}}} w_u \ge \frac{3}{2}\sum_F w_z = \frac{3}{2}(F_+ + F_-) > F_+ + F_-$, so we cannot simultaneously have $c + P_+ - F_- < 0$ and $c - P_- + F_+ \ge 0$. Hence at least one of zero/pos/neg push freezes $\mathbf 1[L\ge 0]$ on $F$. $\square$

**Proposition 5 (Sharp Zero-Margin Obstructions for `PosFree.outputGrid`).**
1. *Blindness of fixed-scale $\varepsilon$-rounding:* With uniform weights and $v(A_z^{(1)}) = 1 + 10^{-10^{100}}\alpha_z$, $v(B_z^{(1)}) = 1 - 10^{-10^{100}}\beta_z$, $v(\text{other}) = 1$, every mean lies within $N\cdot 10^{-10^{100}}$ of the exact `Grid.q` cut $\theta = 1$, defeating any polynomial-scale rounding $B$.
2. *Failure of monochromatic rectangle freezing under non-product $\mu_0$:* Unlike bounded integers (Proposition 3), a single exact-real comparison $f(x) \ge g(y)$ admits no constant-factor monochromatic rectangle under $\mu_0$ inside a general sub-rectangle. On a sub-rectangle whose $\mu_0$-support consists of $K$ disjoint components $\{(x_c, y_c)\}_{c=0}^{K-1}$ with $f(x_c)=g(y_c)=c$, every rectangle $A'\times B'$ on which $f(x)\ge g(y)$ is constant satisfies $\min_{A'} f \ge \max_{B'} g$ (or $\max_{A'} f < \min_{B'} g$), hence contains at most $1$ diagonal edge ($\mu_0$-mass $\le 1/K$). This explains why zero-margin exact-real bounds require recursive staircase potentials ([gt-product.md](../../gt-product.md)).

Verified in T4a–T4c of [verify_freeze.py](verify_freeze.py).

---

## 6. Theorem 5 — New Lower Bound for L1-Adaptive Anchors & Arbitrary-Threshold Layer 2

Using Theorem 2 with just **$k_2 = 1$** free bit per block gives a completely self-contained lower bound—using **neither** Klauck's direct product **nor** planted-XOR—for `PosFree.fixed` Layer 1 paired with a broad adaptive Layer 2 class strictly outside `A4`, `Columns`, and `paired_cells`.

**Definition (L1-Adaptive $R$-Anchor / VC-$V$ Layer 2).** Fix $t$ public targets $T_0,\dots,T_{t-1}$. A (possibly randomized) Layer 2 has **$(R, V)$-adaptive readout complexity** if for every input (and every Layer-2 random tape $\omega_2$), there exist at most $R \ge 0$ input-dependent **anchor rows** $a_1,\dots,a_R \in [N]$ (chosen arbitrarily from the full Layer-1 array) such that, conditional on the $t$ target Layer-1 states $(Z_{T_0},\dots,Z_{T_{t-1}})$ and the $R$ anchor pairs $(a_s, Z_{a_s})_{s=1}^R$, the Layer-2 Boolean output vector $(\mathrm{out}(T_0),\dots,\mathrm{out}(T_{t-1})) \in \{0,1\}^t$ lies in a family $\mathcal H(Z_{T_0},\dots,Z_{T_{t-1}}; (a_s,Z_{a_s})_{s=1}^R) \subseteq \{0,1\}^t$ of **VC-dimension at most $V$**.

*Note on generality:* $\mathcal H$ may depend **arbitrarily** on $(Z_{T_0},\dots,Z_{T_{t-1}})$ (L1-adaptive queries, keys, nonlinearities, and arbitrary real thresholds $\theta(Z_{T_i})$). No Layer-2 quantization $p_2$, no column-span additivity, and no cancellation bound are assumed.

**Theorem 5 (Self-Contained Frozen-Target Lower Bound for `PosFree.fixed`).**
Let $N \ge 16$, and consider a two-layer solver on the direct-product Match3 restriction mod $N^4$ with:
* **Deterministic `PosFree.fixed` Layer 1**: $H_1 \ge 1$ heads, width $m_1 \ge 1$, internal tick bounds $B_E, B_P \le 2^{p_1}$ ($p_1 \ge 1$), and reachable state alphabet $|\mathcal S_1| \le 2^{W_{\mathrm{st}}}$ (in `PosFree`, $W_{\mathrm{st}} \le H_1 m_1 p_1$). Put $W_{\mathrm{anc}} := W_{\mathrm{st}} + \lceil\log_2 N\rceil$.
* **$(R, V)$-adaptive Layer 2**.

Set
$$t := \begin{cases}
\max(10V,\ 2 R W_{\mathrm{anc}} + 2) & \text{(deterministic exact)},\\
\max(10V,\ 2 R W_{\mathrm{anc}} + 4) & \text{(randomized L2, joint success $\ge 2/3$)},\\
\max(1800V,\ 141 R W_{\mathrm{anc}} + 4) & \text{(randomized L2, marginal success $\ge 2/3$ per target)}.
\end{cases}$$
Then either $t > N/6$ (so $R W_{\mathrm{anc}} + V + 1 = \Omega(N)$), or
$$\boxed{\quad 60\, t^3\, H_1^2 m_1 \big(p_1 + \log_2(2N)\big)^2\ >\ N. \quad}$$

*Proof.* Assume $t \le N/6$, so $n = \lfloor (N-t)/(2t)\rfloor \ge N/(4t)$, and suppose for contradiction that $n \ge (2g_1+1)(2g_2+1)$ where $g_1 = \lfloor t H_1\log_2(N B_E + 1)\rfloor$ and $g_2 = \lfloor t H_1 m_1\log_2(N^2 B_P + 1)\rfloor$. By Theorem 2 (with $r=t$), we obtain a frozen direct product $\mathcal D = (\{0,1\}^{k_2}\times\{0,1\}^{k_2})^t$ with $k_2 \ge 1$ on which $(Z_{T_0},\dots,Z_{T_{t-1}}) \equiv (Z_{T_0}^*,\dots,Z_{T_{t-1}}^*)$ is identically constant.

Fix Alice's free bits to $b_A = 1^t$ (picking coordinate $0$ in each block, other free bits $0$) and let Bob's free bits $b_B$ range uniformly over $\{0,1\}^t$. On every $b_B \in \{0,1\}^t$, the exact Match3 answer vector on $(T_0,\dots,T_{t-1})$ is $b_B$, while $(Z_{T_0}^*,\dots,Z_{T_{t-1}}^*)$ is fixed.

* **Deterministic exact / Randomized joint $2/3$:** Because Layer 1 is deterministic, $\mathcal D$ is independent of Layer 2's coins $\omega_2$. Fix one tape $\omega_2$ that is jointly correct on at least $\frac{2}{3}\cdot 2^t$ (resp. $2^t$) inputs $b_B \in \{0,1\}^t$. Each choice of $(a_s, Z_{a_s})_{s=1}^R$ has at most $(N\cdot |\mathcal S_1|)^R \le 2^{R W_{\mathrm{anc}}}$ possibilities, and by Sauer–Shelah each fixed $\mathcal H$ has size at most $\sum_{j=0}^V \binom{t}{j}$. Hence
  $$\frac{2}{3}\,2^t \le 2^{R W_{\mathrm{anc}}} \sum_{j=0}^V \binom{t}{j}.$$
  For $V = 0$ the sum is $1$, contradicting $t \ge 2 R W_{\mathrm{anc}} + 4$ (resp. $+2$). For $V \ge 1$, put $u = t/V \ge 10$: $\log_2(eu) \le u/2$ for all $u \ge 10$ (checked at $u=10$: $4.765 < 5$, and $\frac{d}{du}(u/2 - \log_2(eu)) = \frac{1}{2}-\frac{1}{u\ln 2} > 0$ for $u\ge 3$). Hence $\log_2\sum_{j=0}^V\binom{t}{j} \le V\log_2(et/V) \le t/2$, contradicting $t - 1 > R W_{\mathrm{anc}} + t/2$.
* **Randomized marginal $2/3$:** Take $b = 47$ independent Layer-2 tapes $(\omega^{(1)},\dots,\omega^{(47)})$ and take per-target majority. The exact binomial tail is $\Pr[\mathrm{Bin}(47,1/3)\ge 24] = 0.00900 < 0.01$. By Markov, averaging over the $47$ tapes fixes one tuple whose majority errs on at most $0.02 t$ targets for at least $\frac{1}{2}\cdot 2^t$ inputs $b_B \in \{0,1\}^t$. Each of the $b$ tapes takes at most $2^{R W_{\mathrm{anc}}}(et/V)^V$ outputs, and each majority output covers a Hamming ball of size $\le 2^{H_2(0.02)t}$ ($H_2(0.02) < 0.1415$). Since $t \ge 1800V \implies 47 V \log_2(et/V) \le 0.3201 t$ and $47 R W_{\mathrm{anc}} \le (t-4)/3$, we get $0.8585 t - 1 > 0.6535 t - 4/3$, contradiction.

Thus $n < (2g_1+1)(2g_2+1)$. Since $2g_1+1 \le 3 t H_1(p_1+\log_2(2N))$ and $2g_2+1 \le 5 t H_1 m_1(p_1+\log_2(2N))$, multiplying $N/(4t) \le n$ by $4t$ yields $60 t^3 H_1^2 m_1 (p_1+\log_2(2N))^2 > N$. $\square$

**Corollary 5A (Unquantized Rank-$r_2$ Softmax + Arbitrary L1-Adaptive Degree-$\Delta$ Threshold, $p_2=\infty$).**
Suppose Layer 2 has $H_2$ unquantized exact-softmax heads of target-linear rank $\le r_2$ (on the $t$ frozen target states), width $m_2$, and each target decides $\mathrm{out}(T_i)$ via an arbitrary degree-$\Delta$ polynomial threshold (e.g., $\Delta = H_2+1$ for an arbitrary linear threshold $\sum_h \alpha_h(Z_{T_i})\mu_{ih} \ge \theta(Z_{T_i})$) whose weights and threshold depend arbitrarily on $Z_{T_i}$ ($R=0$, $p_2=\infty$). By Warren's Theorem on $D_2 = H_2 r_2 (m_2+1)$ global variables, $|\mathcal H| \le (4e\Delta t / D_2)^{D_2}$, so $V = O(D_2 \log(2\Delta))$ (using $t = \Theta(D_2\log(2\Delta))$ directly in the proof above). Theorem 5 yields
$$H_1^2 m_1 \big(H_2 r_2 m_2 \log(2\Delta)\big)^3 \big(p_1 + \log_2(2N)\big)^2 = \Omega(N),$$
giving $W \ge \widetilde\Omega((N/r_2^3)^{1/6})$ with **$p_2 = \infty$** (where both `A4` and `Columns` as stated become vacuous). Likewise, any non-additive global summary $\Psi(Z_1,\dots,Z_N) \in \mathbb R^d$ (LayerNorm, max-pooling, median) passed into a depth-$L$, $G$-gate L1-adaptive ReLU/threshold decoder has $V = O(d L G \log(2G))$, giving the same polynomial bound.

**Corollary 5B (Sharper Exponent for `PosFree.outputGrid` Layer 1 with $\eta$-Margin, Arbitrary Spread).**
Replacing Theorem 2 by Theorem 4(a) (1-stage $\varepsilon$-DCFL, requiring $n - t H_1 \ge 2g + 1$ with $g \le t H_1(m_1+1)\log_2(4N^2 V_{\mathrm{val}}/\eta)$) improves $t^3$ to $t^2$:
$$t^2\, H_1 (m_1 + 1)\, \log_2\!\left(\frac{4 N^2 V_{\mathrm{val}}}{\eta}\right) = \Omega(N), \qquad t = \Theta(R W_{\mathrm{anc}} + V + 1).$$
For Corollary 5A ($R=0, p_2=\infty, r_2=1$), this yields $W \ge \widetilde\Omega(N^{1/3})$.

Constants verified in T5 of [verify_freeze.py](verify_freeze.py).

---

## 7. Obstacles 2–5 — Sharp Barriers Stopping an Unrestricted Two-Layer Bound

We document four further exact obstructions (in addition to Obstacle 1) delimiting what receiver freezing can and cannot achieve.

### Obstacle 2 — Public-Target Data-Row Escape Barrier
On the $t$-block direct-product Match3 restriction—and hence on **every** frozen subcube $\mathcal D$ extracted by Theorem 2 or Theorem 4—the Proposition 2 construction of [A4/REPORT.md](../A4/REPORT.md) §6 (adapted to `PosFree.fixed` with nonpositive scores, $E \in [0,S]$) solves all-row Match3 exactly with $H=3, m=O(1), p=O(\log N)$, **already-frozen constant Layer-1 target states**, and a single-head nonnegative 0/1-valued margin-$1/2$ Layer 2. Thus freezing public targets can **never** rule out rank-$t$ / $t$-anchor content-addressed Layer 2, regardless of margin or nonnegativity.

### Obstacle 3 — Identity-Matrix Barrier Against Freezing Free Data Rows
To defeat Obstacle 2, one might try to freeze the *free* data rows $\{A_z : z \in F\}$ themselves against Bob's input $y$. However, in Proposition 2's diagonal lookup, Bob slot $z'$ contributes $E_{A_z, B_{z'}} = S\cdot \mathbf 1[z = z']$ to Alice row $A_z$. For **any** chosen receiver subset $R \subseteq [P]$, the Bob difference vectors $\{\Delta_E^{(B)}(z')\}$ restricted to $R$ are the standard basis vectors $\{S e_z : z \in R\}$ plus zeros outside $R$. Consequently, **every** maximal dissociated set $G_B$ absorbs $100\%$ of $R$, forcing $F \cap R = \emptyset$ (verified for all orderings in T7). One cannot freeze a receiver set that intersects $F$ without first restricting Layer 1's cross-attention kernel.

### Obstacle 4 (New) — Rank-1 `PosFree.fixed` Layer-2 Floor-Escape Counterexample
In `PosFree.outputGrid`, additive Layer-2 scores $s_2(z,z') = \alpha(z) + \beta(z')$ (unfloored target-linear rank $r_2=1$) force $W \ge \widetilde\Omega(N^{1/2})$ ([Columns/actual.md](../../Columns/actual.md) Eq. (2)). We prove this **fails completely** in `PosFree.fixed` (`FullHead.head`), also resolving why [Columns/actual.md](../../Columns/actual.md) §5 cannot infer low rank of $E$ or $P$ from low rank of $e^s$.

**Proposition 6 (Rank-1 Additive Layer-2 All-Row Solver in `PosFree.fixed`).**
On the $t$-block direct-product Match3 restriction ($N$ rows, $M=N^4$, $S = 2^{\lceil\log_2(64N^2)\rceil}$, $p = O(\log N)$), there is an explicit deterministic two-layer `PosFree.fixed` network ([work/PosFree.lean](../../../work/PosFree.lean), **no residual**) solving **all $N$ rows** exactly with $H_1 = H_2 = 3$, constant width $m = O(1)$, frozen target Layer-1 states, and **exact target-linear rank $r_h = 1$ on every Layer-2 head**:
* **Layer 1 ($H_1=3$, bilinear rank $\le 13$):** Head 1 (active Alice looks up partner Bob with target anchor $-\ln 2$) and Head 2 (mirror for active Bob) compute exact participation flags $f_1 \in \{0,1\}$; Head 3 self-copies `(tag, off)` via $-\beta((\mathrm{tag}_i-\mathrm{tag}_j)^2 + (\mathrm{off}_i-\mathrm{off}_j)^2)$. Target rows attend only to themselves and are **$100\%$ frozen**.
* **Layer 2 ($H_2=3$, all target-linear rank $1$):** Set $\Delta = \frac{\ln 2}{t+1}$.
  * **Head A (coord 0):** $s_A(z,z') = \alpha_A(z) + \beta_A(z')$ (exact 2D bilinear form, $e^{s_A}$ has rank $1$). At target $T_i$, $\alpha_A(T_i) = -\ln S - (i - \tfrac12)\Delta$. Senders set $\beta_A = \ell\Delta$ on flagged Alice rows in block $\ell$, $\beta_A(T_0) = \ln(2N)$ on anchor $T_0$, and $-10\ln S$ elsewhere. Then for flagged Alice rows in block $\ell$:
    $$S e^{\alpha_A(T_i)+\beta_A(j)} = e^{(\ell - i + 1/2)\Delta} \implies E^{(A)}_{i,j} = \mathbf 1[\ell \ge i] \in \{0,1\}!$$
    Thus the floored matrix $E^{(A)}$ is **exact upper-triangular of full rank $t$**. With $M(i) := \lfloor 2N e^{-(i-1/2)\Delta}\rfloor \in [N, 4N]$, value $+1$ on flagged Alice rows ($0$ on $T_0$), and suffix count $c_{\ge i}$, Head A outputs $\frac{1}{S} F_{M(i)}(c_{\ge i})$ where $F_M(c) := c\lfloor S/(M+c)\rfloor$.
  * **Head B (coord 0):** $\alpha_B(T_i) = -\ln S - (i+\tfrac12)\Delta$, $\beta_B = \ell\Delta$ on flagged Alice rows, $\beta_B(T_0) = \ln(2N) + \Delta$ (so anchor mass equals the **exact same** $M(i)$!), and value $-1$ on flagged Alice rows. Since $A_{i,j} \in \mathbb Z$, $\lfloor A_{i,j}(-1)\rfloor = -A_{i,j}$ is exact, so Head B outputs $-\frac{1}{S} F_{M(i)}(c_{\ge i+1})$.
  * **Head C (coords 1, 2):** Uniform score $0$ on targets (target-linear rank $1$!) and self-copy on non-targets; coord 1 copies $f_1(1-\mathrm{isT})$ and coord 2 reads $\mathrm{isT}$ ($t\lfloor S/N\rfloor/S > 0$ at targets, $0$ at non-targets).
  * **Sum & `read` (no residual):** `raw_2(T_i, 0) = (F_{M(i)}(c_{\ge i}) - F_{M(i)}(c_{\ge i+1}))/S`. For $S \ge 64 N^2$, $F_M(c+1) - F_M(c) \ge \frac{MS}{(M+c)(M+c+1)} - c \ge \frac{S}{25N} - N > N > 0$, so `raw_2(T_i, 0) > 0` iff $c_{\ge i} > c_{\ge i+1}$ iff block $i$ is positive! `read` returns `(raw_0 > 0)` if `raw_2 > 0` else `(raw_1 > 0)`.

Verified end-to-end with explicit bilinear dot-product matrices, 80-digit `Decimal`, and exact `FullHead.head` floor arithmetic in T6 (`N=38` and `N=68`, 24/24 inputs $100\%$ all-row exact against brute-force Match3 mod $N^4$, rank-$1$ verification of all $2\times 2$ minors of $e^{s_2}$ on $\mathcal S_T \times \mathcal S$, and exact upper-triangular rank-$t$ check of $E^{(A)}$).

### Obstacle 5 — Randomized Layer 1 & Shared-Compensator Non-Affineness
1. **Randomized Layer 1:** Because Theorem 2 builds $\mathcal D = \mathcal D(\omega_1)$ adaptively from Layer 1's weights, a randomized Layer 1 whose correctness guarantee holds only for inputs chosen *before* $\omega_1$ is not covered by model-dependent subcube freezing (unlike [Columns/actual.md](../../Columns/actual.md) or Proposition 3). Theorem 5 covers deterministic Layer 1 (including the full deterministic `PosFree.Model` in [work/PosFree.lean](../../../work/PosFree.lean)) with arbitrary randomized Layer 2.
2. **Cubic vs. linear $t$-loss:** As noted after Theorem 2, handling denominator-dependent floors in `PosFree.fixed` via two stages requires disjoint Stage-1 compensators to keep Stage-2 product totals affine, making $t^3 H_1^2 m_1$ (vs. $t^2 H_1 m_1$ in 1-stage $\eta$-margin `outputGrid`) inherent to the two-stage disjoint-circuit mechanism.

---

## 8. Files and Independent Verification

* [REPORT.md](REPORT.md) — this report.
* [verify_freeze.py](verify_freeze.py) — stdlib only, deterministic seeds, exact `int` / `Fraction` / 80-digit `Decimal` arithmetic, runs in $<2\,$s via `python3 -B sprint/AB/Freeze/verify_freeze.py`:
  * **T1:** Obstacle 1 ($|G|=1$ on $v_z\equiv 1$, $|C_A|<k$ impossibility, basepoint sign conflict).
  * **T2:** Theorem 1 (exact non-asymptotic inequality $g_{\max} < 2J\log_2(4JB)$, full & $s$-dissociation DCFL invariance and zero non-free intersections, random-vector tightness witness with zero relations of weight $\le 4$).
  * **T3:** Theorem 2 (end-to-end Two-Stage `FullHead.head` freezing on $t=2$ blocks, certifying Stage-1 leaves nonzero product sums varying while Stage-2 freezes all 56 direct-product inputs bit-exactly and matches brute-force Match3 mod $N^4$; shared-Stage-1 non-affineness witness).
  * **T4:** Theorem 4 & Proposition 5 (1-Stage $\varepsilon$-DCFL under score spread $40$ with exact `Grid.q` freezing; 100/100 adversarial & exact-tie Quadrant-Sort subcube freezes; zero-margin blindness & $\mu_0$-diagonal $1/K$ rectangle barrier).
  * **T5:** Theorem 5 (exact Sauer–Shelah constant $t \ge \max(10V, 2RW+2)$ with zero $\log V$ factor, and marginal $b=47$ binomial-tail constant check).
  * **T6:** Obstacle 4 / Proposition 6 (full end-to-end all-row `PosFree.fixed` solver with explicit bilinear Q/K/V, frozen targets, exact rank-1 $e^{s_2}$ on $\mathcal S_T\times\mathcal S$, and exact rank-$t$ upper-triangular $E^{(A)} \in \{0,1\}$ on $N=38, 68$).
  * **T7:** Obstacle 3 (identity-matrix barrier showing $G_B$ absorbs $100\%$ of $R$ across all orderings).
* [tests.txt](tests.txt) — full execution transcript (`ALL 7 TEST GROUPS PASSED.`).
* No other repository files were modified.
