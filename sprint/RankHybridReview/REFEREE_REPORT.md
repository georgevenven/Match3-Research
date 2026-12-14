# Adversarial Mathematical Referee Report: Ranked Attention + Dense Final Layer(s)

**Audited files:**
- [`sprint/ranked.md`](../ranked.md)
- [`tmp/quotas.md`](../ranked.md#accounting-for-many-heads-together)
- [`sprint/ranked.py`](../ranked.py)
- [`sprint/gt-product.md`](../gt-product.md)
- [`sprint/direct-product.md`](../direct-product.md)

**Verification suite:** [`sprint/RankHybridReview/adversarial_tests.py`](adversarial_tests.py) (all checks pass using exact integer, `Fraction`, and 150-digit `Decimal` arithmetic).

---

## 1. Executive Verdict

**All main claims (1), (2), (3), (4), the adaptive elimination & charging lemma, the correlated 5-position lifting, the `gt-product.md` real-comparison bound, and the $\eta$-stability reduction hold on unrestricted Match3 modulo $M=N^4$ with $N$ rows (both with and without index reuse, distinct inputs, and single-target guarantee).** No fatal flaw was found.

Key referee findings:
1. **Combined-head quota lemma (4)** is sound and unconditionally geometric ($A'_l / A'_{l-1} \ge 256$ for all $b_a \ge 0$), though [`sprint/ranked.py`](../ranked.py) did **not** test it; our suite exhaustively verifies 16,020 injective multi-list codes and exact tails. Minor clarifications: $\prod_{a<l}$ starts at $a=1$, $\sum z_t \le B-1$, and list 0 already fixes receiver literals so lists $1\dots H$ have free width $\le u$ (tightening $256 \to 128$).
2. **Arbitrary $D \ge 1$**: Works cleanly at $D=1$ ($A_0=A'_0=1$, 0 reveals), for $1 \le D \le \log_2 N$ (failure contribution $\le (A'_l)^2 N^{-9} \ll (A'_l)^2/N^2$), and vacuously for $D > \log_2 N$ (since $A_{D-1} \ge N^7$).
3. **Correlated 5 positions**: Airtight. Including a fresh dummy base $Z^0$ at the target is **essential**—omitting it destroys pairwise independence on $(X_d^1, Y_d^1)$ given $z$. With $Z^0$, all $\binom{5}{2}=10$ base-anchored 2-faces have the exact i.i.d. law of (3), and whole-cube lifting rules out charging even on same-pair mates $(a_d,b_d)$ hitting the matching corner $(1,1,1)$.
4. **Adaptive elimination & charging**: No counterexample exists for enriched ordered records (even with ties, dummy thresholds, $k>N$, lossy maps, and multiple sources sharing the same bit $u$). Dropping **any** of (a) enriched history, (b) ordered lists, or (c) priority-maximizing source choice yields explicit counterexamples.
5. **Supported softmax precision**: Exact per-head-coordinate monotone $p$-bit rounding ($C=O(Hmp)$, noting $2H$ extra bits to detect $a+b=0$) and fixed-grid `FullHead.head` with bounded internal ticks $\le 2^p$ ($C=O(H(m+1)(p+\log 2N))$) are supported. **Unsupported** without extra hypotheses: `FullHead.head` with unbounded exponential ticks, exact real summation of $\ge 2$ heads (or cross-coordinate LayerNorm) *before* quantization (explicit $2\times 2$ non-Ferrers witness `[[1,0],[0,1]]` proves $\frac{A_1+B_1}{a_1+b_1}+\frac{A_2+B_2}{a_2+b_2}\ge\tau$ is not a single comparison), and non-associative interleaved floating-point accumulation.
6. **Literature check**: Ding, *Average-Case Lower Bounds For Sparse-Attention LLMs* ([arXiv:2611.39147](https://arxiv.org/abs/2611.39147), Nov 2026) proves $k=\Omega(n^{1/(L-1)})$ for dynamic Top-$k$ Sparse Transformers with *polylogarithmic hidden-state bit capacity* on Andreev's function (where 2-layer dense wins at $O(\log n)$ width) via a Top-$k$ Switching Lemma (Lemma 5.1). By contrast, `ranked.md` allows *unbounded* hidden-state width on Match3 mod $N^4$, where $b=\Theta_D(N^{1/(2D-2)})$ is tight, avoids per-head log losses via simultaneous multi-head quotas (4), and handles a dense final layer via adaptive elimination + real-comparison direct product.
7. **Multiple dense layers (New Improvement + Sharp Barriers)**:
   - **Improvement (Theorem M)**: An arbitrary interleaved suffix of Type-S ($\Lambda_a,\eta_a$-smooth) and Type-Q (query-capped / low-diversity / register) dense layers followed by 1 unrestricted dense layer preserves the $(S_A,S_B)$ ownership invariant, yielding an **additive** tradeoff inside $A^2(\cdots)=\Omega(N)$ instead of exponential blowup in $A$.
   - **Barrier 1 (`Dense -> Ranked`)**: 1 dense layer ($H_1=2, m_1=\lceil\sqrt{N}\rceil, p_1=O(\log N)$, valid in both `RealHead` and `FullHead`) $\to$ 1 ranked layer ($b_2=1$) solves **all-target** Match3 mod $N^4$ deterministically. Order matters: $(1+b_2)^2(C_1+1)=\Omega(N)$ is false.
   - **Barrier 2 (`Ranked(1) -> Dense -> Dense`)**: 1 ranked layer ($b_1=1$) $\to$ 2 unrestricted `RealHead` dense layers ($H_2=1, m_2=4, p_2=8\log_2 N+6$; $H_3=1, m_3=1, p_3=1$) solves **single-target** Match3 mod $N^4$ deterministically on **all** inputs (both reuse and distinct-index, arbitrary duplicates). Thus Type-S/Type-Q hypotheses on intermediate dense layers are **necessary** for any single-target lower bound.

---

## 2. Audit of the Combined-Head Quota Lemma (4)

Let $L_0, L_1, \dots, L_H$ be term lists with quotas $q_0=1$ (old receiver paths, width $\le u$) and $q_h=k_{ah}$ (compatible receiver+source path pairs ordered by strict priority, width $\le w=2u$, padded with empty true dummy terms), total quota $B=1+b_a$.

### 2.1 Injectivity of the Multi-List Encoder/Decoder
On restriction $\rho$, the canonical decision tree scans $L_0, \dots, L_H$ in order, skipping falsified terms, counting already-satisfied terms as zero-query hits (decrementing the active list's remaining quota $r_h$), and on an unresolved term querying all $d \ge 1$ free variables in one block, decrementing $r_h$ iff the outcome satisfies the term.

For any canonical path reaching depth $\ge s$, truncate right after the first block bringing total queried bits to $a \ge s$, spanning $v \in [1, a]$ blocks on terms $C_1,\dots,C_v$ with disjoint free-variable sets $V_1,\dots,V_v \subseteq \rho^{-1}(*)$. Let $z_t \ge 0$ be the number of zero-query hits encountered strictly between block $t-1$ and block $t$. Because total quota $B$ is not yet exhausted when block $v$ is queried, $\sum_{t=1}^v z_t \le B-1$ (strictly $<B$, tighter than $\le B$ in `ranked.md`).

The encoder sets every variable in $V_1 \cup \dots \cup V_v$ to satisfy its term $C_t$, forming $\rho'$, and records $(z_1,\dots,z_v)$, the block partition of $a$ bits ($\binom{a-1}{v-1}$ choices), each queried bit's position inside $C_t$ ($\le w$ choices), and its true path bit ($2$ choices).

**Proof of exact decoding by induction on $t=1,\dots,v$:**
Suppose before step $t$, the decoder holds the exact scan position right after $C_{t-1}$, exact remaining list quotas, and partial assignment $\sigma'_{t-1}$ agreeing with the canonical tree's state $\sigma_{t-1}$ (which is $\rho$ plus true path bits of $V_1,\dots,V_{t-1}$) on all variables fixed in $\sigma_{t-1}$, while setting $V_t \cup \dots \cup V_v$ to satisfy $C_t, \dots, C_v$.
- Every term strictly before $C_t$ in scan order was either *falsified* under $\sigma_{t-1}$ or *already satisfied* under $\sigma_{t-1}$ (never unresolved, else the canonical tree would have stopped there).
- Since $\sigma'_{t-1}$ extends $\sigma_{t-1}$, falsified terms remain falsified and already-satisfied terms remain satisfied; there are exactly $z_t$ of the latter (spanning list boundaries identically because the decoder tracks the exact same quotas $r_h$).
- Term $C_t$ had no literal falsified by $\sigma_{t-1}$, and all its free variables $V_t$ are set to satisfy $C_t$ in $\sigma'_{t-1}$ (disjoint from $V_{t+1}\cup\dots\cup V_v$). Thus $C_t$ is the unique next satisfied term after skipping $z_t$ satisfied terms!
- Restoring $V_t$ to its recorded true path bits yields $\sigma'_t$ and the exact updated quota $r_h$. Setting $\bigcup_t V_t$ back to `*` recovers $\rho$ uniquely. $\square$

### 2.2 Constants, Failure Tail, and Geometric Growth
- **Auxiliary count for fixed $a$**:
  $$\sum_{v=1}^a \binom{a-1}{v-1}\binom{B-1+v}{v} (2w)^a \le 2^{a-1} \cdot 2^{B+a} (2w)^a = \frac{1}{2} 2^B (8w)^a.$$
- **Probability ratio**: $\Pr[\rho]/\Pr[\rho'] = (2p/(1-p))^a$. With $p=1/(256u)$ and $w=2u$,
  $$\frac{16pw}{1-p} = \frac{1/8}{1-1/(256u)} \le \frac{32}{255} < \frac{1}{4} \implies \Pr[\mathrm{depth}\ge s] \le 2^B \sum_{a\ge s} 4^{-a} = \frac{4}{3} 2^B 4^{-s} \le 2^{B+1} 4^{-s}.$$
- **High-probability depth**: At $s=B+T$, $2^{B+1} 4^{-(B+T)} = 2^{1-B-2T} \le 2^{-2T}$ since $B \ge 1$. Notice $B$ cancels completely from the failure probability.
- **Second moment**:
  $$\mathbb{E}[\mathrm{depth}^2] \le B^2 + \sum_{k=1}^\infty (2B+2k-1) 2^{1-B} 4^{-k} = B^2 + 2^{1-B}\!\left(\frac{2B-1}{3}+\frac{8}{9}\right) \le 5 B^2.$$
- **Failure contribution to (3)**: Union-bounding over $N$ rows and $l-1 \le D \le \log_2 N$ preceding levels gives $\Pr[\mathrm{bad}] \le N D \cdot 2^{-2T} \le N \log_2 N \cdot (2N)^{-12}$. Dividing $4 N^2 \Pr[\mathrm{bad}]$ by $p_*^2 N(N-1)$ adds at most $8 \Pr[\mathrm{bad}]/p_*^2 \le 8 (A'_l)^2 \Pr[\mathrm{bad}] \ll (A'_l)^2/N^2$ since $1/p_* = A'_l / B_l \le A'_l$.
- **Unconditional geometric growth**: With $\prod_{a<l}$ understood as $\prod_{1 \le a < l}$ (empty product $1$ at $l=1$),
  $$\frac{A'_l}{A'_{l-1}} = 256 \cdot \frac{(1+b_l)(1+b_{l-1}+T)}{1+b_{l-1}} \ge 256 \quad (\forall l \ge 2,\; \forall b_a \ge 0),$$
  and $A'_1/A'_0 = 256(1+b_1) \ge 256$. Thus $\sum_{l=0}^{D-1} (A'_l)^2 \le \frac{1}{1-256^{-2}} (A'_{D-1})^2$.
- **Minor sharpening**: Because list $L_0$ (quota 1) finishes before lists $L_1,\dots,L_H$ begin, every receiver-path literal in $L_1,\dots,L_H$ is already determined when those lists are scanned; hence unresolved terms in $L_1,\dots,L_H$ have at most $u$ free variables (not $2u$), permitting $p=1/(128u)$ and base constant $128^l$ instead of $256^l$.

---

## 3. Arbitrary Depth $D$ Audit

- **$D = 1$**: $A_0 = A'_0 = 1$. In (1), $A_0^2 + A_1 = \Omega(N) \implies b_1 = \Omega(N)$. In (2), there are $D-1=0$ ranked layers; level-0 records already depend on $\le 1$ private bit (target is public $z$, left rows depend on Alice, right rows on Bob), so $0$ reveals occur and Alice/Bob evaluate the dense layer at the target in $O(C+1)$ comparisons, forcing $C+1=\Omega(N)$.
- **$1 \le D \le \log_2 N$**: Both $2ND\cdot 8^{-T}$ and $ND \cdot 2^{-2T}$ are $\le N^{-9}$ for $T=\lceil 6\log_2(2N)\rceil$, keeping all union-bound error terms negligible compared to $1/N^2$.
- **$D > \log_2 N$**: $A_{D-1} \ge 128^{\log_2 N} = N^7$ (and $A'_{D-1} \ge N^8$), so $A_{D-1}^2 \ge N^{14} \gg N$, rendering (1), (2), (3), and (4) vacuously true for **all** $D \ge 1$.

---

## 4. Correlated Five Positions Audit

Fix a disjoint control assignment $(a,b)$ ($a_d b_d = 0$ for all $d\in[r]$) and any two distinct switches $p, q \in [2r]$ involving at most two pairs $d_1, d_2$ (5 distinct positions: target $i_0$ and the 2 or 4 endpoints of $d_1, d_2$).
1. **Background conditional independence**: For every $d \notin \{d_1, d_2\}$, since $(a_d,b_d)\neq(1,1)$, the observed pair $(X_d^{a_d}, Y_d^{b_d})$ uses at most one of $\{X_d^1, Y_d^1\}$. If $(0,1)$, $X_d^1$ never appears anywhere else, so $Y_d^1 = -z-X_d^1 \pmod M$ is uniform and independent of $z$ and all other variables. Hence all $N-5$ background positions are i.i.d. uniform, completely independent of the 5-cube.
2. **Pairwise independence of alternatives**: On the 5-cube with fresh uniform dummy base $Z^0$ at the target and alternatives $(z, X_{d_1}^1, -z-X_{d_1}^1, X_{d_2}^1, -z-X_{d_2}^1)$, all $\binom{5}{2}=10$ pairs of alternatives are exactly uniform on $\mathbb{Z}_M^2$, independent of the 5 i.i.d. base values $(Z^0, X_{d_1}^0, Y_{d_1}^0, X_{d_2}^0, Y_{d_2}^0)$. (Verified exhaustively in `test_five_position_law`.)
3. **Why dummy $Z^0$ is indispensable**: Without $Z^0$ (fixing target to $z$), $(X_{d_1}^1, Y_{d_1}^1)$ satisfies $X_{d_1}^1 + Y_{d_1}^1 = -z$, reducing its support from $M^2$ to $M$ and invalidating (3).
4. **Lifting to the actual $(p,q)$ face (including same-pair mates)**: Each of the 10 base-anchored 2-faces at `00000` has the exact independent-replacement law of (3). Union-bounding over 10 faces, $N$ rows, and levels $1\dots D-1$ fails with probability $O(A_{D-1}^2/N)$. Otherwise, the whole-cube induction ("From the faces to the full input") implies every prefix record is univariate on the **entire** 5-cube $\{0,1\}^5$—hence univariate on the actual $(p,q)$ face with target bit set to `1` ($z$ installed) and mates set to their actual bits, even when $p,q$ are mates in the same pair $d_1=d_2$ whose $(1,1)$ corner plants a Match3 triple.

---

## 5. Adversarial Audit of Adaptive Elimination & Charging

### 5.1 Verification (No Counterexample for Enriched Records)
At the earliest level $l$ having a record $R_{l,i}$ depending on $\ge 2$ free bits on the current subcube $Q$:
- **Case 1 (Receiver $R_{l-1,i}$ depends on a free bit $u$)**: Since $R_{l,i}$ contains $R_{l-1,i}$, flipping $u$ changes $R_{l,i}$ at every $x \in Q$. On either slice $Q_{u=a}$, $R_{l-1,i}$ is constant.
- **Case 2 (Receiver $R_{l-1,i}$ is constant on $Q$)**: Pick a head $h$ whose ordered `(index, old_record)` list is nonconstant on $Q$, and let $(j^*, a)$ maximize priority $\pi_j(b)$ over all variable sources $j \in V$ and $b\in\{0,1\}$, with unique dependency bit $u=u_{j^*}$. Because ties are broken strictly, if $j^*$ were not selected at some $x\in Q$ with $x_u=a$, at least $k$ constant sources (including any competing constant dummies) would outrank $\pi_{j^*}(a)$, hence outrank every $j \in V$ on all of $Q$, forcing head $h$'s list to be constant—contradiction. Thus $j^*$ is selected at every $x$ with $x_u=a$; flipping $u$ either changes $j^*$'s index/position in the ordered list or changes its old record $R_{l-1,j^*}(a)\neq R_{l-1,j^*}(1-a)$, changing $R_{l,i}$ everywhere on $Q$ (even when multiple sources depend on $u$).
- **Existence of single-flip witness $v$**: Because $R_{l,i}$ depends on $\ge 2$ bits on $Q$, it is nonconstant on $Q_{u=a}$ for some $a\in\{0,1\}$. On $Q_{u=a}$, $R_{l-1,i}$ is constant and every source $j$ depends on at most one free bit $\neq u$. Starting from $x^{(a)}$ (agreeing with actual $x$ outside $u$, with $u=a$), if no single flip $v \neq u$ changed $R_{l,i}$, then every baseline winner at $x^{(a)}$ would be constant on $Q_{u=a}$ and every non-winner would lose to the baseline winners at both $x^{(a)}$ and $x^{(a)\oplus v}$, hence everywhere on $Q_{u=a}$—contradicting nonconstancy! Thus some $v\neq u$ changes $R_{l,i}$ from $x^{(a)}$, making $R_{l,i}$ depend on **both** $u$ and $v$ on the $(u,v)$ face at $x$ (note: our stress tests observed 212 instances where $v$ only changes $R_{l,i}$ at $x^{\oplus u}$ and NOT at $x$, confirming both slices must be checked).
- **Disjointness**: Since $u$ is fixed immediately after step $t$, no later step can select a pair containing $u$; hence all charged unordered pairs $\{u_t,v_t\}$ are pairwise distinct original faces at $x$.

### 5.2 Explicit Counterexamples When Hypotheses Are Weakened
Verified in `test_five_cube_charging_and_counterexamples`:
1. **Raw (non-enriched) states**: With $k=1$, source 0 priority $10\cdot u$, source 1 priority $5\cdot v$, dummy priority $2$, and lossy local map $\mathbf{1}[\text{winner}\neq\text{dummy}] = u \lor v$, maximizing source $j^*=0$ ($u$) fails to change the raw state when $v=1$ ($f(1,1)=f(0,1)=1$).
2. **Non-maximizing variable source**: Picking $j=1$ ($v$) instead of maximizer $j^*=0$ ($u$) leaves even the enriched record unchanged at $u=1$ when flipping $v$.
3. **Unordered index sets**: With $k=2$ and two variable sources always beating dummy, the unordered index set $\{0,1\}$ is constant even though old records and priorities vary.

---

## 6. Supported Softmax Precision Boundaries & `gt-product.md`

### 6.1 Audit of `gt-product.md`
All steps verified:
- Binary entropy quadratic gap $\ln 2 - H_{\text{bin}}(p) \ge 2(p-1/2)^2$ and Razborov partition step ($(9/11)^2 \cdot (23/25) = 1863/3025 > 1/2$).
- Hypercontractive inequality $9(3+z^3)^2 - 4(2+z^2)^3 - 36 = (z-1)^2(5z^4+10z^3-9z^2+26z+13) \ge 0$ for all $z\ge 0$.
- Comparison-tree potential contraction $(2/3)^{1/12} + 2/100 \approx 0.9868 < 1$, handling ties, strict comparisons (by negation/swap), and negative $\Delta$ via additivity over disjoint rectangles.

### 6.2 Precision Boundary Classification for (2)

| Final-layer softmax precision model | Supported by (2)? | Cost $C$ / Obstruction |
|---|---|---|
| Exact internal softmax (`RealHead`) + monotone $p$-bit quantization **per head coordinate** | **Yes** | $C = O(Hmp)$ real comparisons (plus $2H$ bits to detect $a+b=0$ if $e_j=0$ allowed; strict/weak interval endpoints handled). |
| Fixed-grid `FullHead.head` with bounded internal exp & summand ticks $\le 2^p$ | **Yes** | $C = O(H(m+1)(p+\log(2N)))$ bits (holds even if heads are summed after internal rounding). |
| `FullHead.head` with **unbounded** internal exponential ticks | **No** (for (2)); **Yes** (for $\eta$-stability if $S \ge 4N/\eta, V\ge 1$) | $Z_A, Z_B$ cannot be sent in $O(p+\log N)$ bits, and internal floor $q_S(e_j/Z)$ prevents clearing denominators. In the $\eta$-stability reduction, exact error is strictly $< N(V+1)/S \le \eta V/2$ (verified in `test_precision_and_gt_product`). |
| Exact real sum across $\ge 2$ heads (or LayerNorm across coordinates) **before** quantization | **No** (directly) | Threshold $\frac{A_1+B_1}{a_1+b_1}+\frac{A_2+B_2}{a_2+b_2}\ge\tau$ is **not** a single comparison: Alice $(0,1,0,100),(0,100,0,1)$ vs Bob $(10,1,0,1),(0,1,10,1)$ at $\tau=1$ yields Boolean matrix `[[1,0],[0,1]]` (non-Ferrers!). |
| Interleaved non-associative floating-point summation across Alice/Bob indices | **No** | Order-dependent rounding breaks additive split $A+B$. |

---

## 7. Literature Check (Ding arXiv:2611.39147 and Related Work)

- **Youlong Ding**, *Average-Case Lower Bounds For Sparse-Attention LLMs (Or: Why Open-Source LLMs Are Falling Behind?)*, [arXiv:2611.39147](https://arxiv.org/abs/2611.39147) (Nov 2026):
  - Formalizes multi-layer dynamic Top-$k$ sparse attention ("Sparse Transformer", subsuming DSA, blockwise indexers, sliding-window hybrids) with $O(1)$ indexers per layer and **polylogarithmic hidden-state bit capacity**.
  - Proves an unconditional average-case lower bound on **Andreev's function** (which a 2-layer *dense* transformer computes with 100% accuracy at width $O(\log n)$): for constant depth $L \ge 2$, accuracy is $\le \frac{1}{2} + n^{-\Omega(1)}$ unless $k = \Omega(n^{1/(L-1)})$.
  - Technique: Andreev random-restriction compression + **Top-$k$ Switching Lemma (Lemma 5.1)** generalizing Håstad's switching lemma + final-layer constant-key pruning.
- **Comparison with `sprint/ranked.md`**:
  - `ranked.md` studies **Match3 modulo $N^4$** with **unbounded hidden-state bit capacity** and arbitrary local maps, where the matching $g=\sqrt{N}$ block-tree upper bound shows $b = \Theta_D(N^{1/(2D-2)})$ is **tight** (explaining the exponent $1/(2D-2)$ vs Ding's $1/(L-1)$ under bounded state capacity).
  - Lemma (4) in `ranked.md` extends the switching encoding to **simultaneous multi-head quotas** ($B = 1 + \sum_h k_{ah}$) without a per-head logarithmic factor.
  - Theorem (2) in `ranked.md` handles a **hybrid dense final layer** via adaptive elimination + real-comparison direct product (`gt-product.md`), which is outside Ding's pure sparse-attention framework.
- **Foundational citations checked**: Rossman ([arXiv:2012.05132](https://arxiv.org/abs/2012.05132)) for decision-list switching/shrinkage; Klauck ([arXiv:0908.2940](https://arxiv.org/abs/0908.2940)) and Chattopadhyay–Lovett–Vinyals (CCC 2019) for the Disjointness direct product and comparison-tree potential split; Sanford et al. (2023) and Kozachinskiy et al. (2025) for Match3 and one-layer transformer lower bounds.

---

## 8. Improvement with Multiple Dense Layers & Sharp Barrier Counterexamples

### 8.1 Theorem M (Multi-Dense-Layer Hybrid Lower Bound)
Consider a hybrid network on $N$ rows solving Match3 modulo $M=N^4$ (even single-target, with or without reuse, on distinct inputs, probability $\ge 2/3$):
1. A prefix of $D_1 \ge 0$ **ranked layers** (unbounded states, arbitrary local maps), with parameter $A = \min(A_{D_1}, A'_{D_1})$.
2. An arbitrary interleaved sequence of $K-1 \ge 0$ intermediate **dense softmax layers**, each of either type:
   - **Type S (Smooth / low-concentration dense layer $a$)**: exact softmax with $N \sum_j w_j^2 \le \Lambda_a$, value magnitudes $\le V$, output state width $m_a p_a$ bits, and stability tolerance $\eta_a V$ per coordinate (arbitrary number of distinct queries up to $N$).
   - **Type Q (Query-capped / low-diversity / register dense layer $a$)**: arbitrary concentration ($\Lambda_a$ unbounded) and zero smoothness ($\eta_a=0$), with 1-row comparison cost $C_a$ and either:
     - (Q1) publicly known query alphabet of size $\le Q_a$ ($\tilde{C}_a := Q_a C_a$), or
     - (Q2) at most $d_a$ distinct realized $s_q$-bit queries on valid inputs ($\tilde{C}_a := d_a(2 s_q + C_a)$), or
     - (Q3) at most $r_a$ designated register/CLS rows attending densely whose outputs are broadcast to all rows ($\tilde{C}_a := r_a(C_a + s_{\text{state}})$, or $r_a(C_a+1)$ when registers read only their own pre-dense private bit).
3. A final **completely unrestricted dense softmax layer** (1-row comparison cost $C_{\text{final}}$, no query cap, no smoothness, no $\Lambda$ bound).

**Theorem M.** *On Match3 modulo $N^4$,*
$$A^2 \left(1 + \sum_{a \in \text{Type S}} \frac{\Lambda_a}{\eta_a^2}\, m_a p_a \log(2 N D H m) + \sum_{a \in \text{Type Q}} \tilde{C}_a + C_{\text{final}}\right) = \Omega(N).$$

**Proof.** Use the exact hard input cube of `ranked.md` (lines 120–124) with $r = \Theta(N/A^2)$ and majority amplification over $K_{\text{rep}}=O(1)$ runs.
1. Run adaptive elimination on the $D_1$ ranked layers, truncating at $\varepsilon r$ bits (answering **yes** on truncation; probability $\le 1/100$ under $\mu_0$). On success, every row $j \in [N]$ is owned exclusively by Alice ($j \in S_A$) or Bob ($j \in S_B$), with partition $(S_A, S_B)$ public.
2. Induct through the $K-1$ intermediate dense layers while **preserving the ownership invariant** (each row in $S_A$ is known to Alice given the public transcript; each row in $S_B$ is known to Bob given the public transcript):
   - **At a Type-S layer $a$**: Draw $O(\log(2 N D H m K_{\text{rep}}))$ public batches of $\lceil 256 \Lambda_a / \eta_a^2 \rceil$ uniform row indices from $[N]$. For each sampled index $j$, its owner ($S_A$ or $S_B$) sends row $j$'s current $(m_a p_a)$-bit state. Using the public sampled states, Alice computes exact next states for all $i \in S_A$ and Bob for all $i \in S_B$ via coordinatewise median-of-means (as in `direct-product.md` lines 52–58, failing with probability $\le \frac{1}{200 K_{\text{rep}} K}$). Ownership $(S_A, S_B)$ is preserved.
   - **At a Type-Q layer $a$**:
     - Under (Q1): Evaluate the 1-row comparison protocol on every $q \in \mathcal{Q}_a$ publicly ($Q_a C_a$ comparisons); every row updates locally from its own state and the public table $y_a(\cdot)$.
     - Under (Q2): Alice sends her $\le d_a$ distinct realized queries ($\le d_a s_q$ bits), Bob sends his ($\le d_a s_q$ bits), and they evaluate the $\le d_a$ union queries ($d_a C_a$ comparisons); every row updates locally.
     - Under (Q3): The owners of the $r_a$ register rows disclose their queries (at most $r_a$ bits if controlled by single private bits, or $r_a s_{\text{state}}$ bits in general), evaluate their $r_a$ dense attention outputs ($r_a C_a$ comparisons) publicly, and all $N$ rows update locally.
     In all three cases, $(S_A, S_B)$ is preserved with zero error.
3. **Final layer**: Disclose the target row's private state/bit (making its query public; if the target stayed univariate through Type-Q/S layers, revealing its 1 private bit makes its full history across all intermediate layers public!), and run the 1-row comparison protocol at the target in $C_{\text{final}}$ comparisons.
4. Total cost per run is $\varepsilon r + O(1 + \sum_{a \in S} \Lambda_a \eta_a^{-2} m_a p_a \log(2NDHm) + \sum_{a\in Q} \tilde{C}_a + C_{\text{final}})$. Applying `gt-product.md`'s signed comparison inequality $\mu_0(E) \le 4\mu_1(E) + 100^h (r+1)^3 2^{-\gamma r/8}$ forces the parenthesis to be $\Omega(r) = \Omega(N/A^2)$. $\square$

**Why Theorem M improves over `ranked.md`:** Simulating $D_2$ smooth dense layers via `ranked.md`'s exponential-clock reduction multiplies $A$ by $(H\eta^{-2}\log N)^{D_2}$, degrading the $W$-exponent exponentially in $D_2$ to $1/(2D_1+2D_2+1)$. Theorem M keeps the $D_2$ smooth (and $Q$-capped) dense layers **additive** outside $A^2$: for $D_1$ ranked + $D_2$ constant-$\Lambda,\eta$ smooth dense + 1 unrestricted dense, the exponent remains $1/(2D_1+1)$ up to logarithms!

### 8.2 Barrier Counterexample 1: Order Asymmetry (`Dense -> Ranked`)
A **1 Dense Layer $\to$ 1 Ranked Layer** network solves **all-target** Match3 modulo $N^4$ deterministically (both reuse and distinct-index) with:
- **Layer 1 (Dense)**: Partition $[N]$ into $g=\lfloor\sqrt{N}\rfloor$ public blocks $B_0,\dots,B_{g-1}$ of size $\le s=\lceil N/g\rceil$. Assign $g^2 \le N$ workers to ordered pairs $(u,v)$. Worker $(u,v)$ uses **$H_1=2$ heads** of width **$m_1=s=\lceil\sqrt{N}\rceil$** (head 0 attends uniformly over $B_u$, head 1 over $B_v$; source $j$ at offset $t$ in its block writes $x_j$ in coordinate $t$ and $0$ elsewhere). Exact recovery takes $p_1=O(\log N)$ bits ($C_1 = O(\sqrt{N}\log N)$) in **both** `RealHead` and `FullHead` (with $e_j \in \{0,1\}$!).
- **Layer 2 (Ranked, $b_2=1$)**: Each target $i$ ranks first any worker $(u,v)$ whose stored pair of blocks contains a valid matching pair for $x_i$.

Thus $(1+b_2)^2 (C_1+1) = O(\sqrt{N}\log N) \ll N$, proving **layer order cannot be reversed** in (2). (Verified in `test_barrier_1_dense_then_ranked` across 240 exact instances.)

### 8.3 Barrier Counterexample 2: Two Unrestricted Dense Layers Break Single-Target Bounds
A **1 Ranked Layer ($b_1=1$) $\to$ 2 Unrestricted `RealHead` Dense Layers** network (or 3 dense layers with $W=O(\log N)$) solves **single-target** Match3 modulo $N^4$ **deterministically on ALL inputs** (arbitrary duplicates, both distinct-index and reuse):
- **Layer 1 (Ranked, $b_1=1$)**: Every row $j \in [N]$ selects target row $0$ and stores $(x_j, x_0)$; each $j \ge 1$ sets $w_j = (-x_0-x_j) \bmod M$.
- **Layer 2 (Dense `RealHead`, $H_2=1, m_2=4, p_2 = 8\log_2 N + 6$, so $C_2 = O(\log N)$)**:
  Set $\beta = \ln(8 N M^2)$ and $\gamma = \beta M^2 + \beta$. For row $j \ge 1$, use shift-equivalent quadratic scores $\tilde{s}_{jk} = -\beta(x_k - w_j)^2 - \gamma \mathbf{1}[k=0]$ (from 3D dot product $Q_j = (2\beta w_j, -\beta, -\gamma)$ and $K_k=(x_k, x_k^2, \mathbf{1}[k=0])$) with values $v_k = (x_k, x_k^2, k, k^2)$.
  - If no $k\neq 0$ has $x_k=w_j$: $p_0 \le (8NM^2)^{-1} \implies \mathbb{E}[(X-w_j)^2] \ge 7/8$.
  - If $S_j = \{k \ge 1 : x_k=w_j\} \neq \emptyset$: $p_{\text{bad}} \le (8M^2)^{-1} \implies \mathbb{E}[(X-w_j)^2] \le 1/8$. Moreover, if $S_j=\{j\}$ then $\mathbb{E}[(K-j)^2] \le 1/8$, whereas if $S_j \setminus \{j\} \neq \emptyset$ then $|S_j\setminus\{j\}| \ge |S_j|/2 \implies \mathbb{E}[(K-j)^2] \ge \frac{1}{2}(1 - p_{\text{bad}}) \ge 7/16$.
  - Monotone quantization of $(\mu_1,\mu_2,\mu_3,\mu_4)$ to steps $(32M)^{-1}, 16^{-1}, (32N)^{-1}, 16^{-1}$ perturbs each second moment by at most $1/8$, leaving gaps $[0,1/4]$ vs $[3/4,\infty)$ and $[0,1/4]$ vs $[5/16,\infty)$. Row $j$ sets $\mathrm{flag}_j=1$ iff both checks pass. (Reuse variant omits $\gamma$ and $(k,k^2)$, needing only $m_2=2$.)
- **Layer 3 (Dense `RealHead`, $H_3=1, m_3=1, p_3=1$, so $C_3=1$)**: Target $0$ attends uniformly over $\mathrm{flag}_j$ and thresholds at $\tau = 1/(2N)$.

Verified 100% exact across 213 adversarial cases (including self-matches, duplicates, $x_0=w_j$, and flanking non-matches $w_j \pm 1$) in `test_barrier_2_ranked_two_dense`. This proves that without Type-S ($\Lambda,\eta$) or Type-Q ($Q_a/d_a/r_a$) constraints on intermediate dense layers, **no single-target lower bound** can extend (2) to $\ge 2$ unrestricted dense layers.
