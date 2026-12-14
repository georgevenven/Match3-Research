# Independent Adversarial Review of `sprint/ranked.md`

## Verdict

**Both lower bounds (1) $A_{D-1}^2 + A_D = \Omega(N)$ and (2) $A_{D-1}^2(C+1) = \Omega(N)$ in [ranked.md](../ranked.md) are mathematically sound.** No fatal gaps or counterexamples were found across the decision-list compilation, switching-lemma encoding, moment conversion, whole-cube induction, deterministic reveal-and-charging protocol, or 5-position small-cube coupling.

Below are: (i) audit of each proof component, (ii) minor exposition/constant nits, (iii) matching upper bounds proving optimality of the exponents, (iv) concrete sharpenings, (v) prior literature comparison, and (vi) enumerative stress-test results.

---

## 1. Component-by-Component Audit

1. **Decision-list compilation (Line 49).**
   - Given depth-$\le u$ decision trees for all rows at layer $a-1$, enumerating all non-contradictory tuples $(\pi_r, (j_{h,q}, \pi_{h,q}))$ (with distinct indices within each head and scores in decreasing order within each head) and sorting lexicographically by concatenated priority lists produces an exact width-$(1+b_a)u$ multi-valued decision list computing the enriched record $R_a(r)$.
   - Mutual exclusivity of leaves of $T_{a-1,r}$ ensures cross-leaf sorting is exact; public dummies have depth-0 trees and preserve width $\le (1+b_a)u$.
   - *Essential assumption*: strict tie-breaking (cannot average ties as in AHAT, which breaks both bounded-width lists and "no view of losers").

2. **Multi-valued decision-list switching lemma (Lines 43–47).**
   - The canonical decision tree queries all remaining variables of the first non-falsified term before checking satisfaction, so every root-to-leaf path is a sequence of full query blocks.
   - For fixed block-sum $a \ge s$, encoding $\rho \mapsto (\rho', \text{aux})$ with $\rho'$ setting the $a$ queried stars to satisfy their blocks is strictly injective: at each step the active term is uniquely the first satisfied (and first non-falsified) term under the restored partial assignment.
   - Auxiliary count is $\le w^a \cdot 2^{a-1} \cdot 2^a = \frac{1}{2}(4w)^a \le (4w)^a$, and probability ratio is $(2p/(1-p))^a$, yielding $\Pr[\text{depth} \ge s] \le \sum_{a \ge s} (8pw/(1-p))^a$. With $p = 1/(128w)$, $8pw/(1-p) \le 8/127 < 1/15$, giving $\le 2 \cdot 15^{-s} \le 2 \cdot 8^{-s}$.

3. **Layer composition & moment argument (Lines 51–53).**
   - Composing independent restrictions $\rho_1 \circ \dots \circ \rho_l$ yields an independent $p_*$-restriction with $p_* = 1/A_l$.
   - Union bound over $N$ rows and $l-1 < D$ preceding levels gives failure probability $\le 2ND \cdot 8^{-T}$. With $T = \lceil 6\log_2(2N)\rceil$ and $D \le \log_2 N$, $N^2 \cdot 2ND \cdot 8^{-T} = o(1)$, so $E[\text{depth}^2] = O(1)$.
   - On a live 2-face $(i,j)$ depending on both variables, the first queried variable among $\{i,j\}$ is queried on all 4 vertices, and the second on at least 2 of the 4 vertices (so factor $1/2$ holds, sharpening Line 53's $1/4$). Including pairs containing the tested row $r$ itself automatically covers Line 41.

4. **Whole-cube induction from 2-faces (Lines 57–61) & 3-planting (Lines 65–69).**
   - Single-switch dependence on all weight-$\le 2$ faces at $0^M$ forces a unique dependency $d(l,r)$ ($|d(l,r)| \le 1$) per record across all weight-$\le 2$ vertices.
   - Enrichment guarantees $d(l-1, r) \subseteq d(l, r)$ and $d(l-1, w_q) \subseteq d(l, r)$ for baseline winners $w_q$. For any target $U$ and candidate $j$, $V_j = (U \cap d(l,r)) \cup (U \cap d(l-1,j))$ has weight $\le 2$ and satisfies $V_j \cap d(l,r) = U \cap d(l,r)$, preserving all winner records and loser comparisons on $U$.
   - Enrichment is **strictly necessary**: without it, a top-3 layer can be constant on all weight-$\le 2$ vertices yet flip on $111$ (verified in `stress_test.py`).
   - Both (1) and (2) also hold for *global single-bit decision Match3* at a fixed output position $r^*$ (for (1), excluding $r^* \in \{i_1,i_2,i_3\}$ at cost $3/N$ and union-bounding over the 9 proper edges).

5. **Reveal protocol, 5-position small cube, and dense final layer (Lines 72–111).**
   - At the earliest level $l$ with a multi-bit record $R_l(i)$, either $R_{l-1}(i)$ depends on one bit $u$ (always flips $R_l(i)$) or $R_{l-1}(i)$ is constant and the maximum-priority nonconstant source $j^*$ (depending on $u$) must rank in top-$k$ at its maximizing setting for every setting of other free bits, so flipping $u$ always changes $R_l(i)$.
   - Fixing $u$ to a value where $R_l(i)$ still varies leaves $R_{l-1}(i)$ constant and all candidates $\le 1$-dependent; if no single flip $v$ from the actual assignment changed $R_l(i)$, priority comparison would force constancy across the whole subcube. Thus some $v$ forms a chargeable $(u,v)$ face at the actual assignment, and $u$ is never reused.
   - The 5-position small cube $\{p^*, L_{d_1}, R_{d_1}, L_{d_2}, R_{d_2}\}$ cleanly handles the mate-already-on correlation: outside $Q$, disjointness ensures all observations are independent uniform even given $z$; inside $Q$, alternatives are pairwise independent uniform, so all $\le 10$ weight-2 faces obey (3).
   - Summing over $\binom{2r}{2}$ pairs bounds $E[\text{reveals}]$ under $\mu_0$ by $O(r^2 A^2/N) = O(cr)$, allowing $r = \Theta(cN/A^2)$ (beating the naive zero-collision $r = \Theta(\sqrt{N}/A)$ barrier!) and plugging directly into the signed comparison-tree bound $\mu_0(E) \le 4\mu_1(E) + 100^h (r+1)^3 2^{-\gamma r/8}$ from [gt-product.md](../gt-product.md).

---

## 2. Minor Exposition & Technical Nits

1. **Citation mismatch on Line 26:** Line 26 cites `direct-product.md` right after stating $C = O(Hmp)$ for exact internal softmax. In `direct-product.md`, exact softmax costs $Hmp\log(2N)$ (bit-simulated comparisons); removing the $\log(2N)$ factor to get $O(Hmp)$ relies on the real-comparison model of `gt-product.md` (Line 105).
2. **Tighter $D=2$ dense-last-layer statement (Line 26):** For $D=2$ with exact internal softmax, $A_1 = 128(1+b_1)$ has *no* $T = \log N$ factor and $C = O(Hmp)$ has *no* $\log N$ factor, so $(1+b_1)^2(Hmp+1) = \Omega(N)$ holds **without any logarithmic loss** ($\Omega(N^{1/3})$ true cube root, not merely "up to logarithms").
3. **Global vs. per-row Match3 (Lines 3, 65–69):** Line 65 tests the random target row $i_1$ (per-row Match3); noting that the same proof applies to a fixed output row (global Boolean Match3) strengthens the statement slightly.

---

## 3. Optimality (Matching Deterministic Upper Bounds) & Sharpenings

### Matching Upper Bounds for (1)
Partition the $N$ positions deterministically into $\sqrt{N}$ blocks of size $\sqrt{N}$ (using public positions, infinite precision, arbitrary local maps):
- **Regime 1 ($b_D = 1$, matching $A_{D-1}^2 = \Omega(N)$):** In layers $1, \dots, D-1$, build a balanced fan-in tree of degree $N^{1/(2D-2)}$ so each row $r = (p,q) \in [\sqrt{N}]^2$ collects blocks $B_p$ and $B_q$ ($\prod_{a=1}^{D-1} b_a = 2\sqrt{N}$). At layer $D$, a single top-1 head ($b_D = 1$) checks whether $x_{r^*}$ matches any pair in $B_p \times B_q$.
  - For $D=2, b_2=1$: achieves $b_1 = 2\sqrt{N}$, matching (1)'s $b_1 = \Omega(\sqrt{N})$ **up to a constant factor (no log gap)**.
  - For any fixed $D \ge 2$: achieves $b_a = O(N^{1/(2D-2)})$, proving the exponent $1/(2D-2)$ is **exact**.
  - For constant $b_a = 2$: achieves $D = \frac{1}{2}\log_2 N + O(1)$ (vs. lower bound $\Omega(\log N / \log\log N)$).
- **Regime 2 (matching $A_D = \Omega(N)$):** If $\prod_{a=1}^{D-1} b_a = M \le \sqrt{N}$, collect blocks of size $M$ in layers $1,\dots,D-1$ and read $b_D = N/M$ block-representatives at layer $D$, giving $M \cdot b_D = N$. Thus **both terms** of $A_{D-1}^2 + A_D = \Omega(N)$ are tight up to log factors.
- **Dense last layer ($D=2$):** The same $b_1 = 2\sqrt{N}$ prefix plus a 1-head, 1-bit exact softmax layer ($C = O(1)$) gives $b_1^2(C+1) = \Theta(N)$, matching (2) at $C = O(1)$.

### Sharpenings
1. **Constants & log-factor base:** In Line 47, $p = 1/(128w)$ actually yields base $15$ ($8/127 < 1/15$), so $T = \lceil \log_{15}(2N^3 D) \rceil \approx 0.8\log_2 N$ already gives $N^2 \cdot 2ND \cdot 15^{-T} = O(1)$. Tuning $p = 1/(17w)$ with $T = \lceil 4\log_2(2N) \rceil$ reduces the per-layer factor $p^{-1}T$ from $768\log_2(2N)$ to $68\log_2(2N)$ (>11× tighter per layer). Also Line 53's factor $4$ sharpens to $2$ (at least 2 of 4 vertices query both $i$ and $j$), and `depth` sharpens to path length.
2. **Generalization to Match-$(2t+1)$:** On $(2t+1)$-SUM mod $N^{2t+2}$, bounding $(t+1)$-way dependence via the $(t+1)$-st moment gives $|S \cup T_j| \le 2t < 2t+1$ and $A_{D-1}^{t+1} = \Omega(N^t)$, i.e. $A_{D-1} = \Omega(N^{t/(t+1)})$ (recovering $\sqrt{N}$ at $t=1$).

---

## 4. Strongest Prior Results (Skeptical Literature Check)

- **Sanford, Hsu, Telgarsky (NeurIPS 2023):** Introduced Match3; proved 1-layer softmax needs $Hmp = \Omega(N)$ via Set Disjointness; conjectured multi-layer hardness. **Sanford, Hsu, Telgarsky (ICML 2024):** Multi-layer transformers $\leftrightarrow$ MPC rounds (conditional on 1-vs-2 cycle).
- **Hahn (2020); Hao, Angluin, Frank (TACL 2022); Barceló, Kozachinskiy, Lin, Podolskii (ICLR 2024):** Constant-depth finite-alphabet UHAT $\subseteq \mathsf{AC}^0$ (and AHAT $\subseteq \mathsf{TC}^0$). Crucially, **cannot** give Match3 lower bounds because Match3 mod $N^4$ is already in $\mathsf{AC}^0$ (even depth-2 poly-size DNF on $O(\log N)$-bit inputs).
- **Amiri, Huang, Rofin, Hahn (ICML 2025):** Switching lemma for UHAT to prove Chain-of-Thought length lower bounds for non-$\mathsf{AC}^0$ tasks (e.g., Parity). **Barceló, Kozachinskiy, Steifer (2025/2026):** Exact equivalence between 1-layer UHAT CoT iterations and Ehrenfeucht–Haussler decision-tree rank.
- **Peng, Narayanan, Papadimitriou (2024); Chen, Peng, Wu (arXiv:2412.02975, Dec 2024):** Unconditional multi-layer lower bounds for *causal/decoder-only* transformers on sequential function composition (explicitly separated from bidirectional encoders).
- **Rossman (arXiv:2012.05132):** Decision-list / DNF shrinkage under $p$-random restrictions. **Klauck (arXiv:0908.2940 / 2010); Chattopadhyay, Lovett, Vinyals (CCC 2019):** Disjointness direct product & comparison-tree bounds.

**Gap filled:** No prior work proves unconditional multi-layer polynomial head/top-$k$ lower bounds for bidirectional (encoder) hard/ranked attention on Match3 (an $\mathsf{AC}^0$ task) with unbounded precision, nor for a ranked prefix feeding an unrestricted dense softmax last layer.

---

## 5. Enumerative & Adversarial Stress Tests ([stress_test.py](stress_test.py), [stress_test.txt](stress_test.txt))

All 6 suites passed with zero violations:
1. **Decision-list compilation (Line 49):** Exact match on all $2^4$ inputs across Layer 1 (top-2 + top-1) & Layer 2, with and without public dummies.
2. **Switching-lemma encoder/decoder (Lines 43–47):** Exhaustive over all $3^6 = 729$ restrictions for $w \in \{1, 2, 3\}$ and $s \in \{1, 2, 3\}$: 100% injective decode, $|\text{aux}| \le (4w)^a$, exact tail $\le 2 \cdot 8^{-s}$.
3. **Moment identity (Line 53):** Exact verification over all $2^5 \times 2^5$ mask/input pairs confirming $E[\text{live both}] = p^2 N(N-1)\Pr[\text{both}] = 0.3438 \le 2E[\text{len}(\text{len}-1)] = 0.5156 \le 4E[\text{depth}^2] = 3.9707$.
4. **Whole-cube induction (Lines 57–61):** Verified across 225 valid instances (33 unbiased $M=3, D=2$; 185 near-threshold $M=3, D=3$ with 101 propagated non-marked deps; 7 adversarial multi-head $M=4, D=3$ with 5 propagated non-marked deps) on all $2^M$ vertices; confirmed explicit counterexample when enrichment is omitted (top-3 state) and Line 115's blocker counterexample to deletion.
5. **Deterministic reveal rule & charging (Lines 78–85):** 1280 adversarial executions ($D_{\text{prefix}}=2, M=5$, multi-head `[[2,1],[2]]`, 5120 total reveals): 0 violations of always-flip or distinct-pair charging bound.
6. **5-cube pairwise independence & upper bound:** Exact pairwise uniformity verified over all $\binom{5}{2}=10$ pairs mod 7; deterministic 2-layer Match3 algorithm ($b_1 = 2\sqrt{N}, b_2 = 1$) verified on $N \in \{16, 25, 36\}$.
