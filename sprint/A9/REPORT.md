# Sprint A9: Independent Audit of `sprint/A8/verify_a8.py`, Fixed $O(\sqrt{N}\log N)$ 4-Layer Deterministic `PosFree` Model, and Genuine 3-Layer Randomized Improvement

## 1. Executive Verdict

1. **`sprint/A8/verify_a8.py` is FALSIFIED as written (6 explicit counterexamples/failures):**
   - Its 4-layer script does **not** simulate `work/PosFree.lean` (zero `Q/K/V` projections, zero softmax denominators, zero `TraceWords` checks, hidden global loops/widths) and **crashes with `AssertionError`** on valid inputs at $M = N^4$ in **both** Layer 2 and Layer 3 because its Hankel rank loop breaks early on vanishing leading minors over $\mathbb{F}_Q$ (`else: break` at L119).
   - Compiling A8's Layer 3 and Layer 4 into `work/PosFree.lean` fails on **both** `PosFree.fixed` (`FullHead.head`) and `PosFree.outputGrid` (`RealHead.head`): Layer 2 omits physical leaf populations $P(I)$ needed to unscale Layer 3's conditional means; Layer 4's $\mathbb{F}_Q$ Lagrange readout fails due to unknown per-head denominators $Z_s(J)$, empty-sender-set nearest-key leakage in `outputGrid`, and a false modular-cancellation bound (`sum <= N < Q`).
   - Even if repaired naively, A8's binary trie produces $K = \Theta(\sqrt{d}\log N)$ leaves on multi-spine inputs, forcing `jobs/worker` $= \Theta(\log^2 N)$, $H = \Theta(\log^2 N)$, $m = \Theta(\sqrt{N}\log^2 N)$, and true `PosFree.cost` $mpHD = \Theta(\sqrt{N}\log^5 N)$ — a $\Theta(\log^4 N)$ regression relative to `work/FiveMatrix.lean` ($D=5, H=28, mpHD=O(\sqrt{N}\log N)$).

2. **Fixed & Upgraded 4-Layer Deterministic `PosFree.lean` + `TraceWords` Theorem (Theorem A9-1):**
   Replacing A8's binary trie with a **constant-depth radix-$A$ trie** ($A = \lceil\sqrt{N}\rceil$, $h \le 8$ for $M \le N^4$) with **local greedy sibling super-cell packing**, **packed Prony** encoding $(d_I, P_I)$ with max-rank Hankel decoding, **greedy sorted merging** into $K \le 2\lfloor\sqrt{d}\rfloor+2$ blocks ($\le 4$ pairs/worker, $\le 7$ targets/pair), and **local-offset $0/1$ flags with rank-0 inactive-anchor split** yields an exact, explicit `PosFree.Model` for **both** `fixed R` and `outputGrid R`, **both** reuse and distinct-index Match3, with:
   $$D = 4,\qquad H \le 73 = O(1),\qquad m = O(\sqrt{N}),\qquad p = O(\log N),\qquad mpHD = O(\sqrt{N}\log N).$$
   This strictly improves `work/FiveMatrix.lean` in depth ($5 \to 4$) at the **same** optimal $mpHD = O(\sqrt{N}\log N)$, beating A8 by $\Theta(\log^4 N)$.

3. **Genuine 3-Layer Improvement & Deterministic 3-Layer Obstruction (Theorems A9-2 & A9-3):**
   - **Randomized 3-Layer (`PosFree.lean` + `TraceWords`, arbitrary multiplicities, both modes, reuse & distinct):** Using Baran-Demaine-Pătraşcu almost-linear hashing across $O(\log N)$ dyadic scales, Layer 1 broadcasts physical bucket sizes $P_{s,t}(u)$ and a deterministic splitting bit $\ell^*$ (for $d \ge 2$); Layer 2 fetches assigned triples **and** each row's own bucket (to learn its local offset $t_{s,t}(x_i)$) via Prony over a random prime $Q \in [N^8, 2N^8]$ whose Hankel determinant $\det(H_{B_{\mathrm{cap}}+1}) \equiv 0 \pmod Q$ certifies light buckets (probability $\ge 1 - O(N^{-6})$); Layer 3 routes $0/1$ flags via the $\ell^*$-bit inactive anchor. Total cost: $D = 3, H = O(\log^3 N), m = O(\sqrt{N}\log^3 N), p = O(\log N), mpHD = O(\sqrt{N}\log^7 N)$ (and $O(\sqrt{N}\log^3 N)$ on distinct inputs).
   - **Deterministic 3-Layer Obstructions:** Collapsing post-partition fetch+route into 1 layer is unconditionally blocked by `OneLayer.lower` / `IntervalLower.linear` ($\Omega(N)$); collapsing Layer 1+2 into 1-layer deterministic heavy-hitter/partition discovery is blocked by a generalized **non-uniform Garnaev-Gluskin** kernel barrier even for non-uniform softmax heads at any fixed query $x_0$.

---

## 2. Layer-by-Layer Audit & Explicit Counterexamples Against `sprint/A8/verify_a8.py`

| Check | `sprint/A8/verify_a8.py` Claim / Code | Audit Verdict & Concrete Counterexample |
|---|---|---|
| **Hankel Rank (`prony_recover_fq` L113–119)** | `if det_fq(H, Q) != 0: s_star = s; else: break` | **FALSIFIED (CE-1a & CE-1b):** Over $\mathbb{F}_Q$, intermediate leading principal minors $\det(H_s)$ can vanish mod $Q$ even when $\det(H_{s^*}) = \det(V)^2 \prod w_i \not\equiv 0 \pmod Q$. **CE-1a (Layer 3 crash):** $N=23, M=23^4=279841, Q=2097169$, `arr = [1000, 2183, 568] + [279840]*20` satisfies $\det(H_2) \equiv 0 \pmod Q$ while $s^*=3$, crashing `verify_a8.py` with `AssertionError`. **CE-1b (Layer 2 crash):** $N=21, M=21^4, Q=1048589$, 3 heavy singletons `(10000, 9465, 10379)` crash Layer 2 global Prony with `AssertionError`. |
| **Layer 1 (Binary Trie Counts)** | L269–289 computes `phys_counts` globally | **Derivable in `PosFree.lean`, but misses copy head & has $O(\log N)$ depth:** Using `MeanRank.first` with base $2$, $L+1$ heads ($L = 4\lceil\log_2 N\rceil$) recover $n_x$ and `phys_leaf_of[x]` in both modes; $|L_{\text{phys}}| \le L B_{\text{phys}} + 1$ holds. Missing explicit copy head for $x_i$ (`PosFree.step` has no residual). |
| **Layer 2 (Global Prony & Rank)** | L307 uses `max_s_global = len(phys_leaves_set)`; L321 recovers only $d_I$, never $P(I)$; L330 uses global `sorted(set(arr))` | **Hidden global state + missing $P(I)$:** `max_s_global` must be fixed worst-case $L B_{\text{phys}} + 2$ before input arrives. Omitting physical populations $P(I)$ makes Layer 3's conditional-mean inversion impossible in `outputGrid R` (and without `ExactGather` ticks in `fixed R`). Distinct rank $r(x)$ requires $L$ additional reweighted prefix heads + copy head. |
| **Layer 2→3 (Pruning & Cover)** | L359 $|L_{\text{dist}}| \le (L+1)B_{\text{dist}}+2$; L391 `jobs/worker <= (L+2)^2+4`; L439 `targets <= 9` | **Inequalities hold mathematically, BUT `jobs/worker = Theta(log^2 N)` is tight (CE-1f):** Multi-spine adversary ($N=224, L=32, B_{\text{dist}}=14$: 8 spines of 28 elements) forces $|L_{\text{dist}}|=120 > 8.6\sqrt{N}$ and `jobs/worker = 33`, proving $H = \Theta(\log^2 N)$, $m = \Theta(\sqrt{N}\log^2 N)$, and $mpHD = \Theta(\sqrt{N}\log^5 N)$. |
| **Layer 3 (Prony Bucket Fetch)** | L395–406 sums `px` directly mod $Q$, no softmax denominator | **Fails in `PosFree.lean` without $P(J)$:** Equality-key softmax returns $\mu_k(J) = \frac{1}{P(J)}\sum_{j \in J} (x_j^k \bmod Q) \in \mathbb{R}$, which cannot be reduced mod $Q$ without multiplying by the integer $P(J)$ first. Also drops unused-slot nonempty-key discipline and throws away multiplicities `rec.values()` (preventing distinct-index Match3). |
| **Layer 4 (Lagrange Accumulation)** | L458–476 accumulates `poly_sums[leaf]` mod $Q$ assuming `sum <= N < Q` | **FALSIFIED (CE-1c, CE-1d, CE-1e):** (1) Needs $H_4 = \Theta(\log^2 N)$ routing heads, not 1. (2) **CE-1c:** In `outputGrid R` (`RealHead.head`), an unmatched leaf query with no inactive anchor puts weight $\approx 1$ on the nearest non-matching key, producing false positives. (3) **CE-1d:** Softmax returns $\frac{1}{Z_s(J)}\sum_{j \in S_s(J)} \text{coeffs}(j, s)$ with unknown $Z_s(J) = \sum_{r:\text{dest}(r,s)=J} n_{x(r)}$ depending on unknown individual multiplicities, corrupting $\mathbb{F}_Q$ decoding. (4) **CE-1e:** Unreduced hit sum can reach $27 J_{\max} N \gg N$, falsifying A8's L410 comment. |

---

## 3. Fixed & Upgraded 4-Layer Deterministic Construction (Theorem A9-1)

### Theorem A9-1 (4-Layer $O(\sqrt{N}\log N)$ Deterministic Position-Free Match3)
For all $N \ge 2$, $2 \le M \le N^4$, both `PosFree.fixed R` (`FullHead.head`) and `PosFree.outputGrid R` (`RealHead.head`), and both reuse and distinct-index Match3 with arbitrary multiplicities, there exists an explicit 4-layer `PosFree.Model F H` satisfying `TraceWords.Fits S P T N M` with $|S| \le 2^p$:
$$D = 4,\qquad H \le 73,\qquad m = O(\sqrt{N}),\qquad p = O(\log N),\qquad mpHD = O(\sqrt{N}\log N).$$

### Proof Sketch & Exact Parameter Derivation
Set $A = \max(2, \lceil\sqrt{N}\rceil)$, $h = \lceil \log_A M \rceil \le 8$, $B_{\text{phys}} = \max(1, \lfloor\sqrt{N}\rfloor)$, and $S_{\max} = (2h+2)B_{\text{phys}} + 1 \le 18\sqrt{N}+1$. Choose prime $Q > \max(M h A + 10,\, 2N(N+1)^2 + 10) = O(N^{4.5})$ and grid scale $L_{\text{grid}} = \max(2, \lceil\log_2 Q\rceil + 2) = O(\log N)$, $R = 2^{L_{\text{grid}}} \ge 4Q$.

- **Layer 1 ($H_1 = h+1 \le 9$, $m_1 = O(\sqrt{N})$):** Identical to `FiveRank.first`: 1 copy head for $x_i$ and $h$ radix-$A$ prefix heads returning complete $A$-bin sibling histograms. Descending top-down recovers exact $c_h = N, c_{h-1}, \dots, c_0 = n_{x_i}$.
  - If $n_{x_i} > B_{\text{phys}}$, row $i$ forms heavy singleton cell $(lo=x_i, u^*=0, \text{span}=0)$.
  - Otherwise, there is a unique $u^* \in \{0, \dots, h-1\}$ with $c_{u^*+1} > B_{\text{phys}} \ge c_{u^*}$. All rows exiting heavy parent $v = (u^*+1, \text{pref}(x_i, u^*+1))$ see the exact same sibling histogram $(c_0, \dots, c_{A-1})$ and run deterministic greedy packing on non-heavy digits separated by heavy children ($c_b > B_{\text{phys}}$), forming pairwise disjoint integer intervals $[lo, hi]$ of physical weight $\le B_{\text{phys}}$.
  - **Super-cell count bound:** Let $H_u \le B_{\text{phys}}$ be the number of heavy nodes at level $u$ ($H_0 = 1$ at root $u=h$). At level $u$, removing heavy children creates $\le H_u + H_{u+1}$ maximal light runs; greedy packing ensures consecutive super-cells sum to $> B_{\text{phys}}$, yielding $\le 1 + 2 W_{\text{run}}/(B_{\text{phys}}+1)$ cells per run. Summing over all $h$ levels ($\sum W_u \le N$) plus depth-$0$ heavy singletons gives:
    $$|L_{\text{phys}}| \le 1 + 2h B_{\text{phys}} + 2 B_{\text{phys}} = (2h+2)B_{\text{phys}} + 1 = S_{\max}.$$
  - Injective ID $\text{cid} = (lo \cdot h + u^*)A + \text{span} < M h A < Q$ (since $lo \le \min_{x \in I} x < M$).

- **Layer 2 ($H_2 = h+2 \le 10$, $m_2 = O(\sqrt{N})$):**
  - $h$ reweighted radix-$A$ heads (`FiveRank.second`) + copy head for $(x_i, \text{cid}_i, c_1, \dots, c_{h-1})$ compute exact distinct rank $r(x_i) \in [0, d)$ and diversity $d$.
  - 1 uniform head computes $2S_{\max}+1$ global moments with **packed weights** $w_{\text{pack}}(x) = (N+1)\lfloor(N+1)/n_x\rfloor + 1$. For every $I \in L_{\text{phys}}$, $w_I = (N+1)w_I^{\text{dist}} + P(I) < Q$ satisfies $P(I) = w_I \bmod (N+1)$ and $d_I = \lfloor (w_I/(N+1) + N)/(N+1)\rfloor$ **exactly** (since $0 \le d_I(N+1) - w_I^{\text{dist}} \le P(I) - d_I \le N-1$).
  - Every row runs **fixed** Prony (searching downward from $S_{\max}$ to $1$ for the largest $s^*$ with $\det(H_{s^*}) \not\equiv 0 \pmod Q$), recovers all of $(L_{\text{phys}}, d_I, P_I)$ sorted by $lo$, and greedily merges adjacent cells while $d \le B_{\text{dist}} = \max(1, \lfloor\sqrt{d}\rfloor)$ into $K$ disjoint blocks $L_{\text{dist}}$.
  - Every consecutive pair sums to $> B_{\text{dist}}$, so $K \le \min(d,\, 2\lfloor\sqrt{d}\rfloor+2)$, every block has $d_m \le B_{\text{phys}}$, known $P_m = \sum_{I \subseteq J_m} P_I$, and known `start_rank[m]`, giving every row its exact local offset $t_i = r(x_i) - \text{start\_rank}[m_i] \in [0, B_{\text{phys}})$.
  - **Constant jobs & targets:** For all $d \ge 1$, $\lceil \frac{K(K+1)}{2d}\rceil \le 4$ pairs per worker (checked directly for $d \le 8$; for $d \ge 9$, $(2\sqrt{d}+2)(2\sqrt{d}+3) \le 8d$). By Largest-Interval Additive Cover, for each unordered pair $(v, t)$ with $w_{\max} = \max(w_v, w_t)$, at most $1$ disjoint block of width $\ge w_{\max}$ hits wrap $0$ and at most $3$ hit each of wraps $1, 2$ (interior length $\le 2w_{\max}-3$ holds $\le 1$ full block), giving $\le 7$ targets/pair ($\le 9$ blocks/pair).

- **Layer 3 ($H_3 = 4 \cdot 9 + 1 = 37$, $m_3 = O(\sqrt{N})$):**
  - 36 equality-key heads (key $= m_j \in [0, K)$; unused slots query nonempty block $0$) fetch $2B_{\text{phys}}+1$ moments $x_j^k \bmod Q$, unscaled by the known $P_m$ (`MeanOps.scaled` error $< 1/4$ in both modes!).
  - Fixed Prony recovers exact multisets $\{x: n_x\}$ (supporting both reuse and distinct-index Match3!) and builds $0/1$ local-offset hit vectors `flag[0..B_phys-1]`.

- **Layer 4 ($H_4 = 2 \cdot 36 + 1 = 73$, $m_4 = O(\sqrt{N})$):**
  - 72 routing heads (36 destination slots $\times$ rank-0 inactive-anchor bit $b \in \{0, 1\}$, `FiveLast.lean`) sum their $0/1$ flag responses directly into the same $B_{\text{phys}}$ coordinates; 1 copy head carries $(x_i, d, t_i)$.
  - For $d = 1$, row $i$ answers locally (`3*x_i % M == 0`, plus `N >= 3` for distinct). For $d \ge 2$, both $r=0$ and $r>0$ are nonempty, so every head has a guaranteed inactive anchor. Since `Grid.q_nonneg` ensures all heads return $\ge 0$ and `MeanOps.error` gives $\le 1/(4R)$ on zero heads, $N \cdot \text{sum} \le 72N/(4R) < 1/4$ on NO and $> 1 - N/(4R) > 3/4$ on YES (`MeanOps.positive` separates at $1/2$).

- **`TraceWords` compliance:** All `Q, K, V` matrices are $\{0, 1\}$-selectors (`PortMatrix.lean`), keys/values $\le Q < R$, logits $\in [-192 L_{\text{grid}} R^2, 0]$, raw sums $\in [0, 72R]$ on the $R^{-192}$ grid, giving $|S| \le 2^{385 L_{\text{grid}} + 16} \implies p = O(\log N)$ and $mpHD = O(\sqrt{N}\log N)$.

---

## 4. Genuine 3-Layer Improvement (Theorem A9-2) & Deterministic Obstructions (Theorem A9-3)

### Theorem A9-2 (3-Layer Randomized `PosFree` Match3 with Arbitrary Multiplicities)
With public randomness, for all $N \ge 2$, $M \le N^4$, arbitrary multiplicities, both reuse and distinct-index Match3, and both `fixed R` and `outputGrid R` under `TraceWords.Fits`, a **3-layer** `PosFree.Model` solves all $N$ outputs simultaneously with probability $\ge 1 - O(N^{-2})$ at:
$$D = 3,\qquad H = O(\log^3 N),\qquad m = O(\sqrt{N}\log^3 N),\qquad p = O(\log N),\qquad mpHD = O(\sqrt{N}\log^7 N).$$
*(On distinct inputs $n_x = 1$, `UniqueRank` collapses scales and pair sampling to $H = O(\log N), m = O(\sqrt{N}\log N), mpHD = O(\sqrt{N}\log^3 N)$.)*

**Key Innovations:**
1. **Baran-Demaine-Pătraşcu almost-linear hashing** $h_{s,t}(x) = \lfloor ((a_{s,t} x) \bmod P_{\text{hash}}) \cdot q_s / P_{\text{hash}}\rfloor \in [0, q_s)$ across dyadic scales $q_s = \lceil\sqrt{2^s}\rceil$ ($T = O(\log N)$ hashes/scale) gives $O(1/q_s)$ pairwise collision probability and $\le 5$ carry-shift target buckets per wrap ($\le 15$ total), avoiding the $\log^2 N$ pair blowup of random primes.
2. **Layer 1 (Uniform Broadcast + Splitting-Bit Anchor):** Broadcasts exact physical counts $P_{s,t}(u)$ (total $\sum_s T q_s = O(\sqrt{N}\log N)$ slots) **and** the $L$ bit-means $\frac{1}{N}\sum_j \text{bit}_\ell(x_j)$. If $d \ge 2$, the first bit $\ell^*$ with $0 < \text{mean} < 1$ is identical at all rows and guarantees both $\text{bit}_{\ell^*}=0$ and $\text{bit}_{\ell^*}=1$ are nonempty — providing an inactive anchor in Layer 3 **without computing rank**.
3. **Layer 2 (Self-Bucket Offset + Random-Prime Hankel Certification):** Each row fetches $O(\log N)$ randomly assigned bucket-triples per $(s, t)$ **and its own bucket** $u_i = h_{s,t}(x_i)$ using $2 B_{\text{cap}} + 2$ moments over a uniform random prime $Q \in [N^8, 2N^8]$ ($B_{\text{cap}} = \Theta(\sqrt{N})$). For any overfull bucket ($d_{s,t}(u) > B_{\text{cap}}$), the integer Hankel matrix $H_{B_{\text{cap}}+1} = V \operatorname{diag}(w) V^T$ is strictly positive definite over $\mathbb{R}$, so $0 < \det(H_{B_{\text{cap}}+1}) \le (N M^{2 B_{\text{cap}}})^{B_{\text{cap}}+1} = 2^{O(N\log N)}$, which has $O(N)$ prime divisors in $[N^8, 2N^8]$. Hence $\Pr[Q \mid \det(H_{B_{\text{cap}}+1})] = O(N^{-7}\log N)$: overfull buckets at scales $2^s \ll d$ are rejected with zero false positives, while every light bucket yields exact $\{x: n_x\}$ and row $i$'s own local offset $t_{s,t}(x_i)$.
4. **Layer 3:** Routes $0/1$ local-offset flags with the $\ell^*$-bit inactive-anchor split and reads via `MeanOps.positive`.

### Theorem A9-3 (Barriers Against Deterministic 3-Layer Partition Solvers & Honest Gap)
1. **Post-partition collapse impossible (`Layer 3 + Layer 4 -> 1 layer`):** On uniform-spacing Conv-3SUM instances ($x_j \in [j\Delta, (j+1)\Delta)$), ranks and block partitions are known purely locally before Layer 1; any 1-layer solver after partition discovery implies a 1-layer Match3 solver, unconditionally requiring $mHp = \Omega(N)$ (`work/IntervalLower.lean`, Sanford-Hsu-Telgarsky 2023).
2. **Pre-partition collapse blocked for linear/Layer-1 heavy-hitter discovery (`Layer 1 + Layer 2 -> 1 layer`):** For any fixed query row $x_0$ and arbitrary non-uniform Layer-1 softmax heads $h \in [H]$, the map $\Phi: \mathbb{R}^M \to \mathbb{R}^{2Hm+1}$ sending frequency vector $\mu \mapsto (\sum_x \mu_x,\; (\sum_x w_h(x)\mu_x,\, \sum_x w_h(x)V_h(x)\mu_x)_h)$ has kernel dimension $\ge M - (2Hm+1)$. By Garnaev-Gluskin (1984), $\ker(\Phi)$ contains a vector $z = z^+ - z^-$ with $\|z\|_\infty / \|z\|_1 = \Omega(\sqrt{\log(eM/2Hm)/(2Hm)})$, producing equal-size multisets $X^+, X^-$ with **identical** Layer-1 outputs at $x_0$ yet a heavy hitter of mass $\gg \sqrt{N}$ in $X^+$ absent from $X^-$ whenever $Hm = o(N)$. Static hash grids are similarly killed by the Adversarial Union Killer ($T = \Omega(\sqrt{N})$).
3. **Honest Gap:** Separating arbitrary unconstrained deterministic 3-layer `PosFree.Model`s (not factoring through explicit partition discovery) from $O(\sqrt{N}\operatorname{polylog} N)$ remains open, as total cross-row bandwidth $N \cdot m = N^{1.5}$ exceeds input entropy $4N\log N$.

---

## 5. Prior Art & Cost Comparison

| Construction | Regime | $D$ | $H$ | $m$ | $p$ | `PosFree.cost` ($mpHD$) | Modes / Status |
|---|---|---|---|---|---|---|---|
| Sanford-Hsu-Telgarsky (2023) | 1-layer LB | $1$ | — | — | — | $\Omega(N)$ | Lower bound |
| `work/FiveMatrix.lean` | Det, arbitrary mult | $5$ | $28$ | $O(\sqrt{N})$ | $O(\log N)$ | $O(\sqrt{N}\log N)$ | Verified Lean (`fixed` & `outputGrid`) |
| `sprint/A8/verify_a8.py` | Det (claimed) | $4$ | $\Theta(\log^2 N)$ | $\Theta(\sqrt{N}\log^2 N)$ | $O(\log N)$ | $\Theta(\sqrt{N}\log^5 N)$ | **Falsified (CE-1a..1f)** |
| **Sprint A9 (Radix-$A$ Super-Cells)** | **Det, arbitrary mult** | **$4$** | **$\le 73$** | **$O(\sqrt{N})$** | **$O(\log N)$** | **$O(\sqrt{N}\log N)$** | **Exact in `fixed` & `outputGrid`, reuse & distinct** |
| **Sprint A9 (BDP Almost-Linear)** | **Rand, arbitrary mult** | **$3$** | $O(\log^3 N)$ | $O(\sqrt{N}\log^3 N)$ | $O(\log N)$ | $O(\sqrt{N}\log^7 N)$ | **Exact whp in `fixed` & `outputGrid`, reuse & distinct** |
| **Sprint A9 (BDP + `UniqueRank`)** | **Rand, distinct** | **$3$** | $O(\log N)$ | $O(\sqrt{N}\log N)$ | $O(\log N)$ | $O(\sqrt{N}\log^3 N)$ | **Exact whp in `fixed` & `outputGrid`** |

**Key Literature:** Sanford, Hsu, Telgarsky (NeurIPS 2023; ICML 2024) on Match3 depth separations & MPC equivalence; Ben-Or & Tiwari (STOC 1988) and Kaltofen & Lee (JSC 2003) on finite-field Hankel sparse interpolation and vanishing leading minors; Baran, Demaine, Pătraşcu (WADS 2005 / Algorithmica 2008) on almost-linear hashing for 3SUM; Garnaev & Gluskin (1984) on Gelfand widths of $\ell_1^M$ in $\ell_\infty^M$.

---

## 6. Independent Verification Artifacts

- [`sprint/A9/verify_a9.py`](verify_a9.py): Independent adversarial test suite (CE-1a..1f against `verify_a8.py`; exact `PosFree.lean` + `TraceWords` simulations of the fixed 4-layer deterministic and 3-layer randomized models in both `fixed` and `outputGrid` modes across reuse, distinct-index, Hankel-vanishing, skew, multi-spine, and 15 randomized fuzz cases; non-uniform Layer-1 kernel witness).
- [`sprint/A9/tests.txt`](tests.txt): Recorded execution log of `python3 sprint/A9/verify_a9.py`.
