# A1. All-target reductions for depth-2 all-output Match3: barriers and a compression lemma

**Track A · 14 December 2026 · research draft**

The scope is the following:
- deterministic, depth 2, `work/PosFree.lean` with `outputGrid R`;
- arbitrary embedding;
- `work/TraceWords.lean` word sets with p bits;
- M = N⁴ and the reuse policy, where row i answers 1 iff x_i + x_j + x_k ≡ 0 for some j, k.

Tomar's Theorem C ([Hexagon v4, Theorem 4.12](https://hexagonmath.org/pdf/2612.00225v4#page=40), conditional on Hypothesis F) is taken as supplied. W = |F|·p·|H|·D.

## 0. Outcome

**No power lower bound is proved.** Several partial results are proved instead. Their finite parts are checked exactly by the two scripts listed at the end.

1. **Theorem A (sparse-lookup collapse).** Suppose every solution triple of every input in a family meets a public set T of r residues. Then the family is solved exactly by a depth-2 network with |F| = 5r+5 and |H| = 2r+1. The word length is p = O(log N + log log R), so W = O(r² log N) whenever log log R = O(log N). Public-target hard cubes (r = 1) therefore cost O(log N). This rules them out explicitly.
   - *Corollary A.2.* For such R, a family can force W ≥ N^ε only if its triple-hitting number is at least c·N^{ε/2}/√(log N).
2. **Lemma B (two-party blindness).** The worker flags φ_i = X_iY_{t−i} have the following budgets:
   - Factors (1,n) in the split (X,t)|Y;
   - Factors (n,1) in the split (X,Y)|t;
   - Factors (1,1) in the split X|(Y,t).

   Each of these is below the cost n+2 of a single comparison. Yet OR_i φ_i = DISJ_t for every t. So an all-target reduction cannot rest on per-worker two-party budgets followed by aggregation. It needs a three-party property.
3. **Lemma C (target-profile compression, deterministic).** Fix X and a first-layer receiver whose symbol is fixed. Then the whole target profile Y ↦ (state(X,Y,t))_{t∈C} takes at most (2L²+1)^{|H||F|} values, where L = |C|(2^p−1).
   - The face of Bob's point in a planar arrangement does not depend on t. Only its decoding does. This is the precise form of "target switches preserve comparisons".
   - *Corollary C.1.* No worker can carry target-indexed flags for more than |H||F|·log₂(2|C|²4^p+1) targets.
4. **Explicit obstructions (§5).**
   - **(D)** The final threshold defeats exact-decomposition bounds. DISJ is a threshold of an n-term sum of 1-sparse rank-one matrices.
   - **(E)** Target switches that preserve worker *states* are never forced. One extra head copies t to every row.
   - **(F)** `Fiber.erase_weight` removes normalizing weights from exact products, not thresholds.
   - **(G)** Putting many targets in one input moves the same aggregation problem onto the worker rows. It does not remove it.
5. **The gap (§6).** What remains is to bound an unrestricted threshold-of-sum over the first-layer states, where the workers are compressed in the sense of Lemma C, on a spread target family. It is stated precisely together with the restricted cases that are already known.

## 1. Conventions

- A layer computes `coord i h o = q_R(Σ_j e^{s_hij} v_hoj / Σ_j e^{s_hij})`.
  - Here q_R(u) = ⌊uR^192⌋/R^192 and Δ := R^{−192}.
  - The score is `s_hij = Σ_{a∈F} ⟨X_i,Q h a⟩⟨X_j,K h a⟩` and the value is `v_hoj = ⟨X_j, V h o⟩`.
- Then `raw i o = Σ_h coord i h o` and `step i = act(raw i)`. There is no residual connection, and `read` is arbitrary.
- `TraceWords.Uses S` requires a set S with |S| ≤ 2^p that contains every matrix entry, projection, logit, head coordinate, head sum and row state. Following `PosFree.boundary_eq`, the quantizer is applied per head and per coordinate, and the heads are then summed.

The **paired-cells cube** of `sprint/paired_cells.md` is defined as follows:
- n = ⌊(N−1)/2⌋ and K = 10N;
- Alice slot i holds K+i if X_i = 1, else 7K+i;
- Bob slot j holds 3K+j if Y_j = 1, else 10K+j;
- the target row holds −4K−t mod M;
- one pad row 13K is added when N is even.

All non-target symbols lie in [K, 13K].
- For N ≥ 8, a sum of three such symbols lies in [3K, 39K], which is below M. For N = 7 there is no pad, and the maximum is 3(10K+n) < M.
- Two targets with x would need x ≡ 8K+2t. That value lies strictly between the A0 and B0 ranges, so it is not a symbol.
- Three targets would need 12K+3t ≡ 0, which does not hold.
- A target with x, y needs x+y = 4K+t. Among all pairs, only A1+B1 = 4K+i+j qualifies.

So the only solution triples are (target, K+i, 3K+j) with i+j = t. The answers are:
- the target outputs OR_{i+j=t} X_iY_j;
- an A1 row i outputs Y_{t−i};
- a B1 row j outputs X_{t−j};
- every other row outputs 0.

`target_barrier.py` re-derives all of this by brute force.

## 2. Theorem A: sparse-lookup collapse

**Theorem A.** Let 𝓕 ⊂ Z_M^N and T = {τ_1, …, τ_r} ⊂ Z_M, with the following property: for every x ∈ 𝓕 and all i, j, k with x_i+x_j+x_k ≡ 0, we have {x_i, x_j, x_k} ∩ T ≠ ∅. Fix R with Δ ≤ 1/N, and take an integer G ≥ 192 ln R + ln(4NM) + 1. Then there is a PosFree model with the following properties:
- depth 2, |F| = 5r+5, |H| = 2r+1, all Q/K/V entries integers;
- under `outputGrid R`, it outputs all-output Match3 on every row of every x ∈ 𝓕;
- it uses a single word set S with |S| ≤ 14GM³ + 2M + N + 2.

Hence p = O(log N + log G) = O(log N + log log R). So W = 2(5r+5)(2r+1)p, which is O(r² log N) when log log R = O(log N).

**Network NET_H.**
- *Features:* `one, a, a2, w_c, π_c, cy, lk_c, pr_c, flag_c, own` for c ≤ r.
- *Embedding of a symbol a:* `a, a² , w_c = (−τ_c−a) mod M, π_c = [a = τ_c]`.

Layer 1:
- **COPY:** the score is G(4M·a·y − 2M·y²), which equals 2MG(a² − (y−a)²). It carries the values y → `cy` and π_c → `π_c`.
- **LK_c:** the score is G((4M·w_c+1)·y − 2M·y²), which equals G(2M(w² − (y−w)²) + y). Because 0 ≤ y < M < 2M, the term y never overturns a change of the distance |y−w|. So the top level is exactly the set of rows that carry the single symbol y\* nearest to w_c, taking the larger one on ties. Its value is y → `lk_c`.
- **PR_c:** the same as LK_c with w_c replaced by the constant τ_c, so the query does not depend on a. Its value is y → `pr_c`.
- **act₁:** a ← nearest(cy) and π_c ← nearest. Then flag_c ← [nearest(lk_c) = w_c(a)] and pres_c ← [nearest(pr_c) = τ_c]. Finally own ← OR_c(pres_c ∧ flag_c). The state is (one, a, a², π, own, flag).

Layer 2:
- **COPY:** the same score, applied to the state's a and a². Its values are π_c and own.
- **OR:** score 0. Its values are flag_c.
- **act₂ and read:** flag_c ← [raw > 0]. Read flag_c if π_c = 1, and own otherwise.

**Proof.**
1. *Top levels.* Logits are integer multiples of G, so distinct levels differ by at least G. The rows outside the top level have total relative weight at most N·e^{−G}. Values lie in [0, M), so each mean is within NMe^{−G} < Δ/4 of the common top-level value v. Hence q_R(mean) ∈ {v, v−Δ}, and nearest returns v.
   - In COPY the top level is the set of rows carrying a. The receiver's own row is one of them.
   - In LK and PR the top level is the set of rows carrying y\*.
   - In the layer-2 COPY, the top rows carry the same symbol. Their layer-1 states coincide because a position-free layer is a function of the own symbol and the input multiset.
2. *Flags.* y\* = w exactly when w is present. So flag_c(a) = [−τ_c−a present] and pres_c = [τ_c present].
3. *OR.* The mean is #{ρ : flag_c(ρ)}/N exactly. Since Δ ≤ 1/N, q_R of this mean is positive exactly when the count is at least 1.
4. *Answers.*
   - *Case a = τ_c.* Match3(i) ⇔ ∃ j, k: x_j + x_k ≡ −τ_c ⇔ ∃ ρ: flag_c(ρ). Reuse is allowed, so j, k range over all rows, including i.
   - *Case a ∉ T.* By the hitting property, a witness (j, k) has x_j = τ_c ∈ T for some c, after possibly swapping j and k. Then x_k = −τ_c − a. Conversely, any such pair is a witness. So Match3(i) = own.
5. *Words.* Logits, projections, entries and states are integers of absolute value at most 7GM³. Each output coordinate is written by exactly one head, so raw sums are single coordinates. Head coordinates lie in {v, v−Δ : 0 ≤ v < M} ∪ {⌊kR^192/N⌋Δ : k ≤ N}.

Note why G must grow with log R. Otherwise the softmax leak would exceed a grid tick. Head outputs would then encode the leak, which varies with the input, and could give exponentially many distinct words. ∎

**Specialisation NET_P (public targets on the paired-cells cube).** This version uses index lookups instead of residue lookups. It has |F| = 14+3r and |H| = r+2. Layer 1 has three kinds of heads:
- a copy head with score G(2ιᵤιᵥ − ιᵥ² + ⟨typeᵤ, typeᵥ⟩);
- a target-read head with score G·[target], which copies t;
- r partner lookups with score G(2(t'−ιᵤ)ιᵥ − ιᵥ² + [opposite side]), which copy the partner's bit.

act₁ forms flag_{t'} = own bit ∧ partner bit for t' ∈ C₀, together with the own answer Y_{t−i} or X_{t−j}. Layer 2 consists of a copy head and a uniform OR head. The target reads the OR coordinate of its own t.

**Exact checks (`target_barrier.py`).** The script contains a generic evaluator of the PosFree definitions:
- explicit Q/K/V linear forms, with at most |F| rank-one score terms;
- heads summed coordinatewise and an arbitrary act;
- R = 4, so Δ = 2^{−384}.

Floors are decided by integer arithmetic. The argument is that e^{512} > 2^{738} is checked with integers, so the sign of P_g(e^{−512}) is the sign of its first nonzero coefficient.

| Check | Inputs | Result |
|---|---|---|
| NET_P | Exhaustive: every input, every t ∈ C₀ and every row, for N ∈ {7, 8, 9, 11} and \|C₀\| ≤ 4 | Correct everywhere |
| NET_H | 1300 random planted inputs (N ≤ 9, r ≤ 3). They include duplicates, the reuse triples 2a+τ and a+2τ, and decoys at w±d around absent lookup points | Every row correct |
| Word audit | The whole N = 11, C₀ = {1,7} family (NET_P) | 84 distinct words, so p = 7 bits |
| Word audit | 200 planted inputs, N = 9, r = 2 (NET_H) | 41803 distinct words, so p = 16 bits; the a-priori bound is 14GM³ + 2M + N + 2 |
| Mutants | No partner term; majority cut at 1/2; no tie-break; no OR | Each of the four fails the same tests |

**Corollary A.1 (public targets are cheap).** The paired-cells cube with one public target value is solved exactly at W = O(log N). With r public values it costs O(r² log N). The cube is not a hard family. This is consistent with (1) of `comparison_wires.md`, which needs the target's decision to depend on K states.
- NET_P's decision is an OR of n flags, and each flag depends on 2 bits.
- OR_i X_iY_i has multilinear degree 2n; the script checks this for n ≤ 5.
- So the decision is not a function of fewer than n of NET_P's worker states, and K ≥ n is forced.

**Corollary A.2 (hitting barrier).** Let hit(𝓕) be the least size of a T as in Theorem A. Then depth-2 all-output Match3 on 𝓕 costs at most c·hit(𝓕)²·(log N + log log R). For log log R = O(log N), a family proving W ≥ N^ε must therefore have hit(𝓕) ≥ (N^ε/(c log N))^{1/2}.
- Target values must vary over a set of polynomial size.
- Additively structured target sets also collapse. For interval sets this follows from `SpreadTargets/REPORT.md`, Prop. 3.1 with g = 1, via Block-DFT and `PhaseKernel`. That result is cited and not re-verified here.
- So the family must be additively spread, for example Sidon-shifted blocks.

## 3. Lemma B: two-party blindness

Set φ_i(X,Y,t) = X_iY_{t−i}, with value 0 when t−i ∉ [0,n). Then φ_i has the following explicit factorizations:

| Split | Factorization of φ_i | Budget |
|---|---|---|
| (X,t)\|Y | u_{X,t}(j) = X_i[t−i = j] and v_Y(j) = Y_j | Factors (1, n) |
| (X,Y)\|t | u_{X,Y}(j) = X_iY_j and v_t(j) = [t = i+j] | Factors (n, 1) |
| X\|(Y,t) | rank one | Factors (1, 1) |

All three budgets are at most n+2, the price of one comparison (`Factors.less`, `comparison_wires.md`). Now consider the pseudo-network whose worker states are φ_i and whose target applies a uniform OR. It outputs OR_{i+j=t} X_iY_j = DISJ_t for **every** t.

So the following kind of argument proves nothing beyond constants: one that uses only two-party Factors or blocky budgets of individual workers, in any fixed split, followed by any sum or threshold aggregation. "Cheap products of individual responses" do not change this. A product of k flags is still Factors (1, n^k) in the split (X,t)|Y.

The flags violate a three-party property that real workers have, namely Lemma C. `profile_check.py` verifies the three factorizations and the OR identity exactly for n ≤ 5.

## 4. Lemma C: target-profile compression

**Lemma C.** Fix the following data:
- a first block A;
- a layout in which the rows split into a part fixed by X, n Bob slots whose symbols depend on Y_j, and one target row whose symbol depends on t ∈ C;
- an Alice input X;
- a receiver row ρ whose symbol is fixed given X, such as any Alice slot or the pad.

Assume `Uses S` with |S| ≤ 2^p holds on these inputs. Then

  |{ (step A X(X,Y,t) ρ)_{t∈C} : Y ∈ {0,1}^n }| ≤ (2L²+1)^{|H||F|},  with L = |C|(2^p−1).

For a Bob receiver the bound doubles, because there are two possible own symbols.

**Proof.**
1. *Form of a coordinate.* Fix h and o. Then coord = q_R(𝒩/𝒟) with 𝒩 = A₁ + B₁(Y) + C₁(t) and 𝒟 = A₂ + B₂(Y) + C₂(t), and 𝒟 > 0.
   - A collects the rows fixed by X, including ρ itself and the pad. B collects the Bob rows, and C the target row.
   - This uses the fact that ρ's query, and hence its whole score row, is fixed.
2. *Threshold tests.* Let g₁ < … < g_k, with k ≤ 2^p, be the values this coordinate attains on these inputs. Since q_R(u) ≥ g ⇔ u ≥ g for grid points g, the coordinate is determined by the k−1 tests 𝒩 − g_l𝒟 ≥ 0 for l ≥ 2.
3. *Lines.* With P(Y) = (B₁(Y), B₂(Y)) ∈ ℝ², each test is a closed half-plane {u − g_l w ≥ g_l(A₂+C₂(t)) − A₁ − C₁(t)}. Its boundary is a genuine line, because the coefficient of u is 1. So the t-profile of this coordinate is a function of the face of P(Y) in an arrangement of at most L lines.
4. *Face count.* L lines have at most C(L,2) vertices, at most L² edges and at most 1+L+C(L,2) cells. That makes at most 2L²+1 faces, and each face has a constant sign vector.
5. *Conclusion.* raw = Σ_h coord, and act is applied afterwards. So the state profile is a function of the |H||F| faces. ∎

**Corollary C.1 (no target-indexed worker flags).** Let ρ be as above. Suppose there are decoders d_t with d_t(state_ρ(X,Y,t)) = Y_{σ(t)} for all Y and all t ∈ C, where σ is injective. Then 2^{|C|} ≤ (2L²+1)^{|H||F|}, so |C| ≤ |H||F|·log₂(2|C|²4^p+1). The reason is that the profile determines (Y_{σ(t)})_{t∈C}, and that vector takes all 2^{|C|} values. ∎

Remarks on Lemma C and its corollary:
- Lemma C is the deterministic, single-Alice-point case of the simultaneous cells in `paired_cells.md` ("Compressing a real softmax layer"). That version needs sampling to make Alice's label independent of Bob's input. With X fixed, no sampling is needed and the count is exact.
- Lemma C does **not** apply to the target row, whose query depends on t. So all t-dependent selection at layer 1 happens at the target. At layer 2 it happens through the target's query.
  - NET_P's flags fit Corollary C.1 because there |H| = r+2 grows with r.
  - A spread family with |C| ≫ Hm(p+log N) excludes them.
- **Numerical check (`profile_check.py`).** The comparisons are exact: an exact zero test (e is transcendental) plus an 80-digit sign with an asserted margin. Hill-climbing over layers to maximize the profile count gave these results:

  | n | \|C\| | \|Θ\| | Max profiles found | Bound | Profiles needed by flags |
  |---|---|---|---|---|---|
  | 12 | 12 | 1 | 13 | 289 | 4096 |
  | 10 | 10 | 2 | 26 | 801 | 1024 |
  | 10 | 5 | 3 | 15 | 451 | 32 |

## 5. Explicit obstructions to the suggested route

**(D) The threshold.** We have DISJ_n = 1 − THR(Σ_i X_iY_i ≥ 1), where each term is a 1-sparse rank-one matrix. Equivalently, sign-rank(DISJ) ≤ n+1.
- Tomar's bound concerns *exact* depth-2 decompositions. It cannot pass through a final threshold unless the pre-threshold sum is itself forced to be an exact disjointness.
- In the network, the target's decision for t thresholds at most |H||F|(2^p−1) sums of the form Σ_ρ e^{s(Z_T, Z_ρ)}(v(Z_ρ) − g) over all N rows.
- Lemma B shows that such sums of cheap workers compute every DISJ_t. Only three-party structure, as in Lemma C, distinguishes real workers.

**(E) No forced target switches.** Add one head with score G·[key is the target row] and value t; NET_P's target-read head is such a head. This costs O(1) heads and O(1) features, and every row then knows t exactly after layer 1. So no argument may assume a switch t → t′ that leaves worker states unchanged.

What a switch does preserve is the face of Bob's point (Lemma C). The state is G_ρ(X, face, t), and only the decoding G_ρ depends on t.

A pigeonhole over targets cannot force a state-preserving switch either. Each worker sees the target row through a signature: one score per head and one value per head coordinate. That signature lies in S^{|H|+|H||F|}, which has up to 2^{p(|H|+|H||F|)} values. This exceeds the at most M = N⁴ target values as soon as p(|H|+|H||F|) > 4 log₂ N.

**(F) Fiber.lean.**
- `erase_weight` turns Factors of bit(compatible)·v(u(x)) on an r-fold power of a 0/1 relation E, where the weight has rank ≤ r, into Factors(r·a, b) of E itself.
- `clear_divisor` is the forward direction.

Both remove softmax normalizers from **exact** products of responses. Neither touches a threshold. So "products of individual responses" plus `erase_weight` still requires each response to be given as an exact sum of few blocky terms. For a THR∘SUM decision that is exactly what is missing.

**(G) Many targets in one input.** Consider inputs with a set T of target rows and all-output answers. Alice row i must output OR_{t∈T} Y_{t−i}.
- It is a fixed-query receiver, but Theorem A does not apply to it, because T varies.
- Lemma C applies to its layer-1 state.
- Its layer-2 decision is again a THR∘SUM.

So "reuse of states" moves the same aggregation problem from the target onto the workers. It neither removes the problem nor weakens it.

## 6. The gap, stated precisely

**Sufficient condition (with Tomar Thm C supplied).** Take a spread family F_C, for example block-Sidon targets as in `SpreadTargets`, with hit(F_C) ≥ N^{Ω(1)} and no additive structure. Suppose the following holds.

> **(Agg)** Every depth-2 network solving F_C with W ≤ N^δ has some t ∈ C, a subcube on which DISJ_t is a full disjointness of size N^{Ω(1)}, and K ≤ W^{O(1)} rows, such that the target's decision for t on that subcube is a function of its own state and the layer-1 states of those K rows.

Then `comparison_wires.md` (1) gives K·Hm(p + log 2N) ≥ N^{Ω(1)}, and hence W ≥ N^{Ω(1)}.

**Status of (Agg).**
- *Where it fails:* (Agg) fails on public or few-target families, where Theorem A forces K ≥ n, and on interval families, where DFT aggregates all frequencies. Theorem A and Corollary A.2 say exactly which families must be excluded.
- *Consistency:* (Agg) is consistent with every construction known on spread families. Block-DFT has W = Õ(N^{1/3}) and K ≈ N ≤ W³.
- *Known partial cases:* lower bounds are already proved in restricted aggregation models. These are direct bounds, not instances of (Agg):
  - an OR of pair predicates gives √N (`paired_cells.md`);
  - a bounded-C signed threshold gives N^{1/3} (`paired_cells.md`);
  - C₂-bounded additive kernels give λ√N/C₂ (`SpreadTargets`).

  All of these are randomized or distributional, except for their counting steps.
- *Upper bounds:* the √N block-flag and two-pass constructions have K ≈ √N ≤ W², again consistent with (Agg).
- *The missing case:* an unrestricted threshold with unbounded cancellation over workers that are compressed as in Lemma C, together with a target that runs its own comparison-type query cells. A deterministic exact treatment of this case is the whole remaining difficulty. Nothing here proves it.

## Files

- `sprint/AB/A1/REPORT.md` is this note.
- `sprint/AB/A1/target_barrier.py` contains:
  - the exact generic PosFree/`outputGrid` evaluator;
  - NET_P (exhaustive) and NET_H (planted);
  - the TraceWords word audit, the four mutants and the degree check.

  Run it with `python3 -B sprint/AB/A1/target_barrier.py`; it takes about 2 minutes and needs only the standard library.
- `sprint/AB/A1/profile_check.py` checks Lemma B (exact factorizations) and runs the Lemma C profile counts. Run it with `python3 -B sprint/AB/A1/profile_check.py`; it takes about 20 seconds.

Nothing outside `sprint/AB/A1/` was modified. Lean was not run. The proofs above are on paper and the scripts are finite checks.
