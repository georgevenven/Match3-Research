# Sprint AB/B8: Referee Report on `sprint/AB/B4/REPORT.md`

Scope: a local-only check of B4 against `work/PosFree.lean`, `work/TraceWords.lean` and the raw head rules (`FullHead.head`, `RealHead.head`, `Grid.q`, `SparseLayer`). Files in this folder:

- `test_b8.py`: stdlib-only checks T1–T6. Its transcript is `tests.txt` (all pass, about 6 s).
- `CloneRows.lean`: the lemma that equal inputs give equal rows. It elaborates against the existing build with exit 0 and no `sorry`; the command is in §8.

I re-ran `sprint/AB/B4/verify_b4.py`; it reproduces B4's transcript (exit 0). As §2 and §3 show, those passes do not test the model's constraints.

---

## 0. Verdict

1. **Theorem 2B is false as a statement about one fixed network, and this is fatal.** Theorem 2A is also randomized but can be repaired. Every random choice in 2A/2B (primes, subsampling masks, splitters, Valiant intermediates) only gives a guarantee *for each input separately*. `LengthBridge.solve` instead asks one deterministic network to be correct on all inputs.
   - T5 gives an explicit input that defeats B4's design with a fixed network: 11 734 distinct values at N = 2^14, and t(K+1)+2 = o(N) values in general. Even an ideal oracle with no false positives fails on it.
   - Proposition 1 turns this into a capacity law: deterministic schemes of this kind (oblivious hashing, bounded decoding capacity) cost W = Ω(N).
2. **The factor oracle that B4 leaves open is the original problem in list form.** The Bloom factor u_i = ∨_{j∈Ω(i)} v_j is a compressed copy of row i's answer list.
   - One more layer turns any exact-max factor into exact candidate lists, position-free (Proposition 2; tests T4/T4b).
   - Factors built from each row's own value plus a shared global summary need Ω(N^{3/4+δ/2}) summary words for B4's mod-P oracle, and Ω(N) for exact mod-M partners (Proposition 3).
   - B4's own test builds U by looping over all N² pairs (`verify_b4.py:833-834`) and picks instances using brute-force counts (`:859`, `:872`).
   - A positive answer to B4 §5 would solve the original problem, at least in the randomized model. The rank window of Theorem 2C says nothing about how hard the factors are to compute.
3. **Theorem 1 (the extraction tools) can be repaired.** Repairs: value roots instead of row indices; no anchor in FullHead; rational reconstruction in RealHead; width D + C(r_W+1,2) for squared filters; grid S = Θ(N³D) for Theorem 1B in FullHead; a self-copy head in every multi-layer construction.
4. **Theorem 3 only obstructs particular templates.** The sweeps check exponent algebra for one parametrized design. They are not lower bounds for PosFree.

---

## 1. Model facts used (from Lean)

| Fact | Source | Consequence |
|---|---|---|
| `step P A X i = A.act (raw P A X i)` | `PosFree.lean` | `act` sees only the summed head outputs. It gets no residual stream and no index, so a row must copy its own state back through a self-head. |
| `raw = Σ_h coord`, summed coordinate-wise | `PosFree.lean` | Heads share output coordinates. Separate channels need disjoint coordinates, which makes the width a **sum** of the parts, not a max. |
| `embed : ℕ → Row F` is applied to `x i` | `PosFree.Model`, `output` | A row knows only its value; it has no position. |
| Equal inputs give equal rows at every depth, for any primitive and any `act` | `CloneRows.lean` (checked); T1 numerically | Indices, index parity, designated anchor rows, partners i⊕2^s, round-robin destination rows and "first physical copy" deduplication do not exist. |
| One primitive per model: `output P T` runs every block with the same `P` | `PosFree.output` | FullHead has a single grid R^192 = S for all layers. B4's verifier uses at least five different grids: 1A `S_grid` = Θ(ND) (line 265), Floor #3 `M0·K0` (349), 1B `S_rh` = Θ(N²D) (405), 2A `S_bf` = 2^40 (555), 2B `S_b` (846). |
| `score = Σ_a ⟨X_i,Q_a⟩⟨X_j,K_a⟩` | `PosFree.score` | The score is bilinear in stored features. A product of two quantities from row i must be stored in the row, which costs width. |
| `BlockOK`: every Q/K/V entry, projection, logit, head output and sum lies in S | `TraceWords.lean` | One input-independent alphabet with #S ≤ 2^p (`Fits` quantifies over all x). Products and partial sums inside the score are not constrained. |
| `solve`: ∀ x, ∀ i, output = target | `LengthBridge.solve` | Correctness is deterministic and must hold for every one of the M^N inputs. |
| FullHead: `e_j = q(exp t_j)`, then `Σ q(q(e_j/Z)·v_j)`, and Lean's x/0 = 0 | `FullHead.head` | If every score is below −ln S, then Z = 0 and the output is exactly 0. This gives an exact, anchor-free existence test (used in T4). |

---

## 2. Fatal gaps

### F1. Theorems 2A/2B only hold per input, so they say nothing about a single `PosFree` network

B4 Theorem 2B samples t = ⌈2 log₂N⌉ primes and O(log N) masks per dyadic rate, and says the result holds "with probability 1−O(N⁻²)". Theorem 2A uses random splitters and random Valiant intermediates. `solve` needs one network to be correct on all N^{4N} inputs. A union bound would need failure probability ≤ N^{−4N} per input, which means Θ(N) independent repetitions. B4's own "adversarial" test draws the primes *after* fixing the input (`verify_b4.py:971-973`), which is the wrong order of quantifiers.

**Proposition 1 (capacity law for oblivious hashing channels).**

*Setting.* Use B4's channel structure. A channel c = (P_c, w_c, m_c, K_c) has a modulus, a wrap w ∈ {0,1,2}, a set of values m_c (the mask), and a decoding capacity K_c, all fixed independently of the input. For a row with value a, the channel reports

  Ω_c(a) = {y ∈ X ∩ m_c : ∃z ∈ X, a+y+z ≡ w_c·M (mod P_c)}

if |Ω_c(a)| ≤ K_c, and nothing otherwise. The row answers YES iff some reported y has a genuine partner z with a+y+z ∈ {M, 2M}. This is more generous to B4 than its own oracle: there are no Bloom false positives, and the capacity applies to every row.

*Hypothesis (H) for a value b.* For each modulus P, let K_P be the largest K_c over channels with P_c = P and b ∈ m_c. These masks have at least K_P + 1 common values y ≡ b (mod P) with y > b.

*Claim.* Fix 0 < b < M/6 satisfying (H), and set a = M − 2b.
- For each modulus P, plant K_P + 1 of those common values. Choose each one to avoid the O(|X|) equations y = 4b and y + y′ = M + 2b with values already placed.
- Fill the remaining rows with copies of a.

Then row a is YES (a + b + b = M), and b is its only witness value. In any channel, whether a value y is a candidate depends only on y mod P_c. So every channel whose mask contains b falls into one of two cases:
- it does not report b at all;
- it reports b together with at least K_c + 1 planted values ≡ b, so it overflows.

This holds for every wrap. The row is answered NO.

*Cost.* The attack uses Σ_P (K_P + 1) + 2 values.
- For B4 this is t(K+1)+2 = O(N^{1/2−δ} log² N) = o(N).
- B4's masks are random subsets with rates 2^{−s}. Some values b lie only in the full-rate mask or in a few shallow masks, and the M/P = N^{2.5−δ} values ≡ b in [0, M) leave plenty of room, so (H) holds.

*Consequence.* Suppose (H) holds for some admissible b. A deterministic network of this form is then correct on all inputs only if Σ_P (K_P + 1) ≥ N − 1. Each channel decodes from 2K_c Prony moments, and channels need disjoint output coordinates (`raw` sums heads coordinate-wise). So m·#blocks ≥ Σ_c max(1, 2K_c) ≥ N − 1, and **W = Ω(N)**. Oblivious hashing with bounded capacity cannot be derandomized below √N.

(H) fails only for masks that are sparse inside residue classes mod P. B4 does not use such masks, and I did not analyze them.

**T5 (executed).** Fixed network: N = 2^14, M = 2^56, t = 28 primes in [8 991 607, 17 837 551], K = 418, and 197 value masks (rates 2^−s, 14 per rate).
- The witness b lies in 6 masks: the full-rate mask and 5 at rate ½.
- The attack input has 11 734 distinct values plus 4 650 duplicate rows. Row a is YES, but each of the 168 channels containing b has load ≥ 422 > K, so the fixed network answers **NO**.
- Control: on the same input, a network drawn *after* the input answers YES.
- The attack size scales as N^{0.966} at N = 2^14, N^{0.832} at 2^20 and N^{0.710} at 2^30, tending to N^{1/2−δ}.

T5 uses a single witness. B4 handles many-matching rows only by random subsampling (2B step 3), so they have the same quantifier problem. I did not build a separate deterministic attack for them.

### F2. The factor oracle is the hard part

**Proposition 2 (factors are lists).** Call a factorization *exact-max* if:
- ⟨u_i,v_j⟩ ≤ τ for all pairs;
- equality holds on Ω_{P,w};
- each row of degree ≤ K/2 has at most K equality partners.

B4's 0/1 Bloom filter is exact-max with τ = k. B4's general definition is the threshold version (≥ τ on Ω).

- *Factors give lists.* Suppose rows hold exact-max factors and the powers z_j^r mod Q of their values. Then **one** extra layer writes the exact set {x_j : ⟨u_i,v_j⟩ = τ} ⊇ Ω_{P,w}(i) into each row i, whenever that set has at most K distinct values.
  - FullHead needs H = 1, m = r + 2K + O(1), and a prime Q > max(M, S·N).
  - RealHead works the same way with rational reconstruction.
  - This is deterministic, position-free and holds for any multiplicities (T4, T4b).
  - Threshold factors with bounded excess go through Floor #2 instead (G2, with an anchor). I did not test that case.
- *Lists give factors.* In the randomized model, exact lists give a rank-O(K log N) Bloom factor by random k-sparse hashing (B4's Theorem 2C(1)).
- *Conclusion.* Up to one layer and Õ(K) width, computing the factors is the same problem as listing every mod-P Match3 partner of each row of degree ≤ K/2. In the randomized model, B4's Theorem 2B reduces the original problem to it.
  - So a positive answer to B4 §5 would give at least a randomized sub-√N solution of the original problem. §5 is not an easier question than the one B4 set out to answer.
  - Nothing in B4 computes the factors. Its test of 2B builds U by looping over all N² pairs (`verify_b4.py:833-834`) and selects instances by brute-force counts (`:859`, `:872`).
  - Existence of low-rank factors is trivial: re-encode the lists. So Theorem 2C's window Ω(N^{1/4−δ/2}) ≤ r ≤ O(N^{1/2−δ} log N), and the claim that it "would also settle RealHead", carry no information about computability. RealHead extraction is not an obstacle anyway (T4b).

**Proposition 3 (factors computed from a global summary need many words).** This addresses the "implicit comparison" route in its global form (§6).

- *Statement.* Suppose:
  - u_i = f(x_i, σ(X)), v_j = g(x_j, σ(X)) and τ = τ(σ(X)), for arbitrary functions f, g, τ;
  - σ takes at most 2^s values;
  - these factors satisfy B4's 𝒫_Bloom (threshold or exact-max) at modulus P and wrap 1 on every input.

  Then s ≥ (n/2)·log₂(n/(eK)) with n = Θ(√P). That is s = Ω(N^{3/4+δ/2} log N) bits, or Ω(N^{3/4+δ/2}) words of p = O(log N) bits. For factors of the exact mod-M partner sets, n = N/2 and s ≥ (N/4)·log₂(N/(2eK)) = Ω(N log N) bits, i.e. Ω(N) words, for any K ≤ N^{1−ε}.
- *Instance family (mod P).*
  - Let L = ⌊P/16⌋, and let B ⊂ [s₀, s₀+L) be a Sidon set of n = Θ(√L) values, with n even.
  - For each perfect matching π of B, put C_π = {M − b_i − b_{π(i)} : i < π(i)} and X_π = B ∪ C_π, padded with copies of one value z₀.
  - There are three kinds of unwanted partner for a B-row: 3-sums of B, sums of four B-values minus one, and sums involving z₀. Each lies in a window of at most 5L residues. So the shift s₀ has at most 8L bad choices and the residue of z₀ at most 6L, both fewer than P, and both can be chosen to avoid them all.
  - Then every B-row b_i has exactly two mod-P partners: the rows holding b_{π(i)} and M − b_i − b_{π(i)}. The only remaining case is b_i + b_j + (M − b_k − b_l) ≡ M (mod P). There b_i + b_j − b_k − b_l lies in (−P/8, P/8), so it is 0, and {i, j} = {k, l} by the Sidon property.
  - T6 checks this by brute force (P = 1 000 003, n = 24, 30 random matchings), and also the mod-M version below.
- *Counting.* Fix a value of σ, and consider any π with that value.
  - Each B-row has degree 2 ≤ K/2, so it has at most K positives.
  - The pairs (b_i, b_{π(i)}) must be positive in both directions. So π is a perfect matching in a graph on B of maximum degree ≤ K, and a greedy count gives at most K^{n/2} such matchings.
  - There are (n−1)!! ≥ (n/e)^{n/2} matchings in total, so 2^s ≥ (n/(eK))^{n/2}. ∎
- *Mod-M version.* Take B ⊂ [M/16, M/8) Sidon with n = N/2, N/4 padding copies of M/4, and exact sums in {M, 2M}. The same case check gives exactly two partners per B-row.
- *What this rules out.* Any construction in which rows use only their own value plus shared global statistics: uniform-head moments, power sums, Fourier coefficients, global sort statistics. All of these need far more than √N words.

---

## 3. Gaps that can be fixed, with repairs

| # | B4 claim | Problem | Repair (and where it is tested) |
|---|---|---|---|
| G1 | 1A/1B/1C/2A use roots (j+1), parity j%2, anchor rows j = 0/1, partners i⊕2^s, round-robin rows, first-copy deduplication (`verify_b4.py:283,297,302,419,550,566,576,672,793,888,898`) | These are not PosFree networks (`CloneRows.lean`, T1). | Use z_j = x_j as the roots in F_Q with Q > max(M, S·N). FullHead needs no anchor when all hits share one score: non-hits quantize to e = 0, hits to e = 1, the weights are ⌊S/k⌋, and Prony does not depend on scale (T4). In RealHead, use rational reconstruction with S ≥ 8N² (T4b). Where an anchor is truly needed (Floor #2 with varying hit scores), use the class of the global minimum value, computed in two extra layers (broadcast the minimum with an exact-max head, then count its copies with a uniform head, since N is fixed). Not executed. |
| G2 | 1A: score −L² + ε₀XY has "rank D + r_W + 1" | rank(−L²) = C(r_W+1, 2) (T2: r_W = 6 gives 21, while B4's formula gives 10). | Width D + C(r_W+1,2) + O(1). Theorem 2B must not square a rank-r factor (that costs r² ≫ √N for δ < ¼). Use the linear exact-max score β(⟨u,v⟩−τ) with width r+1. For threshold factors with excess at most E, use Floor #2 with ε₀ ≤ 1/(4(E+1)), which needs an anchor. |
| G3 | 1B: "S = O(N²D), FullHead and RealHead" | FullHead truncates each term, so the error is up to n/S, which is far above the gap ≈ γ/(n+1)². T3 finds false negatives: 18/1023 at N = 2^11, 121/2047 at 2^12, 507/4095 at 2^13, 1466/8191 at 2^14. RealHead has none. | In FullHead take S ≥ 2^⌈log₂(1024N³D)⌉ and β ≥ ln(4S); this gives 0 false negatives. p is still O(log N). |
| G4 | A different S per theorem | One grid per model (§1). | Use one S ≥ the largest requirement, and rescale the Floor #2 anchor mass to S(1+ε₀/2). |
| G5 | Multi-layer constructions with H = 2 | No residual stream (§1). | Add a self-copy head with score −β(x_i−x_j)² (rank 3); clones average to themselves. Give the state and scratch coordinates disjoint value supports. Cost: H+1 and an O(1) width factor. |
| G6 | 1A: m = max(D + r_W + 4, 6K) | Score features, value channels and stored state are different coordinates. | m ≥ (score features) + 2K (+2 for the overflow test) + state. |
| G7 | 1A: "s₀ = k_i tests k_i ≤ K exactly; detects k_i > K with certainty" | With duplicates, s₀ counts physical copies (T4: 33 physical vs 3 distinct). Without an anchor only ⌊S/k⌋·k is visible. The (K+1)×(K+1) Hankel test is only generic over F_Q. | Bound the number of *distinct* roots (Hankel rank / Berlekamp–Massey). Certainty is not needed, because every candidate is verified exactly. |
| G8 | 2A: Valiant butterfly + sample sort, O(log N), W = O(K log³N) | Uses positions and randomness. | Sketch, not executed: address rows by their physical rank ρ_i = #{j : x_j < x_i}. Duplicates share an address; distinct values get distinct addresses. Computing ρ_i needs an exact counting head over bit prefixes, e.g. the repository's AnchorRaw marker; I did not check this. Then run a bitonic merge-split on addresses, with partner heads given by address equality; empty addresses give Z = 0. This is deterministic with depth O(log²N) and W = Õ(K). The naive alternative, K equality heads, costs Θ(K²p), which is below √N only if δ > ¼. |

## 4. Overclaims and unsupported claims

- **O1.** "A single head evaluates all N² entries of XY for any D ≤ N^{1/2−ε} (4× beyond AVW's N^{0.1204})." This is just a rank-D bilinear score. AVW's bound on D concerns operation counts of a sequential algorithm, so the comparison means nothing.
- **O2.** The two-sided bound in Theorem 2C(2), r = Ω(√μ), is unproven. The submatrix/Warren argument is carried over from A17's *labelled* setting. For 1-bit covers that allow K false positives per row there are no labels to count. The one-sided bound Ω(μ) is plausible.
- **O3.** Theorem 3A–B ("every 2-sided score assignment …") and 3C ("depth wall") hold only for B4's block-hashing template and for the VW-style self-reduction. The 777 924-tuple sweep checks exponent inequalities within that template. The bound in 3C(3), mp ≥ log₂C(M,F), is a valid information bound, but only for target-oblivious sketches.
- **O4.** The comparison table in B4 §3: "Reduction depth O(log N)" holds only in the randomized model (F1). "Bounded-entry existence: Proved" is the trivial re-encoding (F2). "RealHead open" rests on the unproven O2.

## 5. Answers to the six focus points

1. **Budget for products inside the score.**
   - The score's internal products and partial sums are free; every factor (a projection) and every logit must lie in the single alphabet S.
   - Any product of two quantities held by the *same* row must be stored in that row. So −L² costs C(r_W+1, 2) coordinates and the XY term costs D.
   - Prony's power channels z^r mod Q are computed by `act` in the previous layer and stored (2K coordinates).
   - The FullHead grid is global (G4). Theorem 1B's FullHead version under-budgets S by a factor of N (G3).
2. **Duplicate-heavy and many-matching inputs.**
   - Clones are unavoidable (`CloneRows.lean`). B4's deduplication and counts are by physical copies (G7, T4).
   - After the repair, K bounds *distinct* candidates and multiplicities only scale the Prony weights. This needs Q > S·N so the weights ⌊S/k⌋·c are invertible.
   - Many-matching rows overflow every channel of bounded capacity. B4 handles them by random subsampling, which fails deterministically (F1, Proposition 1).
   - A deterministic witness search by value-prefix binary search (Theorem 1B, made position-free) works only with an *exact*, false-positive-free hit predicate. With Bloom false positives it can descend into subtrees containing only false positives.
3. **p = O(log N).** This survives every repair: Q ≲ max(N⁴, S·N), S = Θ(N³D), poly(N)-size logit sets, and one alphabet for all inputs.
4. **Physical rows, no positions.** B4's tests violate this throughout (G1). The repaired extraction is position-free (T4, T4b).
5. **Arbitrary non-uniform `act`.**
   - Legitimate uses: Berlekamp–Massey, exhaustive root search over [0, M), Vandermonde solves, rational reconstruction.
   - `act` cannot see its own previous state (G5) or its index.
   - B4 never uses `act`'s power to compute the factors; it assumes them.
6. **Do the rank-threshold factors already assume the hard part?** Yes (F2). u_i encodes a superset of row i's answer list, of size at most K. By Proposition 2, computing it is listing modular Match3. By Proposition 3, it cannot come from a global summary. The rank bounds are irrelevant to computability.

## 6. Independent challenge: build the factors from implicit comparisons?

No efficient construction was found. What was established:

- **Layer 1 cannot select Ω(i).** Its scores form a fixed kernel s(x_i, x_j) that does not depend on the rest of the input, while Ω_{P,w}(i) depends on all of X.
- **Global implicit information is not enough.** Moments, Fourier coefficients and sort statistics shared by all rows need Ω(N^{3/4+δ/2}) words for B4's mod-P factors and Ω(N) for exact ones (Proposition 3).
- **One-sided factors need the list first.** If v_j depends only on x_j, then u_i must determine a superset of Ω(i) of size at most K. So row i must already hold its candidate list before the factor layer (and r = Ω(μ), B4 2C(2)).
- **Equivalent difficulty.**
  - FAC ⇒ lists in one layer (deterministic, Proposition 2).
  - Lists ⇒ FAC by hashing (randomized).
  - Match3 mod N⁴ ≤ FAC (B4 Theorem 2B, randomized only, by F1).
  - Boolean Match3 mod P reduces to Boolean Match3 mod N⁴ at 9× cost and the same length. This is the repository's shift construction: `CountOracle.wraps` and `LengthBridge.compile` with r = 1. The `Mirrors` side condition is proved for `exactMean` (`ReplicateLayers.boundary`). For FullHead it is a reindexing identity that I did not check formally.
  - So the factor problem is equivalent to listing, and it sits above both Boolean problems in the randomized model.
- **Comparisons are not the bottleneck.**
  - Linear decision trees for 3SUM have depth Õ(N) (Kane–Lovett–Moran), i.e. Õ(1) queries per row.
  - Grønlund–Pettie's Fredman-trick tree uses about √N comparisons per row, which is the √N barrier again.
  - KLM's queries are adaptive (depth Õ(N)), and here each query would have to be a bilinear score over stored features. I know of no O(log N)-round parallel version with width N^{1/2−ε}. That is the real open problem, and B4 does not touch it.

## 7. What survives, restated

- **1A′ (position-free extraction).** Take scores β(⟨u_i,v_j⟩−τ) with ⟨u,v⟩ ≤ τ, β > ln S, values x_j^r mod Q for r < 2K+2, and Q > max(M, S·N). Then one FullHead layer with H = 1, m = r + 2K + O(1) (+ state) and p = O(log N) recovers the distinct hit values exactly when there are at most K of them; an empty row outputs 0. RealHead works the same way with S ≥ 8N² and β ≥ ln(8N³Q) + 1. For exact-equality filters the width is D + C(r_W+1,2) + O(1).
- **1B′.** Binary search on value prefixes with H = 3 (including the self-copy head). RealHead with S = Θ(N²D) works as claimed. FullHead needs S = Θ(N³D) and β ≥ ln(4S).
- **2B′ (randomized model only).** For each input, a network drawn from B4's distribution and given a FAC oracle answers all rows with probability ≥ 1−O(N⁻²). This also needs G1/G5/G8. No fixed network of this design is correct on all inputs unless W = Ω(N) (Proposition 1). The oracle is equivalent to listing (Proposition 2).
- **2C′.** Part (1) is a re-encoding of the lists. The one-sided half of part (2) is plausible; the two-sided half is unproven.

## 8. Reproduction

```
python3 -B sprint/AB/B8/test_b8.py            # T1–T6, about 6 s, transcript in tests.txt
cd work && lake build
lake env lean ../sprint/AB/B8/CloneRows.lean
```
