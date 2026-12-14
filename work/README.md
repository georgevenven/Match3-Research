# Match3 Lean Core

This directory holds the portable Lean 4 formalization and numerical verification suite for the Match3 attention depth separation and finite-field matching framework. The project pins `leanprover/lean4:v4.24.0` in `lean-toolchain` and `mathlib` at tag `v4.24.0` in `lakefile.toml` and `lake-manifest.json`. All 349 Lean modules live at the top level with flat module imports, and `Verify.lean` transitively imports every module and runs 1085 `#check`, `#print`, and `#print axioms` declarations across 304 modules. Twenty-four original Python check scripts (`check_*.py`) and their twenty-four baseline reports (`*_results.txt`) accompany the Lean proofs, along with the standard-library static checker `verify_coverage.py`.

## Theorem Groups

The checks in `Verify.lean` are organized into twenty blocks covering the full proof stack.

| Group | Primary Entry Modules | Scope |
| --- | --- | --- |
| Two-layer Match3 and one-layer baseline | `Match3`, `Transformer`, `BoundaryTransformer`, `Network`, `OneLayer`, `Separation`, `Certificate`, `FixedMatch` | Exact two-round character-transform counting over any modulus, both fixed-grid internal and output-rounded softmax conventions, explicit parameter counts, and the one-layer grid-rounded lower bound with separation for `N >= 2^48`. |
| Higher-order matching and spectral rank | `DepthGap`, `OrderCertificate`, `ExactMatch3`, `KLower`, `Spectral`, `FourierLayer`, `KernelRank` | Exact-softmax depth gap across all `N < M <= 2N` and orders `k = d + 1 >= 3`, linear one-layer lower bounds with arbitrary internal real precision via disjointness embeddings, and low-rank complex kernel bounds for shifted zero-sum kernels on `ZMod M`. |
| Distinct indices and finite abelian groups | `DistinctMatch`, `BothGap`, `FiniteGroups`, `SharedNetwork`, `DistinctLower` | Unordered witness counting on distinct indices via Newton elementary symmetric identities, simultaneous depth separation for both counting policies, and generalization to arbitrary finite abelian groups, cyclic groups, and XOR groups via character charts and Walsh systems. |
| Interval-tag lower bounds | `IntervalLower`, `IntervalTags`, `Anchored` | Growing-order lower bounds with reduction-chosen targets improving the `d = k - 1` dependence from inverse quadratic to inverse linear for `M > N` and `N >= 8 d (d + 1)`. |
| Dyadic hashing and seed obstructions | `HashReduction`, `FixedSeeds`, `HashAdaptive`, `UniversalList` | Dyadic hash-and-shift reductions with one-sided error bounds, non-derandomizability of short input-independent seed lists for Boolean intersections, adaptive deterministic query lower bounds, and linear-length universal list existence. |
| Position-free sparse and five-layer networks | `SparseAlgorithm`, `BlockBudget`, `FiveMatrix`, `FiveSafe`, `FiveGap` | Five-layer position-free dot-product attention constructions with shared sparse projections, exact integer gather and radix ranking, a single finite scalar alphabet valid under both rounding modes, and sublinear-budget separation over exact-softmax single-target solvers. |
| Deterministic prime-bridge and quadratic reductions | `CountOracle`, `Deterministic`, `QuadraticBridge` | Same-length deterministic reductions from cubic and quartic alphabets to cubic and quadratic count oracles without changing row identities or assuming weighted oracle interfaces. |
| Congruence residue barriers | `ResidueBarrier`, `ResidueGrid`, `InjectionCount` | Lower bounds showing that candidate retention based solely on modular congruence tests misses or contaminates instances. |
| Row replication and alphabet transfer | `AlphabetTransfer`, `LengthBridge`, `GridReplication`, `ResizeCost` | Position-free length-resizing transfers that lift small-alphabet solvers to polynomial alphabets by virtual row replication without allocating extra runtime rows. |
| Unconditional exact counting separation | `CountGap`, `CountSafe`, `CountStage`, `CountDimensions` | Unconditional five-layer position-free exact-count construction with sublinear resource budget and explicit finite scalar alphabet across all five layers. |
| Anchored gaps and randomized quadratic batches | `AnchoredGap`, `RandomQuadratic`, `RandomBatch`, `RandomBudget`, `CertifiedQuadratic`, `CertifiedBatch` | Quantitative separation against target-dependent one-layer families, high-probability nonadaptive reductions to modulus `N^2` on an explicit finite probability space, and certified prime-filter batches that return exact counts or declare row failure. |
| High-digit channels and sparse moment decoding | `DigitTheorem`, `ChannelBatch`, `PaletteLayer`, `MomentTheorem`, `MomentExamples` | Two-layer networks parameterized by an upper bound on distinct high digits, exact matching from sparse conditional sums without a high-digit dictionary, and dense versus bent-family tightness examples. |
| Public-prime sumsets and prefix certificates | `SumsetTheorem`, `PrefixTheorem`, `PrefixStack` | Certified public-prime trials with uniform seed distributions and deterministic rowwise support certificates at all binary truncations with abstention outside the support limit. |
| Support-adaptive cube-root compiler and separation | `CubeModel`, `CubeGap`, `PortCompiler`, `PortTrace`, `RankStack`, `SmallCount` | Typed-chain compiler into square position-free attention blocks, cube-root five-layer counting and unconditional bounds, and uniform exponent separation against coordinate-rounded one-layer solvers. |
| Diversity envelope, histograms, windows, and global recovery | `Diversity`, `DiversityModel`, `DiversityGap`, `HistogramMatrix`, `WindowModel`, `WindowGap`, `DecisionLower`, `GridMatrix`, `GridAttain`, `GlobalMatch` | Exact integer diversity thresholds, minimax and pointwise one-layer envelopes over diversity bands and intervals, fixed-diversity Boolean and histogram matrix lower bounds, matching two-head histogram attainment, and deterministic algebraic recovery under small doubling. |

## Exact Assumptions and Conventions

All Lean proofs use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Static inspection confirms zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, or `dbg_trace` across all 349 modules.

The formalization models two explicit softmax rounding conventions on the same projections, grids, head counts, and widths. Under the internal fixed-grid convention, softmax exponentials and sums are quantized on an explicit grid `Grid.q R t = floor(t * S) / S` inside the head. Under the boundary-output convention (`BoundaryTransformer` and certified multi-layer stacks), exact real softmax weighted means are rounded once on output into a shared finite scalar alphabet.

Position-free constructions restrict every layer to shared per-row functions and standard dot-product attention with fixed sparse `Q`, `K`, and `V` projections. No positional index, side channel, or separate residual channel passes between layers unless explicitly packed inside the layer output coordinates.

Two witness-counting policies appear across the theorems. The reuse policy counts ordered pairs or tuples allowing repeated indices, and the distinct-index policy bans index reuse and excludes the target position cleanly. Both policies are covered simultaneously in `BothGap`, `FiniteGroups`, `CountOracle`, `RandomQuadratic`, and `DiversityModel`.

Resource bounds use the `m p H D` measure from `OrderCertificate` and its multi-layer counterparts, accounting for precision, word alphabet, head count, and dimension. Local arithmetic allowances such as the conservative `768L`-bit allowance in `FiveSafe` and `CountSafe` bound scalar representation size and exclude local evaluation runtime.

One-layer lower bounds specify their comparison class explicitly in each theorem statement. `OneLayer` and `GridMatrix` bound grid-rounded heads, `ExactMatch3`, `KLower`, `DistinctLower`, `BothGap`, `FiveGap`, and `HistogramMatrix` allow arbitrary internal real softmax arithmetic with monotone coordinate-wise output quantization or bounded readout alphabets, and `AnchoredGap` permits target-dependent score functions, values, quantizers, and decoders at position zero.

Randomized reductions (`HashReduction`, `RandomQuadratic`, `CertifiedQuadratic`, `SumsetTheorem`) operate over explicit finite probability spaces with uniform seed distributions and no asymptotic external probability axioms.

## Verification Commands

Run the lightweight static portability and coverage check from this directory using Python 3.11 or newer.

```bash
python3 verify_coverage.py
```

Add `--strict-clean` before committing or archiving to confirm that `.lake` and `__pycache__` are absent.

```bash
python3 verify_coverage.py --strict-clean
```

Build the full Lean library and verify every theorem signature and axiom report from this directory using Lean 4.24.0 (`elan` reads `lean-toolchain` automatically).

```bash
lake exe cache get
lake build
lake env lean Verify.lean
```

Every `#print axioms` line in the output of `lake env lean Verify.lean` should report only a subset of `propext`, `Classical.choice`, and `Quot.sound`.

Seventeen of the twenty-four numerical check scripts use only the Python standard library and run directly from this directory (`check_block_counts.py`, `check_blocks.py`, `check_channels.py`, `check_distinct.py`, `check_diversity.py`, `check_dyadic_trials.py`, `check_encoding.py`, `check_global.py`, `check_hash.py`, `check_means.py`, `check_moment_sums.py`, `check_prefix.py`, `check_prime_bridge.py`, `check_quadratic.py`, `check_random_primes.py`, `check_replication.py`, and `check_sumset.py`). Seven scripts require `python-flint` version `0.9.0` for certified Arb ball arithmetic (`check_matchk.py`, `check_shared.py`, `check_cube.py`, `check_channels_grid.py`, `check_distinct_grid.py`, `check_moment_grid.py`, and `check_capacity_grid.py`).

## Gaps and Packaging Notes

The upstream `lakefile.toml` listed only the original 44 modules in `roots` from an earlier snapshot, leaving 305 added Lean modules outside the `Verify` library target. This packaged copy updates `roots` in `lakefile.toml` to list all 349 sorted modules so `lake build` compiles the complete import closure of `Verify.lean`. All dependency URLs in `lake-manifest.json` are public HTTPS Git URLs with pinned commit revisions and relative `.lake` directories, so the manifest is portable as provided.

Full Lean compilation (`lake build`) and kernel axiom verification (`lake env lean Verify.lean`) were intentionally skipped during repository staging and remain to be run in a Lean 4.24.0 environment with Mathlib cache access.

Forty-four low-level helper Lean modules are imported transitively by `Verify.lean` without direct `#print axioms` statements of their own in `Verify.lean`. Because `#print axioms` inspects the entire transitive dependency graph of each checked theorem, their definitions and lemmas are checked transitively through the 1085 declarations in `Verify.lean`.

Twelve Python check scripts overwrite their matching sibling `*_results.txt` file when executed (`check_block_counts.py`, `check_blocks.py`, `check_channels.py`, `check_channels_grid.py`, `check_distinct.py`, `check_distinct_grid.py`, `check_dyadic_trials.py`, `check_hash.py`, `check_moment_sums.py`, `check_prime_bridge.py`, `check_replication.py`, and `check_shared.py`). Running them inside a clean checkout will refresh those baseline fixtures in place.
