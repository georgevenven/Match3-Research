# Research catalog

[Results](results.md) · [Correction register](corrections.md) · [Reproduction](reproduce.md) · [Papers](../foundations/README.md) · [Lean core](../work/README.md) · [Experiments](../experiments/README.md)

This index links to the drafts by their original titles. Some titles describe attempts that were later refuted. Check the correction register before relying on an exponent. Folder links include local tests, captured outputs and companion proofs.

[Collections](#collections) · [Second round](#second-round) · [Top-level notes](#top-level-notes) · [Earlier studies](#earlier-studies) · [Proof files](#proof-files) · [Other checks](#other-checks)

## Collections

| Folder | Reports and notes | Companion files |
| --- | --- | --- |
| [Arithmetic](../sprint/Arithmetic) | [Where does the zero test happen?](../sprint/Arithmetic/Decoder/README.md)<br>[The exponent of the two-error cost for one three-party diagonal](../sprint/Arithmetic/digit-tradeoff.md)<br>[What the nine-fourths theorem gives for Match3](../sprint/Arithmetic/matrix.md)<br>[Arithmetic tensor geometry and two-layer Match3](../sprint/Arithmetic/README.md)<br>[Three-party diagonals under two simultaneous errors](../sprint/Arithmetic/robust-diagonal.md)<br>[A direct linear bound for a diagonal with two errors](../sprint/Arithmetic/syndrome.md) | 39 Lean files · 4 programs · 6 records |
| [Columns](../sprint/Columns) | [How many senders does the second layer need on a single input?](../sprint/Columns/actual.md)<br>[A fixed number of adaptive priority queries](../sprint/Columns/adaptive.md)<br>[Two-layer lower bounds from approximate fits to the actual contributions](../sprint/Columns/approximate.md)<br>[Two layers with a dense part and exceptional senders](../sprint/Columns/hybrid.md)<br>[Two layers with logarithmically many learned features and arbitrary score spread](../sprint/Columns/logarithmic.md)<br>[Growing rank and unknown sparse errors on distinct inputs](../sprint/Columns/pivots.md)<br>[Private rank-one terms and a shared dictionary of pair counts](../sprint/Columns/products.md)<br>[A necessary matrix rigidity condition for two-layer Match3](../sprint/Columns/repetition.md)<br>[A lower bound under ordinary row rigidity, with no local mask](../sprint/Columns/rigidity.md)<br>[Sharing the sender table without value spacing](../sprint/Columns/shared-values.md)<br>[Many first-layer heads on one shared embedding](../sprint/Columns/shared.md)<br>[A simultaneous integer sketch for the whole first layer](../sprint/Columns/sketch.md)<br>[Signed decisions after arbitrary learned first-layer reads](../sprint/Columns/smoothing.md)<br>[A single priority winner with an unrestricted ordering](../sprint/Columns/winner.md) | 7 Lean files · 9 programs · 9 records |
| [DeepUpper](../sprint/DeepUpper) | [A constant number of coordinates at deterministic $O(N\log N)$ fractional bits](../sprint/DeepUpper/anchor.md)<br>[Shorter grids by testing several hash collisions inside a single product floor](../sprint/DeepUpper/hashes.md)<br>[Deterministic partner tests with an $O(N\log N)$-bit internal grid](../sprint/DeepUpper/polynomial.md)<br>[The number of stored symbols alone does not bound internal precision](../sprint/DeepUpper/precision.md)<br>[A single rank-one head can encode every equivariant Boolean map if the scale is free](../sprint/DeepUpper/scalar.md)<br>[One rank-one head for Boolean Match3 if the product grid is fine enough](../sprint/DeepUpper/windows.md) | 5 programs · 4 records |
| [Geometry](../sprint/Geometry) | [Removing low-rank weights from disjointness](../sprint/Geometry/face.md)<br>[Removing an arbitrary low-rank completion on disjoint pairs](../sprint/Geometry/face_polynomial.md)<br>[Spectral geometry and one exact normalization](../sprint/Geometry/README.md) | 25 Lean files · [interface.py](../sprint/Geometry/interface.py) · [replay.sh](../sprint/Geometry/replay.sh) · [verification.txt](../sprint/Geometry/verification.txt) |
| [MultiTarget](../sprint/MultiTarget) | [Simultaneous Match3 queries](../sprint/MultiTarget/README.md) | 64 Lean files · 3 programs · 55 records |
| [Triadic](../sprint/Triadic) | [One layer of sliding-window triadic attention](../sprint/Triadic/README.md) | 4 Lean files · [check.py](../sprint/Triadic/check.py) · [check.txt](../sprint/Triadic/check.txt) |
| [Valiant](../sprint/Valiant) | Checks and sources | 5 Lean files |

## Second round

| Folder | Reports and notes | Companion files |
| --- | --- | --- |
| [A1](../sprint/AB/A1) | [A1. All-target reductions for depth-2 all-output Match3: barriers and a compression lemma](../sprint/AB/A1/REPORT.md) | [profile_check.py](../sprint/AB/A1/profile_check.py) · [target_barrier.py](../sprint/AB/A1/target_barrier.py) |
| [A2](../sprint/AB/A2) | [Track A2: Graph-Restricted Hybrid Lower Bounds on Learned Two-Layer `PosFree.outputGrid` Tables and a Sharp Layer-1 Incompressibility Barrier at $m = \Theta(\log N)$](../sprint/AB/A2/REPORT.md) | [verify_a2.py](../sprint/AB/A2/verify_a2.py) · [tests.txt](../sprint/AB/A2/tests.txt) |
| [A3](../sprint/AB/A3) | [Weighted Spectral Bridges for Two-Layer `PosFree.outputGrid` Match3 (Track A / A3)](../sprint/AB/A3/REPORT.md) | [verify_a3.py](../sprint/AB/A3/verify_a3.py) · [verify_a3.txt](../sprint/AB/A3/verify_a3.txt) |
| [A4](../sprint/AB/A4) | [A4 — Private block bits and the face broadcast: a joint-cost lower bound for coarse-key second layers, with the barriers that stop it](../sprint/AB/A4/REPORT.md) | [verify_a4.py](../sprint/AB/A4/verify_a4.py) · [tests.txt](../sprint/AB/A4/tests.txt) |
| [A5](../sprint/AB/A5) | [Independent Referee Report: `sprint/DeepUpper/precision.md`](../sprint/AB/A5/REPORT.md) | [verify_precision.py](../sprint/AB/A5/verify_precision.py) · [test_output.txt](../sprint/AB/A5/test_output.txt) |
| [A6](../sprint/AB/A6) | [Exact Weighted Disjointness $P = Z \cdot \mathrm{DISJ}_n$ at Unbounded Rank and Dynamic Range](../sprint/AB/A6/proof.md) | [verify.py](../sprint/AB/A6/verify.py) · [tests.txt](../sprint/AB/A6/tests.txt) |
| [A7](../sprint/AB/A7) | Checks and sources | [audit_a7.py](../sprint/AB/A7/audit_a7.py) · [tests.txt](../sprint/AB/A7/tests.txt) |
| [A9](../sprint/AB/A9) | [Independent Mathematical Referee Report on `sprint/AB/A2/REPORT.md`](../sprint/AB/A9/report.md) | [check.py](../sprint/AB/A9/check.py) · [tests.txt](../sprint/AB/A9/tests.txt) |
| [A10](../sprint/AB/A10) | [Restricted-Row Face Elimination, Mixed-Row Compression Refutations, and Sparse Positive Denominators](../sprint/AB/A10/proof.md) | [test_a10.py](../sprint/AB/A10/test_a10.py) · [tests.txt](../sprint/AB/A10/tests.txt) |
| [A12](../sprint/AB/A12) | [A12 — Mathematical Audit: Per-Input Column-Span / Empirical-Rank Lower Bounds via Klauck SDPT and Ternary Faces](../sprint/AB/A12/report.md) | [tests.py](../sprint/AB/A12/tests.py) · [tests.txt](../sprint/AB/A12/tests.txt) |
| [AboveLog](../sprint/AB/AboveLog) | [Extending `logarithmic.md` Past $c \log_2 N$: Obstructions, Sharp Restrictions, and Sharpened Thresholds](../sprint/AB/AboveLog/REPORT.md) | [verify.py](../sprint/AB/AboveLog/verify.py) · [tests.txt](../sprint/AB/AboveLog/tests.txt) |
| [ApproxAudit](../sprint/AB/ApproxAudit) | [Independent Mathematical Referee Report: `sprint/Columns/approximate.md`](../sprint/AB/ApproxAudit/REPORT.md) | [test_approx_audit.py](../sprint/AB/ApproxAudit/test_approx_audit.py) |
| [Attained](../sprint/AB/Attained) | [Few score levels per row with arbitrary exceptions: a polynomial two-layer bound at growing logit dimension](../sprint/AB/Attained/PROOF.md) | [verify_attained.py](../sprint/AB/Attained/verify_attained.py) · [tests.txt](../sprint/AB/Attained/tests.txt) |
| [B1](../sprint/AB/B1) | [Sprint AB/B1 (Track B Construction): Demand-Driven Modulus Growth via Overlapping Skinny CRT Transforms, Chunk-Split Asymmetric Bucket Joins, Additive-Core + Large-Sidon-Outlier Decomposition, and Model-Universal Conditional Reductions](../sprint/AB/B1/REPORT.md) | [verify_b1.py](../sprint/AB/B1/verify_b1.py) · [tests.txt](../sprint/AB/B1/tests.txt) |
| [B2](../sprint/AB/B2) | [Sprint AB/B2 (Track B): Code-Addressed Multi-Probe Heads, a Depth-1 Solver for Public-Support Inputs (Sparse Sidon with Isolated Hits Included), and Why Composed Incomplete Filters Stay at $\sqrt N$](../sprint/AB/B2/REPORT.md) | [verify_b2.py](../sprint/AB/B2/verify_b2.py) · [tests.txt](../sprint/AB/B2/tests.txt) |
| [B3](../sprint/AB/B3) | [Sprint AB/B3 (Track B): Overcoming the A24 Dvir–Gopi Carry/CRT Obstruction via CRT–BBR Trilinear Matching Vectors, Base-6 Carry-Query Adjustments, Multi-Layer Adaptive $k$-Server & Coded-Polynomial Laws, and Deterministic All-Output Reuse/Strict Solvers](../sprint/AB/B3/REPORT.md) | [verify_b3.py](../sprint/AB/B3/verify_b3.py) · [tests.txt](../sprint/AB/B3/tests.txt) |
| [B4](../sprint/AB/B4) | [Sprint AB/B4 (Track B): Dense-Score Implicit Skinny Products, 1-Layer Paired-Prony & $O(\log N)$-Layer Witness Self-Reduction, Dual-Regime $P = N^{1.5+\delta}$ Supersparse Bloom Reduction, and Multi-Prime Conservation Laws](../sprint/AB/B4/REPORT.md) | [verify_b4.py](../sprint/AB/B4/verify_b4.py) · [tests.txt](../sprint/AB/B4/tests.txt) |
| [B5](../sprint/AB/B5) | [Track B attempt and a polynomial-scale replacement for the CRT theorem](../sprint/AB/B5/REPORT.md) | [verify_b5.py](../sprint/AB/B5/verify_b5.py) · [tests.txt](../sprint/AB/B5/tests.txt) |
| [B6](../sprint/AB/B6) | [Sprint AB/B6 (Track B): the B3 detector is sum-coupled — parity-cube fooling, a keyed-head 3SUM transfer, and an automaton-width solver](../sprint/AB/B6/REPORT.md) | [verify_b6.py](../sprint/AB/B6/verify_b6.py) · [tests.txt](../sprint/AB/B6/tests.txt) |
| [B7](../sprint/AB/B7) | [Forensic Audit of B4, Constructive Computation of Sparse Threshold Factorizations in `PosFree.lean`, and Weighted-Forster / Disjointness Tradeoffs](../sprint/AB/B7/REPORT.md) | [verify_b7.py](../sprint/AB/B7/verify_b7.py) · [tests.txt](../sprint/AB/B7/tests.txt) |
| [B8](../sprint/AB/B8) | [Referee Report on `sprint/AB/B4/REPORT.md`](../sprint/AB/B8/report.md) | [CloneRows.lean](../sprint/AB/B8/CloneRows.lean) · [test_b8.py](../sprint/AB/B8/test_b8.py) · [tests.txt](../sprint/AB/B8/tests.txt) |
| [B9](../sprint/AB/B9) | [Sprint AB/B9 Independent Review of `sprint/AB/B1/REPORT.md` & Unconditional Deterministic $O(\sqrt{N}\log N)$ Improvement](../sprint/AB/B9/report.md) | [test_b9.py](../sprint/AB/B9/test_b9.py) · [tests.txt](../sprint/AB/B9/tests.txt) |
| [B10](../sprint/AB/B10) | [Independent Audit of the One-Head, Constant-Width Strengthening of B5](../sprint/AB/B10/REPORT.md) | [verify_b10.py](../sprint/AB/B10/verify_b10.py) · [tests.txt](../sprint/AB/B10/tests.txt) |
| [BMMBreak](../sprint/AB/BMMBreak) | [Track A Adversarial Resolution — Breaking Sketch-Based Lower Bounds on Public $t^2$-Target BMM (`Winner/REPORT.md` Thm 4c)](../sprint/AB/BMMBreak/REPORT.md) | [verify_bmm_break.py](../sprint/AB/BMMBreak/verify_bmm_break.py) · [tests.txt](../sprint/AB/BMMBreak/tests.txt) |
| [BMMInfo](../sprint/AB/BMMInfo) | [Track A — Information-Theoretic Analysis of Distinct-Token Bipartite Matrix-DISJ (BMM)](../sprint/AB/BMMInfo/REPORT.md) | [verify_bmm_info.py](../sprint/AB/BMMInfo/verify_bmm_info.py) · [tests.txt](../sprint/AB/BMMInfo/tests.txt) |
| [CubeRoot](../sprint/AB/CubeRoot) | [Cube-root width from two small sets of symbols](../sprint/AB/CubeRoot/README.md)<br>[Attacking $N^{1/3}$ Width for Position-Free Match3 at $M = N^4$: Structural Barriers, Exact Rectangular-MM Lock, Deterministic Asymmetric 3D-Antichain, and Falsifiable Reduced Targets](../sprint/AB/CubeRoot/REPORT.md) | [cover.py](../sprint/AB/CubeRoot/cover.py) · [verify_cuberoot.py](../sprint/AB/CubeRoot/verify_cuberoot.py) · 2 records |
| [FaceAudit](../sprint/AB/FaceAudit) | [Adversarial Referee Report: `sprint/Geometry/face.md`](../sprint/AB/FaceAudit/REPORT.md) | [audit_face.py](../sprint/AB/FaceAudit/audit_face.py) · [tests.txt](../sprint/AB/FaceAudit/tests.txt) |
| [FacePlus](../sprint/AB/FacePlus) | [FacePlus: refereeing `Geometry/face.md`, and weights beyond rank r](../sprint/AB/FacePlus/REPORT.md) | [verify_faceplus.py](../sprint/AB/FacePlus/verify_faceplus.py) · [verify_faceplus.txt](../sprint/AB/FacePlus/verify_faceplus.txt) |
| [Freeze](../sprint/AB/Freeze) | [Dissociated-Generator Freezing: Direct-Product Subcubes, Adaptive Layer-2 Lower Bounds, and Sharp Obstacles](../sprint/AB/Freeze/REPORT.md) | [verify_freeze.py](../sprint/AB/Freeze/verify_freeze.py) · [tests.txt](../sprint/AB/Freeze/tests.txt) |
| [HalfspaceDense](../sprint/AB/HalfspaceDense) | [Track A — Dense 0/1 Hard-Threshold Layer-2 Attention over Arbitrary Layer-1 Sketches](../sprint/AB/HalfspaceDense/REPORT.md) | [verify_halfspace.py](../sprint/AB/HalfspaceDense/verify_halfspace.py) · [tests.txt](../sprint/AB/HalfspaceDense/tests.txt) |
| [HashAudit](../sprint/AB/HashAudit) | [Adversarial Audit of `sprint/DeepUpper/hashes.md`](../sprint/AB/HashAudit/REPORT.md) | [audit_hashes.py](../sprint/AB/HashAudit/audit_hashes.py) · [audit_posfree_and_barriers.py](../sprint/AB/HashAudit/audit_posfree_and_barriers.py) · [tests.txt](../sprint/AB/HashAudit/tests.txt) |
| [HashDet](../sprint/AB/HashDet) | [Deterministic $N^{1+o(1)}$-Bit Hash Match3: Rigorous Limits and Positive Progress](../sprint/AB/HashDet/REPORT.md) | [verify_hashdet.py](../sprint/AB/HashDet/verify_hashdet.py) · [verify_hashdet.txt](../sprint/AB/HashDet/verify_hashdet.txt) |
| [HashTail](../sprint/AB/HashTail) | [Almost-Additive Hash Tails, Obstructions, Derandomization, and Packed-Score Implications](../sprint/AB/HashTail/REPORT.md) | [verify_hashtail.py](../sprint/AB/HashTail/verify_hashtail.py) · [tests.txt](../sprint/AB/HashTail/tests.txt) |
| [HybridAudit](../sprint/AB/HybridAudit) | [Independent Mathematical Referee Report: `sprint/Columns/hybrid.md`](../sprint/AB/HybridAudit/REPORT.md) | [audit_hybrid.py](../sprint/AB/HybridAudit/audit_hybrid.py) · [tests.txt](../sprint/AB/HybridAudit/tests.txt) |
| [LiuProjection](../sprint/AB/LiuProjection) | [A deterministic projection filter with logarithmic words](../sprint/AB/LiuProjection/filter.md)<br>[What sparse modular listing can do for Match3](../sprint/AB/LiuProjection/README.md)<br>[One small role suffices in constant depth](../sprint/AB/LiuProjection/small.md) | 3 programs · 3 records |
| [LogReview](../sprint/AB/LogReview) | [Independent Referee Report: `sprint/Columns/logarithmic.md`](../sprint/AB/LogReview/REPORT.md) | — |
| [PivotAudit](../sprint/AB/PivotAudit) | [Independent Adversarial Audit of `sprint/Columns/pivots.md`](../sprint/AB/PivotAudit/REPORT.md) | [test_end_to_end_boolean.py](../sprint/AB/PivotAudit/test_end_to_end_boolean.py) · [test_pivots_adversarial.py](../sprint/AB/PivotAudit/test_pivots_adversarial.py) · [tests.txt](../sprint/AB/PivotAudit/tests.txt) |
| [PolyAudit](../sprint/AB/PolyAudit) | [Adversarial Audit of `sprint/DeepUpper/polynomial.md` (Sections 1–6)](../sprint/AB/PolyAudit/REPORT.md) | 7 programs · 7 records |
| [PolyShort](../sprint/AB/PolyShort) | [Precision-Curve Improvements, Single-Scalar Normalizer Lower Bounds, Radix-Packed Antichain Separation, and Algebraic Obstructions for Reorganizing `DeepUpper/polynomial.md`](../sprint/AB/PolyShort/REPORT.md) | [verify_polyshort.py](../sprint/AB/PolyShort/verify_polyshort.py) · [tests.txt](../sprint/AB/PolyShort/tests.txt) |
| [ProbeBoost](../sprint/AB/ProbeBoost) | Checks and sources | [verify_probeboost.py](../sprint/AB/ProbeBoost/verify_probeboost.py) · [tests.txt](../sprint/AB/ProbeBoost/tests.txt) |
| [ProductGrowth](../sprint/AB/ProductGrowth) | [Track A Algebraic Subproblem: Product Growth for Rank $r > 1$](../sprint/AB/ProductGrowth/REPORT.md) | 3 programs |
| [RankCompilerAudit](../sprint/AB/RankCompilerAudit) | [Track A Adversarial Audit of `RankVerify/REPORT.md` §1 (2-Layer `PosFree` FMM Compiler under $\omega = 9/4$)](../sprint/AB/RankCompilerAudit/REPORT.md) | [audit_checks.py](../sprint/AB/RankCompilerAudit/audit_checks.py) · [tests.txt](../sprint/AB/RankCompilerAudit/tests.txt) |
| [RankVerify](../sprint/AB/RankVerify) | [Track A Verification under $\omega(F) = 9/4$: Audit of `BMMBreak` & Exact Reach of the Weighted Rank Floor](../sprint/AB/RankVerify/REPORT.md) | [verify_rank_track_a.py](../sprint/AB/RankVerify/verify_rank_track_a.py) · [tests.txt](../sprint/AB/RankVerify/tests.txt) |
| [RealAnchors](../sprint/AB/RealAnchors) | [Track A (`RealAnchors`): Real Signed Bilinear + Affine Strict Thresholds for Balanced Simultaneous BMM](../sprint/AB/RealAnchors/REPORT.md) | [verify_real_anchors.py](../sprint/AB/RealAnchors/verify_real_anchors.py) · [tests.txt](../sprint/AB/RealAnchors/tests.txt) |
| [RepeatAudit](../sprint/AB/RepeatAudit) | [Adversarial Audit of `repetition.md` and `actual.md`, Rank-Loss Analysis, and Distinct-Symbol Extension](../sprint/AB/RepeatAudit/AUDIT.md) | [verify_audit.py](../sprint/AB/RepeatAudit/verify_audit.py) · [verify_audit.txt](../sprint/AB/RepeatAudit/verify_audit.txt) |
| [RigidityAudit](../sprint/AB/RigidityAudit) | [Referee Audit of `rigidity.md` (Rank-Descending Lower Bound for Match3)](../sprint/AB/RigidityAudit/REPORT.md) | [test_rigidity_audit.py](../sprint/AB/RigidityAudit/test_rigidity_audit.py) |
| [ShiftProduct](../sprint/AB/ShiftProduct) | [ShiftProduct — Private Cyclic-Shift Direct Product for Hybrid Two-Layer Attention (`PosFree.outputGrid`)](../sprint/AB/ShiftProduct/REPORT.md) | [verify_shift_product.py](../sprint/AB/ShiftProduct/verify_shift_product.py) · [tests.txt](../sprint/AB/ShiftProduct/tests.txt) |
| [Simultaneous](../sprint/AB/Simultaneous) | [Switching witnesses removes all one-party terms](../sprint/AB/Simultaneous/checkerboards.md)<br>[Two-sided bands and multiple exact quotients](../sprint/AB/Simultaneous/decoders.md)<br>[How many shared features do simultaneous signed thresholds need?](../sprint/AB/Simultaneous/README.md) | 14 Lean files · [check.py](../sprint/AB/Simultaneous/check.py) · [check.txt](../sprint/AB/Simultaneous/check.txt) |
| [SmoothingAudit](../sprint/AB/SmoothingAudit) | [Independent Referee Audit of `sprint/Columns/smoothing.md` (Track A)](../sprint/AB/SmoothingAudit/REPORT.md) | [test_smoothing_audit.py](../sprint/AB/SmoothingAudit/test_smoothing_audit.py) · [tests.txt](../sprint/AB/SmoothingAudit/tests.txt) |
| [Spread](../sprint/AB/Spread) | [What a spread bound buys in two rounds](../sprint/AB/Spread/README.md) | [batch.py](../sprint/AB/Spread/batch.py) · [verify_spread.py](../sprint/AB/Spread/verify_spread.py) · 2 records |
| [StrictWindow](../sprint/AB/StrictWindow) | [Referee Audit of `windows.md` and Strict-Index Match3 in One Rank-One Head](../sprint/AB/StrictWindow/REPORT.md) | [referee_windows.py](../sprint/AB/StrictWindow/referee_windows.py) · [verify_strict.py](../sprint/AB/StrictWindow/verify_strict.py) · 2 records |
| [ThreeScales](../sprint/AB/ThreeScales) | [The 3-Scale Exact Quotient Core of Two-Layer Attention: Positive Collapses, $q$-adic Torsion, and Decisive Obstructions](../sprint/AB/ThreeScales/REPORT.md) | [verify_three_scales.py](../sprint/AB/ThreeScales/verify_three_scales.py) · [tests.txt](../sprint/AB/ThreeScales/tests.txt) |
| [Tomar](../sprint/AB/Tomar) | [Tomar v4 and exact readouts of Match3](../sprint/AB/Tomar/README.md) | [verify_tomar.py](../sprint/AB/Tomar/verify_tomar.py) · [verify_tomar.txt](../sprint/AB/Tomar/verify_tomar.txt) |
| [Traffic](../sprint/AB/Traffic) | [Time-Space Task Tiling, Implicit-Column Recomputation, Fused Masking Filters, and Communication-Reductions for All-Output Match3 mod $N^4$](../sprint/AB/Traffic/REPORT.md) | [verify_traffic.py](../sprint/AB/Traffic/verify_traffic.py) · [tests.txt](../sprint/AB/Traffic/tests.txt) |
| [Winner](../sprint/AB/Winner) | [Track A — Unbounded-Priority Layer-2 Winner over Arbitrary Dense `PosFree.outputGrid` Layer 1](../sprint/AB/Winner/REPORT.md) | [verify_winner.py](../sprint/AB/Winner/verify_winner.py) · [tests.txt](../sprint/AB/Winner/tests.txt) |
| [WinnerGameAudit](../sprint/AB/WinnerGameAudit) | [Adversarial Referee Report: `sprint/Columns/winner.md`](../sprint/AB/WinnerGameAudit/REPORT.md) | [audit_winner.py](../sprint/AB/WinnerGameAudit/audit_winner.py) · [tests.txt](../sprint/AB/WinnerGameAudit/tests.txt) |

## Top-level notes

| File | Subject | Same-name check |
| --- | --- | --- |
| [balanced.md](../sprint/balanced.md) | A square-root lower bound with bounded attention weights and few rounded outcomes | [balanced.py](../sprint/balanced.py) |
| [binary.md](../sprint/binary.md) | Logarithmic dimensions with unrestricted scores on selected digits | [binary.py](../sprint/binary.py) |
| [certificates.md](../sprint/certificates.md) | What two rows can certify after arbitrary preprocessing | — |
| [checkerboard.md](../sprint/checkerboard.md) | Hiding several intersections in Boolean disjointness | [checkerboard.py](../sprint/checkerboard.py) |
| [comparison_wires.md](../sprint/comparison_wires.md) | An exact reduction from comparison layers to sparse linear circuits | — |
| [corridor.md](../sprint/corridor.md) | An absolute exponent at arbitrary depth for scalar grid attention | [corridor.py](../sprint/corridor.py) |
| [cross_rank.md](../sprint/cross_rank.md) | What two layers require of the exponential weight matrix | [cross_rank.py](../sprint/cross_rank.py) |
| [curvature.md](../sprint/curvature.md) | A two-layer lower bound at polynomial grid resolution | [curvature.py](../sprint/curvature.py) |
| [curve_depth.md](../sprint/curve_depth.md) | Many small differences in a scalar or polynomial attention read | [curve_depth.py](../sprint/curve_depth.py) |
| [direct-product.md](../sprint/direct-product.md) | Information needed outside one attention layer | — |
| [exact_alphabet.md](../sprint/exact_alphabet.md) | How many distinct exact means can a head store? | [exact_alphabet.py](../sprint/exact_alphabet.py) |
| [first-state.md](../sprint/first-state.md) | A first-layer constraint on unrestricted quartic Match3 | — |
| [fresh_states.md](../sprint/fresh_states.md) | What any small set of first-layer rows leaves unresolved | [fresh_states.py](../sprint/fresh_states.py) |
| [grid_depth.md](../sprint/grid_depth.md) | A finite-field test for the thresholds of a scalar attention head | [grid_depth.py](../sprint/grid_depth.py) |
| [gt-product.md](../sprint/gt-product.md) | A direct product for real comparisons | — |
| [interactive_depth.md](../sprint/interactive_depth.md) | Interactive simulation of dense, externally rounded attention | [interactive_depth.py](../sprint/interactive_depth.py) |
| [late-queries.md](../sprint/late-queries.md) | One witness from a batch of late queries | — |
| [mean_histories.md](../sprint/mean_histories.md) | Decoding several normalized sums with changing denominators | [mean_histories.py](../sprint/mean_histories.py) |
| [normalization.md](../sprint/normalization.md) | When the last softmax has to use an intermediate scale | [normalization.py](../sprint/normalization.py) |
| [numerics.md](../sprint/numerics.md) | Where rounding happens and which results survive it | — |
| [one_hit.md](../sprint/one_hit.md) | One genuine witness anywhere | [one_hit.py](../sprint/one_hit.py) |
| [opposite.md](../sprint/opposite.md) | Two layers with deterministic query features and arbitrary score spread | [opposite.py](../sprint/opposite.py) |
| [opposite_two.md](../sprint/opposite_two.md) | Two layers with deterministic query features and arbitrary score spread | — |
| [oscillation.md](../sprint/oscillation.md) | Few shared thresholds at arbitrary depth | [oscillation.py](../sprint/oscillation.py) |
| [overview.md](../sprint/overview.md) | Match3 at a quartic modulus | — |
| [paired_cells.md](../sprint/paired_cells.md) | When one other learned row can certify a positive target | [paired_cells.py](../sprint/paired_cells.py) |
| [piecewise.md](../sprint/piecewise.md) | Growing dimension and arbitrary scores from a scalar input | [piecewise.py](../sprint/piecewise.py) |
| [planted_xor.md](../sprint/planted_xor.md) | Several hidden pairs at one target | [planted_xor.py](../sprint/planted_xor.py) |
| [precision_loophole.md](../sprint/precision_loophole.md) | A one-layer universality theorem when the grid precision is free | — |
| [probes.md](../sprint/probes.md) | A square-root bound for two adaptive reads | — |
| [random_values.md](../sprint/random_values.md) | Randomized value tables with bounded weight ratios | [random_values.py](../sprint/random_values.py) |
| [ranked.md](../sprint/ranked.md) | Match3 with ranked attention and a dense final layer | [ranked.py](../sprint/ranked.py) |
| [rational_depth.md](../sprint/rational_depth.md) | Scalar attention with rational queries, keys and thresholds | [rational_depth.py](../sprint/rational_depth.py) |
| [README.md](../sprint/README.md) | Research notebooks | — |
| [repeated.md](../sprint/repeated.md) | Repeated symbols and the precision of a first attention layer | [repeated.py](../sprint/repeated.py) |
| [residue_span.md](../sprint/residue_span.md) | Large key grids at arbitrary depth | [residue_span.py](../sprint/residue_span.py) |
| [scalar_depth.md](../sprint/scalar_depth.md) | A polynomial lower bound at every fixed depth for scalar attention scores | [scalar_depth.py](../sprint/scalar_depth.py) |
| [score_levels.md](../sprint/score_levels.md) | What the score patterns force in deep attention | [score_levels.py](../sprint/score_levels.py) |
| [sector.md](../sprint/sector.md) | A depth-uniform obstruction for scalar attention with moving thresholds | [sector.py](../sprint/sector.py) |
| [sender_groups.md](../sprint/sender_groups.md) | A two-layer lower bound with a shared sender embedding | [sender_groups.py](../sprint/sender_groups.py) |
| [shifted_groups.md](../sprint/shifted_groups.md) | Arbitrarily close values in a shared embedding | — |
| [signed_profiles.md](../sprint/signed_profiles.md) | A common signed combination for all tests of a few learned rows | [signed_profiles.py](../sprint/signed_profiles.py) |
| [sliding.md](../sprint/sliding.md) | A position-free tradeoff for reporting witnesses | [sliding.py](../sprint/sliding.py) |
| [sparse_layers.md](../sprint/sparse_layers.md) | A lower bound when later layers use few sources | — |
| [stability.md](../sprint/stability.md) | Dense attention with separated states | [stability.py](../sprint/stability.py) |
| [transfer.md](../sprint/transfer.md) | From decisions to one witness without added rows | — |
| [uniform_grid.md](../sprint/uniform_grid.md) | A depth-uniform lower bound without a score spread bound | [uniform_grid.py](../sprint/uniform_grid.py) |
| [vector_depth.md](../sprint/vector_depth.md) | A polynomial lower bound at every fixed depth and fixed score dimension | [vector_depth.py](../sprint/vector_depth.py) |
| [vertical.md](../sprint/vertical.md) | A three-dimensional partition for shifted weights | — |
| [window.md](../sprint/window.md) | Arbitrary scalar key grids and unbounded spread with a common cut list | [window.py](../sprint/window.py) |
| [zeros.md](../sprint/zeros.md) | Exact zeros in a dense final layer | [zeros.py](../sprint/zeros.py) |

## Earlier studies

| Folder | Reports and notes | Companion files |
| --- | --- | --- |
| [A](../sprint/A) | Checks and sources | [verify_and_falsify.py](../sprint/A/verify_and_falsify.py) · [tests.txt](../sprint/A/tests.txt) |
| [A2](../sprint/A2) | Checks and sources | [verify_a2.py](../sprint/A2/verify_a2.py) |
| [A3](../sprint/A3) | Checks and sources | [verify_a3.py](../sprint/A3/verify_a3.py) · [tests.txt](../sprint/A3/tests.txt) |
| [A4](../sprint/A4) | Checks and sources | [verify_a4.py](../sprint/A4/verify_a4.py) |
| [A6](../sprint/A6) | Checks and sources | [verify_a6.py](../sprint/A6/verify_a6.py) · [tests.txt](../sprint/A6/tests.txt) |
| [A8](../sprint/A8) | Checks and sources | [verify_a8.py](../sprint/A8/verify_a8.py) |
| [A9](../sprint/A9) | [Independent Audit of `sprint/A8/verify_a8.py`, Fixed $O(\sqrt{N}\log N)$ 4-Layer Deterministic `PosFree` Model, and Genuine 3-Layer Randomized Improvement](../sprint/A9/REPORT.md) | [verify_a9.py](../sprint/A9/verify_a9.py) · [tests.txt](../sprint/A9/tests.txt) |
| [A10](../sprint/A10) | [Nonmonotone Fragment Packing, 2026 Subquadratic 3SUM Circuit Obstructions, and Constructive Sub-$\sqrt{N}$ Position-Free Advances](../sprint/A10/REPORT.md) | [verify_a10.py](../sprint/A10/verify_a10.py) · [tests.txt](../sprint/A10/tests.txt) |
| [A11](../sprint/A11) | [Smooth Nonlinear Mixed-Hessian Conservation, Algebraic-Code Dichotomy, `R1MT` Constant-Depth Small-Sumset Match3, and Position-Free MPC Compilation](../sprint/A11/REPORT.md) | [verify_a11.py](../sprint/A11/verify_a11.py) · [tests.txt](../sprint/A11/tests.txt) |
| [A12](../sprint/A12) | [3-Party Fourier-Truncation TV Bounds, All-Depth Pairwise Gap-Filter & Exclusion Obstructions, Exchange-Graph & Disjointness-Collapse Barriers, and Sub-$\sqrt{N}$ Hub-Rerouting Witness Reuse](../sprint/A12/REPORT.md) | [verify_a12.py](../sprint/A12/verify_a12.py) · [tests.txt](../sprint/A12/tests.txt) |
| [A13](../sprint/A13) | [Ball–Podolskii–Prior (2026) Shifted-Dictionary Obstructions, Sub-$\sqrt{N}$ `PosFree` Degree-Partition & Clipped Global-OR Solvers, and the $k \times k$ Asymmetric Cayley-Cover Dichotomy](../sprint/A13/REPORT.md) | [verify_a13.py](../sprint/A13/verify_a13.py) · [tests.txt](../sprint/A13/tests.txt) |
| [A14](../sprint/A14) | [Concise Proofs & Exact Resource Accounting](../sprint/A14/PROOFS.md) | [verify_a14.py](../sprint/A14/verify_a14.py) |
| [A15](../sprint/A15) | [Sum-Per-Target & Non-Bilinear Counterexamples to A10/A14, Disjoint-Bucket Tensor Conservation, Singer Approximate-Rank Fix, and 2026 Data-Structure Fusion Barriers](../sprint/A15/REPORT.md) | [verify_a15.py](../sprint/A15/verify_a15.py) · [tests.txt](../sprint/A15/tests.txt) |
| [A16](../sprint/A16) | [Nonuniform Cell-Probe Compilers, Locally Decodable Data Structures, Universal Hash Saturation, Rigidity/Threshold Classification, and Disproofs of Current Lower-Bound Assumptions](../sprint/A16/REPORT.md) | [verify_a16.py](../sprint/A16/verify_a16.py) · [tests.txt](../sprint/A16/tests.txt) |
| [A17](../sprint/A17) | [Almost-Additive Random Modulus $P = N^{1.5 - \delta}$ & Repeated-Label Partial Low-Rank Matrix Completion — Conditional `PosFree.fixed` Reduction, Spectral/Non-Rigidity Conservation Laws, and Matching-Vector Packing Walls](../sprint/A17/REPORT.md) | [verify_a17.py](../sprint/A17/verify_a17.py) · [tests.txt](../sprint/A17/tests.txt) |
| [A18](../sprint/A18) | [High-Precision Layer-1 Primitives Beyond $K = N$, Falsification of `B16`'s 1-Layer DFT Obstruction, Sharp 2-Layer Sub-$\sqrt{N}$ Tradeoffs, Razor-Sharpness of `repeated.md`, and Unrestricted Walls](../sprint/A18/REPORT.md) | [verify_a18.py](../sprint/A18/verify_a18.py) · [tests.txt](../sprint/A18/tests.txt) |
| [A19](../sprint/A19) | [Deterministic 3-Pass $O(\sqrt{N}\operatorname{polylog} N)$ Position-Free Match3 mod $N^4$ — List-Recovery Reduction, Radix-Rank Scope, Structured Disproofs, CDF Gelfand-Width Barrier, & Duplicate Obstruction](../sprint/A19/REPORT.md) | [verify_a19.py](../sprint/A19/verify_a19.py) · [tests.txt](../sprint/A19/tests.txt) |
| [A20](../sprint/A20) | [High-Dynamic-Range Algebraic Projections, Exact Grid Boundary Extraction, Precomputed Residue-Table Sparse Correction, and Energy-Adaptive Random-Frequency Match3](../sprint/A20/REPORT.md) | [verify_a20.py](../sprint/A20/verify_a20.py) · [tests.txt](../sprint/A20/tests.txt) |
| [A21](../sprint/A21) | [Rank-2 Center-Dependent Nearest-Neighbor & Dynamic Range-Tree Oracles, Collapse of `scalar_depth.md`, and the Exact $(k, t)$ Phase-Transition Frontier on Many Disjoint Planted Triples in $\mathbb{Z}_{N^4}$](../sprint/A21/REPORT.md) | [verify_a21.py](../sprint/A21/verify_a21.py) · [tests.txt](../sprint/A21/tests.txt) |
| [A22](../sprint/A22) | [Non-Tuple Mechanisms Beyond Rank-2 Equality Routing — Recursive Sumset Bloom Conservation, Outlier-Immune Subspace Interference, Shifted Decompositions, List-Recovery Crossing, and the Exact Depth-$\ge 3$ Multicast-MPC Bottleneck](../sprint/A22/REPORT.md) | [verify_a22.py](../sprint/A22/verify_a22.py) · [tests.txt](../sprint/A22/tests.txt) |
| [A23](../sprint/A23) | [Gaussian Interval Stabbing with Nonlinear Inclusion-Exclusion Correction, Adaptive-Denominator `FullHead` Separation of `vector_depth.md` / `interactive_depth.md`, and Punctured-Interval Batched Implicit Joins](../sprint/A23/REPORT.md) | [verify_a23.py](../sprint/A23/verify_a23.py) · [tests.txt](../sprint/A23/tests.txt) |
| [A24](../sprint/A24) | [Native `PosFree` Compilation of 2-Server Dvir–Gopi IT-PIR, Two-Sided Adaptive $k$-Server & Coded Linear-Response PIR Walls, and Unknown Multiplicative-Automorphism Stride Recovery](../sprint/A24/REPORT.md) | [verify_a24.py](../sprint/A24/verify_a24.py) · [tests.txt](../sprint/A24/tests.txt) |
| [AlgebraicDescent](../sprint/AlgebraicDescent) | [Algebraic Descent for Bounded-Spread Multivariate Exponential Sums ($d \ge 3$)](../sprint/AlgebraicDescent/report.md) | [test_algebraic_descent.py](../sprint/AlgebraicDescent/test_algebraic_descent.py) · [test_end_to_end_d3.py](../sprint/AlgebraicDescent/test_end_to_end_d3.py) |
| [AltEntropy](../sprint/AltEntropy) | [Refutation of the Alternation-Entropy Conjecture via Subcritical Dyadic Trees](../sprint/AltEntropy/report.md) | 4 programs |
| [B](../sprint/B) | Checks and sources | [verify_direction_b.py](../sprint/B/verify_direction_b.py) · [tests.txt](../sprint/B/tests.txt) |
| [B3](../sprint/B3) | Checks and sources | [verify_b3.py](../sprint/B3/verify_b3.py) |
| [B4](../sprint/B4) | Checks and sources | [verify_b4.py](../sprint/B4/verify_b4.py) · [tests.txt](../sprint/B4/tests.txt) |
| [B6](../sprint/B6) | Checks and sources | 4 programs |
| [B7](../sprint/B7) | Checks and sources | [verify_b7.py](../sprint/B7/verify_b7.py) |
| [B8](../sprint/B8) | [Max/Min-Plus Geometry, Lifted Minkowski Sums, Distance Transforms, and Normalized Softmax for N-Row All-Target Boolean Match3 mod $N^4$](../sprint/B8/REPORT.md) | [verify_b8.py](../sprint/B8/verify_b8.py) · [tests.txt](../sprint/B8/tests.txt) |
| [B9](../sprint/B9) | [NOF 3-Cylinder Decompositions, Nonlinear Softmax, `sprint/implicit.py`, Color Weak Factorization, Low-Multiplicity Join, and Coded Group Testing for Position-Free All-Target Match3 mod $N^4$](../sprint/B9/REPORT.md) | [verify_b9.py](../sprint/B9/verify_b9.py) · [tests.txt](../sprint/B9/tests.txt) |
| [B11](../sprint/B11) | [Dual of `sprint/one_hit.md` — Two-Sketch Pair Verification, Additive Abelian Share Codes, Whitened Bilinear Softmax SNR, Sub-Sqrt Modular Convolution vs CRT List-Decoding, 2-Server PIR, and Ruzsa–Szemerédi Induced Matchings](../sprint/B11/REPORT.md) | [verify_b11.py](../sprint/B11/verify_b11.py) · [tests.txt](../sprint/B11/tests.txt) |
| [B13](../sprint/B13) | [Dense First Attention + Arbitrary Ranked Heads — Quantum & Classical Composition Bounds for 3-Party NIH 3SUM, Planted-Triple Tightness, and Sub-$\sqrt{N}$ Attention Upper Bounds](../sprint/B13/REPORT.md) | [verify_b13.py](../sprint/B13/verify_b13.py) · [tests.txt](../sprint/B13/tests.txt) |
| [B14](../sprint/B14) | [Fixed-Grid `FullHead` Breaks `paired_cells.md` in $O(\log N)$ via Denominator Broadcast, Unrestricted $K$-Target Upper Bounds, and Interactive Pair-OR Barriers](../sprint/B14/REPORT.md) | [verify_b14.py](../sprint/B14/verify_b14.py) · [tests.txt](../sprint/B14/tests.txt) |
| [B15](../sprint/B15) | [Exact Inner-Exponential, Single Outer Boundary at 0, Formal Infinitesimals, and Unrestricted All-Target Match3 mod $N^4$](../sprint/B15/REPORT.md) | [verify_b15.py](../sprint/B15/verify_b15.py) · [tests.txt](../sprint/B15/tests.txt) |
| [B16](../sprint/B16) | [Polarity Reversal (Nonzero-on-Positive, Zero-on-Negative), Simultaneous Hidden Targets, Arbitrary-$m$ Barriers, and Higher-Layer `PosFree` Constructions](../sprint/B16/REPORT.md) | [verify_b16.py](../sprint/B16/verify_b16.py) · [tests.txt](../sprint/B16/tests.txt) |
| [B22](../sprint/B22) | [Algebraic Attack on $R(t) = \prod_{x \in X} P_X(-t-x)$, Wrap Elimination, Exact-vs-Boolean Bandwidth/Work Hierarchy, and Sharp $N^{1.5}$ / $N^2$ Barriers](../sprint/B22/REPORT.md) | [verify_b22.py](../sprint/B22/verify_b22.py) · [tests.txt](../sprint/B22/tests.txt) |
| [BalanceAudit](../sprint/BalanceAudit) | [Independent Adversarial Audit & Extensions of `sprint/balanced.md`](../sprint/BalanceAudit/REPORT.md) | [audit_balanced.py](../sprint/BalanceAudit/audit_balanced.py) · [audit_balanced.log](../sprint/BalanceAudit/audit_balanced.log) |
| [BinaryAudit](../sprint/BinaryAudit) | [Independent Audit Report: `sprint/binary.md` and Imports](../sprint/BinaryAudit/report.md) | [adversarial_tests.py](../sprint/BinaryAudit/adversarial_tests.py) |
| [BranchRuns](../sprint/BranchRuns) | [Quadratic-in-Entropy Branch-Run Bounds for Rational Scalar Attention of Unbounded Spread](../sprint/BranchRuns/report.md) | [adversarial_tests.py](../sprint/BranchRuns/adversarial_tests.py) |
| [C](../sprint/C) | Checks and sources | [verify_bounds.py](../sprint/C/verify_bounds.py) · [tests.txt](../sprint/C/tests.txt) |
| [C3](../sprint/C3) | Checks and sources | [audit_c3.py](../sprint/C3/audit_c3.py) |
| [C5](../sprint/C5) | Checks and sources | [verify_c5.py](../sprint/C5/verify_c5.py) |
| [C6](../sprint/C6) | Checks and sources | [test_one_witness.py](../sprint/C6/test_one_witness.py) |
| [C7](../sprint/C7) | Checks and sources | [verify_c7.py](../sprint/C7/verify_c7.py) |
| [C8](../sprint/C8) | Checks and sources | [verify_c8.py](../sprint/C8/verify_c8.py) |
| [C9](../sprint/C9) | [Adversarial Audit and Unrestricted Lower Bounds for Bidirectional Match3 mod $N^4$](../sprint/C9/REPORT.md) | [verify_c9.py](../sprint/C9/verify_c9.py) |
| [C10](../sprint/C10) | [Adversarial Audit, Tightening, Non-Vacuity, Bounded-Logit Extension, and Exact Barriers for All-Depth Randomized Match3 mod $N^4$](../sprint/C10/REPORT.md) | [verify_c10.py](../sprint/C10/verify_c10.py) · [tests.txt](../sprint/C10/tests.txt) |
| [C11](../sprint/C11) | [Randomized Late-Query Lower Bounds, Multi-Scale Softmax Generalization, and Falsifications for Winner-Take-All Priority Boolean Match3 mod $N^4$](../sprint/C11/REPORT.md) | [verify_c11.py](../sprint/C11/verify_c11.py) · [tests.txt](../sprint/C11/tests.txt) |
| [C12](../sprint/C12) | [The Dvir–Gopi PIR Counterexample for Learned-Pair OR, Witness-Multiplicity & Adaptive-Contraction Dense Layer-2 Lower Bounds, and Unbounded-Support Relative-Margin Voting](../sprint/C12/REPORT.md) | [verify_c12.py](../sprint/C12/verify_c12.py) · [tests.txt](../sprint/C12/tests.txt) |
| [C13](../sprint/C13) | [Heavy-Light Frozen-Tail & Asymmetric Two-Layer Bounds, Finite-Fisher Noise Smoothing ($\eta = 0$), Noiseless Hybrid Spike + $\ell$-Level Bounds, and the Exact 2-Layer `PosFree.lean` Dvir–Gopi $M$-Monotonicity Barrier](../sprint/C13/REPORT.md) | [verify_c13.py](../sprint/C13/verify_c13.py) · [tests.txt](../sprint/C13/tests.txt) |
| [C14](../sprint/C14) | [C14 Report: Planted-Pair Interactive XOR Bound, Anonymous Alignment, Adversaries, and Match3](../sprint/C14/REPORT.md) | [verify_c14.py](../sprint/C14/verify_c14.py) · [tests.txt](../sprint/C14/tests.txt) |
| [CellOverlap](../sprint/CellOverlap) | [Cell-Overlap Analysis for All-Target Interactive `JointCells` & Fixed-Grid `FullHead`](../sprint/CellOverlap/REPORT.md) | [verify_cell_overlap.py](../sprint/CellOverlap/verify_cell_overlap.py) · [tests.txt](../sprint/CellOverlap/tests.txt) |
| [CellPriority](../sprint/CellPriority) | [CellPriority: Extending Paired-Cell Two-Layer Lower Bounds to Priority Winners Returning NO, Bounded-Cancellation Signed Thresholds, Rounded-Sum Decoders, and Longer-Label Match3](../sprint/CellPriority/REPORT.md) | [verify_cell_priority.py](../sprint/CellPriority/verify_cell_priority.py) · [tests.txt](../sprint/CellPriority/tests.txt) |
| [CellsAudit](../sprint/CellsAudit) | [Independent Audit: 4-Cell OR Lower Bound for Boolean Convolution](../sprint/CellsAudit/REPORT.md) | [audit_tests.py](../sprint/CellsAudit/audit_tests.py) · [tests.txt](../sprint/CellsAudit/tests.txt) |
| [CheckerAudit](../sprint/CheckerAudit) | [Independent Audit of `sprint/checkerboard.md` Equations (1)–(7)](../sprint/CheckerAudit/report.md) | [audit_exact_protocols.py](../sprint/CheckerAudit/audit_exact_protocols.py) · [audit_sharpness_and_attacks.py](../sprint/CheckerAudit/audit_sharpness_and_attacks.py) · [outputs.txt](../sprint/CheckerAudit/outputs.txt) |
| [CrossRankAudit](../sprint/CrossRankAudit) | [Independent Referee Report: `sprint/cross_rank.md` and Invoked Lemmas](../sprint/CrossRankAudit/REPORT.md) | [adversarial_tests.py](../sprint/CrossRankAudit/adversarial_tests.py) · [tests.txt](../sprint/CrossRankAudit/tests.txt) |
| [CurvatureReview](../sprint/CurvatureReview) | [Independent Review of the Curvature / Divided-Difference `outputGrid` Proof](../sprint/CurvatureReview/review.md) | [verify_curvature.py](../sprint/CurvatureReview/verify_curvature.py) |
| [CurveAudit](../sprint/CurveAudit) | [Audit of `sprint/curve_depth.md` and Pure Scalar Unbounded-Tail Investigation](../sprint/CurveAudit/report.md) | 4 programs |
| [CurveVector](../sprint/CurveVector) | [Constant-Depth Polynomial Lower Bounds and Routing Barriers for Degree-2 Curve and Rank-2 Attention Heads](../sprint/CurveVector/curve_vector_depth.md) | [verify_curve_vector.py](../sprint/CurveVector/verify_curve_vector.py) · [tests.txt](../sprint/CurveVector/tests.txt) |
| [DeepAudit](../sprint/DeepAudit) | [Adversarial Referee Report: `sprint/scalar_depth.md` (and `PosFree.lean` / `TraceWords.lean`)](../sprint/DeepAudit/audit.md) | [adversarial_verifier.py](../sprint/DeepAudit/adversarial_verifier.py) |
| [DenseCellsReview](../sprint/DenseCellsReview) | [Independent Mathematical Review of `sprint/paired_cells.md` and Extensions](../sprint/DenseCellsReview/REPORT.md) | [verify_review.py](../sprint/DenseCellsReview/verify_review.py) · [verify_review.txt](../sprint/DenseCellsReview/verify_review.txt) |
| [DepthUniform](../sprint/DepthUniform) | [Uniform Depth Lower Bounds for Boolean Match3 mod $N^4$: Breaking the Multiplicative Recurrence through $D = \Theta(\log N)$](../sprint/DepthUniform/REPORT.md) | 5 programs |
| [Dictionary](../sprint/Dictionary) | [Exact Rank-1 Dictionary Sums, Linear Data Structures for $u^\top M v$, and Match3 Late-Query Models](../sprint/Dictionary/REPORT.md) | [verify_dictionary.py](../sprint/Dictionary/verify_dictionary.py) · [tests.txt](../sprint/Dictionary/tests.txt) |
| [DigitEmbedding](../sprint/DigitEmbedding) | [Audit of `piecewise.md` and Binary Input Embeddings at Dimension $O(\log N)$ with Unbounded Logits](../sprint/DigitEmbedding/report.md) | [verify_digit_embedding.py](../sprint/DigitEmbedding/verify_digit_embedding.py) |
| [DitherAudit](../sprint/DitherAudit) | [DitherAudit: Referee Report, Bug Fixes, Sharpness Barriers, and Multi-Layer Generalizations for Public-Baseline Dithering Lower Bounds](../sprint/DitherAudit/report.md) | [audit_dither.py](../sprint/DitherAudit/audit_dither.py) · [outputs.txt](../sprint/DitherAudit/outputs.txt) |
| [DivisorReview](../sprint/DivisorReview) | [Adversarial Review: No-Margin Two-Layer Softmax Lower Bound via Möbius Divisor Counting](../sprint/DivisorReview/REPORT.md) | [verify_divisor.py](../sprint/DivisorReview/verify_divisor.py) · [tests.txt](../sprint/DivisorReview/tests.txt) |
| [DualAudit](../sprint/DualAudit) | [Adversarial Referee Audit of `sprint/opposite_two.md`](../sprint/DualAudit/report.md) | [audit_tests.py](../sprint/DualAudit/audit_tests.py) |
| [ExactAudit](../sprint/ExactAudit) | [Adversarial Audit of the Exact Unrounded Softmax Lower-Bound Proof](../sprint/ExactAudit/REPORT.md) | [exact_audit.py](../sprint/ExactAudit/exact_audit.py) · [tests.txt](../sprint/ExactAudit/tests.txt) |
| [FactorialAudit](../sprint/FactorialAudit) | [Adversarial Audit of `sprint/planted_xor.md` (L154–261)](../sprint/FactorialAudit/report.md) | [test_factorial_audit.py](../sprint/FactorialAudit/test_factorial_audit.py) · [results.txt](../sprint/FactorialAudit/results.txt) |
| [FourAudit](../sprint/FourAudit) | [Independent Audit of `sprint/four_pass.py`](../sprint/FourAudit/REPORT.md) | [audit_four_pass.py](../sprint/FourAudit/audit_four_pass.py) |
| [FreshReview](../sprint/FreshReview) | [Adversarial Review: Random-Input GT-Coupling & Simultaneous Alternate Inputs](../sprint/FreshReview/REPORT.md) | [verify_fresh_review.py](../sprint/FreshReview/verify_fresh_review.py) · [verify_output.txt](../sprint/FreshReview/verify_output.txt) |
| [GeoAudit](../sprint/GeoAudit) | [Independent Referee Audit of `sprint/GeoMix/REPORT.md` Theorem 2 and Prerequisites](../sprint/GeoAudit/REPORT.md) | [audit_geomix.py](../sprint/GeoAudit/audit_geomix.py) · [tests.txt](../sprint/GeoAudit/tests.txt) |
| [GeoMix](../sprint/GeoMix) | [GeoMix: Dynamic-Coloring Multi-Party Impossibility vs. Universal 2D Halfspace Separation for Depth-Two Attention](../sprint/GeoMix/REPORT.md) | [verify_geomix.py](../sprint/GeoMix/verify_geomix.py) · [tests.txt](../sprint/GeoMix/tests.txt) |
| [GridJetsAudit](../sprint/GridJetsAudit) | [Adversarial Audit of `sprint/grid_depth.md`](../sprint/GridJetsAudit/audit.md) | [verify_audit.py](../sprint/GridJetsAudit/verify_audit.py) · [test_output.txt](../sprint/GridJetsAudit/test_output.txt) |
| [GridPayload](../sprint/GridPayload) | [GridPayload: Exact Refutation of Unrestricted Matrix-Payload Pair-OR via the 2-Query LDC Reduction, Plus Unconditional Tight 1-Round ($\Omega(\sqrt{n/s})$) and 2-Round $(A, C) \to D$ ($\Omega(N^{1/4})$) Lower Bounds](../sprint/GridPayload/REPORT.md) | [verify_grid_payload.py](../sprint/GridPayload/verify_grid_payload.py) · [tests.txt](../sprint/GridPayload/tests.txt) |
| [GTReview](../sprint/GTReview) | [Adversarial Review of the GT-Tree Strong Direct Product Theorem & Attention Applications](../sprint/GTReview/REPORT.md) | [verify_gt_review.py](../sprint/GTReview/verify_gt_review.py) · [verify_output.txt](../sprint/GTReview/verify_output.txt) |
| [HighScore](../sprint/HighScore) | [High-Dimensional Attention at $m = \Theta(\log N)$: Sharp Spread Barriers, Moving Clusters, Transverse Perturbations, and Bochner Signed-Importance Bounds](../sprint/HighScore/report.md) | [check_obstructions.py](../sprint/HighScore/check_obstructions.py) · [check_theorems.py](../sprint/HighScore/check_theorems.py) |
| [HingeAudit](../sprint/HingeAudit) | [Independent Audit of `sprint/shifted_groups.md`](../sprint/HingeAudit/report.md) | [audit_tests.py](../sprint/HingeAudit/audit_tests.py) · [audit_tests.txt](../sprint/HingeAudit/audit_tests.txt) |
| [IntegralAudit](../sprint/IntegralAudit) | [Adversarial Audit & Sharp Repair: Exponential-Matrix Cofactor and Sum-of-Exponentials Lower Bound](../sprint/IntegralAudit/REPORT.md) | [verify_audit.py](../sprint/IntegralAudit/verify_audit.py) · [tests.txt](../sprint/IntegralAudit/tests.txt) |
| [InteractiveAudit](../sprint/InteractiveAudit) | [Referee Report: `sprint/interactive_depth.md`](../sprint/InteractiveAudit/REPORT.md) | [adversarial_tests.py](../sprint/InteractiveAudit/adversarial_tests.py) · [adversarial_tests.txt](../sprint/InteractiveAudit/adversarial_tests.txt) |
| [InteriorAudit](../sprint/InteriorAudit) | [InteriorAudit Summary](../sprint/InteriorAudit/audit_notes.md) | [audit_tests.py](../sprint/InteriorAudit/audit_tests.py) |
| [JetDegrees](../sprint/JetDegrees) | [Jet Non-Vanishing for Higher-Degree Exponential Polynomials](../sprint/JetDegrees/report.md) | 25 programs |
| [JointCells](../sprint/JointCells) | [All-Target Interactive `JointCells`: Unconditional Polynomial Lower Bounds for 1-Cell & 1-Way Pair-OR (and Passive-Mass `FullHead`), Plus Exact Reduction for Unrestricted Two-Way Protocols](../sprint/JointCells/REPORT.md) | [verify_joint_cells.py](../sprint/JointCells/verify_joint_cells.py) · [tests.txt](../sprint/JointCells/tests.txt) |
| [LargeScalar](../sprint/LargeScalar) | [Scale-Free Pure & Signed Exponential Submatrix Inversion at Arbitrarily Large Logits](../sprint/LargeScalar/REPORT.md) | [verify_large_scalar.py](../sprint/LargeScalar/verify_large_scalar.py) · [tests.txt](../sprint/LargeScalar/tests.txt) |
| [LeverageAudit](../sprint/LeverageAudit) | [Adversarial Audit, Sharpenings, and Unbounded-$A$ Analysis of the Leverage-Peeling Square-Root Proof](../sprint/LeverageAudit/REPORT.md) | [audit_leverage.py](../sprint/LeverageAudit/audit_leverage.py) · [audit_leverage.log](../sprint/LeverageAudit/audit_leverage.log) |
| [LocalCurve](../sprint/LocalCurve) | [Local-Rank, Geometric Trimming, and Sharp Barriers for the `curvature.md` Polynomial Lower Bound](../sprint/LocalCurve/REPORT.md) | [verify_localcurve.py](../sprint/LocalCurve/verify_localcurve.py) · [transcript.txt](../sprint/LocalCurve/transcript.txt) |
| [ManyMasks](../sprint/ManyMasks) | [Many-Masks Coupling, $\mathrm{AM}^{cc}$ Barrier for Union-of-Rectangles Hypercontractivity, and Multi-Diagonal / Parallel-Worker Barriers for 2-Way Pair-OR](../sprint/ManyMasks/REPORT.md) | [verify_many_masks.py](../sprint/ManyMasks/verify_many_masks.py) · [tests.txt](../sprint/ManyMasks/tests.txt) |
| [MaskReview](../sprint/MaskReview) | Checks and sources | [verify_mask_review.py](../sprint/MaskReview/verify_mask_review.py) |
| [MeanAudit](../sprint/MeanAudit) | [Adversarial Audit, Sharp Impossibility Bounds, Improvements, and Unrestricted-Decision Barriers](../sprint/MeanAudit/audit_and_proofs.md) | [verify_audit.py](../sprint/MeanAudit/verify_audit.py) · [verify_audit.txt](../sprint/MeanAudit/verify_audit.txt) |
| [ModularJets](../sprint/ModularJets) | [Modular Jets for Rational-Query Attention: Sharp Case-1 Resolution and Exact Large-Spread Barrier](../sprint/ModularJets/proof.md) | [verify_all.py](../sprint/ModularJets/verify_all.py) · [verify_all.txt](../sprint/ModularJets/verify_all.txt) |
| [NumericAudit](../sprint/NumericAudit) | [Independent Numerical Semantics & Transfer Audit](../sprint/NumericAudit/REPORT.md) | [audit_tests.py](../sprint/NumericAudit/audit_tests.py) · [audit.log](../sprint/NumericAudit/audit.log) |
| [OppositeAudit](../sprint/OppositeAudit) | [Independent Referee Audit of `sprint/opposite.md`](../sprint/OppositeAudit/REPORT.md) | [audit_opposite.py](../sprint/OppositeAudit/audit_opposite.py) · [tests.txt](../sprint/OppositeAudit/tests.txt) |
| [ParabolaReview](../sprint/ParabolaReview) | [Referee Report: Parabola/Sidon Cell-Sampling Lower Bound](../sprint/ParabolaReview/review.md) | [verify_parabola.py](../sprint/ParabolaReview/verify_parabola.py) · [verify_parabola.txt](../sprint/ParabolaReview/verify_parabola.txt) |
| [PathAudit](../sprint/PathAudit) | [Audit of Theorem (3) in `sprint/stability.md`](../sprint/PathAudit/notes.md) | [audit_tests.py](../sprint/PathAudit/audit_tests.py) |
| [PiecewiseAudit](../sprint/PiecewiseAudit) | [Independent Skeptical Referee Report: `sprint/piecewise.md`](../sprint/PiecewiseAudit/REPORT.md) | [audit_tests.py](../sprint/PiecewiseAudit/audit_tests.py) · [test_output.txt](../sprint/PiecewiseAudit/test_output.txt) |
| [PlantedReview](../sprint/PlantedReview) | Checks and sources | [finite_tests.py](../sprint/PlantedReview/finite_tests.py) · [verify_counterexample.py](../sprint/PlantedReview/verify_counterexample.py) |
| [PolyWindow](../sprint/PolyWindow) | [Varying Rational Cuts and Exponential-Polynomial Sums on Arbitrary Key Grids](../sprint/PolyWindow/report.md) | [test_poly_window.py](../sprint/PolyWindow/test_poly_window.py) · [test_output.txt](../sprint/PolyWindow/test_output.txt) |
| [PriorityReview](../sprint/PriorityReview) | [Referee Report: `sprint/paired_cells.md` — Section `(8)–(11)` and Preliminary Lemmas](../sprint/PriorityReview/REPORT.md) | [verify_priority_review.py](../sprint/PriorityReview/verify_priority_review.py) · [tests.txt](../sprint/PriorityReview/tests.txt) |
| [PrivateCurve](../sprint/PrivateCurve) | [Independent Adversarial Audit & Extensions: PrivateCurve Proof](../sprint/PrivateCurve/REPORT.md) | [verify_private_curve.py](../sprint/PrivateCurve/verify_private_curve.py) · [tests.txt](../sprint/PrivateCurve/tests.txt) |
| [ProbeReview](../sprint/ProbeReview) | [Independent Audit, Literature Review, Counterexamples, and Strengthenings for `sprint/probes.md`](../sprint/ProbeReview/review.md) | [verify_review.py](../sprint/ProbeReview/verify_review.py) |
| [ProfileAudit](../sprint/ProfileAudit) | [ProfileAudit: Referee Report on `sprint/signed_profiles.md`](../sprint/ProfileAudit/report.md) | [audit_profiles.py](../sprint/ProfileAudit/audit_profiles.py) · [outputs.txt](../sprint/ProfileAudit/outputs.txt) |
| [QLower](../sprint/QLower) | Checks and sources | [verify_qlower.py](../sprint/QLower/verify_qlower.py) |
| [RankHybridReview](../sprint/RankHybridReview) | [Adversarial Mathematical Referee Report: Ranked Attention + Dense Final Layer(s)](../sprint/RankHybridReview/REFEREE_REPORT.md) | [adversarial_tests.py](../sprint/RankHybridReview/adversarial_tests.py) |
| [RankReview](../sprint/RankReview) | [Independent Adversarial Review of `sprint/ranked.md`](../sprint/RankReview/REPORT.md) | [stress_test.py](../sprint/RankReview/stress_test.py) · [stress_test.txt](../sprint/RankReview/stress_test.txt) |
| [RankTail](../sprint/RankTail) | [Relevant Papers and References for Rank-Tail Bounds of Exponential Kernels](../sprint/RankTail/papers.md)<br>[Analytic Kernel Rank-Tail Bounds for Exponential and Signed Exponential Matrices](../sprint/RankTail/proof.md) | [tests.py](../sprint/RankTail/tests.py) · [tests.txt](../sprint/RankTail/tests.txt) |
| [RationalAudit](../sprint/RationalAudit) | [Adversarial Audit of `sprint/rational_depth.md`](../sprint/RationalAudit/report.md) | [audit_checks.py](../sprint/RationalAudit/audit_checks.py) |
| [RationalSecond](../sprint/RationalSecond) | [Referee Report: `sprint/rational_depth.md`](../sprint/RationalSecond/report.md) | 3 programs |
| [Reciprocal](../sprint/Reciprocal) | [Reciprocal Domination in Fixed-Dimension Attention: Sharp Density Barriers, Constant-Density $2H$-Anchor Domination, and Shieldless Private-Stack Protocols](../sprint/Reciprocal/REPORT.md) | [verify_reciprocal.py](../sprint/Reciprocal/verify_reciprocal.py) · [tests.txt](../sprint/Reciprocal/tests.txt) |
| [RepeatAudit](../sprint/RepeatAudit) | [Independent Adversarial Audit of `sprint/repeated.md`](../sprint/RepeatAudit/REPORT.md) | [stress_test.py](../sprint/RepeatAudit/stress_test.py) · [stress_test.log](../sprint/RepeatAudit/stress_test.log) |
| [ResidualDecay](../sprint/ResidualDecay) | [Inverse Tail Decay for Low-Dimensional Exponential Softmax Sign Matrices](../sprint/ResidualDecay/theory.md) | 9 programs |
| [ResidueReferee](../sprint/ResidueReferee) | [Adversarial Independent Referee Report: `residue_span.md` and its use of `uniform_grid.md`](../sprint/ResidueReferee/referee_report.md) | [referee_tests.py](../sprint/ResidueReferee/referee_tests.py) · [test_results.txt](../sprint/ResidueReferee/test_results.txt) |
| [RoleReview](../sprint/RoleReview) | Checks and sources | [verify_role_review.py](../sprint/RoleReview/verify_role_review.py) |
| [RootAudit](../sprint/RootAudit) | [RootAudit: Rigorous Review of `sprint/oscillation.md` and Bilinear Root Bounds for $F/G - F'/G'$](../sprint/RootAudit/REVIEW.md) | [audit_tests.py](../sprint/RootAudit/audit_tests.py) · [audit_tests.log](../sprint/RootAudit/audit_tests.log) |
| [RoundRigidity](../sprint/RoundRigidity) | [Rounding Rigidity, Quantitative Lindemann–Weierstrass, and the $W_{ij}=2^{\langle i,j\rangle}$ Barrier for Two-Layer Attention](../sprint/RoundRigidity/REPORT.md) | [verify_round_rigidity.py](../sprint/RoundRigidity/verify_round_rigidity.py) · [tests.txt](../sprint/RoundRigidity/tests.txt) |
| [ScalarAudit](../sprint/ScalarAudit) | [Scalar-Logit Bounded-Grid Transformer Lower Bound: Mathematical Audit & Improvements](../sprint/ScalarAudit/REPORT.md) | [audit_scalar.py](../sprint/ScalarAudit/audit_scalar.py) · [audit_scalar.log](../sprint/ScalarAudit/audit_scalar.log) |
| [ScaleReview](../sprint/ScaleReview) | [Independent Referee Report: `normalization.md` and `planted_xor.md` (lines 246–289)](../sprint/ScaleReview/report.md) | [stress_test.py](../sprint/ScaleReview/stress_test.py) · [stress_test.txt](../sprint/ScaleReview/stress_test.txt) |
| [SectorFirst](../sprint/SectorFirst) | [Independent Audit Report: `sprint/sector.md` §§1–3](../sprint/SectorFirst/report.md) | 3 programs |
| [SenderAudit](../sprint/SenderAudit) | [Independent Referee Audit: `sprint/sender_groups.md`](../sprint/SenderAudit/report.md) | [test_sender_audit.py](../sprint/SenderAudit/test_sender_audit.py) |
| [SenderPartition](../sprint/SenderPartition) | [SenderPartition: Dual Two-Layer Lower Bounds with Deterministic Keys and Arbitrarily Randomized Queries](../sprint/SenderPartition/REPORT.md) | [test_sender_partition.py](../sprint/SenderPartition/test_sender_partition.py) · [tests.txt](../sprint/SenderPartition/tests.txt) |
| [SeparationAudit](../sprint/SeparationAudit) | [Adversarial Audit & Sharpening: Probabilistic-Separation Switching Lemma for Stable Softmax](../sprint/SeparationAudit/audit.md) | [test_separation_audit.py](../sprint/SeparationAudit/test_separation_audit.py) |
| [SharpWronskian](../sprint/SharpWronskian) | [Sharp Wronskian and Sup-Norm Lower Bounds for Algebraic-Exponential Sums](../sprint/SharpWronskian/proof.md) | [verify_sharp_wronskian.py](../sprint/SharpWronskian/verify_sharp_wronskian.py) · [tests.txt](../sprint/SharpWronskian/tests.txt) |
| [ShiftAudit](../sprint/ShiftAudit) | [Independent Audit Report: `sprint/opposite_two.md` (§§1–5)](../sprint/ShiftAudit/REPORT.md) | [audit_shift.py](../sprint/ShiftAudit/audit_shift.py) · [tests.txt](../sprint/ShiftAudit/tests.txt) |
| [SiegelOperators](../sprint/SiegelOperators) | [Siegel Differential Operators on Algebraic–Exponential Sums: Construction, New Regimes, and Four Unconditional $h^2$ Obstructions](../sprint/SiegelOperators/proof.md) | [verify_siegel_operators.py](../sprint/SiegelOperators/verify_siegel_operators.py) · [tests.txt](../sprint/SiegelOperators/tests.txt) |
| [SparseGrid](../sprint/SparseGrid) | [Critical Verification of `uniform_grid.md` and Sparse-Grid Obstructions at $U \ge N^2$](../sprint/SparseGrid/report.md) | [tests.py](../sprint/SparseGrid/tests.py) |
| [SparseReview](../sprint/SparseReview) | [Independent Review, Tightening, Linear Regimes, Barriers, and Full-Softmax Extension for Sparse-Layer Match3 Lower Bounds](../sprint/SparseReview/REPORT.md) | [verify_sparse.py](../sprint/SparseReview/verify_sparse.py) · [tests.txt](../sprint/SparseReview/tests.txt) |
| [SpectralSupport](../sprint/SpectralSupport) | [Spectral Depth-2 Wire Bounds for Support-Only Disjointness and Quartic Match3](../sprint/SpectralSupport/REPORT.md) | [stress_tests.py](../sprint/SpectralSupport/stress_tests.py) · [stress_tests.txt](../sprint/SpectralSupport/stress_tests.txt) |
| [SpreadTargets](../sprint/SpreadTargets) | [Spread Targets, Additive Receiver Kernels, and Unrestricted-Margin Barriers for 2-Layer `PosFree.outputGrid` Match3](../sprint/SpreadTargets/REPORT.md) | [verify_spread.py](../sprint/SpreadTargets/verify_spread.py) |
| [SuperCounts](../sprint/SuperCounts) | [Attacking the $(4n+1)^h$ Union Factor at $n = \lfloor N/8 \rfloor$, $b = 2$](../sprint/SuperCounts/proof.md) | [test_supercounts.py](../sprint/SuperCounts/test_supercounts.py) |
| [TwoDimensions](../sprint/TwoDimensions) | [Two-Dimensional Dot-Product Attention at Depth Two: Universal 2D Slab-Cover Lower Bounds, Curvature Repair, and Sharp Multi-Scale Barriers](../sprint/TwoDimensions/REPORT.md) | [verify_2d.py](../sprint/TwoDimensions/verify_2d.py) · [tests.txt](../sprint/TwoDimensions/tests.txt) |
| [TwoNoiseAudit](../sprint/TwoNoiseAudit) | [Independent Adversarial Audit & Extensions of the Unrestricted-Randomness Two-Noise Proof](../sprint/TwoNoiseAudit/REPORT.md) | [audit_twonoise.py](../sprint/TwoNoiseAudit/audit_twonoise.py) · [audit_twonoise.log](../sprint/TwoNoiseAudit/audit_twonoise.log) |
| [UnboundedCurve](../sprint/UnboundedCurve) | [Unbounded-Logit Lower Bounds and Sharp Limitations for Position-Free $D=2$ `outputGrid` Match3](../sprint/UnboundedCurve/REPORT.md) | [verify_unbounded_curve.py](../sprint/UnboundedCurve/verify_unbounded_curve.py) · [tests.txt](../sprint/UnboundedCurve/tests.txt) |
| [UniformReferee](../sprint/UniformReferee) | [Adversarial Referee Report: `sprint/uniform_grid.md`](../sprint/UniformReferee/REPORT.md) | [adversarial_tests.py](../sprint/UniformReferee/adversarial_tests.py) |
| [UnionCheck](../sprint/UnionCheck) | [Independent Audit of `JointCells`, Union-of-Rectangles Hypercontractivity, and All-Target Fixed-Grid `FullHead`](../sprint/UnionCheck/REPORT.md) | 4 programs · [tests.txt](../sprint/UnionCheck/tests.txt) |
| [VectorIndependence](../sprint/VectorIndependence) | [Independent Audit of `sprint/vector_depth.md` and Growing-Dimension Extensions](../sprint/VectorIndependence/REPORT.md) | [verify_vector_independence.py](../sprint/VectorIndependence/verify_vector_independence.py) · [tests.txt](../sprint/VectorIndependence/tests.txt) |
| [VectorReferee](../sprint/VectorReferee) | [Hostile Referee Report on `sprint/vector_depth.md`](../sprint/VectorReferee/referee_report.md) | [adversarial_tests.py](../sprint/VectorReferee/adversarial_tests.py) · [test_results.txt](../sprint/VectorReferee/test_results.txt) |
| [VerticalAudit](../sprint/VerticalAudit) | [Adversarial Audit of `sprint/vertical.md`](../sprint/VerticalAudit/report.md) | [audit_tests.py](../sprint/VerticalAudit/audit_tests.py) · [test_output.txt](../sprint/VerticalAudit/test_output.txt) |
| [WindowAnalytic](../sprint/WindowAnalytic) | [Independent Referee Report: `sprint/window.md` (with `residue_span.md`, `uniform_grid.md`, and Imported Lemmas)](../sprint/WindowAnalytic/report.md) | 3 programs |
| [WindowCurve](../sprint/WindowCurve) | Checks and sources | 3 programs |
| [WindowList](../sprint/WindowList) | [Independent Review of `sprint/window.md`](../sprint/WindowList/report.md) | [test_window_audit.py](../sprint/WindowList/test_window_audit.py) |
| [XorReferee](../sprint/XorReferee) | [Referee Audit of `planted_xor.md`, `sparse_layers.md` Uses, and `planted_xor.py`](../sprint/XorReferee/REPORT.md) | [verify_planted_xor.py](../sprint/XorReferee/verify_planted_xor.py) · [tests.txt](../sprint/XorReferee/tests.txt) |
| [ZeroReview](../sprint/ZeroReview) | [Referee Report: `sprint/zeros.md` and `sprint/zeros.py`](../sprint/ZeroReview/REPORT.md) | [audit_zeros.py](../sprint/ZeroReview/audit_zeros.py) · [results.txt](../sprint/ZeroReview/results.txt) |

## Proof files

Standalone entries in the notebook root. The collection links above include their own sources.

- [AffineLoss.lean](../sprint/AffineLoss.lean)
- [AffineMasks.lean](../sprint/AffineMasks.lean)
- [AffineSample.lean](../sprint/AffineSample.lean)
- [BucketBound.lean](../sprint/BucketBound.lean)
- [BuildMasks.lean](../sprint/BuildMasks.lean)
- [CheckerEnergy.lean](../sprint/CheckerEnergy.lean)
- [CountForcing.lean](../sprint/CountForcing.lean)
- [CrossGroups.lean](../sprint/CrossGroups.lean)
- [DenseLists.lean](../sprint/DenseLists.lean)
- [DirectTags.lean](../sprint/DirectTags.lean)
- [ExpEliminate.lean](../sprint/ExpEliminate.lean)
- [FirstState.lean](../sprint/FirstState.lean)
- [GreedySplit.lean](../sprint/GreedySplit.lean)
- [GridRare.lean](../sprint/GridRare.lean)
- [GTCorruption.lean](../sprint/GTCorruption.lean)
- [ImageTail.lean](../sprint/ImageTail.lean)
- [IsolateMass.lean](../sprint/IsolateMass.lean)
- [LinearModuli.lean](../sprint/LinearModuli.lean)
- [ListCover.lean](../sprint/ListCover.lean)
- [MarkPacking.lean](../sprint/MarkPacking.lean)
- [MarkPairs.lean](../sprint/MarkPairs.lean)
- [MarkPopular.lean](../sprint/MarkPopular.lean)
- [MobiusDivisors.lean](../sprint/MobiusDivisors.lean)
- [NearMobius.lean](../sprint/NearMobius.lean)
- [OneSided.lean](../sprint/OneSided.lean)
- [OracleBatch.lean](../sprint/OracleBatch.lean)
- [OracleCarry.lean](../sprint/OracleCarry.lean)
- [Partners.lean](../sprint/Partners.lean)
- [PlaneMarks.lean](../sprint/PlaneMarks.lean)
- [PoolAudit.lean](../sprint/PoolAudit.lean)
- [PoolMasks.lean](../sprint/PoolMasks.lean)
- [PoolMatch.lean](../sprint/PoolMatch.lean)
- [PoolSearch.lean](../sprint/PoolSearch.lean)
- [PoolSize.lean](../sprint/PoolSize.lean)
- [PoolStep.lean](../sprint/PoolStep.lean)
- [PositiveCycle.lean](../sprint/PositiveCycle.lean)
- [RandomReport.lean](../sprint/RandomReport.lean)
- [RankCover.lean](../sprint/RankCover.lean)
- [ReadBits.lean](../sprint/ReadBits.lean)
- [Reporting.lean](../sprint/Reporting.lean)
- [ReportingAudit.lean](../sprint/ReportingAudit.lean)
- [SameMask.lean](../sprint/SameMask.lean)
- [SignDirections.lean](../sprint/SignDirections.lean)
- [SignedColumns.lean](../sprint/SignedColumns.lean)
- [ThinColumns.lean](../sprint/ThinColumns.lean)
- [UnionBound.lean](../sprint/UnionBound.lean)
- [verification.lean](../sprint/verification.lean) · [verification.txt](../sprint/verification.txt)
- [WitnessAudit.lean](../sprint/WitnessAudit.lean)
- [WitnessBatch.lean](../sprint/WitnessBatch.lean)
- [WitnessBridge.lean](../sprint/WitnessBridge.lean)
- [WordHash.lean](../sprint/WordHash.lean)
- [WorkerBits.lean](../sprint/WorkerBits.lean)

## Other checks

Standalone entries in the notebook root. The collection links above include their own sources.

- [active_sets.py](../sprint/active_sets.py) · [active_sets.txt](../sprint/active_sets.txt)
- [adaptive_pairs.py](../sprint/adaptive_pairs.py) · [adaptive_pairs.txt](../sprint/adaptive_pairs.txt)
- [all_states.py](../sprint/all_states.py) · [all_states.txt](../sprint/all_states.txt)
- [check_lower.py](../sprint/check_lower.py)
- [check_probes.py](../sprint/check_probes.py)
- [check_synopsis.py](../sprint/check_synopsis.py)
- [check_transfer.py](../sprint/check_transfer.py)
- [edge_barriers.py](../sprint/edge_barriers.py) · [edge_barriers.txt](../sprint/edge_barriers.txt)
- [four_pass.py](../sprint/four_pass.py) · [four_pass.txt](../sprint/four_pass.txt)
- [implicit.py](../sprint/implicit.py) · [implicit.txt](../sprint/implicit.txt)
- [masks.py](../sprint/masks.py) · [masks.txt](../sprint/masks.txt)
- [numeric.py](../sprint/numeric.py) · [numeric.txt](../sprint/numeric.txt)
- [select_witness.py](../sprint/select_witness.py) · [select_witness.txt](../sprint/select_witness.txt)
- [selector_checks.py](../sprint/selector_checks.py) · [selector_checks.txt](../sprint/selector_checks.txt)
- [state_separation.py](../sprint/state_separation.py) · [state_separation.txt](../sprint/state_separation.txt)
- [two_pass.py](../sprint/two_pass.py) · [two_pass.txt](../sprint/two_pass.txt)
- [worker_bits.py](../sprint/worker_bits.py) · [worker_bits.txt](../sprint/worker_bits.txt)
