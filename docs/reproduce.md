# Reproduction and verification

Work from the repository root unless a command changes directories. The fast checks use Python 3.11 or newer. They require no network access, Lean installation or training dependencies.

```sh
python3 -B tools/check_repository.py
python3 -B tools/smoke.py
```

[The integrity checker](../tools/check_repository.py) validates the core module graph, all 419 digests in the integrated release manifest, the two archived sets of 972 axiom reports, the nine standalone source digests, Python syntax, local Markdown file links and Lean replay plans. It does not test remote URLs, line anchors or mathematical correctness. [The smoke suite](../tools/smoke.py) uses disposable directories. It runs the original positional examples, the training summary, the window, diagonal and decoder tests, all three preprint notes, the two cube-root checks, seven column tests and both versions of the matrix compiler checks. Reproducing a historical test can expose its limited coverage. In particular, [RankVerify](../sprint/AB/RankVerify/REPORT.md) must be read with [the later counterexamples](../sprint/AB/RankCompilerAudit/REPORT.md).

The [catalog](catalog.md) is generated from notebook headings and filenames. After adding a notebook, run `python3 -B tools/catalog.py --write` and rerun the integrity check.

## Numerical and empirical checks

Use an isolated environment with the [pinned numerical requirement](../foundations/additive-matching-i-v/checks/requirements.txt). Keep one job on constrained machines.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r foundations/additive-matching-i-v/checks/requirements.txt
.venv/bin/python -B foundations/additive-matching-i-v/verify.py numeric --jobs 1
.venv/bin/python -B foundations/two-layer-positional/verify.py numeric
```

The first runner copies each check to a new directory. Some [core scripts](../work/README.md) overwrite a reference file when invoked directly. For a selected check use `.venv/bin/python -B foundations/additive-matching-i-v/checks/run_tests.py blocks`. For neural training use [the separate experiment instructions](../experiments/README.md).

### Frozen-cache benchmark

From the root, run the [offline checks](../beyond/Cache/README.md#reproduce) with Python assertions enabled. The optional benchmark flag includes the constructive softmax simulations, storage experiments and coarsened sumsets.

```sh
python3 -B beyond/Cache/replay.py
python3 -B beyond/Cache/replay.py --benchmark
```

Add `--null --train` to the second command in an environment with NumPy and CPU PyTorch to refit the leakage probes and all 111 learned models. The [protocol](../beyond/Cache/protocol.md) explains the pair sampling, read budgets and scope of the reported intervals.

## Lean 4.24.0

The [toolchain](../work/lean-toolchain) and [Lake manifest](../work/lake-manifest.json) pin the core environment. Install Lean via elan and obtain the matching mathlib cache before building. The first run can require significant disk space. The modular and standalone editions audit the same declaration set using two layouts.

```sh
export LEAN_NUM_THREADS=1
(cd work && lake exe cache get)
python3 -B foundations/additive-matching-i-v/verify.py modular
python3 -B foundations/additive-matching-i-v/verify.py standalone
```

After the modular build, run one notebook group at a time. [The replay helper](../tools/lean_replay.py) checks the Lean version, topologically orders local imports, compiles fresh modules into a temporary directory and checks the printed axiom lists. It leaves upstream dependencies untouched. The `--list` flag only prints the plan.

```sh
python3 -B tools/lean_replay.py arithmetic --list
(cd work && lake env python3 -B ../tools/lean_replay.py arithmetic)
(cd work && lake env python3 -B ../tools/lean_replay.py robust)
(cd work && lake env python3 -B ../tools/lean_replay.py decoder)
(cd work && lake env python3 -B ../tools/lean_replay.py triadic)
(cd work && lake env python3 -B ../tools/lean_replay.py columns)
(cd work && lake env python3 -B ../tools/lean_replay.py simultaneous)
(cd work && lake env python3 -B ../tools/lean_replay.py quartic)
(cd work && lake env python3 -B ../tools/lean_replay.py valiant)
```

| Group | Local modules | Scope |
| --- | ---: | --- |
| `arithmetic` | 19 | Encodings, word accounting, cyclic counterexample, exact floor obstruction, signed reduction and wire arithmetic. `SquareFloor` and the spectral inequality remain premises where used. |
| `robust` | 20 | Dyadic slice-rank bound, wire accounting, rank-one blocks, progression-free packing and the actual two-layer network. The sharper entropy bound is a separate paper proof. |
| `decoder` | 15 | Polynomial degree, two target formulas, the parity family and an affine decoder with its word budget. |
| `triadic` | 4 | Pair masks, public gap, exact normalized reads and the bounded integer protocol. |
| `columns` | 8 | Repetition, clone rows, sparse pivots, reference selection, joint sampling and the logarithm grouping lemma. See the [19 printed axiom reports](../verification/columns.txt). The analytic arguments in the accompanying notes go further than the Lean declarations. |
| `simultaneous` | 15 | Real signed thresholds, arbitrary one-party terms, zero or one witness per queried target, output rank, the distinct-token quartic embedding, shared nonlinear features with exact scores and positive-denominator quotients. |
| `quartic` | 52 | Root-level notebook modules, including the linear-modulus corollary, adaptive reductions, reporting and the verification entry point. |
| `valiant` | 5 | Separate probe, fingerprint, shift and regularity lemmas. |

## Beyond Match3

Run `python3 -B tools/smoke.py --beyond` to compare 14 [proof checks](../verification/beyond.txt) in clean temporary directories. The prefix test includes the full-band schedule. These scripts use only the standard library. [The guide](../beyond/README.md) distinguishes what the checks exercise from the claims proved on paper.

Use the same Lean 4.24 environment as above. To replay the new two-sample calculation, run

```sh
(cd work && lake env python3 -B ../tools/lean_replay.py switching)
```

Replace `switching` with any of the group names below. The counts include dependencies, so the rows overlap. Each link records the actual local modules and the explicit axiom reports.

| Lean group | Modules | Axiom reports | Coverage |
| --- | ---: | ---: | --- |
| [`signed-errors`](../verification/signed-errors.txt) | 14 | 77 | Sharp bounds for switched score errors |
| [`unpaired`](../verification/unpaired.txt) | 13 | 70 | Reduction of each unpaired threshold slice |
| [`count3`](../verification/count3.txt) | 4 | 56 | Basic blocking algorithm, loop and table bounds |
| [`prefix-count`](../verification/prefix-count.txt) | 2 | 30 | Fourier reconstruction and continuous integer readout |
| [`inverse-grid`](../verification/inverse-grid.txt) | 3 | 13 | Causal two-reference rounding argument |
| [`nested-hash`](../verification/nested-hash.txt) | 1 | 41 | Carries, survival and expected collision mass |
| [`swap-line`](../verification/swap-line.txt) | 4 | 38 | Count-preserving integer lines and exceptional cuts |
| [`switching`](../verification/switching.txt) | 5 | 43 | Two samples sharing a count and the signed integer-line bound |
| [`orbit`](../verification/orbit.txt) | 1 | 14 | Orbit count, forced witnesses and one-sided fingerprint error |
| [`buckets`](../verification/buckets.txt) | 3 | 40 | Bucket comparisons, separating weights and one-way message size |

The [spread-embedding replay](../beyond/Li/REPLAY.md) uses Lean 4.35 and the pinned Hermes sources. The full decoder construction, all-distinct indexing reduction and robust tensor rank argument have mathematical proofs. Only their listed components have Lean certificates.

## Lean 4.34.1 and external statements

The remaining groups use a separate environment. Keep its compiled files off the 4.24 search path. Use the [pinned upstream checkout](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) and its mathlib revision. No upstream source tree or prebuilt binary is redistributed. Prepare the imports you need in a separate checkout. Building the full upstream dependency graph can be expensive.

```sh
repo="$PWD"
upstream="$(mktemp -d)"
git clone https://github.com/openai/math.git "$upstream/math"
git -C "$upstream/math" checkout --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
cd "$upstream/math/lean"
lake exe cache get
lake build OAI.LinearAlgebra.MatrixExponent.Rectangle.Dual
lake env python3 -B "$repo/tools/lean_replay.py" rank-premise
lake build OAI.LinearAlgebra.MatrixExponent.FieldFormula
lake env python3 -B "$repo/tools/lean_replay.py" rank
```

The [premise version](../sprint/Arithmetic/Rank/Upstream.lean) identifies the local weighted decomposition with the upstream predicate and accepts the equality $\omega(K)=9/4$. The [closed version](../sprint/Arithmetic/Rank/Checked.lean) imports `OAI.LinearAlgebra.MatrixExponent.omega_eq` through the matrix-exponent namespace to remove that premise. Its hypotheses about the representation of the solver still apply.

For the [multi-target modules](../sprint/MultiTarget/README.md), continue in the same upstream Lean directory. The extended group uses two additional external imports.

```sh
lake env python3 -B "$repo/tools/lean_replay.py" multi
lake build OAI.LinearAlgebra.MatrixExponent.Rectangle.Weights OAI.LinearAlgebra.SpectralBooks.Tensor
lake env python3 -B "$repo/tools/lean_replay.py" multi-all
```

For [planar geometry](../sprint/Geometry/README.md), prepare the imported `FiniteFourier` modules using Lake. The conditional replay takes the spectral-plane statement as a parameter. The full replay additionally needs `OAI.LinearAlgebra.SpectralBooks.EveryField`. Run the following from the upstream Lean directory, with `repo` still defined.

```sh
lake build OAI.LinearAlgebra.FiniteFourier.CharacterSaturation OAI.LinearAlgebra.FiniteFourier.PhaseRegroup OAI.LinearAlgebra.FiniteFourier.PhaseValueLaws OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws OAI.LinearAlgebra.FiniteFourier.RectanglePoint OAI.LinearAlgebra.FiniteFourier.RectangleWidth OAI.LinearAlgebra.FiniteFourier.Transform
bash "$repo/sprint/Geometry/replay.sh" "$PWD" conditional
lake env python3 -B "$repo/tools/lean_replay.py" geometry-probes
lake build OAI.LinearAlgebra.SpectralBooks.EveryField
bash "$repo/sprint/Geometry/replay.sh" "$PWD" full
```

## Reading the evidence

The [core archive](../foundations/additive-matching-i-v/verification) supplies the modular and standalone axiom logs. The [geometry record](../sprint/Geometry/verification.txt) ends at the conditional boundary. The [multi-target records](../sprint/MultiTarget/verified) contain nonempty reports from the original build. These are historical evidence. The steps above allow a fresh replay. Coverage of the current checks is recorded separately below.

Lean's standard axioms in this collection are `propext`, `Classical.choice` and `Quot.sound`. An axiom report identifies logical dependencies of a particular declaration. It does not prove its assumptions. In particular, the [wire inequalities](../sprint/Arithmetic/Wire/Wire.lean) assume the manuscript's spectral inequality. The [two-error analysis](../sprint/Arithmetic/README.md) explains how that differs from the compiled model obstruction.


## Current replay record

| Check | Result | Evidence |
| --- | --- | --- |
| Selected Python checks, including all three preprint notes, the diagonal and the decoder | All 26 suites passed, including 25 output comparisons | [Smoke transcript](../verification/smoke.txt) |
| Independent interval and numerical checks of Volumes I–V | 24 of 24 passed | [Core transcript](../verification/series-numeric.txt) |
| Positional implementation | Oracle, fixed implementation, sweep, floors, interval checks and constants passed | [Positional transcript](../verification/pos-numeric.txt) |
| CPU training | A fresh fit of row zero reproduced both held-out input and logit digests | [Replay](../verification/row0.txt) |
| Modular core | Lean 4.24.0 ran `Verify.lean` against the existing compiled modules. The 972 reports matched the archived modular log byte for byte. | [Modular log](../foundations/additive-matching-i-v/verification/modular.log) |
| Arithmetic reductions | All 19 Lean 4.24.0 modules compiled with 234 axiom reports. The spectral inequality and `SquareFloor` remain explicit hypotheses where used. | [Arithmetic record](../verification/arithmetic.txt) |
| Two-error diagonal, finite bound | All 20 Lean 4.24.0 modules compiled with 155 explicit axiom reports. | [Robust diagonal record](../verification/robust.txt) |
| Disagreement count and affine readout | All 15 Lean 4.24.0 modules compiled with 100 explicit axiom reports. | [Decoder record](../verification/decoder.txt) |
| Simultaneous real thresholds | All 15 Lean 4.24.0 modules compiled with 78 explicit axiom reports. | [Threshold record](../verification/simultaneous.txt) |
| Strengthened planar charge | Lean 4.34.1 compiled the local strengthening with six explicit axiom reports. The plane premise remains explicit. | [Charge record](../verification/sharpened.txt) |
| Sliding-window triadic attention | All four Lean 4.24.0 modules compiled and produced 17 axiom reports. | [Pair-window record](../verification/triadic.txt) |
| Matrix rank with an explicit exponent premise | 8 Lean 4.34.1 modules compiled, with 82 axiom reports. This version retains the exponent hypothesis. | [Rank premise](../verification/rank-premise.txt) |
| Matrix rank with the exponent proved | All 9 local Lean 4.34.1 modules compiled against the upstream `FieldFormula` and `Rectangle.Dual`. All 89 axiom reports passed, including `omega_eq` and the five application theorems. | [Closed rank proof](../verification/rank.txt) |

Absolute paths in verification output have been shortened to repository paths or executable names. Deprecation warnings from using common Lean sources across the two toolchains are preserved.
