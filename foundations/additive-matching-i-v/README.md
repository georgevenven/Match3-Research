# Additive matching through standard attention

This archive contains 5 research notes, two editions of the same Lean development, and independent numerical checks. The English arguments specify where a proof uses a particular computational model or an asymptotic resource estimate. The exact types in `../../work/Verify.lean` and the source definitions determine what Lean establishes.

## Where to start

| Goal | Read | Inspect in Lean |
|---|---|---|
| Arbitrary order, distinct witnesses, finite abelian groups, one-layer separation | `papers/Two-Layer-Additive-Matching.pdf` | `FiniteGroups.Good`, `FiniteGroups.abelian`, `AnchoredGap.separation` |
| Unconditional position-free counts at cubic and quartic moduli | `papers/Match3-at-Large-Moduli.pdf` | `CountSafe.cubic`, `CountSafe.quartic`, `CountGap.separation` |
| Reductions assuming a smaller-modulus oracle | Volume II, second half | `QuadraticBridge.transfer`, `RandomBatch.realize`, `CertifiedQuadratic.certified` |
| Shared Fourier channels, conditional cube-root bounds | `papers/Shared-Fourier-Channels.pdf` | `DigitTheorem.cube`, `MomentTheorem.cube`, `SumsetTheorem.certified` |
| Deterministic row certification and counterexamples | Volume III, final sections | `PrefixTheorem.cube`, `PrefixCheck.exact`, `MomentExamples.obstruction` |
| Position-free counting with a cube-root dependence on the alphabet | `papers/Position-Free-Counting.pdf` | `CubeModel.unconditional`, `CubeModel.small_support`, `CubeGap.exponent`, `PortCompiler.output`, `PortTrace.fits` |
| Vocabulary, diversity and exact slot capacities | `papers/Diversity-Scaling.pdf` | `DiversityModel.pointwise`, `DiversityModel.band`, `DiversityModel.worst`, `DiversityScale.exponents`, `DiversityGap.separation` |
| One-layer complexity under diversity promises | Volume V, pages 10–18 | `HistogramMatrix.sandwich`, `WindowGap.separation`, `GridMatrix.decision`, `GridMatrix.forced`, `DecisionLower.lower` |
| Algebraic recovery of the sumset with an overflow signal | Volume V, page 19 | `MomentTree.recover`, `GlobalAccess.exact`, `GlobalMatch.cube` |

Readers can start with `../../work/standalone/AdditiveMatching.lean`. Search for the section comments beginning with `-- =====`, then for the declaration in its namespace. The single file has 32432 lines and uses only mathlib imports. For development, edit the individual modules and import the relevant module in a scratch file. Loading both editions into the same environment would create duplicate declarations.

## What is being counted

All attention passes are bidirectional. Sequence length is maintained. The resource product multiplies a bound on layer dimension, scalar precision, heads and attention depth. Shared local maps may be arbitrary functions of their exposed finite data. Local running time, table size, training and ordinary floating-point performance are separate questions.

In Volume I the reuse convention counts ordered tuples. Its distinct convention uses unordered subsets, with the target index removed. The triple-counting algorithms in the later volumes count ordered witness pairs for either convention. In particular the strict count in these later volumes equals twice the unordered count. Equal symbols at different indices can both participate.

Check the exact hypotheses on positions, the modulus, distinct support, and the point at which rounding is applied. A result with a smaller-modulus counting oracle is conditional on providing that oracle. A certified abstention is an explicit missing answer. No claim of a general cube-root or subpolynomial upper bound at cubic or quartic modulus follows from these results.

## Reproducing the checks

Python 3.11 or later is required by the helper. It was tested on Python 3.12.13. Run these commands from the extracted directory.

```sh
python3 -B verify.py manifest
(cd ../../work && lake exe cache get)
python3 -B verify.py standalone
python3 -B verify.py modular
```

The first command checks the stored digests and both saved logs. The next steps use an installation of Lean via elan, Git, network access for the first dependency fetch, and space for the mathlib cache. The toolchain and the Lake manifest pin Lean 4.24.0 and mathlib v4.24.0. Keep the supplied manifest. The helper defaults to one Lean thread to limit memory. The modular build can take considerably longer on a cold cache. A standalone recheck also works by copying the single file into a separate mathlib 4.24.0 project and running `lake env lean AdditiveMatching.lean`.

Both logs in `verification/` contain 972 explicit axiom reports. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. The source scan is a convenience. Compilation and the axiom reports are the substantive checks.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r checks/requirements.txt
.venv/bin/python -B verify.py numeric --jobs 2
.venv/bin/python -B checks/run_tests.py prefix moment_sums
```

The 24 checks run in temporary directories. Their saved reports are in `../../work/*_results.txt`. The fixed-grid Fourier simulations use python-flint ball arithmetic for transcendental constants. Other checks exercise exact modular algorithms or floating-point identities. A numerical check covers only the stage and examples named in its output. Last-place floating-point errors and timings can vary by machine.

To rebuild the PDFs, install `typst==0.15.2` in that environment, make Lato and DejaVu fonts available, then run `.venv/bin/python papers/build.py`. The optional `--inspect` flag also needs PyMuPDF. Rebuilding or editing any tracked file may change its digest.

