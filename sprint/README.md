# Research notebooks

Begin with [the quartic overview](overview.md) for the original questions, [the result map](../docs/results.md) for what survived review, and [the correction register](../docs/corrections.md) for superseded claims. The archive preserves research drafts, including unsuccessful approaches, with their numerical witnesses.

| Topic | Starting point | Scope |
| --- | --- | --- |
| Model and precision | [Numerics](numerics.md) and [stored alphabet](precision_loophole.md) | Rounding order, grid scale and words |
| Two-layer communication | [Comparison wires](comparison_wires.md), [direct product](direct-product.md) and [paired cells](paired_cells.md) | Quantized ratios, simultaneous answers and limits of a single public target |
| Column structure | [Actual columns](Columns/actual.md), [approximate span](Columns/approximate.md) and [pivots](Columns/pivots.md) | Rank, exceptions and robustness |
| Layer-one geometry | [Logarithmic dimension](Columns/logarithmic.md) and [sketches](Columns/sketch.md) | Exact cuts, small-dimensional scores and distributional simulation |
| Special final decisions | [Smoothing](Columns/smoothing.md), [priority](Columns/winner.md) and [adaptive queries](Columns/adaptive.md) | Which interference terms each proof controls |
| Arithmetic | [Tensor geometry](Arithmetic/README.md), [matrix rank](Arithmetic/matrix.md) and [spectral reduction](Geometry/README.md) | Site-local restrictions, weighted support and obstructions |
| Simultaneous queries | [Multi-target guide](MultiTarget/README.md) | Separate summaries and an OR decoder |
| Windowed attention | [Triadic attention](Triadic/README.md) | A single public pair window, two precision conventions |
| Constructions | [Four passes](four_pass.py), [two passes](two_pass.py) and [digit windows](DeepUpper/windows.md) | Deterministic, randomized and high-precision algorithms |
| Audit trail | [Second research round](AB/README.md) and [directory catalog](../docs/catalog.md) | Counterexamples, repairs and finite tests |

## Finding and checking files

The historical directory names are significant. For example, `A2/` and `AB/A2/` contain different studies. In most folders a report has a short Python program and a captured output. An output file records a run on a finite set of inputs. Some older scripts write into their working directories. Use a throwaway copy or [the smoke suite](../tools/smoke.py) to keep a checkout clean.

Compiled files are excluded. The [reproduction guide](../docs/reproduce.md) gives the two Lean versions and the distinction between local results and results with explicit hypotheses. Files in [the formal core](../work/README.md) use the older toolchain. The matrix-exponent and planar spectral extensions require a separate upstream environment.

