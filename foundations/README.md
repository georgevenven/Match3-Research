# Foundations and papers

The original [two-layer argument](two-layer-positional/PROOF.md) works with public row positions in the linear-modulus regime. Its [PDF](two-layer-positional/pdf/Match3-in-two-layers.pdf) and [finite tests](two-layer-positional/README.md) are preserved here.

The five-volume series broadens the models and separates unconditional guarantees from reductions that need another algorithm as input.

| Volume | Paper | Source | Selected Lean entry points |
| --- | --- | --- | --- |
| I | [Higher-order additive matching in two attention layers](additive-matching-i-v/papers/Two-Layer-Additive-Matching.pdf) | [Typst](additive-matching-i-v/papers/Two-Layer-Additive-Matching.typ) | [Finite groups](../work/FiniteGroups.lean), [one-layer bound](../work/OneLayer.lean) |
| II | [Match3 at cubic and quartic moduli](additive-matching-i-v/papers/Match3-at-Large-Moduli.pdf) | [Typst](additive-matching-i-v/papers/Match3-at-Large-Moduli.typ) | [Decision](../work/FiveSafe.lean), [counts](../work/CountSafe.lean) |
| III | [Shared Fourier channels for Match3](additive-matching-i-v/papers/Shared-Fourier-Channels.pdf) | [Typst](additive-matching-i-v/papers/Shared-Fourier-Channels.typ) | [Digit hypotheses](../work/DigitTheorem.lean), [moments](../work/MomentTheorem.lean) |
| IV | [Position-free counting with a cube-root alphabet bound](additive-matching-i-v/papers/Position-Free-Counting.pdf) | [Typst](additive-matching-i-v/papers/Position-Free-Counting.typ) | [Cube model](../work/CubeModel.lean), [port trace](../work/PortTrace.lean) |
| V | [The cost of Match3 as input diversity changes](additive-matching-i-v/papers/Diversity-Scaling.pdf) | [Typst](additive-matching-i-v/papers/Diversity-Scaling.typ) | [Diversity model](../work/DiversityModel.lean), [global recovery](../work/GlobalMatch.lean) |

## One shared project

The [series guide](additive-matching-i-v/README.md) links the results to theorem names. Both releases use the [same modular Lean tree](../work/README.md). The original 44-module positional project is covered by the later 349-module project. The standalone edition is for reading or separate compilation. Do not import it alongside its modular definitions.

The integration preserved the proof source bytes, typesetting sources, PDFs, numerical fixtures and saved axiom logs from the five-volume release. The script paths, guide and [checksum manifest](additive-matching-i-v/SHA256SUMS) were adapted for this layout. The [runner](additive-matching-i-v/checks/run_tests.py) copies each test into a temporary directory before execution. Both original 972-report archives are available in [verification](additive-matching-i-v/verification/).

See the [replay guide](../docs/reproduce.md) for Python, Lean and typesetting commands.
