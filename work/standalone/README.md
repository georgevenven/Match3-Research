# Standalone Lean editions

These self-contained source files target Lean and mathlib 4.24. Each imports mathlib and supplies its own project definitions. Compile one edition at a time. They are independent of the modular build. The adjacent text reports record the source digest and original axiom audit.

| Subject | Lean source | Archived result |
| --- | --- | --- |
| Complete Volumes I–V | [AdditiveMatching](AdditiveMatching.lean) | [972 reports](AdditiveMatching.txt) |
| Linear-modulus extension with positions | [LinearModuli](LinearModuli.lean) | [Audit](LinearModuli.txt) |
| Eventual alphabet transfer | [AlphabetTransfer](AlphabetTransfer.lean) | [Audit](AlphabetTransfer.txt) |
| Reductions to smaller moduli | [QuadraticBridge](QuadraticBridge.lean), [CubicBridge](CubicBridge.lean), [DeterministicBridge](DeterministicBridge.lean) | [Quadratic](QuadraticBridge.txt), [cubic](CubicBridge.txt), [deterministic](DeterministicBridge.txt) |
| Witness recovery | [Match3Witness](Match3Witness.lean) | [Audit](Match3Witness.txt) |
| Reporting | [Match3Reporting](Match3Reporting.lean) | [Audit](Match3Reporting.txt) |
| Adaptive reductions | [Match3Adaptive](Match3Adaptive.lean) | [Audit](Match3Adaptive.txt) |

From [the Lean project](../README.md), after obtaining the mathlib cache, run `lake env lean standalone/LinearModuli.lean` or substitute another file. The [transfer note](../../sprint/transfer.md) explains which algorithmic steps are external to the formal statements.
