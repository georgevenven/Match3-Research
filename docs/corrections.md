# Corrections and scope

The numbered drafts are retained so that a reader can reproduce the failed step. A later audit may refute one claim and leave others intact. Use the linked corrections when citing a result. An audit means an independent analysis or a set of counterexamples. It does not imply publication, external peer review or Lean verification.

## Lower bounds

* [The shared embedding argument](../sprint/Columns/shared.md) handles ties as Boolean tests on a finite set. Only the geometric construction perturbs the sampled hyperplanes. Both private candidates and public reference receivers enter the cost bound. A [separate proof](../sprint/Columns/shared-values.md) removes the lower value spacing at a change in the dimension exponent. A small stored alphabet alone does not imply a polynomial range in grid ticks.


* [Decoder placement](../sprint/Arithmetic/Decoder/README.md). The polynomial bound applies to an affine function of the disagreement count. The original post-sum floor permits an affine parity decoder on an infinite family. A redesigned last head even permits an exact affine readout on the cyclic promise for both grids.
* [Tomar v4](../sprint/AB/Tomar/README.md) uses Hypothesis F for the relevant Boolean intersection result. The discussion of support and final gates is in Sections 6.6 and 9. The [spread theorem](../sprint/AB/Spread/README.md) needs a gap. Bounded logit spread alone gives no such conclusion.

| Earlier argument | What to use now |
| --- | --- |
| [A2, sharp and smooth heads](../sprint/AB/A2/REPORT.md) | [A9](../sprint/AB/A9/report.md) gives counterexamples to the tail estimates at logarithmic dimension and to the aligned-restriction encoding. Its repairs require the stated dimension, temperature and precision conditions. |
| [A4, private block bits](../sprint/AB/A4/REPORT.md) and the stacked-rank extension | [A12](../sprint/AB/A12/report.md) explains the missing output-count term in a stacked-rank version. Read [actual columns](../sprint/Columns/actual.md) for the per-coordinate formulation, input bits of guessed columns and success quantifiers. |
| [Smoothing by multiplicity](../sprint/Columns/smoothing.md) | [Smoothing audit](../sprint/AB/SmoothingAudit/REPORT.md) shows why a margin on a normalized read alone gives no polynomial bound on the cleared summands. Check the dynamic-range condition and the order of tape fixing. |
| [Approximate span](../sprint/Columns/approximate.md) | [Approximation audit](../sprint/AB/ApproxAudit/REPORT.md) records the compactness argument needed for exact cuts at zero tolerance. Finite scaled approximants can stay on the wrong side of an exact cut. |
| [Unknown masks](../sprint/Columns/pivots.md), [duplicates](../sprint/Columns/repetition.md) and [hybrids](../sprint/Columns/hybrid.md) | Consult the [pivot](../sprint/AB/PivotAudit/REPORT.md), [repetition](../sprint/AB/RepeatAudit/AUDIT.md) and [hybrid](../sprint/AB/HybridAudit/REPORT.md) audits for locality, caps, duplicate accounting and tighter constants. |
| [Priority game](../sprint/Columns/winner.md) | The [audit](../sprint/AB/WinnerGameAudit/REPORT.md) covers singleton target edges with zero worker vertices, the nonnegative-weight approximation bound and the loss in transfer to output-grid sketches. A priority selector is a special final decision. |
| [Face restriction](../sprint/Geometry/face.md) | The [face audit](../sprint/AB/FaceAudit/REPORT.md) and [extensions](../sprint/AB/FacePlus/REPORT.md) address low-rank completion or bounded incidence. [A10](../sprint/AB/A10/proof.md) gives obstructions to unrestricted compression. |
| [Logarithmic dimension](../sprint/Columns/logarithmic.md) | [The referee report](../sprint/AB/LogReview/REPORT.md) addresses ties, list sizes and conditioning. The [higher-dimensional extensions](../sprint/AB/AboveLog/REPORT.md) have extra structure outside the stated logarithmic range. |

## Boolean matrix multiplication

* [Output span](../sprint/AB/Simultaneous/README.md) and [shared product count](../sprint/Arithmetic/matrix.md) measure different resources. The first can reach $t^2$ for arbitrary real affine-bilinear thresholds even when the latter has no known superquadratic lower bound in that regime. Applying the [multiple-quotient argument](../sprint/AB/Simultaneous/decoders.md) to a bit obtained by a lossy grid floor would require a separate bound on the number of exact NO values before rounding.


[The original barrier argument](../sprint/AB/BMMBreak/REPORT.md) and [the halfspace discussion](../sprint/AB/HalfspaceDense/REPORT.md) invoked the possibility of matrix exponent two. The [upstream exponent result](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/107.md) gives $9/4$. The implication to an exponent above two therefore supplies no reason to discard the balanced family.

- The [finite reduction](../sprint/Arithmetic/matrix.md) uses weighted rank on the exact support. It applies to shared separated products with zero NO scores. Its extension to signed thresholds charges extra coefficients. No universal transformer lower bound follows.
- [RankVerify, Section 1](../sprint/AB/RankVerify/REPORT.md) omitted sentinel collisions, leakage, accurate self-copy and full-domain word bounds. [RankCompilerAudit](../sprint/AB/RankCompilerAudit/REPORT.md) supplies counterexamples and a repaired construction for each fixed $\varepsilon>0$. The precision constant depends on $\varepsilon$. Taking a limit in the exponent does not establish a uniform short-word bound.
- An exponent of zero in the excess rank budget at $t=N^{4/9}$ with padding allows a subpower overhead. It does not guarantee a polylogarithmic one. Duplicate padding also cannot supply arbitrarily many distinct workers in a position-free model.

## Algorithms and precision

* [Modular projections](../sprint/AB/LiuProjection/README.md). The equal-list, short-integer application uses $q=0.33985514$. Its conditional RAM work exponent does not give an attention schedule. [The filter](../sprint/AB/LiuProjection/filter.md) leaves all rows unresolved on some inputs. [The small-target pass](../sprint/AB/LiuProjection/small.md) avoids broadcasting every block endpoint.

| Draft | Correction |
| --- | --- |
| [B1, overlapping transforms](../sprint/AB/B1/REPORT.md) | [B9](../sprint/AB/B9/report.md) checks all-output coverage, fixed network shape, hidden-modulus discovery and wraparound. Use its sorted-block alternative with the stated square-root cost. |
| [B3, CRT detector](../sprint/AB/B3/REPORT.md) | [B6](../sprint/AB/B6/REPORT.md) distinguishes a valid identity for a single pair from an efficient aggregate over all pairs. |
| [B4, sparse pair labels](../sprint/AB/B4/REPORT.md) | [B7](../sprint/AB/B7/REPORT.md) and [B8](../sprint/AB/B8/report.md) cover the missing factor oracle, fixed randomness on adversarial inputs, clone rows and absent residual connections. |
| [B5, digit windows](../sprint/AB/B5/REPORT.md) | [B10](../sprint/AB/B10/REPORT.md), the [four-coordinate calculation](../sprint/DeepUpper/windows.md) and [strict extension](../sprint/AB/StrictWindow/REPORT.md) address receiver information, offsets, signs and strictness. Internal grid precision remains an explicit cost. |
| [Cube-root search](../sprint/AB/CubeRoot/REPORT.md) | [Revised proof](../sprint/AB/CubeRoot/README.md) fixes the routing distribution independently of the coins, states the missing independence premise for the tensor argument and gives a 24-layer solver under an explicit witness promise. |
| [Polynomial zero test](../sprint/DeepUpper/polynomial.md) | [PolyAudit](../sprint/AB/PolyAudit/REPORT.md) gives the constant-degree placement correction $D=55N$ and the missing copy of $P(r_j)$ for tie handling. Apply these whenever using a version with $D=54N+d$ or without the copy. |
| [Packing an arbitrary lookup](../sprint/DeepUpper/precision.md) and [rank-one variants](../sprint/DeepUpper/scalar.md) | [A5](../sprint/AB/A5/REPORT.md) and [A7 checks](../sprint/AB/A7/audit_a7.py) verify limited mechanisms. A polynomial alphabet can sit on a grid with exponentially many bits of precision. |
| [Hash windows](../sprint/DeepUpper/hashes.md) | [HashAudit](../sprint/AB/HashAudit/REPORT.md) distinguishes success over random tapes for each input, universal deterministic success, and validity of the stored alphabet on every tape. |

[Back to results](results.md) · [Full catalog](catalog.md) · [Reproduction guide](reproduce.md)
