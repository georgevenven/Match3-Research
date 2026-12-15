# What the results establish

The output is a vector of $N$ bits. A yes at position $i$ means a pair of input positions completes $x_i$ to zero in $\mathbb Z_M$. The **reuse** convention permits repeated positions. The **strict** convention requires three distinct indices. Equal symbols at different positions are still allowed.

For transformer statements, $m$ is the feature dimension, $H$ the number of heads, $D$ the depth, $p$ the stated word budget, and $W=mpHD$. A promise result assumes the input belongs to a specified family. A lower bound on one promise transfers to a general solver only when all relevant model assumptions apply. A fast solver for that promise alone gives no worst-case upper bound.

## Which resource is small?

| Result | Assumptions that matter | Evidence |
| --- | --- | --- |
| $O(C^2\log^3 N)$ at $N < M \le CN$ | Public positions, two layers, the size and chart hypotheses in the statement | [LinearModuli.lean](../sprint/LinearModuli.lean) and [standalone audit](../work/standalone/LinearModuli.txt) |
| $O(\sqrt N\log N)$ at $M=N^4$ | Five layers, position-free, fully specified grids | [Decision](../work/FiveSafe.lean) and [counts](../work/CountSafe.lean) |
| $O(N^{1/3}\log N)$ at $M=N^4$ | Two sets of at most $\lceil N^{1/3}\rceil^2$ symbols cover the witnesses. Allows duplicates, overlapping roles, strict or reused indices. | [Proof draft and finite checks](../sprint/AB/CubeRoot/README.md) |
| $\widetilde O(M^{1/3})$ in the corresponding alphabet regime | A bound in terms of the **modulus**. Substituting $N^4$ gives $N^{4/3}$ before logs. | [Cube construction](../work/CubeModel.lean) and [Track B](track-b.md) |
| Near square-root lower bounds for certain layer-two kernels | Small actual column span or specified sparse deviations. Low-dimensional logits alone are insufficient. | [Actual columns](../sprint/Columns/actual.md), [pivots](../sprint/Columns/pivots.md) and [independent audit](../sprint/AB/PivotAudit/REPORT.md) |
| Lower bounds with an unrestricted final layer | The first-layer dimension, spread, value range or other geometry has to satisfy the particular theorem. | [Logarithmic dimension](../sprint/Columns/logarithmic.md), [review](../sprint/AB/LogReview/REPORT.md) and [extensions](../sprint/AB/AboveLog/REPORT.md) |
| A one-layer window tradeoff | Fixed public pair mask, deterministic answers and quantized normalized reads. A separate bound handles integer-stage rounding. | [Triadic theorem and proof](../sprint/Triadic/README.md) |

Read [the rounding definitions](../work/PosFree.lean) before comparing these costs. `outputGrid` rounds after the real normalized mean. `fixed` floors internal quantities including the per-sender contributions. [TraceWords](../work/TraceWords.lean) bounds the number of possible stored scalars. The index of a scalar in a small alphabet can be short while its numerical representation needs many bits. This distinction drives the [internal-precision examples](../sprint/DeepUpper/precision.md).

## What does sharing the embedding buy?

The [shared embedding proof](../sprint/Columns/shared.md) permits arbitrary first-layer score spread and arbitrary final Boolean decisions. It assumes repeated inputs are allowed and first-layer sender scores and values are affine functions of a common fixed table. With logarithmic precision and a polynomial grid range and spacing, widths one through three require at least $N^{1/2-o(1)}$ heads, and width six requires $N^{4/13-o(1)}$. These are restrictions on the full problem, so a one-head model can still solve the special cyclic promise below.

[Dropping the spacing condition](../sprint/Columns/shared-values.md) retains a positive exponent at every fixed width. The [Lean checks](../verification/columns.txt) cover selection and a finite-dimensional grouping lemma. The asymptotic communication argument is on paper. The first layer rounds the exact attention output. Internal sender-level floors and a growing joint dimension require separate arguments.

## Does the arithmetic route give an unrestricted lower bound?

**The tensor restriction exists.** Three public tags and a progression-free set isolate a diagonal on the acceptance predicate, including filler positions. [AP.lean](../sprint/Arithmetic/AP/AP.lean) proves the pullback as a sum of site-local selectors. Even with many input rows per site, a direct restriction of one acceptance bit has side at most $M$ and hence logarithmic gain $O(\log N)$ at the quartic modulus. With the target symbol fixed, the side is at most one. [Cap.lean](../sprint/Arithmetic/Cap.lean) records this ceiling.

**Grouping rows changes the scale.** On $N=3n+1+\ell$ distinct tokens with $\ell\in\{0,1,2\}$ and $N\ge10$, the [cyclic construction](../sprint/Arithmetic/Cycle/Cycle.lean) makes rejection at a public target equivalent to equality of three $n$-bit strings. The resulting diagonal has side $2^n$. A [two-layer model](../sprint/Arithmetic/Model/EndToEnd.lean) with one head, six coordinates and logarithmic precision still solves that promise. This rules out a universal cheap conversion based only on behavior on this family.

**The location of the zero test matters.** With logarithmic fractional precision, a polynomial on the count of disagreements requires degree at least $n-O(1)$ under relative Frobenius error below one, even modulo $2^q$ for $q\ge1$. A [second network](../sprint/Arithmetic/Decoder/README.md) uses the same number of heads and coordinates and realizes the answer by an affine function of the final head. Normalization and rounding have already computed the bit.

**The two-error theorem is conditional on the representation.** For the unit equilateral layout, let $s$ count restrictions, $W_{\rm wire}$ bound their maximum wire cost, $\rho$ denote relative Frobenius error, and let $b,q$ be the dyadic denominator and divisibility exponents. Set $u=\log_2(1+3\rho)+b/(b+q)<1$. The [manuscript inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L302) implies

$$
W_{\rm wire}+\tfrac32\log_2 s\ \ge\ \tfrac32 n-\frac{3nu+\tfrac32\log_2 3}{1-u}.
$$

This gives $3/2-o(1)$ wire cost per copy when $\rho,b/q\to0$ and $\log s=o(n)$. The [calculation in Lean](../sprint/Arithmetic/Wire/Wire.lean) takes the spectral inequality as a hypothesis. No bound on the cost of converting a general transformer follows. The [full argument](../sprint/Arithmetic/README.md) identifies the extra requirements on local kernels, exponentials, denominators, error and decoding. Even a single [grid floor](../sprint/Arithmetic/Floors/Floors.lean) can turn a rank-two matrix into a full-rank triangle.

## How much can simultaneous thresholds share?

For the [unpadded square Boolean product](../sprint/Arithmetic/BMM/BMM.lean), the [witness-switching theorem](../sprint/AB/Simultaneous/checkerboards.md) forces $t^2$ independent mixed coefficient matrices at $t\ge70$. The score may include arbitrary one-party functions on top of the bilinear part. Its form and sign need only hold for inputs with zero or one witness at the given target, with no restriction on the other outputs. The same lower bound holds for a linear combination of arbitrary shared functions if it gives the indicated scores exactly before thresholding. One shared function per hit count attains the bound. Thus this counts independent features and alone cannot force a positive power of width with $N=3t^2$ workers.

The [decoder notes](../sprint/AB/Simultaneous/decoders.md) instead count separated products for bounded NO intervals and arbitrary Boolean decoding of exact quotients with few NO values. The [Lean record](../verification/simultaneous.txt) covers the real threshold theorem and its exact-score and positive-denominator applications.

## What changes with the matrix exponent?

At $N=3t^2$ the [unpadded embedding](../sprint/Arithmetic/BMM/BMM.lean) gives $t^2$ simultaneous Boolean matrix-product answers on distinct symbols. For an exact zero test of $R$ shared products of a left and a right function with output-dependent linear coefficients, singleton inputs force the **weighted** matrix-multiplication support. The [finite rank argument](../sprint/Arithmetic/matrix.md) gives $t^9\le R^4$ over a field. If $R\le NP$, then $P\ge N^{1/8}/3^{9/8}$. Here $P$ counts products per worker. [The Lean proof](../sprint/Arithmetic/Rank/Checked.lean) imports the matrix-exponent theorem directly. See [the build record](../verification/rank.txt).

Allowing negative NO scores breaks that zero pattern. A separate [signed theorem](../sprint/Arithmetic/Rank/Signed.lean) charges an explicit correction for three anchor coefficients at every target. Arbitrary normalization, thresholding and local decoding can leave both model classes. The [compiler audit](../sprint/AB/RankCompilerAudit/REPORT.md) gives the repaired upper construction for the promise for each fixed exponent slack. See [the check record](reproduce.md) for the exact statements imported from upstream Lean.

## Does distinctness change the cost of a late query?

[One small rounded attention pass](../beyond/Indexing/sets.md) followed by a query costing $C$ bits or exact comparisons requires $(s+1)(C+1)=\Omega(N)$ at quadratic and quartic modulus. The $s$ advice bits can be any global function of the database. The construction uses no repeated label and also works on two sets of fixed sizes. This model restricts how preprocessing builds the other records.

The causal version distinguishes fixed first-layer dimensions at $M\ge(2+\delta)N$, for fixed $\delta>0$, from the dense regime $M=2N+o(N)$. The latter admits [a sublinear fingerprint protocol](../beyond/Indexing/alphabet.md#a-short-protocol-at-the-threshold) on distinct labels. More precisely, at $M=2N+s$ with $0\le s\le N$, [the bucket test](../beyond/Indexing/buckets.md) uses $O(s+1)$ comparisons or one $O(s+1)$-bit message for a public target. The lower bound after one restricted causal pass matches this order for $s\ge N^\eta$ and fixed $\eta>0$. The one-way version allows unrestricted local search. When repetitions are permitted, the [linear lower bound](../beyond/Inference/README.md) holds already at $M=N$. See [the research guide](../beyond/README.md) for the decoder, streaming and rank variants.

## What does a frozen reader actually retrieve?

In the [matched benchmark](../beyond/Cache/README.md) a learned score with supplied arithmetic recognizes a complement whenever the right source is examined. Eight late reads cover four sources and recover 85 of 512 positives at length 48. With full coverage all queries are correct. The [score certificate](../beyond/Cache/lookup.md) explains these counts. A distinct recurrent experiment shows a large length-dependent loss after repeated reads even when a lookup is supplied early. Its [controls](../beyond/Cache/protocol.md) limit what this says about late queries, passes or precision.

## Three related results

The [December preprint guide](december-work.md) separates the short-integer RAM algorithm from the simultaneous projection filter, identifies the spectral assumptions behind the circuit results, and explains when a two-round comparison theorem transfers to softmax.

## Where to continue

- [Track A](track-a.md) asks for a power lower bound on an unrestricted two-layer model at quartic modulus. The existing reductions leave hypotheses on at least one layer or on the output computation.
- [Track B](track-b.md) asks for a true short-word construction below square-root cost on every input. The cube-root target is a width goal. Its full cost has to include heads, depth and precision.
- [Experiments](../experiments/README.md) measure held-out performance under fixed training budgets. They cannot distinguish impossibility from optimization failure.
- [Corrections](corrections.md) links earlier drafts directly to the audits that qualify them. [The catalog](catalog.md) lists the notebooks, proof sources and checks.
