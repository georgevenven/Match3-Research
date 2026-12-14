# Spectral geometry and one exact normalization

## What has been checked

[Explicit.lean](Explicit.lean) checks the following two bounds in Lean 4.34.1 with an explicit geometric premise. Let \(F\) be any field. The premise is [PlaneExists](Planar.lean) over its algebraic closure. This asks for a single placement on the Euclidean plane for which every finite tensor's price is convex. No lower bound for circuits or for attention is assumed.

* For a weighted disjointness matrix with a nonvanishing rank-\(r\) completion on the disjoint pairs, any sparse factorization with respective row and column degrees \(a,b\) satisfies \(2^{\lfloor n/384\rfloor}\le 2rab\). See [the proof of the reduction](face.md). The symbol \(n\) here counts the private bits per party.
* For \(N=2n+1+l\) and \(M=N^4\), let the first layer have \(h\) scalar exact means per row, each monotonically rounded to an alphabet \(U\). Let a target's **rejection bit** equal a ratio of two sums of arbitrary functions of the target and one sender's first records. The denominator must be nonzero and have a rank-\(r\) completion on disjoint pairs in the chosen embedding. Then
\[
        2^{\lfloor n/384\rfloor}\le
           2r\,\big(2N(2(n+1)|U|)^h\big)^4.
\]
  In particular this forces \(h(\log_2|U|+\log_2 N)=\Omega(N)\) when \(n=\Theta(N)\) and \(\log_2 r=o(N)\). These hypotheses are [ComputesRatio and Completes](Normalized.lean). The completion can take arbitrary values elsewhere. A sum \(u(X)+v(Y)\) has rank at most two. The proof also permits much larger ranks. Neither a general final comparison nor arbitrary rounding of the quotient implies exact equality to the rejection bit.

The assumptions and counts in the formal files take precedence over informal examples. [Tags.lean](Tags.lean) treats both versions of the index rule. [Attention.lean](Attention.lean) models the first layer on the embedded cube, including its actual rounded values. [Bound.lean](Bound.lean) also addresses arbitrary sums of functions of a bounded number of first-layer rows.

## How far the external dependency was checked

The upstream [formalization overview](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md) and [EveryField.lean, lines 67–70](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L67-L70) give the required theorem under the name **matrix_spectral_plane**. Its source statement supplies the exact geometric input used here. This approach goes from the plane to sparse factorizations through the local Lean files. It does not import a theorem from [Tomar's paper](https://arxiv.org/pdf/2612.00720v5#page=40).

The local check compiled the twenty modules through [Explicit.lean](Explicit.lean), including their imported Fourier geometry, and checked all eight applications in [Main.lean](Main.lean) **with the upstream proposition passed as a parameter**. [interface.py](interface.py) reads the actual proposition from the upstream Lean source and specializes it to universe zero. It adds no axiom. The [verification transcript](verification.txt) includes the resulting theorem type with its parameter. The standard axioms in the transcript do not remove a theorem argument.

The full build of the upstream dependency was paused for resource limits. The direct import in [Main.lean](Main.lean) has **not** been replayed end to end locally. This distinction matters when describing the result as machine-checked. The dependency is explicit even though a proof of its statement is present in the upstream source.

## Replay

Use a prepared checkout of [openai/math at 0a7d702b](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean), Lean 4.34.1, and Mathlib at revision d13f23b723b8a846827a245b89c10fc7d3f11612. The upstream modules used by the requested mode must already be compiled and available in the checkout's Lake environment. The script builds the local modules serially in a temporary directory. The conditional mode needs the imported finite Fourier modules. The full mode additionally needs the compiled spectral-plane theorem.

~~~sh
bash sprint/Geometry/replay.sh /path/to/math/lean conditional
bash sprint/Geometry/replay.sh /path/to/math/lean full
~~~

The scripts do not start an upstream build. No compiled binaries or external libraries are included in the review archive.
