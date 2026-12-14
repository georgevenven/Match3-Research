# An exact reduction from comparison layers to sparse linear circuits

This argument separates an elementary reduction from a recent **conditional** linear circuit lower bound. The ordinary-bit results in [signed_profiles.md](signed_profiles.md) do not need any circuit conjecture. This note addresses first layers whose normalized outputs are rounded only after exact, potentially unbounded-precision calculations.

## Assumption and consequence

For \(a,b\in\{0,1\}^n\) write \(R_n(a,b)=1[a\cap b=\varnothing]\), \(T=2^n\). Work over a field \(\mathbb F\). The assumption used here is that every depth-two *linear* circuit computing \(R_n\) as a matrix has at least \(T^{1+\delta-o(1)}\) wires for some absolute \(\delta>0\). The matrix acts on vectors of length \(T\). This is not a Boolean threshold-circuit assumption.

[Tomar v4, Theorem 4.12(a), pp. 40–41](https://hexagonmath.org/pdf/2612.00225v4#page=40) gives this statement for every field with \(\delta=(\sqrt{10}-3)/4\), **under Hypothesis F**. That paper states the hypothesis as the existence of two-dimensional Euclidean spectral prices over every field. See also the [Euclidean prices theorem](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex). These are recent preprint results. We leave this dependency explicit. Our finite checks verify the transformation of the matrices, not the preprints or the wire lower bound.

Use exactly \(N\) rows with \(M=N^4\), either index policy, positions allowed. Consider a deterministic first layer with \(H\) exact normalized heads of \(m\) coordinates each and monotone rounding with at most \(2^p\) outcomes per coordinate. Arbitrary rowwise processing and retained row symbols are allowed. The rest of the network may be any computation with the following property on the disjointness cube. Its final **Boolean** rejection indicator at the tested target, viewed in \(\mathbb F\), can be expressed as a sum of arbitrary functions of at most \(K\) first-layer states at a time. No bound on the number of summands or the field elements is assumed. Under the stated wire assumption exact correctness implies
\[
                K Hm(p+\log_2(2N))=\Omega(N).                    \tag{1}
\]
For example, over a fixed prime field this covers arbitrary decoding of the low base-prime digits in [signed_profiles.md](signed_profiles.md). Over the real field it covers the conditional real sums there and the normalized histories of [mean_histories.md](mean_histories.md), even at unbounded first separating order. With \(O(Hm)\) queries of \(O(1)\) outcomes per later layer, the cost at fixed depth \(D\) is at least \(\widetilde\Omega_D(N^{1/D})\). This gives the square-root exponent at depth two for those classes.

## Proof of the reduction

Use the single-target embedding in [paired_cells.md](paired_cells.md) with \(n=\lfloor(N-1)/2\rfloor\) and \(t=n-1\), reversing Bob's input. The target rejects exactly on \(R_n=1\). It is enough that the asserted expansion is correct on this embedding.

Call a matrix *blocky* if its entries are \(1[f(a)=g(b)]\) for arbitrary labels. Unmatched labels allow empty rows and columns. Equivalently it is a disjoint collection of all-ones rectangles with pairwise disjoint row sets and pairwise disjoint column sets. The entrywise product of two such matrices is again blocky by pairing labels. A scaled blocky matrix has a depth-two linear circuit of at most \(2T\) wires, using one intermediate gate per matched label and multiplying by the scalar on the output wires. This is the [blocky-rank method of Avraham and Yehudayoff](https://eccc.weizmann.ac.il/report/2022/137/).

A comparison of arbitrary real functions of \(a\) and \(b\) has a disjoint representation as a sum of at most \(n+2\) blocky matrices. Sort the at most \(2T\) distinct values on the two sides together. Encode equal values by the same \((n+1)\)-bit rank. Each possible first differing position with the prescribed direction gives one blocky matrix, using the common earlier prefix as label and private unmatched labels for a wrong bit. For a weak inequality add one equality term. A strict inequality needs none. In particular there is no requirement that a score gap be representable by a short word.

Fix the receiver symbol, which has at most two possibilities in this embedding. Its indicator is a rectangle. At this fixed receiver every exact mean coordinate has form \((A(a)+B(b))/(C(a)+D(b))\) with a positive denominator. A comparison to \(\theta\) is just a comparison of \(A(a)-\theta C(a)\) to \(\theta D(b)-B(b)\). Membership in a monotone rounding cell requires at most two comparisons, with strict versus weak endpoints chosen as necessary. Missing bounds are factors of one. This proof also works by sorting the finitely many reachable means, regardless of what the rounding function does outside them.

For one receiver enumerate the symbol and the rounded vector of all heads before the local map. Each indicator is a product of blocky sums, with a total bound across the enumeration of
\[
                 B=2\left(2^p(n+2)^2\right)^{Hm}.                \tag{2}
\]
For any fixed \(l\) receivers, every field-valued function of their states costs at most \(B^l\) scaled blocky terms by multiplying the indicators and attaching the answer to each tuple. This uses arbitrary state values only as labels. No intermediate word size is charged. Combine all terms with the same index set into one function on that set. Including the empty set and taking \(1\le K\le N\), the final matrix is a sum of at most
\[
              \sum_{l=0}^K\binom Nl B^l \le (1+NB)^K
\]
scaled blocky matrices, over the original field even in small characteristic. It therefore has a layered depth-two linear circuit with at most \(2T(1+NB)^K\) wires. Taking logarithms gives (1). If \(K>N\) the claimed bound is immediate.

An equivalent finite conclusion is that below the wire bound there is a weight function on the input cube annihilating every \(K\)-state table, but with weighted sum one on the disjoint pairs. This follows by extending a basis of the span of these tables by \(R_n\) and prescribing a linear functional on the resulting basis. Over the binary field, some set of inputs has every joint \(K\)-state histogram even while the number of rejecting inputs is odd. This witness need not have only one negative input.

## Scope

* The circuit implication concerns the exact indicator. A matrix merely **supported** on disjoint inputs with arbitrary nonzero entries there can have different linear complexity. This argument does not establish a signed representation of one negative input by positives for a real-comparison layer.
* The extension to a public-coin solver is immediate for zero error on every input, by fixing a tape on the finite domain. For an average of \(r\) deterministic field-valued expansions that gives the exact indicator after taking a fixed linear combination, charge \(\log_2 r\) on the left as well. Ordinary bounded-error success probabilities do not imply this condition.
* A final unrestricted comparison or high bit of a large integer can have large expansion arity. Even on this cube the OR of the \(n\) individual intersection flags can be computed by thresholding their sum. The disjointness polynomial \(\prod_i(1-a_i b_i)\) has degree \(n\) in those flags over every field by uniqueness of the multilinear representation.

