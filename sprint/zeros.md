# Exact zeros in a dense final layer

This bound addresses the possibility of exploiting exact cancellation at a rounding boundary, even when the difference of two terms is exponentially small. It has a specific polarity. It applies when an algebraic equality recognizes **positive** targets. An inequality, a rounded interval, or a nonzero test for positives needs a separate argument.

## The claim

Use \(N\) rows, \(M=N^4\), and all inputs. The argument works on distinct inputs with either index convention, with or without public positions. Start with one unrestricted layer using either of the [word conventions](sparse_layers.md), at cost
\[
 J=H_1(m_1+1)(p_1+\lceil\log_2(2N)\rceil).
\]
We can optionally insert layers with the **exact** expansions in that proof. Write \(K\) for their product of expansion factors, one if there are none. Write \(z_i\) for a row state just before the final layer. The states can include any permitted local information.

The last layer has \(d\) scalar mean coordinates across its heads. Each coordinate is of the form
\[
 y=\frac{\sum_{i=1}^N v_i\exp(s_i)}{\sum_{i=1}^N\exp(s_i)}.
\]
At a fixed receiver, the terms can be arbitrary functions of its state, the source state, indices and public tape. Scores are real algebraic numbers, with no range or separation condition. Values are on a public grid with signed numerators of magnitude at most \(2^u\), after choosing a common unit per coordinate, possibly depending on the receiver state. We can include a pairwise mask by omitting terms, taking a prescribed grid value for a head known to be empty, or adding an always present unit term for a default. In the masked case below require the total to be nonzero or the empty status to be determined by the receiver. These are **exact** means before any output rounding.

At each fixed receiver state and tape, assume that the set of mean vectors leading to a YES on actual inputs has cardinality at most \(r\), \(r\ge1\). There is no bound on the corresponding number for NO. The decoder can be arbitrary, including a rounding operation and any local map. We require no false negatives and probability at least \(2/3\) of correct rejection on each negative. Then
\[
       r\left(KJ+u+\log_2(2Nd)\right)=\Omega(N).                   \tag{1}
\]
In particular a two-layer network answering exactly, with ordinary algebraic scores and grid values of word precision, needs \(mpHD=\widetilde\Omega(N/r)\). This rules out a sub-square-root cost with fewer than \(N^{1/2-\epsilon}\) distinct positive mean vectors per state. For example, the scalar exact match count on the usual disjointness instance can attain a linear number of different positive values.

A second version places no restriction on the number of positive vectors. At each receiver state the YES test can be an OR of \(r\) equalities of the form
\[
                       \sum_i a_i e^{b_i}=0,                    \tag{2}
\]
with freely chosen algebraic \(b_i\) and value coefficients as above. Each term depends only on the receiver and one specified source. Using \(P\) summands instead of \(N\) costs \(\log_2(2P)\) instead of \(\log_2(2Nd)\) in (1). Every summand may read the receiver and at most one source. For instance several coordinates or heads can use a tie at zero. A single bounded mean \(y\) can test for exact zero by returning both \(y\) and \(-y\) rounded down on a grid. Both are then zero exactly at equality. A test for a fixed grid value can subtract that value in the numerator. For a conjunction of equalities, sum their energies in (4). This replaces the factor \(r\) by one and \(P\) by the total number of summands.

For a sequence of exact queries with several possible answers at each step see [mean_histories.md](mean_histories.md). The distinction between an exact answer and its rounded value is essential there too.

## A weighted disjointness test

Embed disjointness on \(n=\lfloor(N-1)/2\rfloor\) bits at one target, with exactly the \(N\) input positions of [the two-cell construction](paired_cells.md), \(t=n-1\), and Bob's bits reversed. Let \(U=\frac13\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)\), \(\mu=(2/3,1/3)\). For any matrix \(F\) supported on disjoint input pairs,
\[
                |E_{U^{\otimes n}} F|\le
                 (\sqrt3/2)^n\,\gamma_2(F).                     \tag{3}
\]
Indeed take \(W=\frac16\left(\begin{smallmatrix}2&2\\2&-1\end{smallmatrix}\right)\). It agrees with \(U\) on that support. With \(D=\mathrm{diag}(\sqrt\mu)\), \(D^{-1}WD^{-1}\) has diagonal \(1/2,-1/2\) and both off-diagonal entries \(1/\sqrt2\), hence operator norm \(\sqrt3/2\). Tensor powers multiply this norm. The nuclear norm of \(D^{\otimes n}F D^{\otimes n}\) is at most \(\gamma_2(F)\) by factoring and using the Frobenius inequality, as in [the binary proof](checkerboard.md). Pairing the two matrices gives (3). No upper bound on the ratio of the different nonzero entries of \(F\) is needed. This is related to [de Wolf's nondeterministic rank method](https://homepages.cwi.nl/~rdewolf/publ/qc/nqj_final.pdf), with a weighted factorization norm to handle real-comparison transcripts.

For a fixed tape, any function in \([-1,1]\) of \(l\ge1\) specified pre-final row states on the embedding has \(\gamma_2\) at most \(2^{O(lKJ)}\). For \(l\) states, expand the joint bounded function of the \(l\) arguments. The [exact sparse expansion](sparse_layers.md) reads at most \(lK\) first states per term, with at most \((2+4N)^{O(lK)}\) total bounds. Each such term has the required norm by the interval or tick protocol there. This permits completely arbitrary tests on the chosen states, including equality of algebraic sums. Boundedness is required after factoring out the stated scalar bound.

## Clearing the exact zeros

For a sum \(A=\sum_i a_i e^{b_i}\) as in (2), use integer grid units. Define
\[
       E(A)=\sum_\beta \left(\sum_{i:b_i=\beta}a_i\right)^2
            =\sum_{i,j}a_i a_j\,1[b_i=b_j].                     \tag{4}
\]
It is a nonnegative integer. By [Lindemann–Weierstrass](https://encyclopediaofmath.org/wiki/Lindemann%E2%80%93Weierstrass_theorem), exponentials of distinct algebraic numbers are linearly independent over the algebraic numbers. Thus \(E(A)=0\) exactly when \(A=0\). For rational scores, clearing a common denominator reduces the claim to the transcendence of \(e\). This transformation is part of the lower bound proof. It is never run by the transformer.

Each summand on the right uses the receiver and at most two sources and is bounded by \(2^{2u}\). In the OR case take \(F=\prod_{l=1}^r E(A_l)\), padding with constant ones. It is zero on a YES and at least one on a NO. Subadditivity and pointwise submultiplicativity of \(\gamma_2\), or direct expansion, give
\[
                 \log_2\max(1,\gamma_2(F))
                       =O(r(KJ+u+\log(2P))).
\]
Here each term's label may use all \(O(r)\) selected states. Even the list of tests can depend on the actual receiver state.

For the finite positive vector claim, choose one representative input realizing each YES vector at that receiver state and tape. These choices form a table in the proof and are independent of which input produced that state. For every representative and coordinate clear denominators against that representative. In integer grid units the resulting test is
\[
                 A=\sum_{i,j}(v_i-v'_j)\exp(s_i+s'_j),
\]
with primes denoting constants from the table. The two exact means agree if and only if \(E(A)=0\). Sum (4) over the \(d\) coordinates to test equality to that vector, then multiply these sums over the at most \(r\) representatives. Missing factors are one. This gives a nonnegative integer \(F\) supported on rejection with \(\log_2\max(1,\gamma_2(F))=O(r(KJ+u+\log(2Nd)))\). All coefficients in a coordinate use the same grid because the receiver state is fixed. The table need not be transmitted. A term of the expansion still uses at most two genuine source rows per factor.

With no false negatives the support is disjoint for almost every tape, since there are finitely many inputs. On any disjoint input \(E_{\rm tape}F\ge 2/3\). Apply (3) and average. This proves (1) and the assertion for (2). Equivalently, a solver with smaller parameters must have some receiver state and tape on which **many different exact mean vectors** lead to a positive answer.

## Arbitrary real mixing coefficients

The test can use a subspace whose defining real coefficients have **no precision bound**. At a given receiver state let \(\Phi\) be a vector of \(D_0\) features. After multiplying all entries by a common nonzero scalar, each feature can be written as a sum of at most \(P\) formal terms \(a\exp(b)\). Each term uses the receiver and at most \(q\) specified previous states, \(a\) is an integer of magnitude at most \(2^u\), and \(b\) is real algebraic. Include a constant coordinate before scaling for affine conditions. Term indices must be prescribed independently of undisclosed states, with a public list of possible indices and zero padding allowed. The YES rule is membership in a linear subspace of the feature space. The subspace may depend on the receiver and the tape. Then
\[
        (1+q)KJ+D_0\big(u+\log_2(2PD_0)\big)=\Omega(N).         \tag{5}
\]
For a union of \(r\) such tests multiply the left hand side by \(r\).

To prove this, restrict to the finite input family used for (3) and fix the tape. For each receiver state select a basis of the **span of its accepted vectors** from the accepted vectors themselves. This smaller subspace gives exactly the same answers on this family. A nonzero scalar rescaling of each vector preserves both the span and membership. Let \(a_0\) be the basis size. If \(a_0=D_0\), set the rejection certificate to zero. Otherwise append the actual rescaled feature vector as the last row of the basis matrix. Take the sum of the energies (4) of all its \((a_0+1)\)-column minors. This includes the case of an empty basis. The sum is zero exactly for acceptance, and is at least one on rejection. The same assertion holds when the accepted set is empty provided the unscaled vector never vanishes, for instance when it includes a constant coordinate. For ordinary linear subspace membership the zero vector is always accepted.

There are at most \(2^{D_0}\) minors. Each determinant has at most \(D_0!\,P^{D_0}\) terms of coefficient magnitude at most \(2^{uD_0}\). Each term has a single exponential with algebraic exponent, since multiplication adds exponents. **Only the last row varies once the receiver is fixed.** Thus each summand of the energy needs just the receiver and \(2q\) genuine source states. In counting these terms across different receiver states, use the public lists and pad the table of basis rows, columns and permutations. If the source indices of the last row vary with the receiver, enumerate their at most \(N^{2q}\) choices and check them locally. The logarithm of that overhead is already covered by \((1+q)KJ\). The norm argument gives (5). For a union multiply the rejection certificates.

For example, let a final layer have \(H_2\) exact normalized heads with \(m_2\) coordinates each and grid numerators of \(p_2\) bits. Multiply the augmented feature vector by the product of the \(H_2\) denominators, using integer units separately in each coordinate. Then \(q=H_2,\ P=N^{H_2},\ D_0=1+H_2m_2,\ u=p_2\), allowing arbitrary affine equations among the exact returned coordinates. In two layers with common bounds \(m,p,H\), a single subspace test gives
\[
                     H^2(m+1)(p+\log_2(2NHm))=\Omega(N).
\]
In particular it forces \(mpHD=\widetilde\Omega(\sqrt N)\), and nearly linear cost for polylogarithmically many heads. This includes exact cancellation across different normalizers. A sum of heads **rounded before mixing** need not give such a test. If the last value projection is arbitrary real linear on grid states, use the states' coordinates themselves as values and absorb the linear maps into the equation coefficients. In that case the dimension to charge is \(D_0=1+H_2 d_{\mathrm{state}}\), where \(d_{\mathrm{state}}\) counts the input state coordinates of that layer.

## An optional prefix

Any of these inequalities also allows the ranked or separated prefix of [the binary argument](checkerboard.md), with the right hand side replaced by \(\Omega(N/A^2)\). Use its public inspection procedure at \(n=\lfloor cN/A^2\rfloor\) and a single tape at a time. The charging estimate is pointwise in disjoint assignments, so it also works with the uniform disjoint law in (3). On average at least a constant fraction of that law is rejected correctly without an abort or a bad embedding. Choose such a tape, embedding and path with a constant conditional rejection rate and no false negatives on any completion. This is possible by averaging, since the tape is almost surely sound on the finite set of positive inputs. The law on the undisclosed coordinates is still the product of the uniform disjoint laws. Every input state of the unrestricted layer is now a public function of at most one private bit. Consequently the same norm estimates hold, and (3) applies to at least \(0.99n\) remaining bits. No estimate on fictitious intermediate states is needed.

## Limits

* One can use floor-rounded head outputs in the decoder, but counting only their different **rounded** values is invalid. Positive means can fill an interval within one rounding cell. Internal probability and product floors can also break (4) if they make the summands depend on a shared denominator.
* Reversing the test fails even on the disjointness embedding. The sum \(\sum_i X_iY_i\) is nonzero exactly on intersections and uses just one local product per coordinate. Testing equality to zero in the other direction has different support.
* Arbitrary real logits can create accidental cancellations. For instance \(e^{\ln 2}-2e^0=0\), while the coefficient energy is five. An arbitrary finite alphabet of real words does not alone imply the algebraic-score and common-grid hypotheses.
* A two-sided error bound cannot simply replace the no-false-negative condition. The signed test matrix \(W^{\otimes n}\) gives weight outside the disjoint pairs, where the energy of an incorrect rejection could be large. The same problem arises with errors on positive inputs alone.
