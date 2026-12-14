# How many senders does the second layer need on a single input?

**A two-layer lower bound for Boolean Match3 with arbitrary embeddings and a general final row decoder.** This result restricts the second layer by the linear dependence of its contributions on the actual rows. The allowed first layer has no such restriction. The conclusion applies to the quartic modulus, with either index rule, even if the success guarantee is only marginal at each queried row.

## 1. Statement for exact means followed by output quantization

There are exactly \(N\) rows. The number of scalar reads of layer \(i\) per receiver is \(h_i=H_i m_i\), with \(H_i\) heads of \(m_i\) coordinates each. Each returned coordinate is an exact normalized mean followed by monotone quantization, with at most \(2^{p_i}\) reachable outcomes. Assume \(h_i,p_i\ge1\). Arbitrary position-dependent terms, arbitrary embeddings, retention of the receiver's earlier state, public randomness independent of the input, and arbitrary deterministic row maps given the tape are allowed. Let \(W_i=h_i p_i\). Use \(M=N^4\).

Fix an input and a tape. Select \(t\) target rows. For each sender \(j\) form one column \(c_j\). Stack the following entries for all the selected receivers \(i\) and all second-layer heads \(h\):
\[
 c_j(i,h)=w_{ihj}\big(1,v_{ihj1},\ldots,v_{ihjm_2}\big),
 \qquad w_{ihj}>0.
\]
Each pair's entries are public functions of the two first-layer records and their addresses, given the tape. The sum of these columns supplies every numerator and denominator used at the selected receivers.

**The condition.** For the instances below, suppose that, on each input and tape, the sum of the columns from senders outside the selected targets can be written as a real linear combination of at most \(R\) of those columns. The choice of senders and coefficients may depend on the full input. We may relax equality to asking that the substitute sum, *after adding the target columns back*, gives positive denominators and the very same final Boolean answers. Arbitrary real coefficients are allowed in this test. The number of selected columns is the quantity charged. The actual rank of the stacked matrix, after removing the target columns, always suffices.

For success probability at least \(2/3\) at each row of each input,
\[
 \boxed{\quad (R+1)W_1\,\log_2(2N)
       \big(p_2+\log_2(2Nh_2)\big)=\Omega(N).\quad}                    \tag{1}
\]
For polynomially bounded parameters with logarithmic precision this says that some input requires \(\widetilde\Omega(N/W_1)\) selected sender columns, even to preserve just the Boolean answers. The proof uses the classical bit communication theorem. The [strong direct product for real comparisons](../gt-product.md), if used in its place, removes the first logarithm for external rounding in layer one.

**An immediate parameter bound.** For ordinary sender-only values, if the actual exponentiated weight matrix at each second-layer head has rank at most \(q\) on those targets and senders, take
\[
                       R\le H_2(m_2+1)q.                             \tag{2}
\]
Indeed multiplying its columns by the value scalars cannot increase the rank of each block. In particular, at logarithmic precision,
\[
                    q\,(W_1+W_2)^2=\widetilde\Omega(N).
\]
For \(q=N^{o(1)}\) this gives the square-root exponent. The hypothesis allows different bases for different inputs. It suffices that each second-layer head have at most \(q\) distinct **actual** keys or at most \(q\) distinct **actual** target queries. A shared sender-only bias is harmless. A bound on the rank of the logits themselves does not imply (2).

The improvement over the [global sign-pattern bound](../AB/A4/REPORT.md) is to communicate the selected first-layer records within the direct-product protocol and count signs only on the simultaneous queries that actually occur. The message does not need to describe a function on the universe of possible queries. This also removes the loss from using planted equality in place of independent set-intersection tasks.

## 2. A simultaneous restriction with distinct tokens

For any \(t,n\ge1\) with \(t(2n+1)\le N\), let \(P=tn\), \(K=4N^2\). The parties have \(P\) bits each, grouped into \(t\) blocks of length \(n\). For \(0\le z<P\) and \(0\le i<t\) use
\[
 A_z=(1\text{ if }x_z\text{ else }7)K+z,\qquad
 B_z=(3\text{ if }y_z\text{ else }10)K+P\lfloor z/n\rfloor+P-1-z,
 \qquad T_i=-4K-Pi-P+1 .
\]
Add distinct pads \(16K+j\), and reduce all tokens modulo \(N^4\). This is the [direct-product restriction](../direct-product.md). For \(N\ge16\), the lower parts have absolute value \(<N^2\), the sum of three of them cannot cross a \(K\) boundary, and the total absolute triple sum is less than \(N^4\). Only the tags \(1,3,-4\) add to zero. The remaining equation \(z-z'+P(\lfloor z'/n\rfloor-i)=0\) forces \(z=z'\) and the specified block. Thus all the public \(T_i\) give the \(t\) independent non-disjointness answers. The rows are distinct, and any valid triple already uses three different indices.

## 3. The protocol

Use the two constants \(\alpha,\beta>0\) in [Klauck, Theorem 3](https://arxiv.org/pdf/0908.2940#page=7). A protocol for \(t\) independent length-\(n\) non-disjointness problems using at most \(\beta tn\) bits has worst-input probability at most \(2^{-\alpha t}\) of getting the entire answer vector correct.

First suppose success is joint. We can assume \(W_1\le N\) and \(R\le N\), since otherwise (1) holds. Guess the \(R\) indices publicly, with null padding. For each input and tape fix one successful choice whenever there is one. The chance of hitting that choice is at least \((N+1)^{-R}\), regardless of its input dependence.

The parties now evaluate the first layer only at the \(t\) public targets and the guessed senders. To identify a guessed receiver's original symbol costs at most one bit on this restriction. For each returned coordinate a threshold comparison of an exact mean reduces to a comparison of two local real numbers. The parties order their finite sets of possible values together, using the same rank at ties. Ranks need at most \(tn+2\) bits. A public-coin comparison of those ranks costs \(O(\log N)\) bits with inverse-polynomial error by noisy prefix search as in the [bit simulation](../direct-product.md). Each monotone quantizer needs at most \(p_1\) comparisons on the actual outcomes. Use fresh coins, a union bound over at most \((t+R)W_1\) comparisons, and fixed defaults if a simulated path is inconsistent. The communication cap is \(O((t+R) W_1\log(2N))\) and the probability of any error is at most \(1/10\) conditional on any fixed guess and tape. This step also works under the internal floor rule in layer one if the exponential and product ticks have at most \(p_1\) signed bits. Exchange partial integer sums before and after the denominator, replacing \(W_1\log(2N)\) by \(H_1(m_1+1)(p_1+\log(2N))\).

Both parties now know the target columns, all guessed columns and each target's local first-layer data. There are \(R\) unknown real coefficients. Each numerator and denominator is an affine function of them. Restrict to positive denominators. A cut at \(\theta\) is determined by the sign of the affine form \(\mathrm{num}-\theta\,\mathrm{den}\), including equality. To cover the relaxation in Section 1 one must specify quantizers on the substitute means. We require either the actual rounded coordinates, or substitute means evaluated using the same lists of at most \(2^{p_2}\) output cells. For actual means only the ordered reachable values matter. A quantizer with gaps can be extended to the whole line by a fixed monotone step function with this number of cells that agrees on all reachable values. Use that same extension for any substitute answer. An arbitrary function on its output, including summation across heads, can only reduce the number of distinct answer vectors.

There are \(L\le tH_2+t h_2 2^{p_2}\) cuts and positivity checks. The number of ternary sign patterns in \(\mathbb R^R\) is at most \((1+L)^{2R}\) for \(R\ge1\), and one for \(R=0\). To see this, the zeros of a realized pattern define a nonempty flat determined by at most \(R\) independent equations. On each flat, the number of open cells is at most \(\sum_{i=0}^R\binom Li\), by adding one hyperplane and counting the cells it splits on its trace. The same sum bounds the number of choices of the independent equations. The sum is at most \((1+L)^R\) by encoding a subset as a padded sorted list. Identically zero forms and repeated cuts cause no problem.

Enumerating the attainable labels is free local computation. Both parties can use the same finite, nonuniform lookup indexed by the known records. The cardinality estimate holds even for exact ties. Guess one of these labels with public bits, allowing dummy labels if necessary. For each input the protocol succeeds jointly with probability at least
\[
 \tfrac14\,2^{-R\log_2(N+1)-2R\log_2(1+L)}.
\]
The constant absorbs rounding of guess lengths. There is no charge per guess to the communication cap.

## 4. Marginal correctness and parameters

For a marginal guarantee, take a constant odd number \(b\) of independent tapes and use the majority of the \(b\) answers to each problem. Choose small \(\delta>0\) with binary entropy \(H_2(\delta)<\alpha/4\). Choose \(b\) so each majority error is at most \(\delta/8\), by the binomial tail. Markov's inequality gives at least \(7/8\) probability that at most \(\delta t\) answers are wrong. Guess the required senders and the face labels separately for each run, and set the first-layer error cap for the entire simulation to \(1/10\). Guess a correction set of size at most \(\lfloor\delta t\rfloor\). This has cost at most \(tH_2(\delta)+1\) random bits in the success exponent. No independence across target rows is used.

Write \(L_* = p_2+\lceil\log_2(2Nh_2)\rceil\). Take \(t=\lceil C(R+1)L_*\rceil\) for a sufficiently large absolute \(C\) absorbing \(b,\alpha\) and the rounding constants. The total negative base-two log of the success lower bound is \(<\alpha t\). For \(t\le N\) choose \(n=\lfloor(N-t)/(2t)\rfloor\). If \(t\) exceeds a sufficiently small constant times \(N\), (1) already follows. Otherwise \(tn=\Omega(N)\) with \(n\) larger than any fixed cutoff. The direct-product theorem forces \(O((t+R) W_1\log(2N))>\beta tn\). This proves (1). It is enough to require the column condition on the public targets of all such restrictions. No assumption on the other rows as receivers is used.

## 5. Internal floors in the second layer

Here the normalized weights and the final products are rounded separately. Use two successive matrices over the actual input, again excluding the already known target senders. In tick units, their entries are

* \(E_{(i,h),j}=\lfloor S\exp(s_{ihj})\rfloor\).
* \(P_{(i,h,o),j}=\lfloor A_{ihj} v_{ihjo}\rfloor\), where \(A_{ihj}=\lfloor S E_{ihj}/D_{ih}\rfloor\) and \(D_{ih}=\sum_j E_{ihj}\). Set the weight to zero at a zero denominator. Here \(v\) denotes the real value, so \(P\) is an integer in product ticks.

Assume absolute entries of \(E,P\) are at most \(2^{p_2}\). Let \(R_E,R_P\) bound the fewest actual columns needed to span the respective sums. First guess the sending indices for both stages. After simulating the corresponding first-layer states, form the known columns of \(E\). Discard dependent columns locally by retaining the lexicographically first basis, allowing the empty basis at rank zero. A vector in their span is determined by its entries in any full-row-rank minor of the basis matrix. Choose the lexicographically first such row set locally. Guess the outside total on those rows. These integers cost \(O(R_E(p_2+\log N))\) bits in the success exponent. Solve the linear system to recover the outside total, then add the target senders to recover the actual denominators. Evaluate all selected columns of \(P\) using those denominators and repeat, at cost \(O(R_P(p_2+\log N))\). Inconsistent guesses receive fixed defaults. The argument of Section 4 proves (1) with \(R=R_E+R_P\) and \(L_*=O(p_2+\log N)\). This does not infer low rank of \(P\) from low rank of \(E\). A bound on stored alphabet size alone does not bound intermediate ticks.

## 6. The boundary

A score matrix \(s_{ij}=x_i y_j\) can have rank one while \(\exp(s)\) is invertible. For \(x_i=i\) and distinct \(y_j\), it is a Vandermonde matrix with nodes \(e^{y_j}\). Thus a logarithmic-dimensional embedding does not force a small sender basis. For a full-rank square matrix the unique coefficients of its column sum are all one. Such a rank example alone says nothing about the Boolean answer after rounding. The open problem is to rule out low-cost solutions that make essential use of many independent contributions at once.
