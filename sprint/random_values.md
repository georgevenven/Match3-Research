# Randomized value tables with bounded weight ratios

The square-root exponent in [balanced.md](balanced.md) also holds when the network can randomize its sender values, under a low-dimensional score assumption that includes ordinary dot-product attention. The main issue is a rare private value of enormous magnitude. Merely revealing the bit at such a value does not suffice. Its known contribution can cancel a very large public offset and make an almost constant head sensitive to tiny changes in the other private rows. We control the variance after that cancellation.

## Setting and statement

Use exactly \(N\) rows modulo \(N^4\), either index policy, all inputs including repetitions and public network randomness independent of the input. As before, assume success at least \(2/3\) at a designated row of variable value on each input. The first layer is position-free with \(r\ge1\) scalar head coordinates. Conditional on the random tape, suppose

* the values \(v_c(z)\) are arbitrary real functions of the sender symbol,
* after scaling the weights of each query and head by a common positive number, \(1/A\le w(q,z)\le1\), with \(A\ge1\),
* all functions \(z\mapsto\log w(q,z)\), over every query and head, belong to the span of \(m_0\) common functions and the constant function,
* an exact normalized mean for each coordinate is rounded using a public list of at most \(K-1\) common cuts for that coordinate, with specified tie conventions.

These assumptions hold for the first layer of `PosFree.outputGrid` when the indicated ratio bound holds and `TraceWords.Fits` gives at most \(K\) stored symbols. Indeed the cuts can be taken at the possible returned grid values, using \(\lfloor u\rfloor\ge k\) iff \(u\ge k\) for integer \(k\). One may use the concatenated keys as the common functions, giving \(m_0\le Hm=r\). A common codebook with monotone rounding independent of the query works as well. All tables and cuts may depend on the network tape. Arbitrary local computation, including retention of inputs, is allowed.

With \(\ell=\lceil\log_2(2N)\rceil\), \(P=1+m_0+2rK\) and \(C\ge1\) the remaining one-target communication cost of [repeated.md](repeated.md), we obtain
\[
      A\log(2A)\,rK(C+P\ell)\ell^{7/2}=\Omega(N).               \tag{1}
\]
The final layer may be unrestricted exact softmax with monotone per-head output rounding, or use the bounded-tick version of internal floors in [repeated.md](repeated.md). Thus for the usual common positive parameters at depth two,
\[
                 mpHD=\widetilde\Omega\!\left(\frac{\sqrt N}{K\sqrt A}\right).
\]
In particular no assumption about the first-layer rounding margin or independence of the value tables from random coins is needed for the square-root exponent at bounded \(K,A\). The number of first-layer outcomes and the ratio of weights still matter. This is not a bound at arbitrary logarithmic precision or on a first layer with internal probability floors.

## A random split of a finite list

Here is the sampling lemma we use. Start with an unordered list of \(3n\) vectors \(a_i\in\mathbb R^P\), repetitions allowed. Choose \(2n\) public positions \(U\) uniformly and call the remaining \(n\) positions private. Except with probability \(O(N^{-10})\) one can mark \(O(P\ell)\) private positions so that for **every** direction \(v\)
\[
       \sum_{\text{unmarked private }i} (a_i\cdot v)^2
                   \le 3\sum_{i\in U}(a_i\cdot v)^2.            \tag{2}
\]
Here \(n\le N,\ P\le N^4\). The vectors can be chosen after seeing the unordered list of symbols, provided the choice is invariant under relabeling the positions.

For a proof, first label each position public independently with probability \(2/3\). Conditioning on exactly \(2n\) public positions costs a factor of at most \(3n+1\) in failure probability, since the required number is a mode. Fix an order for breaking ties independently of these labels. Maintain a set of surviving positions, initially all of them. For a survivor define its leverage to be
\[
 \sup_{v:\,D(v)>0}\frac{(a_i\cdot v)^2}{D(v)},\qquad
               D(v)=\sum_{\text{survivors }j}(a_j\cdot v)^2,
\]
with value zero for a zero design. These scores sum to the dimension of the span, by normalizing the Gram matrix on that span to the identity and summing squared row norms. Each surviving score can only increase when a different row is deleted.

Take \(\delta=1/(1000\ell)\). While an **untested** survivor has leverage greater than \(\delta\), choose one by the fixed rule and inspect its label. Mark and delete it if private. Keep it permanently if public. The number of tested public positions is at most \(P/\delta\), since they all remain above threshold. At each inspection an independent fresh label is seen. Except with probability \(O(N^{-30})\) there are fewer than \(\lceil 6P/\delta\rceil\) tests. Indeed that many would require the first such labels to contain at most \(P/\delta\) public ones, an ordinary binomial lower tail. This bounds the number of marks.

At stopping, condition on the inspections and normalize the surviving Gram matrix on its span to the identity. The zero-dimensional case is immediate. Each untested row contributes a positive semidefinite rank-one matrix of operator norm at most \(\delta\). The public contribution is the sum of the already tested public matrices and the remaining independent public selections. The former can be split into deterministic pieces of norm at most \(\delta\). The expected sum dominates \((2/3)I\). The lower tail of [the matrix Chernoff bound, Theorem 5.1.1](https://tropp.caltech.edu/books/Tro14-Introduction-Matrix-FnTML-rev.pdf#page=66) gives probability at most \(P\exp(-1/(12\delta))\) that its minimum eigenvalue is below \(1/3\). Undoing the normalization and conditioning proves (2). In fact the constant two would suffice. Permanently keeping the inspected public rows and withholding the labels of remaining positions are both used here.

## Centered contributions

Use a public reference list \(U\) of \(2n\) iid uniform symbols and one list of \(n\) iid uniform alternatives independent of \(U\). Fix the tape. Randomly break ties independently of the labels. For each value coordinate, additionally mark the first and last \(\lceil256\ell\rceil\) private entries in sorted order. By the prefix argument of [balanced.md](balanced.md), except with probability \(O(N^{-10})\), either tail of the unmarked private values has size at most three times the same public tail, simultaneously at every threshold. Indeed the public fraction in a random merged prefix has mean \(2/3\), and every prefix of length at least \(\lceil256\ell\rceil\) has public fraction at least \(1/4\) with the stated probability. Smaller prefixes contain no unmarked private positions. Both strict and weak tails work, including at ties. Consequently nonnegative increasing or decreasing functions of a scalar value have their unmarked private sums bounded by three times their public sums.

For coordinate \(c\) and cut \(\theta\), let \(D\) be a median of \(|v_c(z)-\theta|\) on the **merged** list of \(3n\) symbols. Use a fixed middle order statistic. Include in the vectors of (2) the constant, the common log-weight functions, and for every coordinate and cut and each \(\sigma\in\{-1,1\}\) the feature
\[
          z\longmapsto\log\max\{D/(8A),\,\sigma(v_c(z)-\theta)\}
                                                                    \tag{3}
\]
when \(D>0\), and zero otherwise. This uses at most \(P\) features. The merged median makes the features independent of which positions were labeled public. Combine the marks from (2) and the tail bounds. All conclusions survive further private deletions.

For any receiver and cut write \(g=w(v_c-\theta)\) using the corresponding head and normalized weights. Put \(a=\operatorname{avg}_{U}g\), \(E=\sum_{U}(g-a)^2\). We claim
\[
       \sum_{\text{unmarked private}} (g-a)^2
                 \le c_1 A^2\log^2(2A)\,E                         \tag{4}
\]
for an absolute constant \(c_1\). In particular a perfectly constant reference contribution forces the residual contributions to be the same constant. This last assertion is important when a known offset creates an exact tie.

If \(E\ge 2n a^2/256\), sum \((g-a)^2\le2(v_c-\theta)^2+2a^2\), apply the two tails about \(\theta\), and use \(\sum_U(v_c-\theta)^2\le A^2(E+2na^2)\). This proves (4), including \(a=0\).

Otherwise put \(h=|a|>0\), \(\sigma=\operatorname{sign}(a)\) and \(u=\sigma(v_c-\theta)\). More than \(7/8\) of public positions have \(wu\in[h/2,3h/2]\). They form a strict majority of the merged list. Hence \(h/2\le D\le 2Ah\) and the floor \(f=D/(8A)\) lies in \([h/(16A),h/4]\). The function
\[
                      F=\log\frac{w\max(f,u)}{h}
\]
is in the span used in (2). On the public list one has
\[
              |F|\le c_2 \log(2A)\,|wu-h|/h.
\]
For \(wu/h\ge1/2\) this follows from the ordinary logarithm inequality, since no clipping occurs. Below \(1/2\) the argument of the logarithm lies between \(1/(16A^2)\) and \(1/2\), and the relative deviation is at least \(1/2\). Thus (2) bounds the unmarked private sum of \(F^2\) by \(O(\log^2(2A)E/h^2)\).

On \(f\le u\le 2Ah\), we have \(|wu-h|=h|e^F-1|\le 2Ah|F|\). For \(u>2Ah\), bound \((wu-h)^2\) by \(u^2\) and use upper-tail domination for \(u^2\mathbf1_{u>2Ah}\). On that public tail \(wu>2h\), so \(u^2\le4A^2(wu-h)^2\). Finally on \(u<f\), bound the squared deviation by \(2h^2+2(\max(0,-u))^2\) and use lower-tail domination. On that public tail \(wu<h/4\) and \(\max(0,-u)\le A|wu-h|\). These estimates prove (4) in all cases.


## Returning to Match3

Reduce from non-disjointness on \(n=\lceil c_3(C+P\ell)\rceil\) bits for a large absolute \(c_3\). Suppose (1) fails with a sufficiently small constant, so all dimensions are polynomially bounded, \(n\le N/8\) and the multiplicities below fit. Use the target, four alternative lists and \(L=2n\) references as in [repeated.md](repeated.md), with \(B_i^1=-t-A_i^1\). Use the balanced multiplicities of [balanced.md](balanced.md) and no zero anchor. Permute the \(n\) private indices jointly and uniformly on the two sides as in that proof. In contrast to selecting a hard input from the value tables in advance, **all** \(n\) pairs are used. The number of copies of each reference and the entire input are independent of the network tape. Accidental hits cost \(O(N^2/N^4)\) in probability.

Apply the estimates to each of the four alternative lists against the same references. Each list separately has the required joint law with \(U\). Correlation across lists is harmless by the union bound. Each sampling statement is made before conditioning on the other lists, the target or any correlated receiver. It holds for all directions and all receivers. The parties know every alternative and the public references, so they can implement the marking rules without knowing the secret bits. Take the union of marked **indices**, and reveal both actual bits of each such index after permutation. There are \(O(P\ell)\) bits to send on the good event. Abort on any failure of the deterministic bounds, checked on the public tables. The marked symbols and the single target are now exact public contributions, of unrestricted magnitude.

Communicate the total Hamming weight on each side. At the unmarked indices predict each choice by the mixture of its two possibilities with that side's overall fraction of ones. For any fixed input, before conditioning on the revealed bits, the permutation is uniform. The sum of squared ranges on each side is at most \(4c_1 A^2\log^2(2A)E\) by (4), using \((g_0-g_1)^2\le2(g_0-a)^2+2(g_1-a)^2\). The fixed-weight Hoeffding calculation of [balanced.md](balanced.md) gives simultaneous prediction error at most
\[
                c_4 A\log(2A)\sqrt{\ell E}
\]
for all tests, except with probability \(O(N^{-8})\). The marked and target terms are exact, so they cancel from the prediction error. Do not condition the estimate on the values just revealed. The unmarked indices are selected independently of the permutation. If \(E=0\), every such test is exact.

For \(E>0\) use the balanced public multiplicities with \(b=\lfloor(N-2n-1)/(2n)\rfloor\). The constant part \(a\) makes no contribution to a balanced direction, and with probability at least \(1-N^{-20}\) one of the sampled directions has slope at least \(\sqrt E/2\) in magnitude. The integer anti-concentration bound in [balanced.md](balanced.md) therefore gives unresolved probability
\[
                 O(A\log(2A)\ell^{3/2}/b)+N^{-20}.
\]
This bounds an unresolved window even when the public offset nearly cancels the marked terms. Simulate each unresolved test by an ordinary public-coin comparison. The expected communication apart from the final simulation is
\[
                 O\left(P\ell+
                 \frac{A\log(2A)\,rK\,n^2\ell^{7/2}}{N}\right)+o(1).
\]
As in [repeated.md](repeated.md), make the marked-bit budget and \(C\) a small fraction of \(n\) by choosing \(c_3\) large, then cap the repairs using Markov's inequality and the assumed violation of (1). The network error, the last simulation error, the cap and all sampling and repair errors total less than \(2/5\). This contradicts the [communication bound for disjointness](https://people.cs.uchicago.edu/~razborov/files/dis.pdf).

The sharper bound for deterministic or fixed value tables in [balanced.md](balanced.md) does not need the common-cut or log-weight dimension assumptions. For arbitrary unbounded logits with no common-cut requirement, [repeated.md](repeated.md) gives a weaker exponent. The finite checks in `random_values.py` exercise the leverage and centered-energy steps and an exact-cancellation example.
