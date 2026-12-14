# A depth-uniform lower bound without a score spread bound

## Statement

Take Boolean Match3 at \(M=N^4\). Require probability at least \(2/3\) of the right answer at one designated row on every input. Either reuse convention works. The following proof can use **distinct** labels, and the local maps may even know positions. Depth, heads, dimensions of local states and the number of scalar outputs per head may grow.

For each scalar read in each of the first \(D-1\) layers suppose a query \(q\) uses the mean
\[
     f(q)=\frac{\sum_i a_i v_i e^{q j_i}}{\sum_i a_i e^{q j_i}},
       \qquad j_i\in\{0,\ldots,U\},\qquad U\ge1.                        \tag{1}
\]
Every receiver in this read uses the same full sender table. There is no receiver-dependent mask. The keys, factors and values can be arbitrary local functions of their sender states. The receiver may locally use **any** ternary comparisons of this mean against rational cuts. Assume fixed \(a\ge1\), \(U\le N^a\), and the following arithmetic bounds.

* Queries and cuts are rational with numerator and positive denominator of absolute value at most \(N^a\).
* The two lists \(a_i>0\) and \(a_i v_i\) share a common positive denominator at most \(N^a\) with integer numerators of magnitude at most \(N^a\), after a common rescaling of both lists. Ordinary fixed-point values with \(a_i=1\) suffice. One may suppose the scaling is public, or normalize by the largest factor.
* For a common grid of step \(h\), the scale and origin can be absorbed into the effective query \(hq\) and a cancelling shift. The rational height condition applies **after** this absorption. The protocol exchanges integer indices, so the absolute origin plays no role. The grid and conversion to effective units are public for the read. The integer index \(j_i\) is the key in grid units. It is the span in **grid steps**, not the absolute magnitude, that matters. One can also use publicly known scalar query directions in a vector space, with a separate list (1) for each direction. Charge these separately.

Write \(U_\lambda\) for the bound in read \(\lambda\), with the sum below over the whole prefix. The final layer is unrestricted subject to its one-target communication cost \(C\) as in [interactive_depth.md](interactive_depth.md). With exact normalization and external monotone \(p\)-bit rounding in that layer one may take \(C=O(1+H_Dm_Dp\log^2(2N))\). Then
\[
                  C+(\log(2N))^{O_a(1)}
                         \sum_{\lambda}\sqrt{U_\lambda}
                          \ \ge\ \Omega(N).                       \tag{2}
\]
The constants and logarithmic exponent are **independent of depth**. If every layer satisfies (1), one may instead include all layers in the sum and take \(C=0\), since both parties then know the output. For \(U\le N\) this gives a square-root lower bound up to logarithms, including at logarithmic depth. More generally \(U\le N^{2-\gamma}\) gives exponent \(\gamma/2\) for \(0<\gamma\le2\). No spread bound occurs in (2), even when the ratio of the largest and smallest attention weights is exponential. This is a scalar or few-direction theorem. It does not establish the same conclusion for unrestricted vector score products, or for floors on each normalized weight.

The proof gives a worst-input simulation separately in each layer. In particular we do not union bound over hypothetical preceding tables, and there is no probability of bad data at an individual layer. The only simulation errors are from the communication protocol itself.

## 1. An integer polynomial cannot vanish to arbitrarily high order

Let \(P(X)\ne0\) have integer coefficients, degree at most \(U\), and sum of absolute coefficients at most \(N^{O_a(1)}\). If \((X-1)^m\mid P\), then
\[
                           m=O_a(\sqrt U\,\log^2(2N)).             \tag{3}
\]
For a prime \(p\) and primitive \(p\)-th root \(\zeta\), either \(P(\zeta)=0\), or
\[
 p^m\le\left|\prod_{\nu=1}^{p-1}P(\zeta^\nu)\right|
                    \le \|P\|_1^{p-1}.
\]
Indeed division by the monic power of \(X-1\) leaves an integer polynomial, its product over the roots is a nonzero integer in the second case, and \(\prod(1-\zeta^\nu)=p\). In the first case \(\Phi_p=1+\cdots+X^{p-1}\) divides \(P\), by irreducibility (apply Eisenstein after translating by one). Put \(\ell=\ln(2N)\). For primes up to \(X_0=\lceil C_a\sqrt U\,\ell\rceil\), the sum of \(p-1\) exceeds \(U\) for a large enough constant. To see this, the central binomial coefficient bound from [grid_depth.md, Section 1](grid_depth.md) gives at least \(cX_0/\log(2X_0)\) primes. Their increasing enumeration bounds the sum below by a constant times the square of this count. Since \(U\le N^a\), the claim follows by choosing \(C_a\) large. Some prime in the list therefore gives the nonzero product, proving (3).

## 2. Preparing a single read

Normalize the factors by their maximum so that \(N^{-O_a(1)}\le a_i\le1\), retaining a common polynomial denominator for both lists. Work with one sign of the query, reflecting the keys if necessary. Subtract the largest occupied key and take absolute query. Write \(j\) now for the nonnegative integer **distance** to that key and collect the coefficients in polynomials
\[
                Z(X)=\sum_{j=0}^U A_jX^j,\qquad
                T(X)=\sum_{j=0}^U B_jX^j,\qquad A_0>0,
\]
where \(A_j\) is the sum of the normalized factors at distance \(j\), and \(B_j\) the corresponding weighted value sum. Empty levels have both coefficients zero. Both lists have common polynomial denominator, polynomial height and polynomial total absolute mass. Define
\[
                y_0=T(1)/Z(1),\qquad y_\infty=T(0)/Z(0).
\]
Both are rational of polynomial height. The case \(q=0\) is immediate. Split nonzero absolute queries into \(O_a(\ell)\) dyadic intervals, writing \(|q|=Qt\), \(1\le t\le2\), with \(Q\) a power of two of polynomial height. The mean is \(f_Q(t)=T(e^{-Qt})/Z(e^{-Qt})\). We always have polynomial bounds on the absolute numerator and denominator on \(\Re t\ge0\), and an inverse-polynomial lower bound on the denominator for positive real \(t\).

Below, a polynomial in \(\ell\) has exponents and constants depending only on the height parameter \(a\). Write \(K=\lceil\sqrt U\rceil\). We use tolerance \(e^{-L}\), \(L=K\ell^{c_2}\), with \(c_2\) a sufficiently large fixed constant. The following input-independent determinant fact was proved in [rational_depth.md, Section 1](rational_depth.md). In each of eight subintervals of \([1,2]\), all rational pairs \((t,\theta)\) of the permitted polynomial heights with \(|f_Q(t)-\theta|\le e^{-L}\) lie on a nonzero \(P(t,y)\in\mathbb Z[t,y]\) of degree and logarithmic height polynomial in \(\ell\). The degree and height bounds use only a preliminary tolerance \(e^{-\ell^{O_a(1)}}\), independent of \(K\) and \(c_2\). At most one \(\theta\) qualifies for any given \(t\). Distinct nodes differ by at least \(N^{-O_a(1)}\).

For \(y_*\) equal to \(y_0\) or \(y_\infty\), consider just the pairs with \(\theta\ne y_*\). Remove any factors \(y-y_*\) from \(P\) and clear denominators, as in [grid_depth.md, Section 2](grid_depth.md). This costs only polynomial logarithmic height, and \(P(t,y_*)\) is now a nonzero polynomial. Define the entire function
\[
                 G(t)=Z(e^{-Qt})^d P(t,f_Q(t)),\qquad d=\deg_yP,    \tag{4}
\]
interpreting it after clearing the denominator. At every such node, \(|G(t)|\le\exp(-L+\ell^{O_a(1)})\) by the mean value theorem along the real \(y\) coordinate.

## 3. Small dyadic scales, including the mean at zero

When \(Q\le 1/K\), the exponent span is at most \(U/K\le K\). For \(\theta\ne y_0\), [grid_depth.md, Sections 1–2](grid_depth.md) applies to (4), giving at most \(K\ell^{O_a(1)}\) near pairs. Recall the reason. The value \(P(t,y_0)\not\equiv0\) gives a low nonzero jet at zero by the modular derivative test. The series \(G\) is bounded by \(\exp(K\ell^{O_a(1)})\) on \(|t|\le8\). Interpolating at sufficiently many near pairs would contradict that jet.

For the exceptional cut \(y_0\), form \(S(X)=T(X)-y_0 Z(X)\). If \(S\equiv0\), the mean is constant and this case is exact. Otherwise clear a common denominator of polynomial size. By (3) the multiplicity \(m\) at 1 is at most \(O_a(K\ell^2)\). Hence \(G_0(t)=S(e^{-Qt})\) has a nonzero derivative of order \(m\) at zero, of magnitude at least \(\exp(-O_a((m+1)\ell))\). Indeed its leading Taylor coefficient is the leading coefficient about 1 of \(S\) multiplied by \((-Q)^m\). The former is a nonzero rational with polynomial denominator. We again have \(\max_{|t|\le8}|G_0(t)|\le\exp(O_a(K+\ell))\).

For completeness, suppose \(u=\lceil K\ell^{c_1}\rceil\) distinct near nodes for this cut exist. On \(|z|\le1\) the interpolating polynomial for \(G_0\) there has modulus at most \(\exp(-L+O_a(\ell+u\ell))\) by the separation of nodes. The contour remainder on \(|w|=8\) is at most \(2\exp(O_a(K+\ell))2^{-u}\), since \(|z-t_i|/|w-t_i|\le3/6\). Taking \(c_1\) sufficiently large and then \(c_2>c_1+2\), Cauchy's derivative estimate contradicts the lower bound above, since \(\log(m!)=O_a(K\ell^3)\). This proves the same bound at \(y_0\), without a random multiplicity assumption.

## 4. Large dyadic scales, including cancellation of the highest keys

We use the following elementary interpolation estimate on the right half-plane. Let \(H\) be analytic and bounded there by \(\exp(\ell^{O_a(1)})\). If it has a real witness \(R\in[4,K\ell^{O_a(1)}]\) with \(|H(R)|\ge\exp(-\ell^{O_a(1)})\), then fewer than \(u=\lceil K\ell^{c_1}\rceil\) separated nodes in \([1,2]\) can have \(|H(t_i)|\le\exp(-L+\ell^{O_a(1)})\), for sufficiently large fixed exponents \(c_1,c_2\) in that order.

Indeed set \(b_i(z)=(z-t_i)/(z+t_i)\). These factors are bounded by one on the half-plane. The analytic interpolant
\[
              I(z)=\sum_i H(t_i)\prod_{j\ne i} b_j(z)/b_j(t_i)
\]
has supremum at most \(\exp(-L+\ell^{O_a(1)}+O_a(u\ell))\), since the nodes are separated by \(N^{-O_a(1)}\). By the Schwarz lemma after mapping the half-plane to the disk, a bounded function vanishing at \(t_i\) remains bounded by the same supremum after division by \(b_i\). Apply this successively to \(H-I\). At \(R\),
\[
     |H(R)|\le\|I\|_\infty+
            (\|H\|_\infty+\|I\|_\infty)\exp(-u/R),
\]
because \(|b_i(R)|\le e^{-1/R}\). This contradicts the witness for the stated choices.

Suppose \(Q>1/K\). For \(\theta\ne y_\infty\), take (4) with \(y_*=y_\infty\). Write \(G(t)=\sum_{j\ge0}p_j(t)e^{-Qjt}\). Each \(p_j\) has degree at most \(s=\deg_t P\), and the sum of all absolute coefficients over all \(j\) is \(\exp(\ell^{O_a(1)})\) or less, by expansion. The constant-frequency polynomial is
\[
                      p_0(t)=A_0^d P(t,y_\infty)\ne0.
\]
At integers where nonzero it has magnitude at least \(\exp(-\ell^{O_a(1)})\), since its coefficients share a denominator of that size in logarithmic units. Divide \(G(t)\) by \((1+t)^s\) to form \(H\). This is bounded as required, since \(|1+t|\ge\max(1,|t|)\) on the half-plane. Choose an integer \(R\) among \(s+1\) consecutive integers starting at \(\lceil K\ell^{c_0}\rceil\) with \(p_0(R)\ne0\). Then \(\log(1+R)=O_a(\ell)\), and the contribution from frequencies \(j\ge1\) to \(H(R)\) is at most \(\exp(\ell^{O_a(1)}-QR)\). For sufficiently large \(c_0\) this is less than half the constant term there. Thus the interpolation estimate applies. The order of choosing constants is the preliminary determinant bounds, \(c_0\), \(c_1\) and then \(c_2\).

**Exceptional cut.** For \(y_\infty\) use \(S(X)=T(X)-y_\infty Z(X)\). If zero the answer is constant. Otherwise take the smallest \(j_*\) with nonzero coefficient and form
\[
                    H(t)= e^{Qj_*t} S(e^{-Qt}).                         \tag{5}
\]
Its constant frequency has magnitude at least \(N^{-O_a(1)}\), and higher frequencies satisfy the same decay estimate. It too has at most \(K\ell^{O_a(1)}\) separated near-zero nodes, **when measured after this shift**. Using the unshifted mean's error here would be invalid. The sign in (5) remains the desired sign. The protocol must locate \(j_*\) and operate on the shifted sum.

## 5. Obtaining all comparisons with few communicated bits

Partition the rows between Alice and Bob. At the beginning of a layer each knows its own actual states. The following protocol learns the answers for **all** rational queries and cuts of the declared heights, a public polynomial-size list even if neither party knows the other's queries. There is no need to construct \(P\), determine its coefficients or identify its witness point.

1. Exchange extrema of the keys and the data for the common normalization. For a maximizing factor sent as a relative reference, use the publicly specified scale, or work with common-grid integer representatives. For example, when the scale is not public each side can normalize by one of its own positive factors, sending the ratio between the two references by rank if needed, as detailed below. After normalization, announce the two subtotals at zero and at the highest key, hence \(y_0,y_\infty\), in \(O_a(\ell)\) bits per direction and sign.
2. Run steps 2–5 separately for each sign of the query, measuring distances from the corresponding extreme and using its own \(y_\infty\). Test whether \(S\) is identically zero, and when needed locate its first nonzero index by binary search on zero prefixes. The coefficients split into sums of the two parties' rational coefficients. Equality of their vectors up to a sign on a prefix is a standard fingerprint test. For example, take inner products of fixed-length binary encodings with independent uniform binary strings over \(\mathbb F_2\), storing reduced rational entries in fixed fields with one canonical representation for zero. Equality is certain on equal vectors and a false equality has probability \(2^{-b}\) with \(b\) probes. Use \(b=O_a(\ell)\) and fresh probes. This step is polynomial in \(\ell\) in communication. If \(S\equiv0\), the entire read has constant mean.
3. For a dyadic interval approximate the numerator and denominator by degree \(O_a(L+\ell)\) polynomials in \(t\), to absolute error at most \(e^{-2L}N^{-10a-10}\) on \([1,2]\), increasing constants for the normalized range. For a coefficient at distance \(j\), discard the exponential if \(Qj>c_a(L+\ell)\), and otherwise use its Taylor polynomial at zero. The absolute Taylor remainder is bounded by \((2Qj)^{d'+1}/(d'+1)!\) for degree \(d'\), since all arguments are nonpositive real. For example take \(d'+1\ge4e c_a(L+\ell)\) with \(c_a\) sufficiently large. The polynomial coefficient lists split additively between the parties. For (5) apply the same rule at distances \(j-j_*\ge0\), omitting **all** indices below \(j_*\) on both sides. Their aggregate coefficients vanish. Thus the approximation does not amplify artificial cancellation errors.
4. All comparisons of the approximate signed sums with two public error endpoints are linear tests of \(O_a(L+\ell)\) additive statistics and a constant. Use [interactive_depth.md, Section 1](interactive_depth.md) to learn their signs with \(O_a((L+\ell)\ell^{O(1)})\) bits. This is the point-location theorem of [Hopkins, Kane, Lovett and Mahajan, randomized linear decision trees for point location](https://arxiv.org/pdf/2004.11380#page=4) with rank comparisons on the possible subtotals. In detail one may take endpoints \(\pm e^{-3L/2}\), since the approximation error in each signed sum is smaller for large \(N\). For the ordinary signed sums, a flagged pair then satisfies \(|f_Q(t)-\theta|\le e^{-L}\) by the lower bound on \(Z\). For (5), a flag implies \(|H(t)|\le e^{-L}\). The large-scale ordinary comparisons exclude \(y_\infty\). Sections 3 and 4 therefore bound the number of flagged pairs by \(K\ell^{O_a(1)}\) per interval. Query zero is already resolved.
5. Resolve each flagged pair by one exact ternary comparison between the two signed subtotals, up to the stated communication error. All subtotals, even with real internal computations, can be ranked in the union of both parties' possible ranges. On the disjointness encoding below each side's input has \(n\le N\) bits. At a forced transcript fix the public coins used so far and define a deterministic default for any impossible local continuation, even on private strings inconsistent with the transcript. Over **all** strings there are at most \(2^n\) possible values on each side. Greater-than on these \(O(N)\)-bit ranks costs \(O_a(\ell^2)\) bits with inverse-polynomial error by binary search with fresh binary prefix fingerprints. Equality is included. If a purported transcript exceeds any stated cap, abort.

For clarity about the optional common rescaling in step 1, let the two locally selected positive reference factors be \(a_A,a_B\). When both parties have rows, \(a_A/a_B\) is rational of polynomial height by the input hypothesis, whether or not either reference has a short absolute representation. Binary search the ordered polynomial-size rational list for this ratio by comparing \(a_A\) with \(c a_B\) for positive public rational \(c\), using the same rank comparison protocol. Normalize all terms by the larger of the two local maxima. The resulting lists have a common denominator at most \(N^a\) and polynomial numerators. Each side can now compute short rational sums. The case of an empty party is immediate. In the reduction of Section 6, the public target row provides a simpler deterministic reference. Its state is known on both sides. Each party can send the ratio of its maximum positive factor to the target factor as a reduced rational of polynomial height. This identifies the normalizing maximum in the same units.

All costs per read are \(K\ell^{O_a(1)}\). After recovering these comparisons, each party performs its own arbitrary local updates and proceeds to the next layer. There is no dependence on prior layer description lengths in this bound. A union over polynomially many comparisons is enough. In proving (2) one may assume that there are fewer than \(N\) charged reads, since otherwise the conclusion is immediate. Take all protocol failure probabilities sufficiently small inverse polynomials, with fresh random bits even on adaptive paths, for a total communication error at most \(1/100\).

## 6. Reduction

Use a length-\(N\) non-disjointness encoding with \(n=\lfloor N/4\rfloor\). For example, take \(L=\lfloor N^4/100\rfloor\), offsets \(a_i=i,\ b_i=3n-i\) for \(0\le i<3n\), and offset sum \(3n\). Use the \(4L\) and \(12L\) tags of [opposite.md, Section 2](opposite.md). The first \(n\) pairs supply the one-bit alternatives, Alice's zero-bit alternatives use indices in \([n,2n)\) and Bob's in \([2n,3n)\). Include the target \(-16L-3n\bmod N^4\) and pad with distinct symbols in \(30L+[0,N)\). The padding cannot match the designated target with either an ordinary symbol, another pad, or the target, by the tag sizes. All rows are distinct. Alice takes the target and padding. The designated answer is precisely non-disjointness.

Use public network coins. After the prefix Alice can announce the required target state if it has a short description. More generally the protocol of Section 5 makes **all** read answers at every query and cut public. The target starts at a public state, hence both parties know its full trajectory by induction, with no charge for announcing a state. Simulate the final layer at cost \(C\). The total success probability exceeds \(3/5\) on every input even after the simulation errors. Randomized communication for non-disjointness is \(\Omega(N)\), giving (2).

This conclusion concerns the numerical model in (1). The rational cuts allow equality and the argument has no margin or stability hypothesis. Neither a word-cardinality bound alone nor a floor on each normalized weight implies (1).
