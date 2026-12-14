# A lower bound when later layers use few sources

Here the entire first layer can read the whole, changing input. Its \(N\) output states can depend on **all** the queries. This removes the data-only memory restriction of the [two-probe proof](probes.md). The trade is a condition on how later attention layers use their sources.

Use the length-\(N\), \(M=N^4\) Boolean task, or one valid witness per positive target plus a correct indication of absence. Require all outputs to be correct with probability at least \(2/3\) for every input. Local maps may be arbitrary, with positional information if desired. For the first layer put
\[
 C=\begin{cases}
 Hmp &\text{monotone \(p\)-bit rounding of each exact normalized head coordinate},\\
 H(m+1)(p+\lceil\log_2(2N)\rceil) &\text{internal grid with bounded ticks}.
 \end{cases}
\]
The word conditions are those in [the communication proof](direct-product.md). \(H,m,p\ge1\) bound heads, coordinates and bits. A requested first-layer row can be reconstructed with \(O(C+\log N)\) real comparisons. Disclose its input symbol in \(O(\log N)\) bits, and then split the attention sums between the parties, using one comparison per threshold bit for the real mean. The whole rounded state, including any local postprocessing, is now known to both parties.

For layer \(a=2,\ldots,D\), let a receiving row use its own previous state and at most \(B_a\) other source rows in total. A source's being active must be decidable from the two previous states, their public indices and the public tape. Given the active sources and the receiver, its whole output can be an arbitrary function, including an arbitrary rule for empty sets. The identities and number of sources can depend on the whole input. The cap must hold on actual computations, including unsuccessful random tapes. For the norm proof it need only hold on the hard inputs below. Set
\[
 K=\prod_{a=2}^D(1+B_a).
\]
Zero-source layers can be folded into local maps. One can also use \(K\) as a bound for the number of leaves of a full expansion with the indicated layerwise caps.

**Bounds.** Write \(J=H(m+1)(p+\lceil\log_2(2N)\rceil)\) under either convention.

1. If each receiver's source count is recoverable from its own previous state and public data, then
   \[
      K(C+\log(2N))=\Omega(N).
   \]
2. If even the number of active sources is unknown and their absence can affect the answer, then
   \[
      KJ=\Omega(\sqrt N).
   \]

3. With **deterministic exact** answers, or zero error for every input, the second bound strengthens to
   \[
      KJ=\Omega(N)
   \]
   even for unknown counts.

For instance, if each later head uses at most \(b\ge1\) other sources, set \(B_a=Hb\). With independently known counts **per head**, the first proof can use separate lists of that size, even when the number of distinct sources in their union is unknown. For fixed \(D\), \(b=O(1)\), \(W=mpHD\), the exponents for \(W\) are at least \(1/D\) and \(1/(2D)\) respectively, up to logarithms. Thus two layers with constant size lists per head have the square-root bound in the deterministic exact case, even with unknown counts and an unrestricted first pass. The same exponent holds with bounded error for certified list sizes. With unknown sizes and a constant total number of active sources, two layers also have the square-root bound up to logarithms. No such cap is assumed of ordinary softmax.

The [binary disjointness argument](checkerboard.md) gives \(K^3(J+\ell)\ell^3=\Omega(N)\), with \(\ell=\log_2(2N)\), for unknown counts even with bounded error. With no prefix this uses only distinct inputs. A different [proof using several hidden pairs](planted_xor.md) covers a larger alphabet of matching partners. In particular polylogarithmic \(K\) forces \(mpHD=\widetilde\Omega(N)\). The second bound above is useful when \(K\) is larger.

## Reading the condition in the actual arithmetic

In `FullHead.head` the unnormalized mass \(e_{ij}=q_R(\exp(s_{ij}))\) is a function of the two states. Its being positive is a valid pair test. The union of the positive supports over later heads is sufficient, since omitted zero masses affect neither denominator nor numerator. Another application is a masked operation with a pairwise key test, if deletion of every nonmatching key leaves the actual next state unchanged. In that application the proof concerns the promised equality of states after deletion, including empty cases.

For ordinary exact softmax every exponential is positive. A short list of the *largest* weights, or of the nonzero probabilities **after** normalization, does not satisfy the condition just by being short. Identifying either list can require information from every other key. Also, a repeated symbol can have many physical copies. The theorem counts the actual rows needed by the update.

## Known counts

Use the \(t\)-target disjointness instances in [the direct-product proof](direct-product.md), with \(t\) a sufficiently large absolute constant. For each target guess the entire dependency tree, listing the active indices in increasing order and using unused slots in the tree only with canonical padding. The tree includes the receiver as a child at every step. There are at most \(2K\) nodes per tree after folding layers with \(B_a=0\). Guessing costs \(O(tK\log(2N))\) bits. Reconstruct the requested first-layer leaves by comparisons and work upwards. At each node check the promised count, every pair predicate, and the indices. Use each row only in its prescribed role. With separate per-head counts use sorted lists per head and keep repeated indices in different lists.

For every input and fixed coins exactly one guess passes. The induction starts from the real first-layer states. At the next level a sorted list of the right length containing only active sources is the actual list. Thus the recomputed state is exact, allowing the induction to continue. The resulting sum over guesses is a family of trees with total weight at most one on every input. The [comparison direct product](gt-product.md) with \(r=\lfloor(N-t)/(2t)\rfloor\) and \(2^{-\alpha t}<2/3\) gives the first bound. Guessing a list without checking its completeness would be unsound.

## Unknown counts

Use a signed expansion so that all incomplete lists cancel. Suppose a receiving row has actual active set \(A\). For any function \(f\) of that update, with the receiver state understood, write \(f(T)\) for its value on the hypothetical list \(T\). Extend to unused cases arbitrarily within the original range. Then
\[
 f(A)=\sum_{\substack{S\subseteq[N]\\|S|\le B_a}}
       \mathbf1[S\subseteq A]\sum_{T\subseteq S}(-1)^{|S|-|T|} f(T).
\]
For fixed \(T\subseteq A\) its coefficient is \((1-1)^{|A\setminus T|}\). Testing \(S\subseteq A\) needs just the receiver and the rows of \(S\).

More generally, start with any function in \([-1,1]\) of \(v\) specified output rows of this layer. Apply this identity in each of the \(v\) list variables. Each resulting term has absolute value at most one, depends on at most \(v(1+B_a)\) previous states, and the term count is at most \((1+2N)^{vB_a}\). This holds also for a joint function that is far from multilinear. Induct backwards from one target bit written as a sign. With \(v=1\) at the top and \(v\gets v(1+B_a)\), the sum of the exponents \(vB_a\) telescopes to \(K-1\). We have a signed sum of at most \((1+2N)^{K-1}\) bounded functions of at most \(K\) first-layer rows.

### A norm bound for comparison transcripts

For a finite matrix define \(\gamma_2(A)\) to be the least product of the maximum row and column vector lengths in a representation \(A_{xy}=\langle u_x,v_y\rangle\). For sums use direct sums after balancing the two maxima. For pointwise products use tensor products. These give subadditivity and submultiplicativity respectively.

On the one-target instance Alice and Bob have at most \(N\) bits each. Each comparison is a comparison of ranks of length at most \(N+2\) bits over the union of the two finite ranges, including ties. Its indicator is the disjoint sum of equality and first-difference events. At a specified first difference, match the prefixes by one-hot vectors and impose the two required bits locally, giving norm at most one. Hence either branch indicator has norm \(O(N)\). At any fixed comparison-tree path the functions asked along it are fixed. Multiply the indicators and sum over all leaves with their bounded labels. A tree of depth \(h\) has norm at most \((O(N))^h\). A transmitted-bit tree gives \(2^h\) since each path then gives just a rectangle. The same bounds survive averaging over random tapes.

For the grid protocol the depth \(O(K(C+\log(2N)))\) is in ordinary bits. For real comparisons we can improve on the generic tree estimate. Partition according to the \(K\) requested input symbols, costing at most \(N^{4K}\) rectangles. With their queries fixed, each **individual** possible rounded coordinate corresponds to an interval, whose indicator is a difference of two comparisons of norm at most \(O(N)\). Empty and unbounded intervals pose no problem. For \(v\le KHm\) coordinates, sum over at most \(2^{pv}\) output tuples. Each summand is a product of \(v\) such indicators times a bounded label. Its norm is at most \((O(N))^v\). Including the number of expansion terms now gives, in both cases,
\[
 \log_2\gamma_2(E[\mathrm{output\ sign}])\le O(KJ).
\]

### Exact outputs

On the one-block disjointness input of length \(r=\lfloor(N-1)/2\rfloor\), the zero-one matrix of **negative** answers is exactly
\[
 B^{\otimes r},\qquad B=\begin{pmatrix}1&1\\1&0\end{pmatrix}.
\]
For any square matrix \(A\) of side \(d\), its nuclear norm satisfies \(\|A\|_*\le d\,\gamma_2(A)\) by factoring and applying Frobenius Cauchy–Schwarz. The two singular values of \(B\) sum to \(\sqrt5\), and singular values multiply under tensor product. Thus the norm of the negative-answer matrix is at least \((\sqrt5/2)^r\) in \(\gamma_2\). The expansion works for zero-one labels just as for signs. Taking logarithms proves the exact bound. On a finite input set a solver with probability one of correctness on every input can also be fixed to a single good tape.

### Bounded error

Here is a self-contained specialization of [Sherstov's pattern matrix method](https://arxiv.org/abs/0906.4291). Use the single public target of the encoding with \(r=\lfloor(N-1)/2\rfloor\) and \(u=\lfloor r/4\rfloor\). Divide the input bits into \(u\) blocks of four, using zeros on any remainder. Per block Alice chooses two bits \(x_0,x_1\) and supplies the four bits \(x_i\mathbin{\mathrm{xor}}w\) indexed by \(i,w\in\{0,1\}\). Bob puts a single one at \((i,w)\). The target computes OR of \(u\) such selected bits. Write \(F\) for OR in sign convention.

The uniform approximation of \(F\) to error \(1/2\) needs degree \(\Omega(\sqrt u)\). Indeed symmetrize a polynomial by averaging over inputs of weight \(j\). Each multilinear monomial of degree \(d\) becomes \(\binom jd/\binom ud\). The resulting polynomial \(p\) has \(|p(j)|\le3/2\) on the integers in \([0,u]\) and \(|p(1)-p(0)|\ge1\). If its degree is \(d\), the classical Markov inequality for polynomials gives
\[
 1\le\|p'\|_\infty\le (2d^2/u)\|p\|_\infty,\qquad
 \|p\|_\infty\le3/2+\tfrac12\|p'\|_\infty .
\]
This forces \(d^2\ge u/4\). By finite-dimensional norm duality, there is a function \(\psi\) with uniform \(E|\psi|=1\), \(E[F\psi]>1/2\), and zero Fourier coefficients below degree \(d_0=\lfloor\sqrt u/2\rfloor\). This follows by separating \(F\) from the sum of the low-degree subspace and the closed sup-norm ball of radius \(1/2\).

Lift \(\psi\) to the \(4^u\)-by-\(4^u\) input matrix \(\Psi\). One coordinate contributes either the all-ones matrix \(J\), or \(G_{x,(i,w)}=(-1)^{x_i\ \mathrm{xor}\ w}\). Both \(J^\top G\) and \(JG^\top\) vanish, and \(\|J\|=4,\ \|G\|=2\sqrt2\) in operator norm. Distinct Fourier terms therefore have orthogonal row and column spaces. Since every Fourier coefficient has absolute value at most one,
\[
 \|\Psi\|\le 4^u 2^{-d_0/2}.
\]
For the expected output sign matrix \(A\), worst-case error at most \(1/3\) gives entrywise distance at most \(2/3\) from the correct sign. To use the \(1/2\)-error dual above, first reduce the error to at most \(1/9\) by taking a majority of a constant number of independent runs. Their majority is a bounded function of a constant number of output rows, so the expansion and its cost change only by an absolute factor. The amplified matrix \(A'\) satisfies
\[
 4^{-2u}\langle A',\Psi\rangle\ge1/2-2/9,\qquad
 |\langle A',\Psi\rangle|\le4^u\gamma_2(A')\|\Psi\|.
\]
The second inequality follows by factoring and applying Frobenius Cauchy–Schwarz. Hence \(\log_2\gamma_2(A')=\Omega(\sqrt N)\), proving the second bound.

The hard family uses exactly \(N\) distinct residues, requires no padding beyond the encoded input rows, and never needs a repeated index in a match. The argument proves a restriction on sparse dependencies. It leaves open whether a standard unrestricted computation can avoid them at low total cost.

## Exact choice from the first occupied tier

There is an extension where the decision to select a source can depend on **all** the other states. For each head partition candidates by a test on the receiver and one source into \(L\) ordered tiers or no tier. The output may use every item in the first occupied tier, with a default if all are empty. Assume only that this winning tier has size at most \(B\) on actual inputs and tapes. There is no limit on later occupancies. For example, a maximum with gap \(\Delta>0\) above the runner-up and all scores in a known interval of length \(A\) uses \(B=1\), \(L\le 1+\lceil 2A/\Delta\rceil\). The scores may be computed from the learned states. An unbounded range with a vanishing gap gives no useful conclusion here.

The unknown-count bounds, including (8) of [the binary argument](checkerboard.md) with an empty prefix, hold with
\[
             K=\prod_{a=2}^D\left(1+\sum_h L_{ah}B_{ah}\right).
\]
In particular for deterministic exact answers \(KJ=\Omega(N)\). The sum of tier bounds charges every head. These results include updates that sort or further select among the winners. If normalized means followed by a decoder agree exactly with this selection on all reachable states, the same computation qualifies. Merely selecting an important part of the mass does not imply this agreement.

To see this, denote the actual tier sets by \(A_l\) with sizes \(c_l\), and put
\(E(c)=\sum_{v=0}^B(-1)^v\binom cv\).
This is one at zero, zero on integers \(1,\ldots,B\), and may be arbitrarily large elsewhere. For a bounded function of one selected list let \(M_l\) be the unknown-count expansion above on \(A_l\), **with value zero specified for the empty list**. Use
\[
       \sum_{l=1}^L\left(\prod_{q<l}E(c_q)\right)M_l
                      +f_{\emptyset}\prod_{q=1}^L E(c_q).
\]
Before the first occupied tier all \(M_l\) vanish. That tier gives its exact value and its \(E\) kills every subsequent summand. All-empty inputs give the default. Expand each binomial into subset tests. A term inspects at most \(LB\) sources and the receiver. For \(L,B\ge1\) there are at most \((L+1)(1+2N)^{LB}\le(2+4N)^{LB}\) terms. Empty heads can be omitted. Treat other list arguments as parameters and repeat this identity, one head and row at a time, **before** moving down to the previous layer. This gives the same telescoping bound with base \(2+4N\). All uses of the occupancy promise are on actual computations. The intermediate hypothetical lists are only arguments of bounded functions. A genuinely dense approximate version with changing normalizers is in [normalization.md](normalization.md).
