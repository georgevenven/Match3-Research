# Arbitrary scalar key grids and unbounded spread with a common cut list

This argument treats very large score spreads and very fine integer grids **at the same time**. The new restriction is on the number of distinct cuts shared by a scalar read. The number of layers need not be fixed. We use public finite enumeration, with no efficiency claim about local computation.

## Theorem

Use the numerical assumptions and either version of the last layer in [uniform_grid.md](uniform_grid.md). In each scalar read \(\lambda\) there is a public list of at most \(J_\lambda\) rational thresholds of polynomial height, with the receiver free to choose and use any of their ternary comparisons. Lists may vary by layer, head, coordinate and public coins. Assume \(J_\lambda\ge1\). For \(M=N^4\), even on distinct inputs, success probability at least \(2/3\) at one designated row on every input requires
\[
                 C+N^{6/7}\log^{O_a(1)}(2N)\sum_\lambda J_\lambda
                      \ \ge\ \Omega(N).                            \tag{1}
\]
In particular this gives an exponent of \(1/7\) up to logarithms on the total number of reads for polylogarithmically many common cuts. The grid span may be \(N^a\) for any fixed \(a\), the spread may be polynomially large, and the derivative and precision constants do not grow with depth. The proof uses common arithmetic bounds on **individual coefficients**. There is no lower bound on a nonzero signed sum.

## 1. Single-cut communication problem

Use the public candidate lists in [residue_span.md, Section 2](residue_span.md). For each read the support, including all possible candidates consistent with the public tables, has at most \(2N\) distinct key indices. The extrema and normalizing data cost \(O_a(\ell)\) bits using the public target as a reference as in [uniform_grid.md, Section 5](uniform_grid.md). After normalizing by the largest factor, subtracting the cut and collecting equal keys, each party knows its partial coefficients. They have polynomial-size rational numerators and a common polynomial denominator, since the cut is shared. Each side announces a common denominator for its own active terms (their reduced denominators' least common multiple suffices), and use the product of the two denominators. Multiply through by it. All partial coefficients and their sums are now integers of magnitude at most \(N^A\) for a fixed \(A\) depending only on \(a\). There is no information requirement about the source of a given integer.

Handle \(q=0\) directly. For each sign and dyadic scale \(Q\) write \(t=|q|/Q\in[1,2]\). After reflecting if necessary and subtracting the extreme key the comparisons are signs of
\[
                   F(t)=\sum_{i=1}^s c_i e^{-\lambda_i t},
             \qquad 0\le\lambda_1<\cdots<\lambda_s,\quad
                         \lambda_i=Q j_i.                           \tag{2}
\]
Here \(s\le2N\), \(j_i\) are public distinct integers of polynomial size, and \(Q\) is a power of two of polynomial height. The list of candidate queries for the layer is public and has at most \(2N\) entries. Distinct \(t\)'s differ by at least \(N^{-O_a(1)}\). We process the distinct ones. A bound \(2N\) on the list is useful here, unlike the polynomial-size universal list of [uniform_grid.md](uniform_grid.md).

Set
\[
 \ell=\ln(2N),\quad h=\lceil N^{4/7}\rceil,\quad
 K=\lceil N^{5/7}\rceil,\quad B=h\ell^4,\quad
 u=\lceil K\ell^2\rceil,\quad L=K\ell^5 .
\]
All estimates are for sufficiently large \(N\). Thus \(B=o(K)\). Exact real comparisons, floors in the protocol and finite exhaustive searches are interpreted in the usual communication model with arbitrary local functions. We distinguish the actual grid flooring of the network from the analytic estimates used to learn its exact decisions.

## 2. A window of integer moments

Here is the analytic step. Let \(G(z)=\sum_i d_i e^{-\mu_i z}\), with \(0\le\mu_i\le N^{O_a(1)}\), at most \(2N\) terms and integer \(|d_i|\le2N^A\). Assume
\[
              |G(t_j)|\le 2e^{-L}
                 \quad\text{at }u\text{ distinct permitted nodes}.    \tag{3}
\]
Use the interpolation factors \(b_j(z)=(z-t_j)/(z+t_j)\) of [uniform_grid.md, Section 4](uniform_grid.md). On \(\Re z>0\) the interpolant for these values has supremum at most \(2e^{-L+O_a(u\ell)}\). The difference from \(G\) has modulus at most \(N^{O_a(1)}\prod_j |b_j(z)|\) by successive applications of Schwarz's lemma. The identity
\[
                    |b_j(z)|^2=1-\frac{4t_j\Re z}{|z+t_j|^2}
\]
shows that for \(0<\gamma\le1/2\), \(|\Im z|\le2\) and \(\gamma/2\le\Re z\le2\gamma\),
\[
                   |G(z)|\le e^{-L/2}+N^{O_a(1)}e^{-c u\gamma}
\]
with an absolute \(c>0\).

Suppose also that \(\mu_i=Q(j_i-j_{\rm ref})\), with \(j_{\rm ref}\) an integer of polynomial magnitude and \(Q\) as in (2). Let \(b\) be any number in \([K,3K]\), and suppose \(d_i=0\) for every term within distance \(B\) of \(b\). We claim
\[
              \sum_{\mu_i<b} d_i j_i^l=0
                            \quad (0\le l<h).                      \tag{4}
\]
To prove this take \(G_l=(j_{\rm ref}-Q^{-1}\partial_z)^lG\), which multiplies coefficients by \(j_i^l\). Put \(A_0=h\ell^3\) and \(\gamma=A_0/(100K)\). On the segment \(z=\gamma+i y,\ |y|\le1\), Cauchy's formula on disks of radius \(\gamma/2\) gives
\[
                 |G_l(z)|\le e^{O_a(h\ell)}(e^{-L/2}+e^{-cu\gamma}).
\]
Every omitted polynomial factor is absorbed since \(\log(1/\gamma)=O_a(\ell)\). On the remaining vertical line use \(|G_l(z)|\le e^{O_a(h\ell)}\).

Consider
\[
                 I_l=\frac1{2\pi i}\int_{\gamma-i\infty}^{\gamma+i\infty}
                      e^{bz+A_0z^2}G_l(z)\,\frac{dz}{z}.
\]
On the central segment, \(b\gamma+A_0\gamma^2\le A_0/3\) and \(u\gamma\ge A_0\ell^2/100\). The preceding derivative bound makes this integral \(o(1)\), including \(1/\gamma\). Off the segment the Gaussian factor contributes \(e^{-A_0y^2}\), again giving \(o(1)\). These bounds are uniform in \(l<h\).

For a single mode the multiplier at \(x=b-\mu_i\) is
\[
             \frac1{2\pi i}\int_{\gamma-i\infty}^{\gamma+i\infty}
               e^{xz+A_0z^2}\frac{dz}{z}
               =\int_{-\infty}^{x}\frac{e^{-w^2/(4A_0)}}{\sqrt{4\pi A_0}}\,dw .
\]
Indeed differentiate in \(x\), use the real Gaussian Fourier integral, and use the limit zero as \(x\to-\infty\) on the original fixed line. The integral is absolutely convergent. The deviation from the step function at \(|x|\ge B\) is at most \(e^{-B^2/(4A_0)}\). Since \(B^2/A_0=h\ell^5\), the total error with the moment coefficients \(d_i j_i^l\) is \(o(1)\). Thus the integer sum in (4) is \(o(1)\). It is exactly zero. No gap is needed in the original frequency list. The protocol will publicly reveal a thin band so that **differences** vanish there.

## 3. Recovering a block from common near comparisons

At a stage of the protocol the parties know all \(c_i\) strictly before a suffix of (2). If the suffix has fewer than \(h\) terms they exchange these remaining coefficients and finish. Otherwise let \(H\) be the frequency of its \(h\)-th term. The magnitude used for the next ambiguity test is relative to \(e^{-Ht}\). In the interval \(H+[K,2K]\) choose deterministically a cutoff \(b'\) for which the number of suffix indices in the band \([b'-B,b'+B]\) is at most
\[
            \frac{2B}{K}\,
              \#\{i\text{ in suffix}:\lambda_i\in H+[K-B,2K+B]\}.
                                                                    \tag{5}
\]
Averaging a uniform cutoff proves existence, and a rational one can be chosen off the finitely many boundary events. Exchange the two partial coefficients at each index of the band. The block to be recovered runs from the start of the suffix through \(b'+B\), including the announced band. It contains at least \(h\) terms.

Consider two possible completions consistent with the prefix and band whose scaled sums satisfy \(|e^{Ht}F(t)|\le e^{-L}\) at \(u\) or more **common** query nodes. Take their difference \(d_i\). Then
\[
             S(t)=\sum_{i\text{ in suffix}} d_i e^{(H-\lambda_i)t}
                    \quad\text{satisfies}\quad |S(t)|\le2e^{-L}
\]
at those nodes. There are at most \(h-1\) positive exponents.

First, every \(d_i\) with \(H-\lambda_i>B\) is zero. Fix such an \(i\). Interpolate \(S\) by the polynomial \(E\) of degree \(<u\) at any \(u\) common nodes. Its coefficient norm is at most \(e^{-L+O_a(u\ell)}\). Apply the operator
\[
                   \prod_{j:\lambda_j<H,\ j\ne i}
                     (\partial_t-(H-\lambda_j))
\]
over the suffix only. At some point of \([1,2]\) the images of \(S\) and \(E\) agree. This follows successively from Rolle's theorem after multiplying by the appropriate nonvanishing exponential, since the initial difference has \(u\) zeros. The image of \(E\) has magnitude below one there. The nonpositive exponent terms in the image of \(S\) total at most \(e^{O_a(h\ell)}\). The \(i\)-th term, if present, has magnitude at least \(e^{B-O_a(h\ell)}\) since \(|d_i|\ge1\) and each key gap is at least \(N^{-O_a(1)}\). This is impossible.

Let \(\lambda_{\rm ref}\) be the first suffix frequency at least \(H-B\), so \(\lambda_{\rm ref}\le H\). Delete the proved zero terms and multiply \(S(t)\) by \(e^{-(H-\lambda_{\rm ref})t}\). Section 2 now applies to nonnegative frequencies \(\mu_i=\lambda_i-\lambda_{\rm ref}\) with cutoff \(b=b'-\lambda_{\rm ref}\in[K,3K]\). The difference vanishes on the announced band. Therefore the first \(h\) integer moments of the block difference vanish. This is also true with the deleted terms restored.

Form the public residue matrix of [residue_span.md, Section 1](residue_span.md) for the block's \(s_b\) indices, using primes at most \(h/\ell^2\) in place of \(M_0/\ell^2\). The same cyclotomic and Gram argument gives
\[
             d_{\rm block}\in\ker A,\qquad
             \dim\ker A\le O_a(s_b^2\ell^8/h^2).                    \tag{6}
\]
Before deciding whether to recover the block, exchange the parties' coefficients on a fixed set of determining coordinates for this kernel. Thus any two completions consistent with all announcements and having \(u\) common near comparisons agree on the entire block.

## 4. Finding out whether the block can be recovered

We need a low-communication way to use Section 3 without performing all comparisons at every stage. Let \(p\le2N\) be the number of distinct nodes. Put
\[
                      v=\lceil4\sqrt{2Nu}\rceil .
\]
If \(v>p\) the parties can simply compute the exact signs individually and stop. Otherwise, both enumerate all integer completions of the public suffix within the coefficient bounds and satisfying the announcements on **sums** of the two parties' coefficients. Realizability as actual inputs need not be tested. Keep the completions for which \(|e^{Ht}F(t)|\le e^{-L}\) at at least \(v\) of the \(p\) nodes. Form the list of distinct block vectors among the kept completions. This is a public list depending only on the messages so far. The cost model permits finite enumerations of this size.

The list contains at most \(2p/v\) vectors. In fact take one completion per distinct block and \(v\) of its near nodes. Different sets have intersection \(<u\) by Section 3. If there are \(s'\) sets, Cauchy–Schwarz gives
\[
                     (s'v)^2/p\le s'v+s'(s'-1)u.
\]
Use \(v^2\ge 2pu\) to get the claim. Test whether the actual block equals any listed vector by public equality fingerprints. For each candidate, Alice's integer partial vector must equal the candidate minus Bob's partial vector. Use fixed-length encodings, independent binary masks and \(O_a(\ell)\) bits per candidate. A false match has arbitrarily small inverse-polynomial probability. If a candidate matches, its block is publicly known. Remove that block and repeat, always using the full known prefix when defining the next scaled comparison. If the actual block matches a candidate with a different suffix, this still recovers exactly the desired block.

If none matches, the true scaled sum has fewer than \(v\) near nodes. This happens at most **once** since the protocol then finishes the entire read on this interval. The known prefix is a public offset, even when enormous. Retain the at most \(h-1\) positive exponent terms in the suffix as individual additive statistics. Approximate its nonpositive exponent part on \([1,2]\) by Taylor truncation after dropping frequencies farther than \(O_a(L+\ell)\) below the anchor, with absolute error at most \(e^{-L}/8\) as in [uniform_grid.md, Section 5](uniform_grid.md). This costs \(O_a(h+L+\ell)\) additive statistics. Use point location on the resulting affine forms and their two shifts by \(\pm e^{-L}/2\), which leaves fewer than \(v\) ambiguous nodes. Resolve these by individual ternary comparisons. The prefix is evaluated exactly and is never approximated or sent as a real. A zero or equality is treated as ambiguous when necessary. The protocol always gives the exact signs on its error-free paths.

## 5. Accounting

There are \(O(N/h)\) blocks, including at most one that is tested but not recovered. The intervals counted on the right of (5) have overlap at most two. In fact the next anchor exceeds \(b'+B\ge H+K+B\), so every other interval is disjoint. The total number of band coefficients exchanged is \(O(NB/K)\). The recovered or tested blocks are disjoint, so (6) charges \(O_a(N^2\ell^8/h^2)\) coefficient coordinates in total. The list tests cost \(O_a((N/h)(N/v)\ell)\) bits. The single terminal point-location and repair step costs \((L+h+v)\ell^{O_a(1)}\) bits. The resulting bit cost, suppressing polynomial logarithmic factors, is
\[
                O\left(Nh/K+N^2/h^2+N^2/(hv)+L+h+v\right)
                             =\widetilde O_a(N^{6/7}).
\]
This procedure is applied independently to each common cut, sign and dyadic interval. Abort on any prescribed budget overflow. On an error-free path every bound holds for the realized candidate states. The number of invocations is polynomial whenever (1) is nontrivial. Fresh public randomness and inverse-polynomial error per test thus give total failure at most \(1/100\) for the prefix, even for adaptive tests. The public candidate induction and the distinct-input non-disjointness reduction of [residue_span.md](residue_span.md) and [uniform_grid.md](uniform_grid.md) prove (1).

The principal limitation of this argument is that the same signed coefficient list must serve all the nodes of (2). Changing the threshold with the receiver changes that list. Performing the whole protocol separately for many different cuts may cost more than the desired bound.
