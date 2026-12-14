# Many small differences in a scalar or polynomial attention read

The determinant of a derivative matrix with \(O(h)\) columns can carry \(O(h^2)\) bits of conditioning loss. Recovering every single unknown count from the matrix pays that loss in full. Here the target is less demanding. If an event permits a large family of count vectors, then **many independent differences** of vectors in that family must all be nearly invisible to the matrix. In a determinant bound each such difference contributes its own small factor. This divides the required precision exponent by order \(h\).

## The result

Consider bidirectional position-free Boolean Match3 on exactly \(N\) rows modulo \(N^4\), including repetitions, with index reuse allowed or prohibited. Assume success with probability at least \(2/3\) at a designated row on every input. Allow arbitrary internal local state, local updates, local retention and input-independent random tapes preserving equal states on identical symbols. Write \(\ell=\log(2N)\), \(D\ge2\) for the fixed depth and \(r\ge1\) for a bound on the number of scalar reads in each of the first \(D-1\) layers. Use the last-layer cost \(C\) of [interactive_depth.md](interactive_depth.md), which allows a general multidimensional last layer. For external monotone per-coordinate \(p\)-bit rounding of each exact head the one-target cost can be taken to be \(O(1+Hmp\ell^2)\).

Each prefix read has a receiver parameter \(x\), and returns any local function of the ternary comparisons with a list of cuts of the mean
\[
        \frac{\sum_i m_i w_i v_i \exp(p_i(x))}
             {\sum_i m_i w_i \exp(p_i(x))}.                    \tag{1}
\]
Here \(i\) runs over occupied symbols of multiplicities \(m_i\). The polynomial \(p_i\), positive factor \(w_i\) and value \(v_i\) depend on the sender state. A common receiver-only shift of the scores has no effect. Assume for some fixed \(a\ge1\) the following on all inputs and tapes.

* Parameters and cuts are rational of height at most \(N^a\), meaning the maximum of the absolute numerator and the positive denominator in lowest terms. The polynomial degrees and the **logarithmic** heights of their rational coefficients are at most \(\ell^a\).
* The factors \(w_i\) have ratio at most \(N^a\), and \(|v_i|\le N^a\). For any rational cut \(\theta\) of the allowed height a nonzero \(v_i-\theta\) has magnitude at least \(N^{-a'}\), for a separate fixed \(a'\). Polynomial-height rational values suffice. The factors and values need not share a grid.
* At every actual receiver the difference between the largest and smallest \(p_i(x)\) is at most \(B\). No bound between receiver parameters is assumed. The mean may be exactly on a cut. Rounding is external to the average.

A fixed public family of polylogarithmically many such parameterizations per read is also allowed, with the family member selected by the receiver. The conclusion is
\[
               C + r^{D-1}(1+B)^D \ell^{O_{a,a',D}(1)}
                         \ \ge\ \Omega(N).                      \tag{2}
\]
For polylogarithmic spread this gives the exponent \(1/(D-1)\) on the width, up to logarithms, when the last layer has comparable resources. In particular the bound is nearly linear at two layers and has the square-root exponent at three layers. At subpolynomial spread it loses only a subpolynomial factor. This includes \(p_i(x)=x k_{i,1}+x^2 k_{i,2}\) with arbitrary rational key pairs, and dot products on any one-parameter rational-coefficient polynomial query curve satisfying the given bounds.

The theorem does not include arbitrary vector queries, even in dimension two. A scalar-parameter read with polynomially large spread can route to a particular sender using \(p_i(x)=2x k_i-k_i^2\), so an argument using a fixed encoding of one target needs the spread hypothesis here. For pure scalar products at arbitrarily large spread use [interactive_depth.md](interactive_depth.md). For scalar products on common grids [grid_depth.md](grid_depth.md) gives a better power of \(1+B\) and a deterministic bound outside one cut.

## 1. Dividing the public demands into intervals

Use the non-disjointness input and public multiplicities of [interactive_depth.md, Section 1](interactive_depth.md). The two sides have \(n=\lfloor N/8\rfloor\) bits apiece. The active symbols are fixed by the bits. Every ordinary symbol has independent uniform multiplicity one or two. A single public filler symbol takes the remaining positive multiplicity. For now fix the bits, network tape and candidate preceding table, with a state supplied even for inactive alternatives. The analysis of this table uses the original distribution of counts. The parties know all candidate states, while each knows its own active symbols. Public senders, including the target and filler, belong to Alice for the protocols.

Let \(k\ge1\) be a public degree bound for the current parameterization, padded up to one if necessary. Take the target as anchor. From the coefficients of occupied polynomial differences \(p_i-p_*\), each side names a basis of maximum volume in its span by sending the corresponding symbol indices. Empty spans cost nothing. Exchange also the names of senders attaining the largest factor on each nonempty side, and divide all factors by the maximum. These names cost \(O((k+1)\ell)\) bits. Keep only locally valid candidate demands whose parameters satisfy
\[
             |p_j(x)-p_*(x)|\le B
\]
for the at most \(2(k+1)\) named basis polynomials. All actual receivers pass. On the entire real set defined by these tests, \(|p_i(x)-p_*(x)|\le (k+1)B\) for every active column, by expanding in the corresponding basis and exchanging one column. The test set intersected with \([-N^a,N^a]\) has \(O((k+1)^2)\) intervals and points. This follows by cutting at the roots of the nonconstant polynomials defining their endpoints, treating constant tests separately. Within each interval containing candidate parameters take the closed segment between the least and greatest such parameters. These endpoints are public rationals. A segment consisting of one point is handled by point location in two statistics.

Here are details of a subdivision that works even when \(k\) is polylogarithmic. On a nontrivial segment scale its variable to \([-1,1]\). Each polynomial difference \(g_i\) on this scale has magnitude at most \(R=(k+1)(1+B)\) there. Its Chebyshev coefficients have magnitudes at most \(2R\), by integrating \(g_i(\cos u)\) against \(\cos(ju)\) on \([0,\pi]\). On the complex neighborhood of radius \(\delta=1/(100(k+1)^2)\) of \([-1,1]\), the two roots of \(w^2-2zw+1=0\) have moduli at most \(1+4\sqrt\delta\). Indeed for \(z\) near a real \(x\) in the interval, choose the sign of \(\sqrt{x^2-1}\) nearer the given \(\sqrt{z^2-1}\). The smaller difference of the square roots is at most \(\sqrt{|z^2-x^2|}\) by taking the product with the larger difference. Both original roots at \(x\) have modulus one. It follows from \(T_j(z)=(w^j+w^{-j})/2\) that \(|g_i(z)|\le 4(k+1)R\) on this neighborhood. Cauchy's derivative estimate gives \(|g_i'|\le8(k+1)R/\delta\) within radius \(\delta/2\).

Divide the segment into equal subintervals, using
\[
                   J=\left\lceil 200(k+1)R/\delta\right\rceil
\]
pieces on the scaled interval. On each piece use \(t\in[-1,1]\), with the midpoint at zero. For the resulting difference \(g_i(t)\), in the new coordinates,
\[
                |g_i(t)-g_i(0)|\le1\qquad (|t|\le8).             \tag{3}
\]
Indeed the displacement in the old coordinates is at most \(8/J\). Assign endpoints consistently. We can assume \(1+B\le N\) as otherwise (2) is immediate. Parameters in these coordinates have polynomial height and polynomial inverse spacing, since they come from the original rational parameters, the two rational endpoints and \(J\le N^{O_a(1)}\). Polynomial substitution keeps degrees and logarithmic coefficient heights polylogarithmic, including after taking differences. Altogether we use at most \((1+B)\ell^{O_a(1)}\) pieces per read.

On a piece let \(b_i(t)=g_i(t)-g_i(0)\), and divide the positive factors \(w_i e^{g_i(0)}\) by their largest value, naming an index from each nonempty side for this purpose. Denote the result by \(a_i\). Then
\[
        1\ge a_i\ge N^{-a}\exp(-2(k+1)B),\qquad \max_i a_i=1.
\]
Write \(Z=\sum_i m_i a_i e^{b_i(t)}\), \(T=\sum_i m_i a_i v_i e^{b_i(t)}\), \(f=T/Z\). On the disk in (3) the sums are bounded in modulus by \(e N^{a+1}\). On the real segment \(Z\ge e^{-1}\). All choices of representatives, intervals and normalizations can be fixed without seeing the counts, given the occupied labels and preceding table.

## 2. A determinant estimate for many small differences

We use \(4\le h\le N\). A letter \(L_*\) below denotes a sufficiently large fixed power of \(\ell\) with a constant factor, independent of \(h\) and \(B\). The numerical constants in the proof can be enlarged for all large \(N\). In the interval and probability estimates below, subscripts \(a\) on constants and asymptotic bounds also allow dependence on the fixed parameter \(a'\).

Fix a primitive irreducible integer polynomial \(P(t,y)\) of polylogarithmic degree and logarithmic height depending on both variables. Also fix \(h\) distinct polynomials \(b_1,\ldots,b_h\) from the piece. They vanish at zero, so any two have nonconstant difference. There is a rational \(t_0\) in the middle half of \([-1,1]\) of polynomial height with the following properties.

1. The roots of \(P(t_0,y)\) give disjoint analytic branches \(\phi\) on the complex disk of radius \(e^{-L_*}\) about \(t_0\). The branches have magnitude at most \(e^{L_*}\) with mutual separation at least \(e^{-L_*}\), and the absolute leading coefficient of \(P(t,y)\) is at least \(e^{-L_*}\) there.
2. For each branch form a \(u=2h\) square derivative matrix \(A\) at \(t_0\), of orders \(0,\ldots,u-1\), with paired columns
\[
                e^{b_j(t)-b_j(t_0)},\qquad
                 \phi(t)e^{b_j(t)-b_j(t_0)},\quad 1\le j\le h .
\]
Then
\[
            |\det A|\ge e^{-h^2L_*},\qquad
                        \max|A_{ij}|\le e^{h L_*}.              \tag{4}
\]
For a specified constant cut use only the \(h\) first columns, with \(u=h\) and no algebraic branch, and again (4) holds for a suitable \(t_0\).

For clarity, the proof of [rational_depth.md, Section 2](rational_depth.md) works with polynomial exponents for the following reasons. Distinct polynomial exponentials with nonconstant differences are linearly independent over algebraic germs, by the minimum-relation argument of [vector_depth.md, Section 3](vector_depth.md). In one variable this also follows by differentiating a shortest normalized relation. A nonconstant polynomial with its exponential algebraic would give an algebraic exponential in the polynomial's own variable by local inversion. For the paired columns any constant linear dependence would force a dependence over the algebraic germs or a constant branch. A constant branch is impossible for the stated irreducible mixed \(P\). The Wronskian is therefore nonzero as an algebraic function. After removing the exponential column factors, the successive derivative coefficients are obtained by applying
\[
               U\longmapsto \partial_t U-(P_t/P_y)\partial_y U
                                      +b'_j(t)U
\]
to \(1\) or \(y\). After \(l\) steps clear \(P_y^{2l}\) and the \(l\)-th power of a common coefficient denominator of the individual \(b_j\). These denominators have polylogarithmic logarithms per polynomial. Each step increases degrees and logarithmic coefficient norms by at most a polylogarithmic quantity, since \(l\le2N\). Hence the cleared determinant has degree and logarithmic norm at most \(h^2\ell^{O_a(1)}\). Its resultant with \(P\) in \(y\) is nonzero and has degree \(h^2\ell^{O_a(1)}\) at most, by the number of rows of each type in the Sylvester determinant. Avoid its roots and those of the leading coefficient and discriminant on a rational grid of polynomial size. At the chosen point the specialized nonzero integer resultant, after clearing the point denominator, gives the first bound in (4) by the product formula over the polylogarithmically many roots. All other factors and denominator powers there are at most \(\exp(h^2\ell^{O_a(1)})\). For the branch neighborhoods first take an auxiliary polylogarithmic bound \(L_1\) on the logarithmic losses, so the analytic radius is at least \(e^{-L_1}\) and the modulus is at most \(e^{L_1}\), as in that section. By (3) and Cauchy's estimate the derivative entries of order \(l<2h\) are at most \(l!\exp((l+1)L_1+2)\) after increasing \(L_1\). Take \(L_*\ge 4L_1+10\log(2N)\), enlarging it further for the determinant bound. We may then shrink the working disk to radius \(e^{-L_*}\), retaining (4). For a constant cut the cleared determinant is a nonzero univariate polynomial, and ordinary rational evaluation suffices.

The following argument uses the determinant bound directly. Enlarge \(L_*\) so that
\[
                 M=(h+1+B)L_*
\]
also satisfies \(a_i e^{b_i(t_0)}\ge e^{-2M}\) and \(a_i |v_i-\theta|e^{b_i(t_0)}\ge e^{-2M}\) whenever the second expression is nonzero and \(\theta\) is an admissible cut.

Select one ordinary symbol per chosen polynomial whenever possible. At most one polynomial can occur only on the filler, leaving \(m\ge h-1\) selected symbols. In the constant-cut case restrict to symbols with \(v_i\ne\theta\) when choosing both polynomials and representatives. Freeze the unselected ordinary counts and propose one fixed filler count, of which there are at most \(h+1\). For a fixed branch consider assignments of the \(m\) selected counts for which
\[
        |(T-\phi Z)^{(l)}(t_0)|\le e^{-100M}\quad(0\le l<u).     \tag{5}
\]
For a constant cut replace \(\phi\) by \(\theta\).

If this set is nonempty subtract one of its assignments from every other one. Let \(s\) be the real dimension of the span of the differences. Choose \(s\) independent differences and \(s\) selected coordinates supporting an invertible minor. That minor is integral, so its absolute determinant is at least one. Each difference maps to a coefficient vector in the column basis used in (4). For a selected symbol \(i\) with count difference \(d_i\), the two coefficients are
\[
          a_i e^{b_i(t_0)}(v_i d_i,-d_i),
\]
or the single coefficient \(a_i e^{b_i(t_0)}(v_i-\theta)d_i\) in the constant case. In the paired case take the **second** coordinate of each selected pair. Thus the chosen \(s\)-row minor of these vectors has absolute determinant at least \(e^{-2Ms}\). Complete the \(s\) vectors to a square matrix \(U\) by adjoining the standard unit vectors outside these rows. Expansion in those columns gives \(|\det U|\ge e^{-2Ms}\).

By (5), \(s\) columns of \(AU\) have entries at most \(2e^{-100M}\) in modulus. The rest are original columns of \(A\). Therefore
\[
 e^{-h^2L_*-2Ms}
          \le |\det(AU)|
          \le (2h)!\,(2e^{-100M})^s e^{2h^2 L_*}.               \tag{6}
\]
This is impossible for \(s\ge h/4\), since \(M\ge h L_*\). Projection onto the same \(s\) coordinates is injective on the original family of assignments, which consequently has at most \(2^s\) members. Returning to independent fair counts, the probability of (5) for some filler count and branch is at most
\[
             (h+1)\max(1,\deg_y P)\,2^{\,1-3h/4}.               \tag{7}
\]
Importantly this did not require a lower bound on the smallest singular value of the matrix at the linear precision scale.

## 3. Exact rank at the ambiguous comparisons

On a piece consider all locally admissible candidate pairs \((t,\theta)\) with
\[
                          |f(t)-\theta|\le e^{-L_2}.             \tag{8}
\]
Take \(L_2=(h+1+B)\ell^{O_a(1)}\) sufficiently large, with precise order choices below. By rational spacing each distinct \(t\) has at most one such cut. The determinant argument of [rational_depth.md, Section 1](rational_depth.md) on the disk of radius 8 in (3) puts all these pairs on a nonzero integer polynomial of polylogarithmic degree and logarithmic height, **independent of \(h,B\)**. To recall the estimates, for \(b=(d+1)^2\), \(d=\lceil C_a\ell\rceil\), a nonzero square evaluation determinant on the monomials \(t^i y^j\), \(0\le i,j\le d\), is at least \(\exp(-O_a(bd\ell))\) in magnitude. Multiply rows by \(Z(t)^d\) and replace the cuts by the true values. The error is at most \(\exp(O_a(bd\ell+b\log b)-L_2)\). The new columns are values of \(t^iT^j Z^{d-j}\), bounded by \(\exp(O_a(d\ell))\) on the disk. Expanding the determinant in Taylor powers, the powers must be distinct. This gives the upper bound \((b!)^2\exp(O_a(bd\ell))(8/7)^b8^{-b(b-1)/2}\). Take \(C_a\) sufficiently large, then a preliminary \(L_2\) at least a sufficiently large power of \(\ell\). A kernel polynomial and all of its primitive irreducible factors have the stated height by the cofactor and substitution arguments there. There are only \(2^{\ell^{O_a(1)}}\) possible individual factors.

Fix a mixed factor \(P\) on this list, **without conditioning on its selection**. If the active symbols have fewer than \(h\) different polynomials \(b_i\), then the matrix of the exact linear comparisons
\[
               \mathcal A_{(t,\theta),i}
                      = a_i(v_i-\theta)e^{b_i(t)}              \tag{9}
\]
has rank at most \(2h\) on any demand set. Indeed a group of identical \(b_i\) uses just the two common column vectors \(e^{b_i(t)}\) and \(\theta e^{b_i(t)}\). Otherwise choose \(h\) polynomials by a fixed rule and use (4). We claim that, outside the event bounded by (7), there are fewer than \((h+1+B)\ell^{O_a(1)}\) distinct demands from (8) on \(P\).

Here are explicit choices up to the common polylogarithmic bounds already established. Let \(d_0\) bound all factor degrees and take \(L_*\) above to dominate all their logarithmic heights, the analytic and arithmetic estimates of Section 2, and \((d_0+1)(a+a'+10)\ell^2\). Set
\[
    E=10^5(d_0+1)M,\quad u_0=\lceil 10E\rceil,\quad
             L_2=C_a' (u_0\ell+L_*+\ell^6).
\]
If necessary enlarge \(C_a'\) to dominate the preliminary tolerance. On \(|z|\le 8\) the holomorphic expression \(G=Z^{\deg_y P}P(t,T/Z)\), expanded without divisions, has modulus at most \(e^{2L_*}\). At any hit in (8) with \(P(t,\theta)=0\) it has modulus at most \(e^{-L_2+2L_*}\). At \(u_0\) distinct hits interpolate on \([-1,1]\). The Lagrange coefficients there are bounded by \(\exp(O_a(u_0\ell))\) by rational spacing. The contour remainder on \(|z|=8\) is bounded by \(2e^{2L_*}(2/7)^{u_0}\). Since \(Z\ge e^{-1}\) on the real interval, it follows that \(|P(t,f(t))|\le e^{-E}\) there.

On the real interval of radius \(e^{-L_*}/2\) about \(t_0\), the product formula in \(y\) and the branch separation give
\[
                         |T-\phi Z|\le e^{-10000M}
\]
for a single branch throughout this interval. Indeed the nearest root is within \(\exp((-E+L_*)/\deg_y P)\) and continuity precludes changing branches. On the full disk of radius \(e^{-L_*}\) the modulus of \(T-\phi Z\) is at most \(e^{2L_*}\). For clarity, take \(\delta_0=e^{-200M/h}\) and interpolate the Taylor polynomial of order \(4h-1\) in the variable \(j=(t-t_0)/\delta_0\) at \(j=0,\ldots,4h-1\). The remainders are at most \(2e^{2L_*}(4h\delta_0 e^{L_*})^{4h}< e^{-700M}\). The Lagrange coefficients on these integer nodes are bounded in absolute coefficient sum by \((4h+1)^{4h}\) per basis polynomial. Thus, after multiplying by \(l!\delta_0^{-l}\) for \(l<2h\), we obtain (5). This proves the claim. The interpolation nodes used in the argument never have to be specified in a union bound.

For a horizontal factor, each rational root \(\theta\) can be treated separately. Discard the columns with \(v_i=\theta\) at this cut. If fewer than \(h\) groups remain, the rank there is at most \(h\). Otherwise repeat the same interpolation with \(G=T-\theta Z\) and the single-column version of (4)–(7). In this case there is no branch choice. Vertical factors contribute at most their degrees in distinct demands. Consequently, apart from the union of the events in (7) over the short factor list and cuts, the exact matrix (9) on the rows of (8) has rank at most
\[
                             (h+1+B)\ell^{O_a(1)} .              \tag{10}
\]
For this assertion one partitions the rows among the applicable factors and adds their ranks. The same bound holds for any subset of these rows, including a subset depending on the random counts.

## 4. Simulation cost

Use the protocol of [interactive_depth.md, Sections 1 and 4](interactive_depth.md). Approximate each \(e^{b_i(t)}\) by its Taylor polynomial at zero on this piece. By (3) a degree \(O(L_2+(a+1)\ell)\) suffices for the ratio error to be at most \(e^{-L_2}/8\), since the tail on \([-1,1]\) is bounded by a geometric series of ratio \(1/8\), the factors are at most one and the true denominator is bounded below. The coefficients of the two polynomial sums split additively between the parties. By public point location on the candidate list they learn all signs of the approximate mean against the cuts and their shifts by \(\pm e^{-L_2}/2\). This settles every demand except a public sublist satisfying (8). On that sublist use the exact matrix (9), with each party sending **indices** of a basis of its occupied columns, followed by point location in their combined span. This costs \((h+1+B)\ell^{O_a(1)}\) bits per piece by (10). Neither side has to discover any implicit curve or know the other side's list of occupied senders. On any invalid or oversized transcript cap the messages and abort.

All these signs can be described with the same order of bits by the arrangement bound. Names, public tests and choice rules are determined by the previous table, the network tape and the transmitted indices. The decomposition into intervals used only those data. Public multiplicities in the protocol do not have to be given to a decoder of the sign descriptions. Inactive alternatives can be assigned defaults. If \(s\) bounds the previous description length take \(h=\lceil c(s+\ell^{c'})\rceil\), where \(c,c'\) are sufficiently large. A union over the \(2^s\) possible tables, the reads and pieces and the \(2^{\ell^{O_a(1)}}\) possible individual factors in (7) has probability at most \(N^{-3}\) per layer. Apply this to the original counts on each fixed pair of bit strings and fixed tape. We can restrict to \(r\le N\) and \(h\le N\), since otherwise a direct transmission of both strings is within the asserted budget. The representation of public demand lists and all comparisons uses polynomially many items, so the public-coin comparison errors can be made jointly at most \(1/100\) within the displayed polylogarithmic factors.

With constants also allowed to depend on \(a'\), the cumulative description and communication budgets obey
\[
                   s'\le r(1+B)(s+1+B)\ell^{O_{a,a'}(1)} .
\]
There are \(D-1\) such steps from \(s=0\). This yields the prefix cost in (2). Both parties now know the target state and can simulate the last layer at cost \(C\). As in [interactive_depth.md](interactive_depth.md), the total error remains below \(2/5\) for sufficiently large \(N\). Randomized non-disjointness needs \(\Omega(N)\) communication, proving (2).

The argument is a lower bound on the Boolean answer, without any certificate, support or robustness hypothesis on the last layer beyond its one-target cost. The one-dimensional parameter in (1) is essential to the proof. A general \(d\)-dimensional query need not belong to any short list of such curves.
