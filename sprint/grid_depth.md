# A finite-field test for the thresholds of a scalar attention head

A scalar head on a common rational grid has a distinguished cut, the mean at query zero. On each dyadic interval, at most \((1+B)\operatorname{polylog} N\) rational queries can come exponentially close to **any other rational cut**. This holds for every input, with no randomization of the multiplicities. Here \(B\) bounds the spread of the scalar products. The proof uses differentiation modulo a small prime after analytic interpolation to the origin.

## Consequence for Match3

Use [the interactive model](interactive_depth.md) on \(N\) rows, modulus \(N^4\), \(D\ge2\) fixed and \(\ell=\log(2N)\). The last layer is unrestricted subject to its one-target communication bound \(C\). The earlier layers have at most \(r\) scalar reads each, with score \(q k_i\) and exact weighted average before external rounding. They may retain local information. The hypotheses of [rational_depth.md](rational_depth.md) apply, with these additional arithmetic and spread conditions.

* In each read there is a common positive integer denominator at most \(N^a\) for the keys, sender factors \(w_i\) and products \(w_i v_i\) of the present symbols. Separate polynomial denominators for the three lists give this condition after changing \(a\). There must be **one and the same** common rescaling of the factors for which the denominator condition and \(N^{-a}\le w_i\le1\) both hold. A bound on their ratio with the denominator condition imposed only before rescaling would not suffice. In particular \(w_i=1\) and ordinary fixed-point keys and values suffice. The common denominator need not be known to the parties.
* The score spread at every actual receiver in each prefix layer is at most \(B\ge0\). The queries and the cuts may have different denominators of polynomial size. The gap for comparisons with a sender value, even at a hypothetical rational cut, follows from these height bounds. There is **no** gap assumption for the result of an average.

Success with probability at least \(2/3\) at one designated row on every input, with either index convention, implies
\[
                 C + (1+B)r^{D-1}\ell^{O_{a,D}(1)}
                       \ \ge\ \Omega(N).                            \tag{1}
\]
At \(D=3\) and polylogarithmic spread, this gives the square-root exponent up to logarithms. At \(D=2\) the stronger spread-independent scalar result of [interactive_depth.md](interactive_depth.md) already applies. The proof here gains a factor in the depth recurrence by using only one exceptional cut, with a separate near-zero test there. It does not cover general vector scores or internal rounding in the prefix.

## 1. A modular obstruction at zero

Fix the senders and their positive integer multiplicities, without probability or any assumption about how their states were computed. Use a dyadic interval \(Q\le |q|\le2Q\) with nonzero queries of one sign, reflecting the keys for the negative sign. With \(k_*\) the maximum reflected key, put
\[
 t=|q|/Q,\qquad \lambda_i=Q(k_i-k_*),\qquad
 Z(t)=\sum_i m_i w_i e^{\lambda_i t},\qquad
 T(t)=\sum_i m_i w_i v_i e^{\lambda_i t}.
\]
Only intervals containing a demand satisfying the spread bound are used, so \(-B\le\lambda_i\le0\). The denominators of all \(\lambda_i,w_i,w_i v_i\) divide one integer \(A\le N^{O_a(1)}\), since \(Q\) is a power of two of polynomial height. The mean \(y_0=T(0)/Z(0)\) has rational height \(N^{O_a(1)}\), and \(Z(0)>0\).

Let \(P\in\mathbb Z[t,y]\) have degree and logarithmic height at most a fixed power of \(\ell\), let \(d=\deg_y P\), and suppose \(P(t,y_0)\) is not identically zero. Form the entire function
\[
                    G(t)=Z(t)^dP(t,T(t)/Z(t))
                         =\sum_{\lambda} p_\lambda(t)e^{\lambda t},       \tag{2}
\]
where the left side is expanded without divisions. In the formal expansion, coefficients of the polynomials \(p_\lambda\) have denominators dividing \(A^d\), and the exponents have denominators dividing \(A\). No estimate of the number of distinct exponents is required.

**Lemma.** Some integer \(0\le l\le \ell^{O(1)}\) satisfies \(|G^{(l)}(0)|\ge\exp(-\ell^{O(1)})\). The powers depend only on the fixed height and degree bounds.

To see this, choose \(j\) with
\[
              c_j=[t^j]\,Z(0)^dP(t,y_0)
                       =\sum_\lambda [t^j]p_\lambda(t)\ne0.
\]
The integer \(A^d c_j\) is nonzero and has polylogarithmic logarithmic height, by the formula on the left and the bounds on \(T(0),Z(0)\). Choose a prime \(p>\deg_t P\) with \(p\nmid A(A^dc_j)\) and \(p\le\ell^{O(1)}\). For completeness, \(\binom{2u}{u}\ge 4^u/(2u+1)\) and the exponent of any prime \(p\) in this binomial is at most \(\lfloor\log_p(2u)\rfloor\), by the factorial valuation formula. Consequently the number of primes up to \(2u\) is at least \(\log(4^u/(2u+1))/\log(2u)\). Taking \(u\) to be a sufficiently large power of \(\ell\) beats both \(\deg_t P\) and the number of prime divisors of the nonzero integer.

Work over the rationals with denominators prime to \(p\), reducing **jets at zero**, never the exponential power series. On a term \(u(t)e^{\lambda t}\), ordinary differentiation acts on the coefficient as \(\partial+\lambda\), where \(\partial=d/dt\). Over \(\mathbb F_p[t]\),
\[
                   (\partial+\lambda)^p-(\partial+\lambda)
                          =-\partial .                            \tag{3}
\]
Indeed \(\partial^p=0\) on polynomials, the middle binomial coefficients vanish and \(\lambda^p=\lambda\) in the prime field. Therefore
\[
           [(\partial^p-\partial)^jG](0)
                      \equiv (-1)^j j!c_j\ne0\pmod p.             \tag{4}
\]
This calculation applies independently to every term of (2), evaluating the remaining exponential at zero as one. The left side is an integer combination of derivatives of orders at most \(pj\), so at least one is nonzero. Its denominator divides \(A^{d+pj}\), which proves the lemma. The case \(j=0\) simply tests \(G(0)\).

## 2. A deterministic bound on exceptional demands

For a suitable \(L=(1+B)\ell^{O_a(1)}\), among **all** admissible rational pairs \((t,\theta)\) on this interval satisfying
\[
                  |T(t)/Z(t)-\theta|\le e^{-L},\qquad
                              \theta\ne y_0,                     \tag{5}
\]
there are at most \((1+B)\ell^{O_a(1)}\) distinct pairs. It suffices to prove this for large \(N\). At most one such cut occurs at any given \(t\), by rational spacing.

Split the interval into eight as in [rational_depth.md, Section 1](rational_depth.md). On each subinterval the determinant argument there supplies a nonzero integer polynomial \(P\) of polylogarithmic degree and logarithmic height vanishing on the pairs in (5), since \(L\) can exceed the required initial tolerance exponent. If \(P(t,y_0)\equiv0\), divide out the maximal power of \(y-y_0\), then clear denominators. The remaining polynomial still vanishes on (5) and specializes to a nonzero polynomial at \(y_0\). Its logarithmic height remains polylogarithmic. For example, expand \(P(t,y_0+u)\), remove the common power of \(u\), substitute \(u=y-y_0\) and clear a denominator dividing the denominator of \(y_0\) to twice the original degree.

Use (2) for this new \(P\). On \(|z|\le8\) we have
\[
                      |G(z)|\le \exp((1+B)\ell^{O_a(1)})
\]
by \(|T|,|Z|\le N^{a+1}e^{8B}\) there. At the real nodes \(t_i\) of (5),
\(|G(t_i)|\le\exp(-L+\ell^{O_a(1)})\) by the derivative bound for \(P\) on the bounded real arguments, \(P(t_i,\theta_i)=0\) and the real upper bound on \(Z\). For any \(u\) distinct such nodes, the Lagrange polynomial on \(|z|\le1\) has modulus at most
\[
                       \exp(-L+\ell^{O_a(1)}+O_a(u\ell))
\]
since every node gap is at least \(N^{-O_a(1)}\). The analytic interpolation error on that disk is at most
\[
                      2\exp((1+B)\ell^{O_a(1)})\,2^{-u}.
\]
Indeed in the contour remainder on \(|w|=8\) each factor \((z-t_i)/(w-t_i)\) has modulus at most \(3/6\), and \(8/|w-z|\le8/7\).

Take \(u=\lceil(1+B)\ell^{c}\rceil\) with \(c\) sufficiently large, and then \(L=(1+B)\ell^{c+2}\), increasing the powers if necessary. The two estimates and Cauchy's derivative bound on the unit disk contradict the lemma, absorbing \(l!\) for the polylogarithmic derivative order. All powers are uniform because the determinant argument used a preliminary tolerance independent of \(L\). This proves (5). The same \(y_0\) works for every sign and dyadic interval of this read.

## 3. Communication and iteration

Use the non-disjointness encoding, independent public counts and candidate tables from [interactive_depth.md, Sections 1 and 4](interactive_depth.md). At each read assign the public target and filler to Alice and divide all factors by the occupied maximum, exchanging one maximizing index per nonempty side. In the simultaneous grid normalization above the maximum is itself a rational of polynomial height, so taking ratios preserves a common polynomial denominator. Exchange the indices of the two extremal occupied keys on each side when present. Retain the candidate queries satisfying the spread bound at the global extrema. They include the actual queries. The zero-query signs can be computed by point location in two statistics. For each other interval compute the signs using the Taylor approximation and two shifted comparisons in [rational_depth.md, Section 4](rational_depth.md) at precision \(e^{-L}/8\). Since \(L\) can be taken at least \(B+1\), the required number of common additive statistics is \(O(L+\ell)\). In particular all the parties need from this step are the unambiguous signs and the public list of flagged pairs, each within \(e^{-L}\) of the mean. The point-location communication and sign description each cost \((1+B)\ell^{O_a(1)}\) bits. The value \(y_0\) is public after the two sides send their unweighted-by-exponent subtotals for the numerator and denominator at zero. These four rationals have polynomial height, since their terms have a common polynomial denominator. Their inclusion in a table description costs \(O_a(\ell)\) bits. Cap the subtotal descriptions at these lengths, aborting on overflow as with the other messages.

For the pairs whose cut differs from \(y_0\), (5) allows individual exact comparisons at the same total cost up to logarithms. If \(y_0\) occurs in the public list of candidate cuts, use [the change-of-anchor test](interactive_depth.md) for this one cut. For fixed tape, private strings and preceding table, that test with parameter \(h\) needs \(h\ell^{O_a(1)}\) bits and fails with probability at most \((h+1)2^{-(h-1)}\) per interval and predetermined cut, apart from the independently controlled comparison errors. Use the union over all polynomially many permitted rational cuts **before** selecting \(y_0\), which can depend on counts.

With \(s\) preceding table bits, choose \(h=\lceil c(s+\ell^{c'})\rceil\) for sufficiently large fixed constants. The union over previous tables and reads on the original independent count law is valid as in [interactive_depth.md, Section 4](interactive_depth.md). The next description length, and the communication through that layer including the earlier transcript budget, can each be bounded by
\[
                        s'\le r(s+1+B)\ell^{O_a(1)} .
\]
Here \(r\ge1\). In particular **\(B\) enters additively** in each step. Starting from \(s=0\) gives total prefix communication \((1+B)r^{D-1}\ell^{O_{a,D}(1)}\). Use the same caps, error budgets and last-layer simulation as there. Randomized communication for non-disjointness requires \(\Omega(N)\) bits, proving (1).

The grid hypothesis enters in two places. It makes low-order nonzero derivatives quantitatively visible, and makes the value at zero cheap to announce. An arbitrary set of rational keys of individual polynomial height need not have a common polynomial denominator. The argument gives no improvement in the worst case of polynomially large spread. The positive bound at arbitrary scalar spread with separate denominators remains [the interactive bound](interactive_depth.md).
