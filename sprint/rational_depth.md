# Scalar attention with rational queries, keys and thresholds

Here is a stronger depth bound for scalar attention on standard grids. It exploits the arithmetic of the points at which the algorithm asks for a sign. The scalar values being averaged can still be arbitrary bounded real numbers. The proof allows very large logits, signed cancellation, exact ties, changing intermediate states and input-independent randomness.

## The result

Use the position-free, \(N\)-row model in [scalar_depth.md](scalar_depth.md). Repeated symbols have identical states and updates. For each scalar read, the output at a receiver can be any function of its local state and the signs of comparisons of
\[
          f(q)=\frac{\sum_i m_i w_i v_i e^{q k_i}}
                        {\sum_i m_i w_i e^{q k_i}}
\]
with a strictly increasing list of cuts (duplicates can be removed locally). Here \(i\) runs over present symbols of multiplicity \(m_i\), the sender table \((k_i,w_i,v_i)\) is shared across receivers, and \(q\) and the cut list can depend on the receiver state. In particular, a vector-valued head with one scalar query-key product is counted once for each value coordinate. Local computation and retained local information are unrestricted. Fix \(a\ge1\). On every valid input and tape assume the following.

* Each query, key and cut is rational, with numerator and positive denominator of absolute value at most \(N^a\) in lowest terms. Common grids are unnecessary.
* Values satisfy \(|v_i|\le N^a\). The positive sender factors have ratio at most \(N^a\). By a common rescaling we use \(N^{-a}\le w_i\le1\).
* For any cut \(\theta\), every nonzero \(v_i-\theta\) has magnitude at least \(N^{-a}\). This condition is used only for constant cuts. More generally it suffices that the nonzero magnitudes \(|w_i(v_i-\theta)|\) have polynomial ratio.

The logit spread may be polynomial in \(N\), so the weight ratios *after* including \(e^{qk_i}\) can be exponential. The conditions apply to the actual sender and receiver lists. They do not require any margin of the mean from a cut. The rule covers per-coordinate external rounding of exact softmax, including endpoint tests with equality. It does not cover a separate floor applied to every normalized weight before summation.

Let \(r\ge1\) bound the number of reads per layer. For every fixed depth \(D\), computing Boolean Match3 modulo \(N^4\) on all inputs with success at least \(2/3\) at each row requires
\[
                r=\widetilde\Omega_{a,D}
                         \big(N^{1/(2^D-1)}\big).                 \tag{1}
\]
If only the first \(D-1\) layers meet these conditions, the last layer can have general multidimensional attention at one-target communication cost \(C\) as in [scalar_depth.md, Section 5](scalar_depth.md). With **joint** success at least \(2/3\) on all rows,
\[
                  r^{\,2^{D-1}-1} C\ge N/(\log(2N))^{O_{a,D}(1)}. \tag{2}
\]
In particular for \(D=2\) this gives the square-root exponent up to logarithms when the first layer has scalar scores, even if it has many different heads, and the last layer uses arbitrary vector scores with monotone per-coordinate output rounding. The construction of the hard inputs uses multiplicities and works for either index convention. It is a lower bound on an actual Boolean output, with no restriction on how witnesses are found or used.

We write \(\ell=\log(2N)\). In estimates, “polylogarithmic” means bounded by \(C\ell^c\) for fixed constants depending only on \(a\), unless additional dependencies are indicated. Constants may be enlarged in later estimates. The **logarithmic height** of an integer polynomial means \(\log(2+\max |c|)\) over its coefficients. For rational numbers we use the corresponding maximum of numerator and denominator. All bit counts below allow an absolute constant conversion between natural and binary logarithms.

## 1. Near comparisons lie on a short list of curves

Work on one fixed interval \(Q\le q\le 2Q\), where \(Q>0\) is a power of two. Reflect the keys for negative queries. Put \(t=q/Q\), take \(k_*\) to be the largest occupied key, and write \(\lambda_i=Q(k_i-k_*)\le0\). There are \(O_a(\ell)\) relevant intervals. The rational numbers \(t,\lambda_i\) have logarithmic height \(O_a(\ell)\), and the distinct \(t\)'s have spacing \(N^{-O_a(1)}\). In the new variable set
\[
         Z(t)=\sum_i m_i w_i e^{\lambda_i t},\qquad
         T(t)=\sum_i m_i w_i v_i e^{\lambda_i t}.
\]
On the closed complex right half-plane \(|T|,|Z|\le N^{a+1}\). On the positive real line \(Z\ge N^{-a}\). We now use \(f(t)=T(t)/Z(t)\). Split \([1,2]\) into eight intervals of length \(1/8\), assigning endpoints consistently. In a fixed such interval \(I\), consider any set of distinct rational pairs \((t,\theta)\) of the permitted heights satisfying
\[
                        |f(t)-\theta|\le e^{-L_0}.              \tag{3}
\]
For a fixed, sufficiently large polylogarithmic \(L_0\), **all** these pairs lie on an integer polynomial \(P(t,y)=0\) of degree and logarithmic height polylogarithmic in \(N\), with \(P\ne0\). In particular a polynomial covering them can be named in polylogarithmically many bits independent of the finer tolerance used later.

Here is the argument, a version of the [Bombieri–Pila determinant method](https://msp.org/ent/2025/4-2/ent-v4-n2-p03-s.pdf) with an error allowance. Take the \(b=(d+1)^2\) monomials \(t^i y^j\), \(0\le i,j\le d\), with \(d=\lceil C_a\ell\rceil\). A nonzero \(b\)-row minor of their evaluation matrix has magnitude at least \(\exp(-O_a(bd\ell))\), by clearing the two denominators to power \(d\) in each row. Multiply each row by \(Z(t)^d\), preserving such a lower bound with a changed constant. Replacing \(\theta\) by \(f(t)\) gives the matrix of the analytic functions
\[
                         t^i T(t)^j Z(t)^{d-j}.
\]
Their moduli on the disk of radius \(1/2\) about the midpoint of \(I\) are at most \(M=\exp(O_a(d\ell))\). In the variable scaled by that radius the Taylor coefficients are bounded by \(M\), and the nodes have magnitude at most \(1/8\). In the determinant expansion by columns of these series, repeated powers give zero. Summing the absolute bounds on the remaining terms gives at most
\[
               (b!)^2 M^b(8/7)^b\,8^{-b(b-1)/2}.
\]
Indeed, order the powers increasingly, remove their obligatory lower bounds \(0,\ldots,b-1\), then sum independent geometric series. By multilinearity, reverting to the original cuts changes the determinant by at most \(\exp(O_a(bd\ell+b\log b)-L_0)\), using (3). First choose \(C_a\) large enough that \(b^2\) dominates \(bd\ell\) with the needed constant, then choose \(L_0\) sufficiently large, for example a large constant times \(\ell^5\). Both upper bounds together are smaller than the nonzero lower bound. Thus the rank is less than \(b\), including when there are fewer than \(b\) rows. Use independent rows after clearing denominators and the cofactors of a maximal nonsingular square minor with one extra column to obtain a nonzero integer relation of logarithmic height \(O_a(bd\ell+b\log b)\). The empty set needs no relation.

We can split \(P\) into its primitive irreducible factors over \(\mathbb Q\), dropping multiplicities. Each factor still has polylogarithmic logarithmic height. To see this, substitute \(t=x,y=x^{2d+1}\). No monomials within the individual degree bounds of \(P\) or its factors collide. The univariate degree is \(O(d^2)\), each root is bounded in modulus by one plus the largest absolute coefficient, and a factor's leading integer coefficient divides the leading coefficient of the product. Expanding the product of linear factors gives the claimed bound. Factors in \(t\) alone cover at most \(O(d)\) distinct queries in total. Factors in \(y\) alone give at most \(O(d)\) constant cuts. It remains to treat an irreducible factor, also denoted \(P\), depending on both variables.


## 2. A quantitative derivative test

The following lemma does not involve random multiplicities. Fix an irreducible \(P\) as above, the interval \(I\), and \(1\le m\le N\) distinct rational exponents \(\lambda_1,\ldots,\lambda_m\) of logarithmic height \(O_a(\ell)\). There is a rational point \(t_0\) in the middle half of \(I\) of logarithmic height \(O_a(\ell)\), chosen without knowing the multiplicities, with the following properties for a common polylogarithmic \(L_1\).

1. The specialization \(P(t_0,y)\) has full degree in \(y\) and simple roots. Its roots give analytic branches \(\phi(t)\) on \(|t-t_0|\le e^{-L_1}\), bounded by \(e^{L_1}\), with mutual distances and the magnitude of the leading coefficient at least \(e^{-L_1}\).
2. For **each** branch the square matrix of derivatives of orders \(0,\ldots,2m-1\) at \(t_0\) of
\[
             e^{\lambda_j(t-t_0)},\qquad
             \phi(t)e^{\lambda_j(t-t_0)},\quad 1\le j\le m,
                                                                    \tag{4}
\]
has inverse of maximum row sum at most \(\exp(m^2 L_1)\).

The exponential functions in (4) have been centered at the test point. There is no factor \(e^{|\lambda_j|}\) in this bound.

### Nonvanishing

Any local analytic branch of \(P\) makes the \(2m\) functions in (4) independent over the complex constants. Indeed, an identity \(A(t)+\phi(t)B(t)=0\) would express \(\phi\) as a ratio of two exponential sums, unless both vanish identically, in which case all the coefficients vanish by the ordinary Vandermonde determinant. For a nontrivial ratio, substituting it in \(P\) and clearing the denominator gives an identity of polynomials in \(t\) times exponentials, valid everywhere by analytic continuation. Choose a common positive denominator \(b_0\) of the exponents, without imposing a height bound on \(b_0\). In the formal variable \(x=e^{t/b_0}\) the ratio becomes a rational function \(R(x)\) with complex coefficients. A finite Laurent polynomial in \(x\) with polynomial coefficients in \(t\) that vanishes after this substitution is zero formally. Divide by its largest exponential and let real \(t\to+\infty\) to see that the corresponding polynomial is zero, and repeat. Consequently \(P(t,R(x))=0\) as a rational function in two independent variables. A nonconstant \(R\) has infinite image, contradicting that a nonzero coefficient polynomial in \(y\) of \(P(t,y)\) has finitely many roots. A constant root common to all those coefficient polynomials is impossible as well, since they are rational and have greatest common divisor one by irreducibility and the dependence on \(t\).

The Wronskian of independent analytic functions is not identically zero. For example, by constant linear combinations take germs of strictly increasing orders at an ordinary point. The leading Wronskian coefficient is a nonzero multiple of the Vandermonde determinant of those orders, using falling factorials in place of powers. Centering each exponential at the evaluation point amounts to nonzero column scalings. Thus the determinant of the derivative matrix after those scalings is a nonzero element of the function field of \(P\).

### Height and choice of the point

Here are details ensuring that the exponent in the inverse estimate is quadratic in \(m\). Denote by \(d_0\) a polylogarithmic bound for the total degree and logarithmic height of \(P\). Implicit differentiation uses
\[
              \frac{d}{dt}=\partial_t-\frac{P_t}{P_y}\partial_y .
\]
The \(j\)-th derivative of a branch is \(B_j(t,\phi)/P_y(t,\phi)^{2j}\) with \(B_0=y\), where
\[
 B_{j+1}=P_y(P_y\partial_t-P_t\partial_y)B_j
                   -2j B_j(P_y\partial_t-P_t\partial_y)P_y .
\]
Hence \(B_j\) has degree \(O((j+1)(d_0+1))\) and logarithmic coefficient norm \(O((j+1)(d_0+\log(2+j)))\), using the sum of absolute coefficients, which is submultiplicative. Differentiation costs at most the current degree in that norm. For derivative order \(j<2m\) the entries of (4) are \(\lambda_i^j\) and
\[
        \sum_{l=0}^j \binom jl\lambda_i^{j-l}
                   B_l(t,y)/P_y(t,y)^{2l}
\]
at the evaluation point. Clear \(P_y^{4m}\) and the corresponding \(\lambda_i\) denominator to power \(2m\) **separately in each column**. This gives integer polynomials of degree and log norm at most \(m\,\mathrm{polylog}(N)\). The cleared determinant \(W(t,y)\) has degree and log norm at most \(m^2\,\mathrm{polylog}(N)\), by the determinant expansion. It is nonzero modulo \(P\) by the preceding argument.

Avoid the zeros of the leading \(y\)-coefficient of \(P\), the resultant \(\operatorname{Res}_y(P,P_y)\), and \(\operatorname{Res}_y(P,W)\). The latter two are nonzero by coprimality over \(\mathbb Q(t)\). The Sylvester determinant formula bounds the total degree of this exclusion polynomial in \(t\) by \(m^2\,\mathrm{polylog}(N)\), since each term in the last resultant uses at most \(\deg_y P\) entries from \(W\) and \(\deg_y W\) entries from \(P\). A regular rational grid in the middle half of \(I\) with more nodes than this degree gives \(t_0\) of the claimed height. Use a fixed rule for choosing it.

At \(t_0\) clear the powers of the point denominator in \(P\) and \(W\), obtaining integer polynomials \(P_0,W_0\) with log norms bounded by \(\mathrm{polylog}(N)\) and \(m^2\,\mathrm{polylog}(N)\), respectively. The roots of \(P_0\) are bounded by \(\exp(\mathrm{polylog}(N))\) using the elementary root bound. Their mutual distances have reciprocal at most this type of bound, by the nonzero integer discriminant and its product formula. In degree one use a nominal lower separation bound of one, as no pair has to be separated. The same conclusion holds for the reciprocal of \(|P_y(t_0,\phi(t_0))|\). To obtain the analytic neighborhoods, draw disjoint small circles about all the roots, of radius a quarter of a common lower separation bound capped by \(1/4\). On them \(|P(t_0,y)|\ge\exp(-\mathrm{polylog}(N))\) by factoring. A change \(|t-t_0|\le e^{-L_1}\) with sufficiently large polylogarithmic \(L_1\) changes \(P(t,y)\) by less than this bound by the coefficient estimates. Shrink the disk if necessary to keep the leading coefficient within half its nonzero magnitude at \(t_0\), which is at least \(\exp(-\mathrm{polylog}(N))\) by rational height. Each disk still contains one simple root by Rouché's theorem. The implicit function theorem gives the analytic branches, with the claimed bounds by increasing \(L_1\).

The specialized polynomials have no common root by the choice of \(t_0\), including when the degree of the specialized \(W\) drops. Recompute the resultant using their actual degrees. The nonzero integer resultant of \(P_0,W_0\) is, up to sign, the leading coefficient of \(P_0\) raised to \(\deg W_0\) times \(\prod_\alpha W_0(\alpha)\) over the roots of \(P_0\). Every factor and the leading coefficient power have magnitude at most \(\exp(m^2\,\mathrm{polylog}(N))\). There are only polylogarithmically many roots. Thus every \(|W_0(\alpha)|\) is at least \(\exp(-m^2\,\mathrm{polylog}(N))\). Undoing the denominator scalings preserves this form of lower bound on the determinant. Each original matrix entry is bounded by \(\exp(m\,\mathrm{polylog}(N))\), so its cofactors are bounded by \(\exp(m^2\,\mathrm{polylog}(N))\). Cramer's rule proves the inverse estimate after a common increase of \(L_1\). This completes the derivative test.


## 3. Many near hits force independent counts

Fix the tape, the actual input symbols and a candidate preceding table, so the read, queries, keys and cut lists are fixed. Use the multiplicities of [oscillation.md](oscillation.md), independent uniform counts in \(\{1,2\}\) on the ordinary symbols and one positive filler count determined by the total. Fix also a single possible factor \(P\) from Section 1 depending on both variables. No conditioning on the event that it was chosen is used.

Let \(2\le h\le N\). Enlarge the preceding common polylogarithmic \(L_1\) so that \(L_1\ge (100a+100)\ell^2\) and it dominates the logarithmic heights and degrees needed above. Put
\[
              M_0=h^2L_1,\qquad E=10^5(\deg_y P+1)M_0 .
\]
The parameters below can be taken uniformly over all possible factors, by using an upper bound on \(\deg_y P\) in \(E\). There are \(u=O(E)\) and \(L_2=O_a(E\ell+L_0)\), with \(L_2\ge L_0\), for which the following holds. The event that **at least \(u\) distinct queries in \(I\)** have a cut satisfying
\[
                   P(t,\theta)=0,\qquad |f(t)-\theta|\le e^{-L_2}       \tag{5}
\]
has probability at most
\[
                     (\deg_y P)(h+1)2^{-(h-1)}.                    \tag{6}
\]

### From near hits to a single analytic branch

Set \(d_1=\deg_y P\). The entire function \(G(t)=Z(t)^{d_1}P(t,T(t)/Z(t))\), interpreted by expanding the polynomial, is bounded by \(\exp(\mathrm{polylog}(N))\) on the closed \(1/2\)-neighborhood of \(I\). No complex lower bound on \(Z\) is needed. At each hit its magnitude is at most \(\exp(-L_2+\mathrm{polylog}(N))\) by the polynomial derivative bound at bounded real arguments. Choose \(u\) sufficiently large, a constant times \(E\), and interpolate at any \(u\) of the hits. On \(I\) each Lagrange coefficient has magnitude at most \(N^{O_a(u)}\) by rational node spacing. Cauchy's estimate on disks of radius \(1/2\) bounds the interpolation remainder by \(\exp(\mathrm{polylog}(N))\,4^{-u}\), using \(|I|=1/8\) and the usual derivative remainder on a real interval. With \(L_2\) sufficiently large as above, and taking \(L_1\) to dominate the preliminary polylogarithms, we get
\[
                    |P(t,f(t))|\le e^{-E}\qquad(t\in I) .        \tag{7}
\]
Here we used \(Z\ge N^{-a}\). The interpolation nodes need **no** description or union bound.

Call an exponent near if \(-20M_0\le\lambda\le0\). Let \(m\) be the smaller of \(h\) and the number of distinct near exponents. Use the \(m\) largest distinct ones, which include zero, in the derivative test of Section 2. In its neighborhood of \(t_0\), on the real interval of radius \(e^{-L_1}/2\), (7) and the product formula for \(P(t,y)\) give
\[
                  |T(t)-\phi(t) Z(t)|\le e^{-10000M_0}            \tag{8}
\]
for one fixed branch \(\phi\). Indeed the distance to the nearest root is at most \(\exp((-E+L_1)/d_1)\), and the disks of this radius about the branches are disjoint. By continuity the branch cannot change there. This argument uses at most \(d_1\) choices, all determined by \(P\) and the fixed exponent list.

We record explicitly the passage to derivatives. Let \(R(t)=T(t)-\phi(t)Z(t)\). On the complex disk of radius \(e^{-L_1}\) it has magnitude at most \(e^{2L_1}\) by the right-half-plane estimates. Take \(\delta=\exp(-200M_0/h)\). At \(t=t_0+j\delta\), \(0\le j<4h\), truncate Taylor's formula at order \(4h-1\). The remainder is at most
\[
              2e^{2L_1}(4h\delta e^{L_1})^{4h}\le e^{-700M_0}.
\]
The nodes are within the real interval of (8). The coefficients in the polynomial in \(j\) are \(R^{(l)}(t_0)\delta^l/l!\). The coefficients of the Lagrange polynomials at \(0,\ldots,4h-1\) have magnitude at most \((4h+1)^{4h}\) by expanding the numerator and using integer denominators of magnitude at least one. Thus for \(0\le l<2h\), restoring the factor \(l!\delta^{-l}\) gives
\[
                            |R^{(l)}(t_0)|\le e^{-100M_0}.       \tag{9}
\]
All displayed slack holds for large \(N\), uniformly for \(2\le h\le N\).

### The role of the highest levels

If \(m<h\), the terms omitted from the derivative matrix all have \(\lambda<-20M_0\). On the complex disk of Section 2 they have \(|e^{\lambda t}|\le e^{-20M_0}\), since the disk has real part at least one. Their total contribution to the first \(2m\) derivatives is bounded by \(e^{-20M_0} e^{2L_1}(2m)!\exp(2m L_1)< e^{-10M_0}\), by Cauchy's estimate. Group the remaining terms by exponent. Their coefficients in (4) are
\[
     e^{\lambda_j t_0}\sum_{i:\lambda_i=\lambda_j}m_i w_i v_i,
        \qquad -e^{\lambda_j t_0}\sum_{i:\lambda_i=\lambda_j}m_i w_i .
\]
By (9) and the inverse bound, their magnitudes must be less than \(e^{-8M_0}\). At exponent zero the second coefficient has magnitude at least \(N^{-a}\), a contradiction. This rules out the case with too few levels near the top, even when many keys occur arbitrarily far below them.

If \(m=h\), choose a single ordinary symbol at each selected level, missing a level only when it contains exclusively the filler. There are at least \(h-1\) selected ordinary symbols. Freeze all other ordinary counts. There are at most \(h+1\) possible filler counts, since the total of the selected counts has at most \(h+1\) possible values. For a fixed filler count and fixed branch, subtract (9) for two count vectors satisfying it. All unselected terms cancel, regardless of their distance from the highest key. Applying the inverse bound shows that the differences of all the coefficients in (4) have magnitude at most \(2e^{-99M_0}\). If a selected count changed, the corresponding second coefficient would change by at least \(e^{-40M_0}N^{-a}\), since \(t_0\le2\). Hence there is at most one assignment per filler count and branch. The unfrozen counts were independent fair choices, proving (6).


## 4. Encoding all the comparisons

Use \(n=\lfloor N/8\rfloor\) hard bits, \(3n\) ordinary symbols and one filler, as in [oscillation.md](oscillation.md). In particular \(2(3n)<N\) and every actual label is present for every choice of the counts. Let a family of at most \(2^s\) candidate tables cover the preceding states where the earlier steps succeeded. Each table supplies states to all candidate labels, including the inactive alternative for each bit. Fix the bit string and the tape for the probabilistic estimates. Apply those estimates separately to each table using the *original* count law, ignoring tables invalid for the actual symbols. Take \(r\le N\), since larger \(r\) is already sufficient for (1) and for (2) when \(D\ge2\).

Choose \(h=\lceil c(s+\ell^{c'})\rceil\), with fixed \(c,c'\) sufficiently large. The possible irreducible factors from Section 1 number at most \(2^{\mathrm{polylog}(N)}\) by the degree and height estimates there, **independent of \(h\)**. For each fixed table, read, sign and interval, take a union over them in (6). Also apply the constant-cut bound (3) of [oscillation.md](oscillation.md) to the actual receiver cuts of this fixed candidate table on the fixed symbol set, of which there are \(N^{O_a(1)}\). Its key separation assumption follows from rational heights and the polynomial key range. Thus, taking the union over the candidate tables as well, the probability of any failure at this layer is at most \(N^{-3}\). If \(h>N\) the asserted description length below already exceeds the length of a direct list of all the bits and counts. Equivalently, one can work throughout in the case of budgets smaller than a small constant times \(n\), which ensures \(h\le N\) at every required step.

Here is an encoding on the complement of this failure event. In each dyadic interval replace every exponential \(e^{\lambda_i t}\) by zero for \(\lambda_i<-U\), and otherwise by the Taylor polynomial of degree \(\lceil 20 U\rceil\), where \(U=2L_2+C_a\ell\). The summands have absolute error at most \(e^{-U}\), since \(1\le t\le2\) and the remainder for \(\exp(-x)\) is bounded by \(x^{j}/j!\) at degree \(j-1\). The approximate denominator stays positive, and the approximate mean \(\widehat f\) has error at most \(e^{-L_2}/8\). Put \(\epsilon=e^{-L_2}\). Record all signs of comparisons of \(\widehat f\) with \(\theta\) and \(\theta\pm\epsilon/2\) for all candidate receivers. These are linear comparisons of \(O(U)\) common moment statistics, the polynomial coefficients of the two approximate sums, using the positive denominator. There are polynomially many comparisons, so the number of bits to specify their ternary sign pattern is \(O_a(U\ell)\) by the arrangement bound in [scalar_depth.md, Section 3](scalar_depth.md). It is not necessary to transmit any high-precision real number. For the zero query, two statistics suffice.

Only the pairs flagged by \(|\widehat f-\theta|\le\epsilon/2\) need further attention. Every flagged actual pair satisfies (3) and the proximity inequality of (5). There is at most one flagged actual cut for each distinct query by rational spacing. Apply Section 1 to the flagged actual pairs in each \(I\).

* Each factor depending on both variables accounts for fewer than \(u\) distinct queries, by Section 3. Each vertical factor contributes at most its degree. Send the correct signs for these pairs individually, using a representative label and a cut index, or the rational pair itself. Occurrences at other labels of an identical pair have the same sign.
* For each horizontal factor with actual flagged pairs, name its constant cut and give the runs of the true ternary sign on the sorted queries for this cut. There are \(O_a(h\ell)\) runs by [oscillation.md](oscillation.md), including equality runs. An identically zero comparison needs only one run.

The decoder can give the named constant cuts priority over the individual corrections, both taking priority over the approximate answers. A run on active receivers can be extended across intervening inactive entries. Locally invalid receivers can be assigned default states. Signs at inactive alternatives are immaterial. All lists are generated from the preceding table and fixed tape, so no list of which alternatives are active is sent. In fact the polynomial is needed only for the proof of the size bound.

This gives a description through the next layer of length
\[
                s'\ \le\ r(s+1)^2 \ell^{O_a(1)} .                \tag{10}
\]
Indeed \(L_2,u,U\) are \(h^2\) times at most a polylogarithmic factor, the number of intervals and factors is polylogarithmic, and each representative and run endpoint costs \(O_a(\ell)\) bits. Include the preceding table index, all list lengths and flags, and pad to the common budget. The same construction gives a public family of possible new tables, indexed by these descriptions, independent of the bit string.

## 5. Iteration and scope

Starting at \(s_0=0\), (10) gives \(s_j\le r^{2^j-1}\ell^{O_{a,j}(1)}\). For every fixed input bit string and tape the failure probability over the counts is at most \(jN^{-3}\). With uniform bits, an answer vector having at most \(5n/12\) errors covers a fraction at most \(e^{-n/72}\) of strings. Marginal accuracy at least \(2/3\) gives such agreement with probability at least \(1/5\) by Markov's inequality. For each tape this probability is at most \(DN^{-3}+2^{s_D}e^{-n/72}\), since the public target labels are fixed. This proves (1).

For (2) use the \(t\)-block reduction of [scalar_depth.md, Section 5](scalar_depth.md) with \(n=\lfloor N/8\rfloor\), \(P=t\lfloor n/t\rfloor\), independent counts in \(\{1,2\}\) for the \(2P+t\le3n\) ordinary slots, and the remaining copies of the filler. The \(4P+t+1\) possible labels are still polynomially many. The prefix proof is unchanged. Publicly guessing the \(s_{D-1}\)-bit description gives a protocol with joint success at least \(2^{-s_{D-1}}/2\) at communication \(O(tC)\) capped even for wrong guesses. The [strong direct product theorem for disjointness](https://arxiv.org/pdf/0908.2940#page=7) with \(t=\lceil(s_{D-1}+2)/\alpha\rceil\) as in that section yields \((s_{D-1}+1)C=\Omega(n)\), or \(s_{D-1}+1=\Omega(n)\) directly when the block length would be too small. This proves (2). One also has the same two bounds with \(rJ\) in place of \(r\) for a menu of \(J\) scalar directions satisfying the hypotheses per direction.

The proof uses a single scalar to order the keys for a given query sign, a univariate parameter for the analytic interpolation, and rational heights for the determinant and derivative estimates. General multidimensional queries lack those guarantees. For example, a rank-two score \(2xy-y^2\) routes a query at \(x\) to the sender \(y=x\) when the distinct labels are well separated. This can decode the designated bit in the Section 4 hard inputs by giving each target the identifier of the corresponding bit slot. Thus compressing every intermediate state on these fixed hard inputs cannot establish the general lower bound.
