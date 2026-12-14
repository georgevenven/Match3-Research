# A polynomial lower bound at every fixed depth and fixed score dimension

The dimension of a query-key dot product can exceed one. In this setting there need not be a common ordering of senders or a common sequence of highest scores. Here we give a different argument, based on a covering lemma for rational points, differentiation on an implicit set, and random multiplicities. The result uses logarithmic-bit rational operands and an upper bound on score **spread**. It allows exact ties at rounding boundaries.

## Theorem

For sufficiently large \(N\), fix a depth \(D\ge1\), a positive integer \(d\), and \(a\ge1\). Consider bidirectional, position-free attention on **exactly** \(N\) rows with arbitrary local maps and arbitrary retained local state. Allow any input-independent randomness for which equal symbols evolve identically on each fixed tape. Each layer uses at most \(r\ge1\) scalar reads, each of the form
\[
           f(q)=\frac{\sum_i m_i w_i v_i e^{q\cdot k_i}}
                         {\sum_i m_i w_i e^{q\cdot k_i}},
     \qquad q,k_i\in\mathbb Q^d.                                \tag{1}
\]
Here \(i\) ranges over present symbols, \(m_i\) counts copies, and \(w_i,k_i,v_i\) are functions of the sender state shared across receivers. The query and a strictly increasing list of cuts are functions of the receiver state. The read returns any function of all the ternary comparisons of (1) with those cuts. Each output coordinate of a vector-valued head counts as one read. Assume on every input and tape that

* query coordinates, key coordinates and cuts are rational with numerator and denominator of magnitude at most \(N^a\) in lowest terms,
* \(|v_i|\le N^a\), and for every cut \(\theta\), each nonzero \(|v_i-\theta|\) is at least \(N^{-a}\),
* the positive factors \(w_i\) have ratio at most \(N^a\), and for each actual query \(\max_i q\cdot k_i-\min_i q\cdot k_i\le B\).

These hypotheses hold, for example, for bounded-spread dot products on common polynomial-sized fixed-point grids with polynomial value magnitudes. No gap of \(f(q)\) from a cut is assumed. Internal rounding of each normalized weight is outside (1). A word alphabet with no arithmetic hypotheses need not satisfy these conditions.

Let \(\ell=\log(2N)\). For Boolean all-row Match3 modulo \(N^4\), with either index convention and arbitrary repetitions, success probability at least \(2/3\) **at each row** on every input implies
\[
                   N\le [r(1+B)\ell]^{O_{a,d,D}(1)} .            \tag{2}
\]
In particular, any \(B=N^{o(1)}\) gives a polynomial lower bound on \(r\), hence on \(mpHD\) when \(r\le Hm\). There is also a version with an unrestricted last layer and joint correctness. Neither version gives a dimension-independent exponent. For \(d=1\), [rational_depth.md](rational_depth.md) gives explicit exponents and allows arbitrary spread subject to the height assumptions.

Here is the main observation. Approximate the exponential sums with a polynomial, and describe every decision except comparisons within an exceptionally small tolerance. The latter are rational points \((q,\theta)\) close to a level set. On a fixed smooth piece, one of two things happens. Either there are very few different exponential functions up to constant factors, so all signs there have a short description, or many of the derivatives cannot vanish simultaneously without determining many independent counts. This forces any unresolved point close to a set of **lower dimension**. The determinant method then puts the rational points exactly on a short list of polynomial equations. Crucially, the bit length of each individual equation depends only polylogarithmically on \(N\), even when there are many equations. That lets us apply the same probability estimate after several reductions of dimension.

We use \(\operatorname{poly}(\cdot)\) for a polynomial upper bound with constants depending only on \(d,a\), and additionally the fixed number of steps where indicated. A small quantity of the form \(\exp[-\operatorname{poly}(\cdot)]\) can be chosen with a sufficiently large fixed polynomial. We specify the order of these choices. “Height in bits” for integer polynomials is the logarithm of two plus the largest absolute coefficient, up to a constant factor. Rational heights use the maximum of the numerator and denominator.

## 1. A covering fact for nearby rational points

We use one quantitative real algebraic geometry result. The [Binyamini–Novikov form of the Yomdin–Gromov lemma, Theorem 1](https://arxiv.org/pdf/1802.07577#page=2) covers a semialgebraic subset of a fixed-dimensional unit cube of dimension \(\mu\) by \(\operatorname{poly}(\beta,R)\) images of \(C^R\) maps on \((0,1)^\mu\), where \(\beta\) bounds the sum of the degrees in the description. Each derivative of multi-order \(\alpha\), through order \(R\), has sup norm at most \(\alpha!\). The coefficients of the defining polynomials may be real. We only need an upper bound polynomial in both parameters. In particular, taking \(R=1\) bounds the number of connected components by a polynomial in \(\beta\), since each chart has connected image.

Let \(p=d+1\). The following fact is useful for each \(1\le b\le p\). Let \(Y\) be a semialgebraic set inside \((-2N^{a+1},2N^{a+1})^p\) of dimension at most \(b-1\), described by polynomials of total degree sum at most \(\beta\). Project onto any fixed \(b\) coordinates by \(\pi\). There is a number
\(\rho=\exp[-\operatorname{poly}(\ell)]\), independent of \(\beta\), such that rational \(b\)-tuples of the permitted heights within sup distance \(\rho\) of \(\pi Y\) lie on the union of at most \(\operatorname{poly}(\beta,\ell)\) nonzero integer polynomials, each of degree and height in bits \(\operatorname{poly}(\ell)\). Only points in the original coordinate bounds are in question.

To prove it, rescale to the unit cube by a rational affine map with polynomially bounded integer denominator, using a larger integer box if needed. The transformed rational heights in bits are \(O_a(\ell)\). For \(b=1\) there are at most \(\operatorname{poly}(\beta)\) points in \(Y\), and each projected point is within \(\rho\) of at most one permitted rational by spacing. The same argument applies to a zero-dimensional set for any \(b\).

For \(b\ge2\) and \(1\le\mu=\dim Y\le b-1\), take monomials in the \(b\) projected coordinates of individual degrees \(\le L\), with \(L=\lceil C_{a,p}\ell^b\rceil\) and \(M=(L+1)^b\). Choose \(R\) of order \(M^{1/(b-1)}\) with small fixed constant so \(\binom{R-1+\mu}{\mu}\le M/2\). Then \(R/(L\ell)\) tends to infinity. Subdivide each parameter cube into boxes of side at most \(1/(8p(bL+1))\), still using polynomially many boxes. For each monomial composed with the projected chart, its derivatives divided by the multi-index factorial are at most \((bL+1)^j\) in order \(j\le R\). This follows by distributing the derivatives among at most \(bL\) factors with the given normalized derivative bounds. Taylor expansion about the box center, through order \(R-1\), therefore has error at most \(4^{-R}\) on the box by the directional Taylor remainder. We need no derivative control at an excluded outer endpoint.

For \(M\) rational points each close to the image of this box, the monomial evaluation matrix is within \(4^{-R}+O(bL\rho)\) entrywise of a matrix of rank at most \(M/2\), since all those Taylor polynomials use the same parameter monomials. Take \(\rho\) sufficiently small that this error is at most \(2^{-R}\). The determinant has magnitude at most \(2^M M! 2^M 2^{-RM/2}\), by expanding its columns, since at least \(M/2\) error columns are required and the approximating entries are bounded by two. Any nonzero determinant has magnitude at least \(\exp(-O_{a,p}(ML\ell))\) by clearing the \(b\) individual rational denominators to power \(L\) in each row. Thus all \(M\)-row minors vanish. The rank is less than \(M\) also when there are fewer points. A nonzero integer relation follows by clearing denominators on independent rows and taking maximal minors with one extra column. Its height in bits is \(O_{a,p}(ML\ell+M\log M)\). Undoing the rational affine rescaling preserves the polylogarithmic bounds. Take the minimum \(\rho\) and maximum degree and height bounds over the finitely many dimensions and projections. This proves the covering fact, including for projections of sets that are themselves given in higher dimension.


## 2. The regular pieces and their descriptions

Work in the coordinates \(x=(q,\theta)\in\mathbb R^p\). Keep systems of \(p-b\) integer equations \(P_j(x)=0\) of the polylogarithmic degree and height in bits from Section 1, with a specified nonzero \((p-b)\)-row Jacobian minor in the dependent coordinates. The other \(b\) coordinates are called free, and \(\pi\) projects onto them. Take the regular locus \(U\) where this minor does not vanish, inside a large open integer box containing \([-N^a,N^a]^p\) in its interior with room at least one. We take, for instance, the box of radius \(\lceil N^a\rceil+2\). The condition \(\Delta\ne0\) on a minor is the strict polynomial inequality \(\Delta^2>0\). Initially there are no equations, the minor is one and \(b=p\). Each connected component is an analytic manifold of dimension \(b\), locally graphed over the free coordinates. There are \(\operatorname{poly}(\ell)\) components by Section 1. One can specify a component by its index in a fixed enumeration. Only the existence of short descriptions is used.

The rule for descent is the following. Suppose a set of rational points of \(U\) has projections within \(\rho\) of projections of at most \(\operatorname{poly}(h,B+1,\ell)\) semialgebraic sets of dimension at most \(b-1\), each of complexity \(\beta=\operatorname{poly}(h,B+1,\ell)\) as in Section 1. Here \(2\le h\le N\) is an integer parameter. Then the points are covered by \(\operatorname{poly}(h,B+1,\ell)\) new systems of the same kind with \(b-1\) free coordinates. Indeed each covering equation \(P(\pi x)=0\) is nonzero as a polynomial in the free coordinates. At any of its roots there is a partial derivative of some order, possibly order zero, vanishing there with a nonzero first partial derivative there. To see this, take a derivative of minimum order with nonzero value and undo one differentiation. Use that vanishing polynomial as the new equation, declaring the coordinate of its nonzero derivative dependent. The new minor is a product up to sign, by block triangularity. Enumerating the choices costs only a polylogarithmic factor. The derivative polynomials have degree and height in bits \(\operatorname{poly}(\ell)\) independent of \(h,B\). Enlarge the fixed bound for system descriptions to include all these derivatives. No degree growth depending on the number of points or the complexity \(\beta\) is introduced into the new equations.

There are at most \(\exp(\operatorname{poly}(\ell))\) possible individual systems and component indices. Each descent decreases \(b\). At \(b=0\) there are at most \(\operatorname{poly}(\ell)\) points in the regular locus of one system. Their signs can be specified separately, even if some of the actual labels have identical queries.

We will use an elementary way of avoiding the complexity of describing a component by inequalities. For any real polynomial \(G\) in \(x\), the levels \(G=\delta\) in \(U\) have dimension at most \(b-1\) except for finitely many \(\delta\). Indeed, a level having dimension \(b\) contains a relatively open piece, so by analyticity \(G\) is constant on a component. The open-piece assertion also follows in local free coordinates from the fact that a semialgebraic set of full dimension has interior. Equivalently one can cover a full-dimensional level by smooth charts and use a regular point of a full-rank chart. There are finitely many components. In particular, on any component where \(G\) is nonconstant, **any finite set of its zeros** is arbitrarily close to the union of two levels \(G=\pm\delta\) of dimension at most \(b-1\) in all of \(U\), for one sufficiently small positive \(\delta\). At each zero choose a nearby point in the same small graph patch with nonzero value, and use continuity along the patch. We can take a common \(\delta\) since there are finitely many specified points. This use of real levels incurs no height cost in the covering fact.

## 3. Many distinct key functions on a component

Fix the bit string, tape, candidate table, and hence all actual sender labels for the probabilistic argument. Use independent ordinary counts uniform in \(\{1,2\}\) and a remaining positive filler count as in [oscillation.md](oscillation.md). Normalize the \(w_i\) as in [rational_depth.md](rational_depth.md) and subtract a fixed occupied key \(k_*\) from all keys. Put
\[
       g_i(x)=q\cdot(k_i-k_*), \qquad
       F(x)=\sum_i m_i w_i(v_i-\theta)e^{g_i(x)} .                 \tag{3}
\]
Thus the actual comparisons are signs of \(F\), with \(|g_i(x)|\le B\) at all actual demand points. The formula defines an analytic function off those points as well. All exponents are rational linear forms with coefficients of height \(O_a(\ell)\) in bits.

On a connected component \(V\) of one regular locus \(U\), group the exponents according as their difference is constant on \(V\). If \(\theta\) is constant there, drop all terms with \(v_i=\theta\) on \(V\) before grouping. This choice is independent of the counts. If there are fewer than \(h\) groups then **all** signs on that component have a short description. Choose one representative of each group. For real constants \(a_j,b_j\) unknown to the decoder the function there is
\[
                   \sum_{j<h} (a_j-\theta b_j)e^{g_j(x)} .
\]
The representative sender labels and anchor can be named in \(O(h\ell)\) bits, since the public set of possible labels has size \(O(N)\). After these choices the signs are comparisons of \(O(h)\) unknown reals with polynomially many fixed linear forms. Their entire ternary sign vector costs \(O_a(h\ell)\) bits by the arrangement bound in [scalar_depth.md, Section 3](scalar_depth.md). We can include all possible labels and cuts in this comparison list. The component need not be navigated by the network. The description is an information bound.

Now suppose \(b\ge1\) and there are at least \(h\) groups. Choose a fixed representative from each of \(h\) distinct groups. At least \(h-1\) of these are ordinary symbols. Make these choices using a fixed rule, before seeing the counts. The following derivative argument uses **only those \(h\) representatives**. The total number of other symbols is irrelevant.

### A nonzero determinant on the component

On \(U\) let \(D_z\) be differentiation along the local graph in the direction \(z\in\mathbb Z^b\) of the free coordinates. By implicit differentiation this is a vector field with rational function coefficients and common denominator the chosen Jacobian minor \(\Delta\). The numerators and denominator have integer coefficients, degree and height in bits \(\operatorname{poly}(\ell)\).

There exists one direction \(z\) with \(\|z\|_\infty\le h^2+2\) in which the \(g_i-g_j\) for selected pairs, and also \(\theta\) when nonconstant, all have nonzero derivative at a common point of \(V\). Each of these nonconstant analytic functions has nonzero differential on a dense open subset of the connected component. At a point of their intersection, avoid the finitely many proper hyperplanes of forbidden directions. A grid of side length greater than the number of hyperplanes suffices by counting coordinate slices.

If \(\theta\) varies on \(V\), consider the list
\[
               e^{g_j},\quad \theta e^{g_j},\quad 1\le j\le h .    \tag{4}
\]
If \(\theta\) is constant, use just the exponentials. Write \(u=2h\) or \(u=h\), respectively. In the \(u\)-by-\(u\) matrix of derivatives \(D_z^l\) for \(0\le l<u\) take out \(e^{g_j(x)}\) from each associated column. The resulting matrix \(A(x)\) has rational function entries. It has determinant **not identically zero** on \(V\).

For completeness, take the local straight line in free coordinates in the chosen direction. Along its lift the coordinate functions are algebraic analytic germs over \(\mathbb C(t)\), where \(t\) is the line parameter. One explanation is to adjoin the dependent germs to \(\mathbb C(t)\). If this finitely generated extension had positive transcendence degree, a derivative with respect to one element of a transcendence basis, fixing the others and \(\mathbb C(t)\), would extend over the finite algebraic extension by differentiating minimal polynomials in characteristic zero. Applying it to the defining equations, the nonsingular dependent Jacobian would force it to annihilate every generating germ, a contradiction.

Exponentials of algebraic germs with pairwise nonconstant differences are independent over the algebraic germs. Otherwise take a shortest relation, divide by one term, and differentiate. Differentiation preserves algebraicity. Minimality forces each remaining summand to be constant, so the exponential of a nonconstant algebraic germ would be algebraic. Locally invert the latter germ at a nearby regular point avoiding poles and zeros of the nonzero coefficient germs. The inverse is algebraic by interchanging variables in a polynomial relation. This would make \(e^t\) algebraic over \(\mathbb C(t)\), which is impossible by dominance of the largest exponential on the positive real axis after clearing denominators. Thus (4) is independent over constants, since \(1,\theta\) are independent there when the pair is used. The Wronskian of independent analytic germs is not identically zero by the leading-order argument of [rational_depth.md, Section 2](rational_depth.md). This proves the determinant assertion. It does **not** require the determinant to be nonzero at every point.

Clear its denominators, obtaining a polynomial \(W(x)\) with degree and height in bits \(\operatorname{poly}(h,\ell)\). Here and below the polynomial dependence holds even though we take many derivatives. Indeed write \(D_z=\Delta^{-1}\sum_j U_j\partial_j\) and iterate
\[
                     H\longmapsto D_z H + (D_z g_i) H
\]
starting at \(1\) or \(\theta\). At stage \(l\) clear \(\Delta^{2l}\) and the fixed denominators of \(g_i\) raised to power \(l\). Each differentiation increases polynomial degree by \(\operatorname{poly}(\ell)\) and logarithmic coefficient norm by \(\operatorname{poly}(\ell)+O(\log(2h))\), using sum of absolute coefficients and the quotient rule. Thus the determinant, by its expansion, has the asserted bounds. At a rational point of the permitted height with \(W\ne0\), every entry and every inverse entry of \(A(x)\) has magnitude at most \(\exp(\operatorname{poly}(h,\ell))\), by rational evaluation and Cramer's rule. The same calculation bounds \(D_z^l x_j\) and the derivatives of every \(g_i\), selected or otherwise, through order \(2h\).

All actual demand points on \(V\) with \(W=0\) are covered by the descent rule of Section 2. If \(W\) is constant nonzero there are none. Otherwise apply the nearby-level observation to the polynomial \(W\), with sets \(W=\pm\delta\) in \(U\). The polynomial \(W\) itself is **not** added to the next system.


### The random count estimate

At a fixed rational demand point of \(V\) with \(W\ne0\), the vector
\((D_z^l F(x))_{0\le l<u}\) cannot be too small except with low probability. More precisely, for a sufficiently large \(P_1=\operatorname{poly}(h,1+B,\ell)\),
\[
     \Pr\left[\max_{0\le l<u}|D_z^l F(x)|\le e^{-P_1}\right]
                           \le (h+1)2^{-(h-1)}.                    \tag{5}
\]
Fix the ordinary counts except for the chosen ordinary representatives. There are at most \(h+1\) possible filler counts, by the sum constraint. For each proposed filler count compare two solutions. Their difference, after multiplying the derivative vector by \(A(x)^{-1}\), gives precisely the differences in coefficients of the selected columns, including the \(e^{g_j(x)}\) factors. With the paired list (4), a changed count changes the second coefficient of its pair by at least \(N^{-a}e^{-B}\) in magnitude. In the constant-cut case a changed selected count changes its coefficient by at least \(N^{-2a}e^{-B}\) by the deletion rule. Both contradict the inverse bound once \(P_1\) is sufficiently large. Thus each filler count allows at most one assignment. This proves (5) on the original independent ordinary counts.

For a fixed symbol choice, tape and preceding table, we may impose the complementary derivative bound simultaneously on **all** the systems and components above and all the rational demands in question. The union costs \(\exp(\operatorname{poly}(\ell))\) times the right side of (5). This includes a polynomial number of possibilities for each coordinate of \(x\) in fixed dimension. The representatives, the component, the analytic direction and the determinant test can be determined from this information and the actual sender list, independently of the counts. Ignore cases in which the promised numerical restrictions do not hold at the actual labels. No assumption on the activation of an inactive alternative is needed.

## 4. Turning derivatives into a dimension drop

Here is why a sufficiently close comparison at a point not already handled above descends by one dimension. We give details because the scale must be uniform even near singularities of the equations and the count-dependent level polynomial can have real coefficients.

At a regular rational point \(x\) of the permitted height and for the chosen direction \(z\), there is a lifted analytic line \(x(t)\) through \(x=x(0)\), with free coordinates \(\pi x+t z\), on a complex disk of radius at least \(\exp(-\operatorname{poly}(\ell))\). We take \(h\le N\). Throughout this disk the point stays within a prescribed \(N^{-C_a}\) of \(x\), where \(C_a\) may depend on \(p\) as well. To verify the claim, the inverse dependent Jacobian at \(x\) has norm at most \(\exp(\operatorname{poly}(\ell))\) by rational height, and derivatives of the polynomials through order two on the unit complex polydisk about \(x\) obey the same type of bound. With free coordinates fixed at \(\pi x+tz\), map dependent coordinates \(y\) to
\[
                     y-J(x)^{-1}P(\pi x+tz,y)
\]
using the vector of defining equations and the dependent Jacobian at \(x\). On a ball about the original dependent coordinates of sufficiently small radius \(\exp(-\operatorname{poly}(\ell))\) the map is a contraction of ratio at most \(1/2\), and its center moves by at most half that radius on taking the \(t\)-disk sufficiently small. The fixed point is analytic by uniform convergence of the analytic iterations on smaller disks. This also keeps the minor nonzero. In the absence of dependent coordinates the straight line works directly. On the real interval the lift stays in the component.

Choose \(C_a\) so that all \(g_i\) change by at most one there. Hence \(F(x(t))\) is bounded by \(\exp(B+O_a(\ell))\) on the disk. Its first \(u\) derivatives at zero are the derivatives used in (5). Let \(\rho\) be the scale in Section 1. Whenever (5)'s small-derivative event fails, there is a real point \(x(t)\) in the same component within sup distance \(\rho/2\) of \(x\) and with
\[
                           |F(x(t))|> e^{-P_2}                    \tag{6}
\]
for a common \(P_2=\operatorname{poly}(h,1+B,\ell)\). Indeed shrink the disk so that all its points have this distance bound or better, retaining a radius of the form \(\exp(-\operatorname{poly}(\ell))\) by the preceding contraction argument. Write \(R\le1\) for the resulting radius and \(M_F\) for the upper estimate on \(|F|\), increased to at least one. If all samples at \(t=j\epsilon\), \(0\le j<u\), have absolute value at most \(e^{-P_2}\), then Taylor interpolation to order \(u-1\) gives for each \(l<u\)
\[
 |D_z^l F(x)|\le l!\epsilon^{-l}\,u(u+1)^u
                 \big(e^{-P_2}+2 M_F(u\epsilon/R)^u\big).
\]
This uses \(u\epsilon<R/2\), Cauchy's estimate and the elementary coefficients of the Lagrange basis on the integers \(0,\ldots,u-1\). First choose \(\epsilon=\exp[-\operatorname{poly}(h,1+B,\ell)]\) small enough that the second term after multiplication is \(\le e^{-P_1}/3\), possible since \(u-l\ge1\). Then choose \(P_2\) large enough for the first term. This contradicts the required derivative. All these choices are uniform upper or lower estimates for the specified system complexity.

Replace each \(e^{g_i}\) by a common Taylor polynomial in \(g_i\) of degree \(\operatorname{poly}(h,1+B,\ell)\), obtaining a real polynomial \(G(x)\) approximating \(F(x)\) to error at most \(e^{-P_2}/100\) throughout the neighborhoods just used at all actual demands. The exponential remainder on real \([-B-1,B+1]\) is bounded by \(e^{B+1}(B+1)^j/j!\) at degree \(j-1\). This gives the prescribed error including the polynomial factors from values, cuts and counts. The degree can be chosen identically for all systems, by taking worst-case bounds for at most \(p\) equations and the fixed \(\rho\). In particular the degree and tolerance are chosen **before** the descent. They do not grow in response to the individual polynomials returned by Section 1.

Consider an actual comparison with \(|G(x)|\le e^{-P_2}/10\). If it is on \(V\) with many groups and \(W(x)\ne0\), then (6) gives a nearby point with \(|G|>9e^{-P_2}/10\). Choose a common real \(\delta\in(e^{-P_2}/3,2e^{-P_2}/3)\) such that \(G=\pm\delta\) in \(U\) have dimension at most \(b-1\), using Section 2. The continuous lifted segment reaches one of these levels within \(\rho\) of \(x\). Their complexity is polynomial in \(h,1+B,\ell\), even though \(G\) depends on all the counts. Section 1 and the descent rule now apply. Together with the \(W=0\) case this deals with every such comparison on \(V\).

## 5. Encoding and iteration

Use the hard symbols with \(n=\lfloor N/8\rfloor\) independent bits from [oscillation.md](oscillation.md), with two ordinary choices per bit slot and all other ordinary and filler labels fixed. Let \(2^s\) bound the family of preceding tables. Initially there is one table. Each table assigns a state to every possible label, including unused alternatives. Fix the bit string and the network tape. For each table take the simultaneous estimate following (5) on the original distribution of the counts, irrespective of the event of arrival at this table. A union over the tables and at most \(r\le N\) reads succeeds with probability at least \(1-N^{-3}\) if
\[
                  h=\left\lceil C(s+\ell^{C'})\right\rceil
\]
with sufficiently large fixed constants. In particular we take a union over the possible **individual** systems of bounded description length, never over all collections of covering polynomials returned by a descent. This is why even a polynomial number of such polynomials in \(h\) is permissible.

On success, first communicate the signs of \(G\) and \(G\pm e^{-P_2}/10\) at all candidate queries and cuts of a read. For inactive alternatives discard any locally invalid numerical lists and assign defaults. Adjoin a known constant coordinate for the shifts. This gives linear comparisons of the \(\operatorname{poly}(h,1+B,\ell)\) unknown coefficients of a polynomial in fixed dimension against polynomially many known vectors. Thus all signs cost \(\operatorname{poly}(h,1+B,\ell)\) bits by the arrangement argument. This settles every actual demand except those flagged by \(|G|\le e^{-P_2}/10\). On the initial regular locus, and successively in the new systems, use the short sign descriptions for components with fewer than \(h\) groups. For the other components apply the two descents of Sections 3 and 4 to the remaining flagged points. At dimension zero give signs individually by representative indices. At most \(p\) descents are needed along any path. The total number of resulting systems, even after branching at each step, is \(\operatorname{poly}(h,1+B,\ell)\) since \(p\) is fixed.

Each terminal statement is valid for all the actual demands in its specified component or for its explicitly named point. Thus one may simply list these statements, extending signs over inactive entries arbitrarily. No membership list of active labels is sent. In case of overlap on actual demands all applicable true signs agree. Give a default for an uncovered inactive point. All possible polynomials defining the regular systems can be named in \(\operatorname{poly}(\ell)\) bits each. The high-degree polynomials \(G,W\) used to find the covers are not part of these systems. The local row update is fixed once the tape, preceding table and comparison answers are specified. Include the previous table index, flags and list lengths, and pad to a common budget. The description length through the new layer satisfies
\[
                        s'\le r\,\operatorname{poly}(s+1,1+B,\ell). \tag{7}
\]
If \(h>N\) a direct list of bits and counts already fits this type of budget. If \(r>N\) (2) is immediate. Iterating (7) gives \(s_D\le [r(1+B)\ell]^{O_{a,d,D}(1)}\) and failure probability at most \(DN^{-3}\) for any fixed bit string and tape.

The public target answers are the original \(n\) independent bits. Correctness at each target with probability at least \(2/3\) gives probability at least \(1/5\) of at most \(5n/12\) errors under uniform bits. On every tape that probability is bounded by \(DN^{-3}+2^{s_D}e^{-n/72}\) by the binomial tail and the number of possible descriptions. Hence \(s_D=\Omega(n)\), proving (2). The same proof for the \(t\)-block labels of [rational_depth.md, Section 5](rational_depth.md) shows that if only the prefix of \(D-1\) layers satisfies these assumptions, joint correctness and one-target communication cost \(C\) for the last layer imply
\[
                   C\,[r(1+B)\ell]^{O_{a,d,D}(1)}\ge N .
\]
This last extension uses the communication direct product bound explained there.

The exponents in (7) depend on the score dimension. The approximation cost also depends polynomially on the spread. Replacing the fixed dimension by a growing width, or taking spread polynomially large with no further restriction, need not give a nontrivial inequality here. In particular this proof does not establish the square-root claim for unrestricted transformers.
