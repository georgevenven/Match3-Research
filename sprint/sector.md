# A depth-uniform obstruction for scalar attention with moving thresholds

The restrictions in [uniform_grid.md](uniform_grid.md) concern the arithmetic of one read. We remove the loss from a large key span while allowing arbitrary query-dependent lists of rational cuts. The method gives a small positive exponent. For small key grids the earlier bound is stronger.

## Theorem

Use the model of [uniform_grid.md, equation (1)](uniform_grid.md). In every charged scalar read all receivers use one full sender table. Keys are indices on a grid of at most \(N^a\) steps. The effective query in grid units and all thresholds have rational height at most \(N^a\). For the actual sender factors \(a_i>0\) and weighted values \(a_iv_i\), one common rescaling of both lists gives integer numerators of magnitude at most \(N^a\) over one denominator at most \(N^a\). There is no bound on the number of cuts beyond the height bound. Reads make exact ternary comparisons **after** normalization. Local maps can be arbitrary and the state may retain earlier information.

For fixed \(a\ge1\) there is a constant \(\zeta_a>0\) such that Boolean Match3 modulo \(N^4\), with probability at least \(2/3\) of the correct answer at a designated row of each input, requires
\[
        C+N^{1-\zeta_a}\sum_\lambda 1\ \ge\ \Omega_a(N).           \tag{1}
\]
The sum is over the scalar reads in the first \(D-1\) layers. The last layer has a one-target communication budget \(C\) as in [interactive_depth.md](interactive_depth.md). It may instead be included in the sum when eligible, with \(C=0\). The exponent and constants are independent of depth. This applies to distinct inputs with either index convention and permits positional local maps. There is no additional spread restriction. In particular the ratio of the largest to smallest unnormalized mass can be exponentially large. This does not treat a general dot product of independently varying vector queries and keys. It does not treat internal floors on the normalized weights.

### Overview of the proof

The parties simulate all cuts on all actual and candidate queries using the public alternative states of [residue_span.md, Section 2](residue_span.md). Preliminary tests leave near pairs \((t,\theta)\) on algebraic curves. Horizontal components use [window.md](window.md). For a moving component, two candidate sender tables that are ambiguous on many of the same comparisons have differences with two small exponential sums linked by an algebraic branch. We will show that after a thin band of coefficients is fixed, the low-frequency parts of **both** sums have many exactly vanishing moments. To do this we continue one branch into a sector of opening greater than \(\pi\), after centering at the frequency cutoff. This gives a power gain near zero. An integer derivative test converts the gain into linear restrictions on the two lists of coefficients. The final list argument uses no bound on the complexity of a local function.

All assertions below are asymptotic. Constants depending only on fixed height and degree bounds are harmless. Write \(\ell=\ln(2N)\) and use \(\ell^{O_a(1)}\) for a fixed positive polynomial bound in \(\ell\).

## 1. Public comparisons on curves of bounded degree

Use [uniform_grid.md, Section 5](uniform_grid.md) to normalize, exchange the active extreme indices and handle zero queries. Use the two query signs separately. In one dyadic interval write \(t=|q|/Q\in[1,2]\), with \(Q\) a positive dyadic power of polynomial height. Use the public list of at most \(2N\) possible key indices from the two alternatives per row. After reflection and subtraction of the active extreme, the frequencies in the list are
\[
       \lambda_i=Q j_i,\qquad 0\le j_1<\cdots<j_s,\quad s\le2N.
\]
Discard hypothetical indices outside the active range. After normalization each side announces a common denominator of its own active coefficients and we multiply both lists by the product of the denominators. These cost \(O_a(\ell)\) bits, since each denominator can be taken to divide the common one. Thus
\[
  T(t)=\sum_i a'_i e^{-\lambda_i t},\qquad
  Z(t)=\sum_i b'_i e^{-\lambda_i t}
\]
have integer coefficient pairs bounded by \(N^{O_a(1)}\), split between the two parties. Here \(b'_i\ge0\), \(b'_1\ge1\), \(j_1=0\). Use the notation \(T,Z\) also for their entire extensions. The comparison is the sign of \(T(t)-\theta Z(t)\). The number of distinct candidate queries is at most \(2N\). Distinct \(t\)'s are separated by \(N^{-O_a(1)}\).

First resolve all comparisons except for a public flagged set satisfying \(|T(t)/Z(t)-\theta|\le e^{-\ell^{c_a}}\), for a sufficiently large fixed \(c_a\). This costs \(\ell^{O_a(1)}\) bits, by the Taylor approximation and linear point location in [uniform_grid.md, Section 5](uniform_grid.md), with a sufficiently large polylogarithmic precision. One can also directly exchange rounded Taylor coefficients at this preliminary step. Each \(t\) has at most one flagged threshold by rational spacing. All flagged pairs in each of eight equal subintervals of \([1,2]\) lie on a nonzero integer polynomial of degree and logarithmic height at most \(\ell^{O_a(1)}\), by [rational_depth.md, Section 1](rational_depth.md). This polynomial can be computed using the public flagged set only, by clearing a maximal minor. Its primitive irreducible factors over \(\mathbb Q\) have the same type of height bound by the univariate substitution argument there.

We can afford to resolve \(O_a(\sqrt N\,\ell^{O_a(1)})\) flagged pairs individually. After doing so, we may assume **constant total degree** \(d_*=O_a(1)\) for every factor used. Here is the detail. Divide each subinterval into \(\lceil\sqrt N\rceil\) pieces and repeat the determinant estimate for the \((d_1+1)^2=m\) monomials \(t^i y^j,\ 0\le i,j\le d_1\), for a sufficiently large constant \(d_1=d_1(a)\). On disks of radius \(1/2\) about the midpoints, \(T,Z\) have polynomial upper bounds independent of the largest frequency. After multiplication of the rows by \(Z(t)^{d_1}\), the analytic determinant bound is
\[
   (m!)^2 N^{O_a(md_1)} (O(N^{-1/2}))^{m(m-1)/2}.
\]
For the rational cuts, a nonzero minor has magnitude at least \(N^{-O_a(md_1)}\) before and after this row scaling. The perturbation in returning to the rational cuts is at most \(N^{O_a(md_1)}e^{-\ell^{c_a}}\). Taking \(d_1\) large enough forces a nonzero relation of total degree at most \(d_*=2d_1\) on each piece. A global irreducible factor of higher degree has no common component with this relation, since both are rational. Bézout bounds the intersections by the product of the degrees. This gives the asserted total. Equivalently, coprimality over \(\mathbb Q\) here implies coprimality over \(\mathbb C\), by taking all conjugates of a common absolute factor or using the rational resultant. A global factor in \(t\) alone also costs only its degree in points. A horizontal factor with rational points gives a single constant cut, handled by [window.md](window.md) at cost \(\widetilde O_a(N^{6/7})\).

We process separately the remaining polylogarithmically many irreducible factors \(P(t,y)\) of total degree at most \(d_*\), each depending on both variables. Assign a pair on several factors to any one of them. Write \(d=\deg_y P\ge1\) and
\[
                 P^h(t,X,Y)=Y^d P(t,X/Y)
\]
as a homogeneous polynomial in the last two variables. For every rational pair \(x,y\), not both zero, \(P^h(t,x,y)\) is a nonzero polynomial in \(t\). Indeed a finite rational constant root would force a horizontal factor, and for \(y=0\) this follows from the leading coefficient.

## 2. Scales and the comparison of two completions

Let \(D_0\ge1\) bound the number of complex roots, counted with multiplicity, of the leading coefficient in \(y\) times \(\operatorname{Res}_y(P,P_y)\) as a polynomial in \(t\), uniformly in \(P\). For example \(D_0=4(d_*+1)^2\) suffices. Put
\[
 \begin{split}
 e&=1/(10^5(D_0+1)),\qquad K=N^{4/5},\qquad B=K N^{-e},\\
 g&=\lceil N^{1/20}\rceil,\qquad h=\lceil N^{2/3}\rceil,\\
 u&=\lceil N^{47/50}\rceil,\qquad L=u\ell^3,\qquad v=\lceil4\sqrt{2Nu}\rceil .
 \end{split}                                                        \tag{2}
\]
Here \(e\) is a small positive exponent, and \(\exp\) denotes the exponential function.

At a stage of [window.md, Section 3](window.md) the two coefficient vectors up to an initial prefix are public. If fewer than \(g\) terms remain, exchange them and stop. Let \(H\) be the frequency of the \(g\)-th term of the remaining suffix. Choose \(b'\in H+[K,2K]\) by the averaging argument there and exchange the two lists on the band \([b'-B,b'+B]\). The block now in question is the suffix through \(b'+B\). The sum of the band sizes over disjoint successive blocks is \(O(NB/K)\), by the overlap argument of [window.md, Section 5](window.md).

Call a node near for a candidate completion if
\[
               |\exp(Ht)(T(t)-\theta Z(t))|\le\exp(-L).             \tag{3}
\]
Suppose two integer completions agree on the prefix and the band, have the stated coefficient bounds, and are near at \(u\) or more common nodes on \(P(t,\theta)=0\). Write \(A_i,B_i\) for the differences of the two coefficients at term \(i\). We will prove
\[
             \sum_{\text{block}} A_i j_i^k=
             \sum_{\text{block}} B_i j_i^k=0
                      \qquad(0\le k<h).                            \tag{4}
\]
No positivity of the difference coefficients is imposed. The estimates are uniform over all pairs of completions. In particular, we need no information about which alternative states are jointly realizable.

## 3. Removing positive exponents far above the anchor

At the common nodes
\[
         \left|\sum_{i\ {\rm in\ suffix}}
                (A_i-\theta B_i)\exp((H-\lambda_i)t)\right|
                    \le2\exp(-L).
\]
We claim \((A_i,B_i)=(0,0)\) whenever \(H-\lambda_i>B\). The number of positive exponents is less than \(g\). Omit zero pairs. For a proposed nonzero pair at such an \(i\), order the remaining positive modes with \(i\) last. On a regular real branch \(y=\phi(t)\), let
\[
                 f_j(t)=(A_j-\phi(t) B_j)\exp((H-\lambda_j)t)
\]
for this ordered list of length \(m<g\). Every initial Wronskian is nonzero as a function. Indeed no nonzero rational linear polynomial in \(\phi\) vanishes identically. Exponentials with distinct real exponents are linearly independent over algebraic functions, by the growth argument of [rational_depth.md, Section 2](rational_depth.md). This applies on every branch, also when the curve splits over \(\mathbb C\), since an identically constant branch would force a factor in \(y\) alone over \(\mathbb Q\).

Here are details of the uniform bounds needed for Rolle's theorem. Strip each exponential from its Wronskian column. Implicit differentiation as in [rational_depth.md, Section 2](rational_depth.md), clearing powers of \(P_y\) and the exponent denominators in each column, gives integer numerators of degree \(O_a(g^2)\) and log coefficient norm at most \(g^2\ell^{O_a(1)}\) for the stripped minors. Take the resultants with \(P\) of the \(m\) leading Wronskian numerators. By irreducibility and nonvanishing these are nonzero integer polynomials of degree \(O_a(g^2)\) and log norm at most \(g^2\ell^{O_a(1)}\) each, by the Sylvester expansion. Include the leading coefficient and discriminant exclusions of Section 2. Remove real intervals of radius \(N^{-c}\) about the real parts of all these roots, for fixed \(c\) large enough that each interval meets at most one node. There are \(O_a(g^3)\) such intervals. On the complement, every exclusion polynomial has magnitude at least \(\exp(-O_a(g^2\ell))\) by its integer leading coefficient and root factorization. The leading coefficient and discriminant alone have constant degree. Thus all branches and \(1/|P_y(t,\phi)|\) are bounded by \(\exp(\ell^{O_a(1)})\) there, by the elementary root bound and product formula. Applying the resultant product formula to the stripped Wronskians bounds their inverses by \(\exp(g^2\ell^{O_a(1)})\) as well, up to increasing the polylogarithmic exponent. The same upper bound for the magnitudes of all stripped minors follows by expansion.

Since \(u\gg g^4\), some component of the complement contains at least \(m\) nodes using the same real branch. Choose \(m\) of them. Interpolate the values of the full signed difference on this branch at those nodes by a polynomial \(E\) of degree less than \(m\), of coefficient norm at most \(\exp(-L+O_a(g\ell))\). Let
\[
          \mathcal L w=\frac{\operatorname{Wr}(f_1,\ldots,f_{m-1},w)}
                                 {\operatorname{Wr}(f_1,\ldots,f_{m-1})}
\]
with the empty Wronskian equal to one. At some point in the component the image of the full difference under \(\mathcal L\) equals \(\mathcal L E\). Indeed start with the difference minus \(E\), and successively divide by the current image of \(f_j\) and differentiate for \(j=1,\ldots,m-1\). All divisors are nonzero by the leading Wronskians, since the order-\(k\) operator killing the first \(k\) functions, divided by its leading coefficient, is uniquely their monic Wronskian operator. Each step retains at least one fewer zero by Rolle's theorem. For \(m=1\) use the original node.

The coefficients of \(\mathcal L\) are bounded by \(\exp(g^2\ell^{O_a(1)})\), since the exponential factors cancel. The image of every nonpositive exponent term, and of \(E\), is bounded by this type of quantity, including the cost of derivatives, powers of the polynomial-size frequencies, and all \(2N\) summands. In contrast \(|\mathcal L f_m|\ge\exp(B-g^2\ell^{O_a(1)})\) by the ratio of consecutive Wronskians. This is impossible, proving the claim.


## 4. A sector crossing the imaginary axis

Let \(\lambda_*\) be the first frequency in the suffix with \(\lambda_*\ge H-B\). It is at most \(H\). Shift the surviving exponents by this frequency, writing \(\mu_i=\lambda_i-\lambda_*\ge0\) after dropping the zero pairs proved in Section 3, and \(b=b'-\lambda_*\in[K,3K]\). The two difference sums are
\[
                 U(z)=\sum A_i\exp(-\mu_i z),\qquad
                 V(z)=\sum B_i\exp(-\mu_i z).
\]
The signed difference \(U(t)-\theta V(t)\) remains bounded by \(2\exp(-L)\) at the common nodes because \(\lambda_*\le H\). Both sums have polynomial upper bounds on \(\Re z\ge0\). Their parts \(U_0,V_0\) below \(b\) contain only modes of frequency at most \(b-B\). The tails have frequency at least \(b+B\). We show that the entire function
\[
                    G_0(z)=P^h(z,U_0(z),V_0(z))
\]
satisfies
\[
             \max_{|z|\le r}|G_0(z)|\le\exp(-N^{7/10})
             \quad\text{for some }r\ge N^{-1/20}.                     \tag{5}
\]

### 4.1. A branch on a regular sector

Put \(G(z)=P^h(z,U(z),V(z))\). Then \(G(z)/(1+z)^{d_*}\) is bounded by \(\exp(\ell^{O_a(1)})\) on the right half-plane. At the \(u\) common nodes, \(P(t,\theta)=0\) and homogeneity give the bound \(\exp(-L+\ell^{O_a(1)})\) there, by replacing \(U(t)\) with \(\theta V(t)\). The half-plane interpolation estimate of [window.md, Section 2](window.md) gives, for \(|z|\le1\), \(\Re z>0\),
\[
              |G(z)|\le\exp(-L/2)
                      +\exp(\ell^{O_a(1)}-c u\Re z)                  \tag{6}
\]
for an absolute \(c>0\). The cost \(O_a(u\ell)\) in the interpolation exponent is absorbed by \(L\).

Choose \(R\) with \(N^{-1/25}\le R\le 1/100\) such that the annulus
\[
                      RN^{-12e}\le |z|\le 100R
\]
has no zero of the leading coefficient or resultant from Section 2. For example use \(R_j=10^{-2}N^{-20e j}\), \(0\le j\le D_0\). For all sufficiently large \(N\) the annuli are disjoint, the smallest proposed radius exceeds \(N^{-1/25}\), and one annulus works. Put \(r_0=RN^{-10e}\). In the smaller region \(r_0\le|z|\le 10R\) every distance to a forbidden root is at least \(r_0/2\). Coefficient bounds, integer factorization into the leading coefficient and complex root factors, and the elementary root bound give
\[
      |\operatorname{lc}_y P(z)|\ge\exp(-\ell^{O_a(1)}),
                  \qquad |\phi_j(z)|\le\exp(\ell^{O_a(1)})
\]
for all \(d\) branches. They admit separate holomorphic labels on an open neighborhood of the closed annular sector \(r_0\le |z|\le10R,\ |\arg z|\le3\pi/4\), using a slightly enlarged simply connected sector inside the regular annulus. This follows by the implicit function theorem and continuation of simple roots, with no root escaping to infinity.

On the disk \(|z-R|\le R/4\), equation (6) and the factorization of \(G\) show that at least one of the factors \(U(z)-\phi_j(z)V(z)\) has modulus at most \(\exp(-c_a uR)\) at each point. A **single** factor achieves this bound on a measurable subset of at least \(1/d\) of the disk area. Write it as \(F=U-\phi V\). Throughout the right part of the regular sector, \(\log|F|\le A\), where \(A=\ell^{O_a(1)}\) will be enlarged by fixed powers and constants as needed. For every center within distance \(R/8\) of \(R\), the disk of radius \(R/2\) about it contains that entire subset and stays in the regular right half-sector. The area submean inequality for \(\log |F|\) yields \(\log|F|\le -c'_a uR\) throughout \(|z-R|\le R/8\). If \(F\) is identically zero this conclusion is immediate.

We need a bound on the entire right semicircle of radius \(R\). In the variable \(w=x+iy=\log(z/R)\), use the rectangle
\[
                  |x|\le1,\qquad |y|\le\pi/2 .
\]
The subharmonic function \(\log|F(R\exp w)|\) is bounded above by \(A\) there. It is at most \(-c'_a uR\) on a fixed disk about zero in \(w\). On the compact rectangle \(|x|\le1/2,\ |y|\le\pi/4\) it is at most \(-c''_a uR\). To justify the constant, propagate the area submean bound along straight segments inside that smaller rectangle. Use successive centers at most \(\rho/2\) apart for a fixed small \(\rho>0\) with the initial disk of radius \(\rho\) covered. At any point in the next disk of radius \(\rho\) the disk of radius \(3\rho\) includes the previous one, stays in the large rectangle, and retains at least \(1/9\) of the deficit from \(A\). A bounded number of steps suffices. In \( |x|\le1/2,\ \pi/4\le y\le\pi/2\) compare the deficit from \(A\) with a sufficiently small positive constant times
\[
             uR\cos(\pi x)\sinh\bigl(\pi(\pi/2-y)\bigr).
\]
This function is harmonic, vanishes on three sides and is bounded by the deficit on the fourth. Reflecting the argument for negative \(y\) gives
\[
          \log |F(R\exp(i\theta))|\le A-c'''_a uR\cos\theta,
                   \qquad |\theta|\le\pi/2 .                       \tag{7}
\]
All constants in this step are independent of \(N\) and of the curve coefficients.

### 4.2. Moving the estimate toward zero

The function
\[
                      J(z)=\exp(bz)(U_0(z)-\phi(z)V_0(z))
\]
is holomorphic on the annular sector. On the **left** part, the gap in the low frequencies gives
\[
                 \log |J(z)|\le A-B|\Re z|.
\]
On the **right outer semicircle**, use (7) for the full difference and subtract the tail. Since \(u/K\to\infty\) and the tail starts at \(b+B\), the same upper bound holds there, after enlarging \(A\). On the inner circle the bound \(A+b r_0\) holds trivially. Thus the outer arc has a deficit \(BR|\cos\theta|\), both radial sides have an upper bound \(A\), and the inner arc can cost \(b r_0\).

For \(\rho=|z|/R\), \(\theta=\arg z\), the harmonic function
\[
           w(\rho,\theta)=\tfrac18\bigl(
                 \rho^{2/3}\cos(2\theta/3)+\rho^2\cos(2\theta)\bigr)
\]
vanishes at \(\theta=\pm3\pi/4\). On the outer arc \(w(1,\theta)\le|\cos\theta|\). In fact for \(|\theta|\le3\pi/8\) the right side is larger than \(1/4\). On the rest, with \(x=\cos(2\theta/3)\in[0,1/\sqrt2]\), the numerator \(4x^3-2x\) is nonpositive. The maximum principle now gives
\[
       \log|J(z)|\le A+b r_0+BR(r_0/R)^{2/3}-BR\,w(\rho,\theta)
                    \qquad (r_0\le |z|\le R,\ |\theta|\le3\pi/4).
\]
Indeed \(|w|\le\rho^{2/3}\) at the inner arc. Set \(r=RN^{-4e}\), \(E=BR(r/R)^{2/3}\). On \(|z-r|\le r/4\) we have \(w\ge c(r/R)^{2/3}\) for an absolute \(c>0\). Also
\[
       E\ge N^{4/5-1/25-11e/3},\qquad
       \frac{Kr}{E}=N^{-e/3},\qquad
       \frac{BR(r_0/R)^{2/3}}{E}=N^{-4e}.
\]
It follows that \(|U_0-\phi V_0|\le\exp(-c'E)\) throughout this disk. The other factors of \(G_0\) and its leading coefficient are bounded there by \(\exp(A)\). Thus the same assertion, with a smaller constant, holds for \(G_0\). The gain arises from the strict inequality \(2/3<1\) in the harmonic function on the wide sector.

Finally \(G_0\) is entire, including at all branch points of \(P\). On \(|z-r|\le4r\) its log modulus is at most \(A+O_a(Kr)=o(E)\), by the polynomial degree and the frequency bound on \(U_0,V_0\). Hadamard's three-circles inequality at radii \(r/4,2r,4r\) about \(r\) gives a negative upper bound \(-c''E\) at radius \(2r\), since the inner term has coefficient \(1/4\). The disk contains \(|z|\le r\), proving (5). There is no analytic continuation of an individual branch through the center.

## 5. From small values to two lists of zero moments

We use a homogeneous form of the modular derivative test in [grid_depth.md, Section 1](grid_depth.md). The effective frequencies \(\mu_i=Q(j_i-j_*)\) have one common denominator \(D\le N^{O_a(1)}\). Each derivative \(G_0^{(k)}(0)\) has denominator dividing \(D^k\), by expansion of the integer polynomials and exponentials. From (5) and Cauchy's estimate it is zero for every \(k\le N^{69/100}\). Indeed the bound \(k!r^{-k}\exp(-N^{7/10})\) is smaller than \(D^{-k}\).

Suppose that \(m<h\) is the first index for which \(x=U_0^{(m)}(0),\ y=V_0^{(m)}(0)\) are not both zero. Denote the coefficients of \(P^h\) in \(t\) by \(P_j^h(X,Y)\). Some \(P_j^h(x,y)\ne0\) by Section 1. The integer \(D^{dm}P_j^h(x,y)\) has logarithmic magnitude at most \(O_a((m+1)\ell)+\ell^{O_a(1)}\) since \(|\mu_i|\le N^{O_a(1)}\). Choose a prime \(p>dm+2d_*+1\) avoiding this integer and \(D\), with \(p\le (m+1)\ell^{O_a(1)}\). There are enough primes by the elementary prime count used in [grid_depth.md](grid_depth.md).

Let \(\partial\) denote differentiation. On a polynomial times an exponential, \(\partial^p-\partial\) acts on the polynomial as minus its ordinary derivative modulo \(p\), since the frequency reduces to an element of \(\mathbb F_p\). This identity concerns derivative values at zero, with denominators prime to \(p\). Apply \((\partial^p-\partial)^j\) to \(G_0\), then \(\partial^{dm}\), and evaluate at zero. The result modulo \(p\) is
\[
           (-1)^j j!\,\frac{(dm)!}{(m!)^d} P_j^h(x,y)\ne0.       \tag{8}
\]
Indeed the terms of polynomial degree below \(j\) disappear, and those of higher degree retain a positive power of \(t\) times a homogeneous product of \(d\) functions each vanishing to order at least \(m\). At degree \(j\) the product rule gives exactly the stated multinomial coefficient. Yet every derivative used has order at most \(pj+dm\le h\ell^{O_a(1)}<N^{69/100}\). This contradiction proves the vanishing of both lists of derivatives through order \(h-1\). Undo the nonzero common scale \(Q\) and translate the powers of \(j_i-j_*\) by the binomial theorem to obtain (4), restoring the zero pairs and the band.

## 6. Communication and depth

The residue matrix of [residue_span.md, Section 1](residue_span.md) for a block of \(s_b\) distinct indices, using primes at most \(h/\ell^2\), now puts **each** block difference vector in a known kernel of dimension \(O_a(s_b^2\ell^8/h^2)\). Choose determining coordinates for the kernel and exchange partial coefficient pairs at those coordinates. This forces two candidate completions with \(u\) common near nodes to agree on the entire block.

Apply [window.md, Section 4](window.md) with pairs of integer coefficients. For \(p_0\le2N\) distinct nodes enumerate all completions respecting the public coefficient bounds and announced sums, retaining those with at least \(v\) near nodes as in (3). If there are fewer than \(v\) nodes, finish by direct comparisons instead. One representative per distinct pair of block vectors gives subsets of size \(v\) with pairwise intersections less than \(u\). Since \(v^2\ge2p_0u\), their number is at most \(2p_0/v\) by Cauchy–Schwarz. Equality fingerprints check actual membership in this public list. A match recovers the block and the procedure advances. If no candidate matches, then on an error-free path fewer than \(v\) nodes are near. The parties retain the known prefix exactly and the first \(g-1\) positive exponent terms individually. They approximate the remaining nonpositive modes by additive Taylor statistics with absolute error in the signed difference at most \(\exp(-L)/8\), allowing for \(|\theta|\le N^{O_a(1)}\). Multiplication by the publicly assigned threshold at each node preserves linearity of the comparisons. The point-location and repair procedure of [window.md, Section 4](window.md) finishes in \((g+L+v)\ell^{O_a(1)}\) bits. The final step occurs at most once per factor, scale and sign.

The total cost per scalar read, up to polynomial logarithmic factors, is bounded by
\[
 \sqrt N+N^{6/7}+ NB/K+N^2/h^2+N^2/(gv)+g+L+v
                         \ =\ O_a(N^{1-e}) .
\]
Here at most \(O(N/g)\) blocks are tried, and the sum of their squared sizes is \(O(N^2)\). The list term is \(O(N^{49/50})\) and the terminal threshold count is \(O(N^{97/100})\). An incomplete suffix costs \(O_a(g\ell)\) bits. All searches, including mutual agreement on candidates and the choice of irreducible factors, are finite local operations on public data. Exact real signs in the enumeration are permitted in the communication model.

Take \(\zeta_a=e/2\) to absorb logarithms. Use the candidate-state induction from [residue_span.md](residue_span.md) and the distinct-label disjointness encoding of [uniform_grid.md](uniform_grid.md). All query answers, including those for hypothetical receivers that meet the declared local bounds, are public. This allows the next candidate table to be computed on both sides. Only the selected alternatives have to correspond to an actual input. The normalizations use actual totals and index extrema. Abort on excess cost or an inconsistent transcript. For each fingerprint or ranked comparison use fresh coins with a sufficiently small inverse-polynomial failure probability. When the bound is nontrivial there are fewer than \(N\) reads, each involving polynomially many tests, so all prefix errors together cost probability at most \(1/100\). The usual \(C\)-bit protocol for an optional last layer costs at most another \(1/100\) in error. Randomized communication for non-disjointness is linear, which gives (1).

This is a mathematical draft. The small exponent in (1) is a worst-case estimate for arbitrarily fine polynomial key grids. A square-root exponent follows in the smaller-span regime from [uniform_grid.md](uniform_grid.md) without using this argument.

