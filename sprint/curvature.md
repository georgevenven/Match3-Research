# A two-layer lower bound at polynomial grid resolution

We allow an exact softmax followed by an external floor, with **no separation from a rounding boundary**. The precision may be a large constant times \(\log N\). This argument uses how the mean changes when the multiplicity of each input symbol varies. The part that controls boundary hits uses only integer arithmetic and the shape of a normalized mean. We separate that part from the approximation of exponentials.

## Result

Use \(N\) position-free input rows, modulus \(N^4\), repetitions allowed and either index convention. The Boolean answer at one designated target must be correct with probability at least \(2/3\) on every input. All network coins are independent of the input. Local maps can be arbitrary. Write \(r\) for the total number of first-layer scalar head outputs, counting before mixing heads. A coordinate has the form
\[
             f(q)=\frac{\sum_i e^{s(q,z_i)} v(q,z_i)}
                              {\sum_i e^{s(q,z_i)}}.
\]
Here \(q\) is the receiver symbol and \(z_i\) a sender symbol. The head has dot-product dimension at most \(m\). Values may depend on the receiver if the low-dimensional representation of the three families of functions in the simulation below still holds. For the dot-product bound we use sender-only values \(v(z_i)\), as in `PosFree`.

For each coordinate allow an affine grid with mesh \(\epsilon>0\) and offset \(a_0\), taking the floor of \((f-a_0)/\epsilon\). The mesh and offset may depend on the coordinate, receiver and network tape. Fix a constant \(a\ge1\). For each receiver on each tape suppose
\[
    \max_z v(z)-\min_z v(z) \le N^a\epsilon,\qquad
    \max_z s(q,z)-\min_z s(q,z) \le B.                 \tag{1}
\]
These ranges hold on the symbol domain, including candidates that may be absent on the current input. The score bound is on a row's spread. Absolute shifts are free. The first bound concerns the range in grid units, not the bit complexity of a real constant. It holds, for example, for polynomially bounded values with inverse-polynomial grid mesh. A bound on the number of word symbols alone need not give that range. No numerical margin, minimum nonzero score difference, stability of an intermediate state, or independence of value tables from the tape is assumed.

Let \(C\ge1\) bound the remaining one-target communication cost as in [repeated.md](repeated.md). In particular an unrestricted last layer with monotone rounding into \(p_2\)-bit head coordinates has \(C=O(1+H_2m_2p_2\log^2(2N))\). An internally rounded last layer with the specified exponential and product tick bounds has \(C=O(1+H_2(m_2+1)(p_2+\log(2N)))\).

Take an even \(d\ge2\) with
\[
             e^{5B}\frac{B^{d-1}}{d!}\le N^{-2a-8},\qquad
             R=\binom{m+d}{d}.
\]
Then
\[
                         r(C+rR)\ \ge\ N^{1-o(1)} .              \tag{2}
\]
The \(o(1)\) can be replaced by an arbitrary fixed \(\eta>0\) with an implied constant depending on \(a,\eta\). Consequently, with standard common positive parameters \(W=mpHD\), two layers, a final layer as above and logarithmic word precision, \(W\ge N^{1/2-o(1)}\) whenever \(R=N^{o(1)}\). This includes any of the following regimes.

* \(m=O(\log N)\) and \(B=o(\log N)\).
* \(m=o(\log N)\) and \(B=O(\log N)\).
* \(m=O(1)\) and \(B=N^{o(1)}\), using \(d=O_a(B+\log N)\).

For \(B\le N^{-\beta}\) with fixed \(\beta>0\), the dimension \(m\) is unrestricted. Take a fixed even \(d\) with \(\beta(d-1)>2a+8\). Then \(R=O_d(m^d)\), giving the weaker but polynomial bound \(W\ge N^{1/(d+2)-o(1)}\). These conclusions follow from \(d!\ge(d/e)^d\) and the binomial estimate \(\binom{x+y}{y}\le[e(x+y)/y]^y\), used with the smaller index. In the first regime one may take \(d=O_a(\log N/\log(2+\log N/(1+B)))=o(\log N)\). In the second one can take \(d=O_a(\log N)\).

The dimension and score conditions are substantial. In particular (2) does not establish the square-root exponent for unrestricted width and logits, or for first-layer rounding **inside** the normalized sum.

## The variable multiplicities

Take non-disjointness on \(n\) bits on each side, \(S=2n+1\le N/2\). Use the one-block [tag construction](direct-product.md). With \(K=4N^2\), put \(t=-4K-n+1\). Slot \(i=0,\ldots,n-1\) on Alice's side carries \(K+i\) or \(7K+i\) according as her bit is one or zero. The corresponding slot on Bob's side carries \(3K+n-1-i\) or \(10K+n-1-i\). There is one public slot carrying \(t\). All values are read modulo \(N^4\). For large \(N\) a match at \(t\) is exactly a common one. Its two partners and the target are distinct, and arbitrary positive multiplicities preserve the answer.

Let \(b=\lfloor N/S\rfloor-1\) and take \(S\) independent uniform public integers \(c_i\in\{0,\ldots,b\}\). Make \(1+c_i\) copies of each **actual** slot, and fill the remaining positions with \(t\). A copy of \(t\) is always at the designated position. Thus there are exactly \(N\) rows. The parties know the ownership of each position. All copies of a first-layer symbol give the same first-layer answer, so at most \(4n+1\) candidate receivers need evaluating, including both alternatives at each private slot. The inputs themselves do not depend on the network tape.

All that follows until the final averaging works with the private bits and network tape fixed. A candidate is evaluated even when that alternative does not occur, using the actual sender list. The tables on all symbols are public.

## Locating many signs cheaply

Subtract the score of the public target sender and put \(x_z=s(q,z)-s(q,t)\). Then \(|x_z|\le B\). The Taylor polynomial \(T(x)=\sum_{j<d}x^j/j!\) has pointwise error at most
\[
                       E_z=e^B x_z^d/d!.
\]
This nonnegative error bound is itself polynomial because \(d\) is even. For every grid threshold \(\theta\) in the full value range compute the signs of the endpoints of
\[
 \sum_i T(x_{z_i})(v(z_i)-\theta)
 \quad\pm\quad
 \sum_i E_{z_i}\bigl(|v(z_i)-v(t)|+|v(t)-\theta|\bigr).          \tag{3}
\]
The interval contains the exact signed numerator \(\sum_i e^{x_{z_i}}(v(z_i)-\theta)\). The lower endpoint being nonnegative settles the comparison as true. A negative upper endpoint settles it as false. Only a remaining comparison is called unresolved. A zero-width interval always settles the comparison, including equality. There are at most \(N^a+1\) threshold tests per candidate and coordinate.

Both endpoints are linear in a single vector of \(O(rR)\) additive statistics. For each head take all monomials through degree \(d\) of the key difference \(k(z)-k(t)\), summed with each of the multipliers \(1\), \(v(z)\) and \(|v(z)-v(t)|\) as needed for its value coordinates. The key dimension and sender-only values give the stated dimension. A query-dependent constant in the score cancels. All the multipliers, including \(v(t)\), are specified before seeing the secret bits.

We use the bounded-error linear decision tree for point location of [Hopkins, Kane, Lovett and Mahajan, Theorem 1.5](https://arxiv.org/pdf/2004.11380#page=4). Given \(Q\) specified linear forms on \(\mathbb R^p\), it determines **all** their signs, including zero, with error at most \(1/1000\) for each input vector in \(O(p\log^2(2p)\log(2Q))\) linear sign queries. The statistic vector is the unknown point. Public affine constants can use one extra coordinate. With \(p=O(rR)\) and \(Q=O(nr(N^a+1))\), each tree query compares two real subtotals on the two sides. Each side has at most \(2^n\) possible strings. The rank and randomized prefix test of [repeated.md](repeated.md) costs \(O_a(\log^2(2N))\) bits per comparison with arbitrarily small inverse-polynomial error. Both parties know the results. At each node the current form is public, and the lists for ranking may include strings inconsistent with the transcript. Thus adaptivity and ties cause no loss. We can assume \(rR,C\le N\), as otherwise (2) follows immediately. A union bound makes the total comparison error at most \(1/1000\). The point-location step costs \(O_a(rR\log^5(2N))\) bits. In particular no coefficient has to be communicated to precision proportional to its number of initial zero digits.

## How close can an unresolved cut be?

At the fixed candidate normalize the actual weights by their maximum over the \(S\) slots, writing \(w_i\in[e^{-B},1]\), \(\rho=\max_i w_i-\min_i w_i\), and \(\Delta=\max_i v_i-\min_i v_i\) over the actual slots. These quantities are used in the analysis only. They do not change when multiplicities change, since all slots are present. All differences from the target satisfy \(|x_{z_i}|\le e^B\rho\) by the mean value theorem for the logarithm. Therefore
\[
             E_{\max}\le \rho e^{2B}B^{d-1}/d!
                         \le \rho e^{-3B} N^{-2a-8}.
\]
If (3) is unresolved, the absolute true numerator is at most twice the displayed error radius. Dividing by \(\sum_i e^{x_{z_i}}\ge N e^{-B}\) (here the sum counts copies), and using \(|v(t)-\theta|\le\Delta+|f-\theta|\), gives
\[
         |f-\theta|\le 2e^B E_{\max}(2\Delta+|f-\theta|)
                \ \Longrightarrow\
         |f-\theta|\le \rho\Delta e^{-2B}N^{-2a-4}=:\lambda.        \tag{4}
\]
If \(\rho=0\) the interval is exact. If \(\Delta=0\), (4) forces \(\theta=v(t)\), and then the error radius vanishes as well. Otherwise \(\lambda<\epsilon/3\), so at most one comparison per candidate and coordinate is unresolved. The factor \(\rho\Delta\) in (4) is crucial when the relevant symbols happen to give almost identical logits or almost identical values.


## A ratio on a line of integer points

Assume \(\rho\Delta>0\). The following line count is the part that goes beyond approximation at a prescribed margin. It is immaterial which grid index might be returned. The grid may contain a very large polynomial number of levels.

Choose differences \(u_1,u_2\) of standard unit vectors in the \(S\) slot positions, from a weight maximum and minimum and from a value maximum and minimum, respectively, taking maximum minus minimum. Use the three candidate directions
\[
                            u_1,\quad u_1+u_2,\quad u_1-u_2.
\]
At every point of the count cube at least one direction \(u\) has both
\[
 |u\cdot w|\ge \rho/2,\qquad
 |u\cdot [w(v-f)]|\ge \Delta e^{-B}/2.                              \tag{5}
\]
Indeed \(u_1\cdot w=\rho\) and \(u_2\cdot[w(v-f)]\ge\Delta e^{-B}\), because \(f\) lies between the value extremes. If the first direction fails the second test, the other two pass that test and one has weight slope at least \(\rho\) in magnitude. Ignore zero directions. A choice that works may depend on the actual counts. We take a union bound over all three.

For one direction, split the count cube into integer progressions \(c+j u\), maximal inside the cube, using steps exactly \(u\), even if it is not primitive. There are at most
\[
                       \|u\|_1(b+1)^{S-1}\le 4(b+1)^{S-1}
\]
such progressions. A first point cannot step backward, so some coordinate is within the first or last \(|u_i|\) places of its interval. Along a progression, the extra target copies used as fill are constant since \(\sum_i u_i=0\). Number its points by \(0\le j\le b\), allowing a shorter interval. The exact mean there is
\[
                     f(j)=\frac{P_0+jP_1}{Z_0+j Z_1},\qquad
       P_1=u\cdot(wv),\quad Z_1=u\cdot w,\quad N e^{-B}\le Z(j)\le N .
\]
Consider a progression containing some point \(j_*\) satisfying (5) for this direction. The cross product obeys
\[
       |D|=|P_1 Z_0-P_0 Z_1|
             =Z(j_*)|u\cdot[w(v-f(j_*))]|
             \ge \tfrac12\Delta N e^{-2B}.
\]
At any distinct nodes of the progression, the first and second divided differences are
\[
  f[i,j]=\frac{D}{Z(i)Z(j)},\qquad
  f[i,j,k]=\frac{-D Z_1}{Z(i)Z(j)Z(k)}.
\]
Their absolute values are at least \(\Delta e^{-2B}/(2N)\) and \(\Delta\rho e^{-2B}/(4N^2)\) respectively.

Call a node a hit if its mean is within \(\lambda\) of a grid point. Replace its mean by that grid point. The first and second divided differences of hits change by at most \(2\lambda\) and \(4\lambda\), since the nodes have integer gaps of at least one. By (4) neither can become zero. In particular the grid values at the hits are distinct and no three hit points with their grid values are collinear.

### Integer rigidity of the hits

Choose \(a_*\) to be the grid point at or immediately below the smallest actual value and put \(y_j=(f(j)-a_*)/\epsilon\). At a hit there is an integer \(z_j\) with
\[
 |y_j-z_j|\le\lambda/\epsilon\le N^{-a-4},\qquad
                  |y_j|,|z_j|\le N^a+2.
\]
The determinant with four rows \((1,j,y_j,jy_j)\) is zero on any four nodes because the exact function is fractional linear. Replacing \(y_j\) by \(z_j\) on any four hits changes the determinant in absolute value by \(O(N^2(N^a+2)\lambda/\epsilon)<1\). Indeed each of its 24 terms has at most two factors \(j\) and exactly two factors from the ordinates. The determinant after replacement is integral, so it is zero too.

If there are at most two hits, we are done. Otherwise three hits are noncollinear, so their rows in columns \(1,j,z_j\) are independent. Take the signed three-by-three minors for those three rows in the four-column matrix. They give integer coefficients of size \(N^{O_a(1)}\) such that **every** hit satisfies
\[
                       (\gamma j+\delta)z_j=\alpha j+\beta ,
                  \qquad \gamma\ne0.
\]
The coefficient of \(jz_j\) is nonzero by noncollinearity. Also \(\gamma\beta-\alpha\delta\ne0\). Otherwise at least two of the three distinct ordinates would be equal, even allowing a pole at one node. Consequently
\[
                  (\gamma j+\delta)(\gamma z_j-\alpha)
                         =\gamma\beta-\alpha\delta\ne0.         \tag{6}
\]
Distinct \(j\)'s give distinct signed divisors of a single nonzero polynomial-size integer. There are \(N^{o(1)}\) such divisors, uniformly over the progression. For completeness, for any fixed \(\xi>0\) and sufficiently large prime \(p\), \(e+1\le 2^e\le p^{\xi e}\). For the finitely many smaller primes use \(e+1\le C_{p,\xi}p^{\xi e}\). Multiplying over prime powers proves the required subpolynomial estimate.

Thus a progression that contains even one point satisfying (5) has at most \(N^{o(1)}\) hits. Progressions that contain no such point need not have that property. Since each unresolved point is a hit covered by at least one of the three choices, the unresolved probability at any candidate and coordinate is at most
\[
                  \frac{N^{o(1)}}{b+1}
                           \ \le\ N^{o(1)}\,\frac{n}{N}.        \tag{7}
\]
The directions need not be known to the parties. They are used only to prove (7) for every fixed pair of strings and every tape. In particular the argument does not select input multiplicities after seeing the network coins.

## Completing the simulation

Both parties get the list of unresolved comparisons from (3). For each remaining test they compare the **actual** signed subtotals by the same real comparison protocol. This recovers every grid coordinate, hence each side can compute its actual first states and both can compute the target's. The comparison error on the correct point-location path can be bounded by \(1/1000\). The expected repair bit cost on the ideal endpoint signs is at most \(N^{o(1)}rn^2/N\) by (7). Cap that part of the protocol and abort on overflow. The point-location and sign computation errors are counted separately, so false predicted lists never require a worst-case cost assumption.

In detail, suppose for some fixed \(\eta>0\) that \(r(C+rR)\le N^{1-\eta}\) along an infinite sequence. Take \(n=\lceil c_0(C+rR\log^5(2N))\rceil\) with \(c_0\) a sufficiently large constant. Then \(n=o(N)\) and \(rn\le N^{1-\eta+o(1)}\). The expected repair cost is \(o(n)\). If \(c n\) is the public-coin non-disjointness bound at error \(2/5\), cap repairs at \(c n/3\) bits. Markov's inequality gives failure \(o(1)\), while the point-location and final simulations together use at most \(cn/3\) bits by the choice of \(c_0\). Include the network error \(1/3\), the final simulation error \(1/100\) and the small sign and point-location errors. The total is below \(2/5\) for large \(N\). This contradicts [Razborov's disjointness lower bound](https://people.cs.uchicago.edu/~razborov/files/dis.pdf) with standard constant-error amplification, proving (2).

The formal lemmas `NearMobius.card_le_two_mul_divisors_of_near_affine_mobius` and `MobiusDivisors.card_le_two_mul_divisors_of_det_zero` in `Match3Reporting.lean` check the integer perturbation and signed divisor steps, assuming the stated node, size and nondegeneracy conditions. The remaining analytic and communication arguments are mathematical proofs.

The finite checks in `curvature.py` test the integer argument, sign bracketing, arithmetic at ties and the exact-length construction. They are separate from the asymptotic proof.

## Unbounded score spread along a few query directions

Here is a second application of the line count. It is useful when the preceding Taylor dimension would be too large. Suppose each scalar read partitions its candidate receivers into at most \(J\) known families, with scores of the form
\[
                 s(q,z)=c(q)+u(q)\,k(z),\qquad u(q)\ge0
\]
within each family. The keys may differ by family. For example, a vector query can be a nonnegative multiple of one of \(J\) fixed directions. A scalar score \(qk\) uses two families. Assume \(u>0\) falls in at most \(L\) prescribed intervals of the form \([U,2U)\) per family, allowing \(u=0\) separately. Suppose distinct sender values at each coordinate differ by at least \(N^{-a}\epsilon\), with the original upper bound \(N^a\epsilon\) on their range. These bounds use the receiving grid. There is no bound on the keys, no separation needed between different keys, and no assumption on the minimum weight. The conclusion is
\[
                        r(C+rJ(L+1))\ge N^{1-o(1)} .              \tag{8}
\]
Thus polynomially bounded fixed-point query scalars, arbitrary real keys, ordinary logarithmic fixed-point values and a polynomial grid denominator give the square-root exponent with an unrestricted last layer. Here the first layer uses scalar products of two **numbers**. Formula (8) also applies for a subpolynomial number of directions. The unrestricted set of dot products in dimension two already permits many more directions.

### Public anchors

Use the same variable counts and target. For each family and read, exchange the label of a maximum actual key \(k_0\), its value \(v_0\), a minimum key, and a maximum key \(k_1\) among senders with \(v\ne v_0\), or a flag when there are none. Each side first contributes its extreme candidates, then contributes the second maximum of the specified type after learning \(v_0\). Only labels are sent, costing \(O(rJ\log(2N))\) bits. The values themselves are known from the public tables. These extrema refer to actual symbols, irrespective of multiplicities. A coordinate with all values equal is settled exactly. The uniform case uses ordinary sums.

For receivers with \(u(k_0-\min k)\le1\), apply the preceding proof with \(B=1\), using the maximum label instead of the target for the reference. The proof only uses that the reference is always present. The actual extrema supplied by both parties now certify the spread even if absent alternatives are outliers. Use the computed forms on the actual slot strings. As in the preceding point-location protocol, ranks can be taken over all strings with the same public data, or a larger finite set of strings. The input-dependent choice of reference is therefore harmless.

For the other queries put \(w_i=\exp(u(k_i-k_0))\), \(\rho=1-\min w>1/2\), and
\[
      G=\max_i w_i|v_i-v_0|,\qquad E=\exp(u(k_1-k_0)).
\]
Here \(k_i\) in the formula for \(w_i\) denotes an actual sender key, with the subscripts \(0,1\) reserved for the two anchors above. Even if \(G\) is arbitrarily small, \(E N^{-a}\epsilon\le G\le E N^a\epsilon\).

### Comparing near a tiny signal

Write the signed sum for a cut as
\[
    (v_0-\theta)\sum_i e^{u(k_i-k_0)}
       + E\sum_{i:\,v_i\ne v_0}e^{u(k_i-k_1)}(v_i-v_0),
\]
including copies. Both exponentials inside the sums have nonpositive exponents. For each interval \([U,2U)\) approximate them to absolute error \(\xi=N^{-4a-12}\) by discarding the terms at distance more than \(\ln(1/\xi)/U\) below the respective anchor and using Taylor degree \(O_a(\log N)\) on the remaining terms. The error follows from the same remainder bound as in [the scalar-depth argument](scalar_depth.md). The common statistics are the moments of the two key differences, weighted by \(v_i-v_0\) in the second sum. These require \(O_a(rJ(L+1)\log(2N))\) real coordinates. The factor \(E\) is a public, possibly tiny coefficient in the linear test.

Use both interval endpoints around the resulting approximation, with radius
\[
                     N\xi\big(|v_0-\theta|+E N^a\epsilon\big).
\]
If unresolved, the actual signed sum is within twice this radius of zero. As \(Z\ge1\), \(|f-v_0|\le NG\), and \(EN^a\epsilon\le N^{2a}G\), we get
\[
          |f-\theta|\le 2N\xi(|f-\theta|+NG+N^{2a}G)
                      \le G N^{-2a-5}
\]
for large \(N\), where the last inequality follows by moving the first term to the left. In particular at most one cut is unresolved.

### Curvature without a minimum weight

For fixed actual senders and a fixed receiver, let \(g_i=w_i(v_i-f)\). We have \(\max_i |g_i|\ge G/2\) since \(w_i(v_i-v_0)=g_i-w_i g_0\) and \(w_0=1\). The \(g_i\) have multiplicity-weighted sum zero. Consequently \(\max_{i,j}|g_i-g_j|\ge G/2\).

Choose a basis from the vectors
\[
                      (w_i-w_j,\ w_i v_i-w_j v_j).
\]
In dimension two maximize the absolute determinant, and in dimension one take a longest vector. Every vector in the family has coefficients of absolute value at most one in this basis. Applying the functional \((x,y)\mapsto y-fx\), some basis pair gives \(|g_i-g_j|\ge G/4\). The basis is independent of the counts. Let \(p\) be a difference of unit vectors from a weight maximum and minimum, and let \(q\) run over the at most two basis differences of unit vectors. Among the at most five directions \(p,p+q,p-q\), at every count vector one has
\[
                         |u'\cdot w|\ge\rho/2,\qquad
                         |u'\cdot g|\ge G/8 .
\]
Indeed \(p\) suffices if its second test holds. Otherwise both signs for the chosen basis pair pass that test, and at least one has weight slope at least \(\rho\). There are still at most \(4(b+1)^{S-1}\) progressions per direction.

For any such line with a qualifying node, \(1\le Z\le N\) implies \(|D|\ge G/8\). The first and second divided differences are bounded below in magnitude by \(G/(8N^2)\) and \(G\rho/(16N^3)\). Thus the unresolved tolerance \(G N^{-2a-5}\) preserves distinctness and noncollinearity. Also \(G\le N^a\epsilon\), so the determinant perturbation is less than one. The same signed divisor count and (7) apply. Point location, repairs and the final communication argument now give (8).
