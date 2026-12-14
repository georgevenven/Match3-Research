# How many distinct exact means can a head store?

A first-layer head that must store its exact answer in a short word has a rigidity property. This note gives a polynomial lower bound at every fixed logarithmic word size for that convention. The distinction between storing the exact answer and storing a rounded version is essential. A counterexample to the rigidity step for rounded answers appears below.

## Statement

Use the length-\(N\) Boolean Match3 problem modulo \(N^4\). Require correctness on all inputs, including repetitions, with success probability at least \(2/3\) at a designated row of variable value. Either index convention works. All local computations can be arbitrary. The first layer has \(H\) position-free heads with scores given by inner products of dimension at most \(m\) and at most \(m\) returned coordinates per head. Its values depend only on the sender. On each network tape assume the following.

1. Within a fixed query, all differences of scores are algebraic numbers. This includes rational scores with an algebraic scaling. Query-dependent shifts can be arbitrary.
2. For every fixed receiver symbol and head coordinate the **exact normalized exponential mean** has at most \(K\) possible values as the other \(N-1\) symbols vary. A public codebook may be different for each receiver, head, coordinate and tape. One may postprocess these means in any way.

Let \(C\) be the communication cost of computing just the target output after both parties know its first state and own disjoint parts of the first-state array, as in [repeated.md](repeated.md). Put \(L=\lceil\log_2(2NK)\rceil\). For a fixed integer \(d\ge1\) and \(N\ge 2(d+1)\), the conclusion is
\[
 K<\binom{N}{d+1}
 \quad\Longrightarrow\quad
 Hm\binom{m+d-1}{d-1} L+C=\Omega_d(N).                       \tag{1}
\]
For \(K=O(N^c)\) take \(d=\max(1,\lfloor c\rfloor)\) for fixed \(c\ge0\) and sufficiently large \(N\). In particular \(K=o(N^2)\) gives a linear bound up to logarithms and \(K=o(N^3)\) gives the square-root exponent. Here the latter two statements concern two layers with positive common parameters, logarithmic word sizes, and last-layer communication \(C=\widetilde O(Hm)\), for instance an unrestricted final softmax with monotone output rounding. More generally \(mpHD=\widetilde\Omega_d(N^{1/d})\) in this setting. Encoding a word by an arbitrary real number from a finite public alphabet is allowed.

The result also applies to a rounded network if its **pre-rounding** means meet the hypothesis. For example, if each of \(K_0\) rounded symbols conflates at most \(B\) attainable means, one can use \(K=BK_0\). Having \(K_0\) stored symbols alone gives no such bound.

## A counting lemma

Choose \(t\ge2\) sender symbols including the receiver itself. Write \(w_i>0\) for the corresponding weights at this receiver and \(v_i\) for one value coordinate. Assume one of the following conditions.

* All \(t\) weights differ and the values are nonconstant.
* Exactly one pair has equal weights, with different values on that pair. All remaining weights are distinct and differ from the pair.

If \(N\ge t-1\), the exact normalized coordinate takes at least
\[
                              \binom{N}{t-1}                   \tag{2}
\]
different values. In the second case \(t=2\) it takes exactly \(N\) values on the two-symbol inputs, by varying one count. In the other cases we prove a little more. At least the number in (2) of the histograms with a copy of the receiver are determined uniquely among those histograms by the scalar answer.

A simpler estimate illustrates the mechanism. Put the receiver among \(N-1\) terms and reserve the last slot for a minimum or maximum value, using fixed representatives \(a,b\) with \(v_a<v_b\). The two means \(y_a<y_b\) determine the preceding numerator \(P\) and denominator \(Z\) from \(P-y_i Z=w_i(y_i-v_i)\). For \(t\) distinct scores the weights are linearly independent over the rationals by [Lindemann–Weierstrass](https://encyclopediaofmath.org/wiki/Lindemann_theorem), after removing a common shift. Thus the denominator determines all score counts. This immediately gives a bound on \(K^2\). The next argument uses a single mean and also handles two different values in one score class.

### Symbolic ratios

Subtract a common score from every logit. Choose a rational basis for the shifted scores and divide the basis elements by a common positive integer so that the scores are integer combinations of the resulting \(\beta_j\). These numbers are algebraic and linearly independent over \(\mathbb Q\). By Lindemann–Weierstrass the \(e^{\beta_j}\) are algebraically independent over \(\mathbb Q\). We may identify the weights with Laurent monomials \(u_i=X^{a_i}\) in indeterminates \(X=(X_1,\ldots,X_b)\), and the field they lie in with a subfield of \(F=\mathbb Q(X)\) evaluated at these exponentials.

The values need not be algebraic. In the \(F\)-linear span of the finitely many real values, choose a linear functional into \(F\) which preserves one specified nonzero value difference, meaning its image is nonzero. In the repeated-weight case use the difference on that pair. Such a functional is obtained by extending the difference to a basis. Equality of two actual means implies equality after the projection, since the coefficients of the values lie in \(F\). Multiply all projected values by a common nonzero Laurent polynomial to clear denominators. Write \(z_i\) for the resulting numerator contribution, including \(u_i\). The ratios \(z_i/u_i\) are nonconstant, and in the second case the two \(z_i\)'s on the repeated weight differ.

For indeterminates \(x=(x_1,\ldots,x_t)\), set
\[
                W(x)=\sum_i x_i u_i,\qquad Z(x)=\sum_i x_i z_i .
\]
Regard the coefficients in \(X\) of
\[
                 W(y) Z(x)-Z(y) W(x)=0                        \tag{3}
\]
as linear equations in \(y\). Their matrix has entries that are homogeneous linear forms in \(x\) over \(\mathbb Q\). We claim its rank over \(\mathbb Q(x)\) is exactly \(t-1\).

Indeed \(W(x)\) is prime in \(\mathbb Q[X^{\pm1},x]\). Its coefficient of \(x_1\) is a unit, so quotienting amounts to solving for \(x_1\) in a domain. It does not divide \(Z(x)\), since both have degree one in the counts and the ratios are nonconstant. It cannot divide a nonzero polynomial in \(x\) alone. To see this, choose a real linear functional distinguishing the finitely many different exponents of the monomials. The width of the support along this functional is positive for \(W(x)\), zero for a polynomial in \(x\) alone and additive under multiplication of nonzero Laurent polynomials. Additivity follows by multiplying the extreme parts in a domain. Consequently primality and nondivisibility persist after passing to coefficients in \(\mathbb Q(x)\).

Equation (3) now implies \(W(x)\mid W(y)\) in \(\mathbb Q(x)[X^{\pm1}]\). The support of \(W(y)\) is contained in the support of \(W(x)\). If \(W(y)\ne0\), the quotient must be a scalar in \(\mathbb Q(x)\). Indeed all its directional widths vanish and a translation of a finite set into itself is zero. If \(W(y)=0\) take the scalar zero. Thus \(W(y)=aW(x)\) and (3) gives \(Z(y)=aZ(x)\). Distinct monomials force \(y=ax\) except possibly on the repeated pair, where the sum of the two coefficients is known. The additional equation for \(Z\) separates the two since their numerator contributions differ. This proves the rank claim.

### Counting the nonsingular histograms

Take \(t-1\) independent rows of the matrix. The vector of signed maximal minors is a nonzero polynomial vector, homogeneous of degree \(t-1\) and proportional to \(x\). In fact it equals \(xP(x)\) for a nonzero homogeneous polynomial \(P\) of degree \(t-2\). To see this, \(x_i M_j=x_j M_i\) and the indeterminates \(x_i,x_j\) are coprime for different indices. Wherever \(P(x)\ne0\) and \(\sum_i x_i=N\), (3) determines the entire count vector among vectors with total \(N\).

Set \(x_1=N-\sum_{i>1}x_i\), indexing the receiver first. This substitution cannot annihilate a nonzero homogeneous \(P\), by scaling vectors with nonzero coordinate sum to have sum \(N\). Let \(P_0\) be the resulting polynomial of degree at most \(t-2\). The remaining variables are nonnegative integers with sum at most \(N-1\). Evaluation on this simplex is injective for polynomials of total degree at most \(N-1\). In the basis \(\prod_{i>1}\binom{x_i}{a_i}\) with \(\sum a_i\le N-1\), the evaluation matrix is triangular with diagonal entries one when the indices and points are ordered by total sum.

Multiply polynomials of degree at most \(N-t+1\) by \(P_0\) and evaluate. This is still injective, and its image vanishes off the points where \(P_0\ne0\). Its dimension is \(\binom{N}{t-1}\). This proves (2), including cases where some other histograms really do collide.

## One degree saved by using the values

Discard heads whose whole value vector is constant. For every remaining head and every fixed receiver there are at most \(d+1\) score levels. Moreover, **if there are \(d+1\) levels then the full value vector is constant within each level**. Indeed, if there are at least \(d+1\) levels and some level has two different vectors, choose that pair and representatives of \(d\) other levels, including the receiver. If the receiver is in the doubled level, use it as one member of the pair and choose a differing vector there. Select a coordinate distinguishing the pair. This contradicts (2) with \(t=d+2\). If there are at least \(d+2\) levels with constant vectors on each, nonconstancy lets us choose \(d+2\) representatives including the receiver and a pair with different values. Again (2) contradicts the bound on \(K\).

Here is the saving. Put \(R=\binom{m+d-1}{d-1}\). For each query and each attained score consider the indicator, as a function of the sender symbol, of that level. We can use the whole alphabet of \(N^4\) possible sender symbols because all one-receiver histograms were allowed in the hypothesis.

* If no query reaches \(d+1\) levels, every indicator is a polynomial of total degree at most \(d-1\) in the \(m\) key coordinates. Interpolate its zero-one values on the at most \(d\) scores of that query.
* Otherwise partition the sender alphabet by the **full vector** of values. There are between two and \(d+1\) classes, by considering any query reaching \(d+1\). This partition is the same for all receivers because values depend only on senders. On each class, every query attains at most \(d\) levels. This is immediate for the smaller queries. For the others each level belongs to one class and at least one level lies in a different class. Interpolate separately on each class.

The span of all indicators for this head therefore has dimension at most \((d+1)R\). Use a fixed public basis chosen from the indicators themselves. This argument improves the degree from \(d\) to \(d-1\).

## Simulation and lower bound

For a split into two nonempty parties, each party sends the count and the unweighted vector sum of the values in each basis set among its own rows. A count costs \(O(\log N)\) bits. A scalar sum for a fixed count \(k\le N-1\) has at most \(K\) possibilities. Indeed this basis set is a level of a known query \(q\). Pad those \(k\) rows with \(N-k\) copies of \(q\), and consider the answer at one copy of \(q\). Its denominator is fixed by the count, its padding contribution is known and the coefficient of the sum is positive. The exact answer distinguishes all possible sums. Thus even arbitrary real values require only \(O(L)\) bits for this statistic. Public finite tables and unlimited local computation suffice.

Both parties extend the sums and counts by linearity to every indicator and compute the corresponding first states for their own rows. They can make the designated target's state public by putting its symbol in the public input, as in the communication reduction. All costs are \(O_d(HmRL)\) before the final simulation. Include local retention of the input if desired.

Use the one-block [tag encoding](direct-product.md) on \(\Theta(N)\) bits. Alice and Bob know their respective symbols and the target is public. Its Boolean answer computes non-disjointness even on distinct inputs, so the [randomized communication bound](https://people.cs.uchicago.edu/~razborov/files/dis.pdf) gives (1). The counting lemma uses hypothetical repeated inputs even though the final communication instance need not contain duplicates. Independent public coins can fix the whole network before the simulation, provided the alphabet bound holds on every tape. The final simulation may use error \(1/100\) as in [repeated.md](repeated.md).

### Two useful boundary cases

If values and all exact returned coordinates are algebraic, an even shorter argument applies. For a fixed query and an input with algebraic mean \(a\), grouping \(\sum_j e^{s_j}(v_j-a)=0\) by score forces the mean **on each occupied level** to equal \(a\), by Lindemann–Weierstrass. With a nonconstant coordinate, take just the query and copies of any symbol of different value. Their scores must be equal. A third symbol of the query's value but a different score is then impossible by using all three together. For \(N\ge3\) such a head is uniform. This case permits a linear lower bound up to logarithms.

For positive weights without an algebraicity assumption on scores, the two-reserved-choices argument still bounds the number of **rationally linearly independent** weights. If \(s\) weights are independent, reserve the query and one of the two extremal symbols and vary the other \(N-2\) rows among their representatives. Then \(K^2\ge\binom{N+s-3}{s-1}\). This gives no bound on the total number of different weights unless independence is known.

## Removing algebraicity below the quadratic threshold

Here is a different conclusion that holds for **arbitrary real scores**. Keep all the hypotheses of the statement except algebraicity and suppose \(K<N^2/100\). Then
\[
                          HmL+C=\Omega(N).                       \tag{3}
\]
In particular the near-linear conclusion for **exact** alphabets of size \(o(N^2)\) holds for unrestricted real dot products. We need neither bounds on logits nor an effective description of the word symbols.

### Slopes of the histogram triangle

Fix a receiver \(q\) and a scalar coordinate. Plot the points
\[
                            P_z=(w_z,w_zv_z).
\]
If these points are not collinear, select a noncollinear triple containing \(P_q\), say \(P_q,P_u,P_v\). Consider one reserved \(q\), then \(i\) copies of \(u\), \(j\) copies of \(v\), and \(N-1-i-j\) additional copies of \(q\). The mean is the slope from the origin to
\[
             NP_q+i(P_u-P_q)+j(P_v-P_q).
\]
All first coordinates are positive. The affine map of \((i,j)\) is invertible. Thus equal answers on the integer triangle \(i,j\ge0,\ i+j<N\) group its \(N(N+1)/2\) points into lines through one fixed point outside the triangle.

Fewer than \(N^2/6\) points belong to lines carrying at least 33 points. Indeed each such line has a primitive integer direction of maximum norm \(1\le r\le N/32\), determined up to sign. There are at most \(4r\) such directions for each \(r\), at most one line through the fixed point with each direction, and fewer than \(1+N/r\) points on that line. Their total is at most
\[
       \sum_{1\le r\le N/32}4(r+N)\le \frac{4N}{32}(N+N/32)<N^2/6 .
\]
The remaining points give at least \(N^2/96>N^2/100\) distinct answers. Hence all these point sets are collinear.

### The possible weight profiles

Ignore heads with all coordinates constant. Fix one nonconstant value coordinate \(v\). If the scores are sender-independent for every query, each party can send its coordinate sums as in the padding argument above, with one symbol from the corresponding alphabet per coordinate. Otherwise fix one query with nonconstant weights. For this query the line containing the points is not vertical. For every value coordinate \(v'\) its equation gives \(v'_z=a'+b'/w_z\). For the chosen \(v\), the coefficient \(b'\) is nonzero. Hence **every** coordinate of the value vector is affine in \(v\), with global coefficients. This conclusion uses sender-only values.

Let \(x_z=v_z-\min v\) and use a sender \(z_0\) with \(x_{z_0}=0\). Applying collinearity at each query shows that all weight profiles are of the form
\[
             w(q,z)/w(q,z_0)=(1+\lambda_q x_z)^{-1}
\]
with positive denominators, including \(\lambda_q=0\) for uniform heads. If there are at most \(m+1\) distinct \(x_z\), it suffices to exchange their counts.

Otherwise at most \(m\) distinct **nonzero** parameters occur. To prove it, the matrix of \(\log(1+\lambda_q x_z)\) is a negated score difference with rank at most \(m\). For \(m+1\) distinct nonzero parameters, a linear dependence would make a nontrivial combination of the log functions vanish at \(m+2\) distinct arguments. Differentiation and Rolle's theorem give at least \(m+1\) distinct zeros of
\(\sum_j c_j\lambda_j/(1+\lambda_j x)\) inside the observed interval. Clearing the denominators gives a polynomial of degree at most \(m\), identically zero. Substitution of each \(-1/\lambda_j\) into that polynomial gives \(c_j=0\), a contradiction.

It remains to send one pair of scalar sums per profile, up to its common weight factor. Reserve two positions in the padding construction, which is possible since each side owns at most \(N-2\) rows. Include one copy of the representative receiver, fill the other empty slots except the last with that receiver, and fill the last with either a minimum-value sender or a maximum-value sender. The two exact mean symbols determine numerator and denominator by the two-choice argument above. Remove the known padding and communicate those two symbols per profile. The affine dependence supplies all value coordinates. This costs \(O(mL)\) bits per head. The same non-disjointness reduction gives (3).

The \(N^2\) threshold in the geometric step is meaningful. For a fixed positive integer \(t\), take keys and queries to be incidence vectors of \(t\)-subsets of \([m]\), and use weights \(2^{|A\cap B|}\) with binary values. Each mean has integer numerator and denominator at most \(2^tN\), so \(K=O_t(N^2)\). Yet the weight matrix on all subsets of size \(t\) has full rank \(\binom mt\). Indeed its entries count all subsets of \(A\cap B\), making it a Gram matrix of containment indicators with an identity submatrix at level \(t\). This example allows arbitrary real scores and concerns the rank argument alone.

## Where the inference fails

For \(N=2^b\), label rows by \(b\)-bit strings and let a head use weights \(w(i,j)=2^{\langle i,j\rangle}\) and a nonconstant binary value. The score dimension is \(b\), and the weight matrix on all strings is
\[
                        \begin{pmatrix}1&1\\1&2\end{pmatrix}^{\otimes b}
\]
of rank \(N\). A query of all ones has \(b+1\) levels. Nevertheless the exact means are ratios of integers bounded by \(N^2\), hence have a polynomial-size alphabet. The scores contain \(\ln 2\) and are outside the algebraic hypothesis.

With a dyadic rational close to \(\ln 2\) in place of \(\ln 2\), the scores are algebraic. Apply an **external** floor to a grid of inverse-polynomial mesh. Every scalar answer in \([0,1]\) still has a polynomial-size **rounded** alphabet, although the number of score levels grows and the weight matrix has full rank (replace the lower right entry by the new base). This is a literal position-free example by using the low \(b\) bits of the symbols and binary embeddings. It shows why a bound on words after rounding alone cannot imply the level bound. These heads demonstrate the failure of that proof step. They need not solve Match3.
