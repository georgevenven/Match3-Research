# A one-layer universality theorem when the grid precision is free

**Scope.** This is a counterexample to one choice of precision accounting. It gives no small-bit implementation. In particular it does not refute a lower bound that charges the precision of intermediate probabilities, requires a polynomial number of grid ticks per unit, or uses exact normalization followed by external rounding.

## 1. Statement

Use the literal `PosFree.fixed R` primitive with the three floors of [numerics.md](numerics.md). In that notation the number of ticks per unit is \(S=R^{192}\). Suppose the budget \(p\) charges only the cardinality in `TraceWords.Fits`, so that one set of at most \(2^p\) real numbers must contain all matrix entries, input and output states, projections, logits, per-head coordinates **after the sum over senders**, and sums across heads over all valid inputs. Do not charge \(R\) or the values computed *inside* a primitive. In particular do not bound \(S\) by \(2^p\).

Let \(N\ge1\) and \(M\ge2\). Let \(c=(c_y)_{0\le y<M}\) be the input histogram. Specify an **arbitrary** Boolean table \(b(c,x)\) for pairs with \(\sum c_y=N,\ c_x>0\). There is a deterministic, one-layer, position-free network of constant width and constant head count outputting \(b(c,x_i)\) at every row \(i\). It admits a single stored alphabet with \(p=O(\log(2NM))\). Even \(R=2^L\) for an integer \(L\) is possible, with all logits of constant magnitude and all projections and matrix entries rational. There is **no** logarithmic bound on the bit length of those rationals or on \(L\).

Thus at \(M=N^4\), every such table, including Boolean Match3 with either index convention, has \(mpHD=O(\log(2N))\) under this cardinality-only convention. Neither a stored alphabet nor the mere use of a binary floor implies logarithmic arithmetic precision. The distinction is essential even at depth one.

## 2. The information in the lost probability mass

For positive weights \(W_{xy}\) let \(E_{xy}=\lfloor S W_{xy}\rfloor/S\) and \(p_{xy}=E_{xy}/\sum_z c_z E_{xz}\). We always arrange nonzero denominators. A head with constant scalar value one returns
\[
                Y=\frac1S\sum_y c_y\lfloor S p_{xy}\rfloor,\qquad
                k=S(1-Y)=\sum_y c_y\{S p_{xy}\}.
\]
Here \(\{z\}=z-\lfloor z\rfloor\). Although \(S\) may be arbitrarily large, \(k\) is an integer between \(0\) and \(N-1\). This leaves at most \(N\) stored answers. It does not imply that the intermediate rounded probabilities have a small alphabet.

### A direct construction for arbitrary integer grid bases

This first proof is optional. It uses integer weights and shows why there is information in this head. Section 3 gives a different proof for binary grids.

Fix an integer \(B>N^2+1\). For every pair \(\sigma=(c,x)\) of support size at least two form the integer vector
\[
                        a^\sigma_y=c_y B^{xy}.
\]
These vectors are pairwise nonproportional over the rationals. Equal supports and proportionality at two distinct indices \(y,z\) would give \(B^{(x-x')(y-z)}\) as the ratio of two positive integers at most \(N^2\). Thus \(x=x'\), and equal histogram totals then give \(c=c'\). No vector is proportional to a coordinate vector.

For each pair with output one, choose a different sufficiently large prime \(p_\sigma\) preserving all these nonproportionalities and larger than the number of pairs plus \(M\). There are only finitely many nonzero minors to preserve. In the hyperplane \(a^\sigma\cdot U=0\) over \(\mathbb F_{p_\sigma}\), avoid each coordinate hyperplane and each hyperplane given by another pair. Each forbidden intersection takes a \(1/p_\sigma\) fraction or less of the chosen hyperplane. The union bound therefore supplies a valid \(U\) modulo each chosen prime. Use the Chinese remainder theorem separately in every coordinate to obtain positive integers \(U_y\) working simultaneously.

Set \(W_{xy}=U_yB^{xy}\), obtainable by the score \(\ln U_y+x y\ln B\) of dimension two. Write \(Z_\sigma=a^\sigma\cdot U\). Choose \(R\) to be a positive multiple of \(N\) and all \(Z_\sigma\) having output zero, coprime to all the chosen primes, and at least four. For instance take \(N\) times the product of the indicated \(Z_\sigma\), and multiply by four if needed, choosing all primes larger than \(2N\). The weights are unchanged by the first floor. At every zero pair, \(Z_\sigma\mid S\), hence \(Y=1\). At every one pair, \(p_\sigma\mid Z_\sigma\) and \(p_\sigma\nmid S W_{xy}\) on the entire support, choosing the primes coprime to \(B\). Some mass is lost, so \(Y<1\). The uniform moment head of Section 4 recognizes a singleton and its label. This construction already gives universality when the free base can be any integer.

## 3. A binary grid and bounded logits

We give a separate argument because a power of two cannot contain all the prime factors used above. We use a single real parameter to control the fractional parts of the normalized probabilities, simultaneously for every receiver and histogram of support size at least three. The parameter can finally be taken dyadic.

### 3.1. Independence of the analytic probability functions

Let \(D\) be an integer greater than the total number of pairs \((c,x)\) in this finite problem, plus two. Choose positive dyadic rational numbers \(a_x,b_y\in(1,2)\) with this property:
\[
  \sum_{x,y} m_{xy} a_x b_y \ne0
  \quad\text{for all nonzero integer arrays }(m_{xy}),\
                                      |m_{xy}|\le D .               \tag{1}
\]
Each forbidden equality is a nonzero polynomial equation in the \(2M\) independent real variables. The finite union of their zero sets has empty interior, and its complement in the open box contains a dyadic point. This uses linear independence only up to this fixed finite size. Define
\[
      W_{xy}(t)=\exp(t a_x b_y),\qquad 2<t<3,\qquad
      f_y^\sigma(t)=\frac{W_{xy}(t)}{\sum_z c_z W_{xz}(t)}
                           \quad(c_y>0).
\]
All logits lie in \((2,12)\). For pairs \(\sigma\) of support size at least three, the only real linear combinations of these functions that are constant are combinations of the identities \(\sum_y c_y f_y^\sigma=1\), one identity per pair.

To prove this, replace \(W_{xy}\) by independent indeterminates \(X_{xy}\). Clear all the denominators \(L_\sigma(X)=\sum_z c_z X_{xz}\) in a proposed linear relation with a constant. The degree is at most the number of pairs. Distinct monomials produce distinct exponential frequencies upon substituting \(X_{xy}=W_{xy}(t)\) by (1). Their linear independence follows, for example, by taking successive derivatives at one interior point and using the Vandermonde determinant. Thus an identity of the functions implies the cleared polynomial is identically zero. The linear forms \(L_\sigma\) are pairwise nonproportional, since different receivers use disjoint variables and histograms have the same total. Reducing the polynomial identity modulo one such form leaves its numerator times the product of the other forms. The quotient ring is an integral domain, and that product is nonzero there. The numerator is therefore proportional to the corresponding denominator. This proves the assertion.

### 3.2. The simultaneous fractional parts

For each such \(\sigma\) let \(d_\sigma=\gcd\{c_y:c_y>0\}\). On the support extend the primitive integer row \(c/d_\sigma\) to a square integer matrix \(U_\sigma\) of determinant \(\pm1\). This is the elementary integer Euclidean algorithm on a primitive row, followed by inversion of its column operations. The first coordinate of \(U_\sigma f^\sigma\) equals \(1/d_\sigma\). Concatenate all the other coordinates from all pairs into a vector \(F(t)\) of finite dimension \(m'\). By Section 3.1 every nonzero integer linear combination of its coordinates is nonconstant.

For uniform \(t\) on \((2,3)\), the distributions of \(S F(t)\bmod1\) approach the uniform distribution on the torus as \(S\to\infty\), in particular along powers \(2^{192L}\). Here are details to specify the existence assertion. For any nonzero integer frequency vector \(h\), the analytic function \(g(t)=h\cdot F(t)\) has derivative with finitely many zeros on the closed interval, since it is analytic on an open neighborhood and nonconstant. Remove open neighborhoods of these zeros of arbitrarily small total length. On the remaining finitely many intervals \(g'\) is bounded away from zero. Integrating \(\exp(2\pi i Sg(t))\) by parts gives \(O_g(1/S)\) for each interval with the neighborhoods fixed. Letting their length tend to zero gives convergence of every nonconstant Fourier coefficient to zero. Approximation of continuous periodic functions by trigonometric polynomials now gives the claimed convergence. In particular every fixed nonempty open set is hit for all sufficiently large \(S\). Equivalently apply the argument to a nonnegative continuous bump supported in the set and with positive integral.

Pass to an infinite subsequence of the powers \(S=2^{192L}\) with fixed residues modulo every \(d_\sigma\), which is possible by finiteness. Since each support has at least three elements, \(d_\sigma\le N/3\). Choose an integer \(k_\sigma\equiv S\bmod d_\sigma\) in
\[
               [N/16,7N/16]\quad\text{for output zero},\qquad
               [9N/16,15N/16]\quad\text{for output one}.
\]
Each interval has length \(3N/8>d_\sigma\). The vector with all entries \(k_\sigma/N\) on the support lies in the required torus fiber: its first transformed coordinate is \(k_\sigma/d_\sigma\equiv S/d_\sigma\bmod1\). Since \(U_\sigma^{-1}\) is again integral, varying the other transformed coordinates in a sufficiently small open neighborhood puts all original fractional parts within \(1/64\) of \(k_\sigma/N\). There are finitely many \(\sigma\), and their remaining transformed coordinates are disjoint factors of the torus. We obtain one nonempty open set of simultaneous requirements. Section 3.1 and the preceding convergence supply \(t\) and an arbitrarily large such \(S\). For this \(S\) the set of working parameters is open, so \(t\) can be taken dyadic. If there are no large supports the requirements are vacuous.

Thus for the exact probabilities of every large support the sum of fractional parts with multiplicities is an integer within \(N/64\) of \(k_\sigma\), on the desired side of \(N/2\). In fact, by taking the neighborhoods smaller it can be made equal to \(k_\sigma\). What matters next is the distance of each individual fractional part to the boundary.

### 3.3. The floor before normalization

Adding a fixed logit shift in the argument just given controls the first floor of `FullHead`. Specifically use the score \(10+t a_x b_y\), still bounded, of dimension two. The shift has no effect on the exact probabilities, and each unrounded mass \(W'_y\) is at least \(e^{12}\). Let \(p_y\) be the probability obtained after flooring these masses and dividing by their new sum, before flooring that probability. With \(\delta_y=W'_y-Q_S(W'_y)\), \(\Delta=\sum c_y\delta_y\), and \(Z=\sum c_y W'_y\),
\[
 S|p_y-f_y^\sigma|\le
 \frac{1+N f_y^\sigma}{Z-\Delta}
 \le \frac{1+e^{10}}{N(e^{12}-1)} <\frac{1}{32}
 \quad (N\ge 5).
\]
For a uniform statement at all \(N\), use the fixed shift **20** instead of 10. Then the denominator lower bound is \(N(e^{22}-1)\), the same numerator bound holds, and the last inequality holds for every \(N\ge1\). This shift is a chosen part of the actual network. It is not an invariance claim about fixed-grid arithmetic. The fractional parts before this perturbation were in \([3/64,61/64]\), so none crosses an integer. Consequently \(\lfloor S p_y\rfloor=\lfloor S f_y^\sigma\rfloor\) simultaneously. The product floor on the constant value one is exact. The final loss \(S(1-Y)\) therefore gives every desired answer on supports of size at least three by comparison with \(N/2\).

## 4. Small supports, equal rows, and word counts

Use a second, uniform head with four coordinates \(y,y^2,y^3,y^4\) as integer values. Each returns \(\lfloor S/N\rfloor\sum_y c_y y^j/S\), since all its logits are zero and the grid is integral. Choose \(S>N\). The four sums are recovered exactly, as is the zeroth sum \(N\). The \(3\times3\) moment matrix with entries \(\sum_y c_y y^{i+j}\), \(0\le i,j\le2\), has rank equal to the smaller of three and the support size. This follows by writing it as the product of the Vandermonde matrix, the positive multiplicity diagonal and the transposed Vandermonde. When the support size is at most two the moments determine the histogram uniquely. The difference of any two such histograms has at most four support points, and the first four powers including degree zero give an invertible Vandermonde system on these points.

A third head identifies the receiver in the two-label case. Use bounded logits \(xy/M^2\) and value \(P y/S\) for \(P=100N^3M^2\). Let \(\mu(x)\) be the exact tilted mean of \(y\). Then
\[
                  \mu'(x)=\operatorname{Var}_x(y)/M^2
                                \ge 1/(e^2 N^2 M^2)
\]
whenever the support has at least two labels. Indeed each of two distinct labels has tilted mass at least \(1/(eN)\) and their squared difference is at least one. Thus any two possible receiver labels give means separated by at least this bound. If \(Y_3\) is the actual fixed output, the estimate \(S Y_3/P\) differs from \(\mu(x)\) by at most \(2NM/S+N/P\), by [numerics.md, Section 3](numerics.md) or direct application of the three floors. For all sufficiently large \(S\) the bound is less than half the displayed separation. The decoder knows the histogram for support size two and can choose the closer of the two means. A singleton has only one possible receiver. The third head outputs a nonnegative integer multiple of \(1/S\) with numerator at most \(P M\), since the rounded probabilities sum to at most one.

For clarity, put these three heads in disjoint output coordinates, one, four and one respectively. A width of eight suffices, using input channels \(1,y,y^2,y^3,y^4,a_y,b_y\) and a spare zero. In the first head take projected query \((20,t a_x)\) and key \((1,b_y)\). The uniform head can use zero queries and keys. The third uses a single product with projections \(x/M^2,y\). The output index of a value need not coincide with an index used by the query and key projections. Zero entries contribute zero. Use identity activation, and a row-local read of these six coordinates as just described. Alternatively let the activation produce the Boolean state. In the integer-base version one can replace the two slope channels by the log channels of Section 2 and dispense with the third head.

The input symbols, projections and weights of the matrices have \(O(M)\) different scalar values and the logits have \(O(M^2)\). The first head has at most \(N\) returned values, the four uniform outputs together use at most \(4(NM^4+1)\), and the third uses at most \(PM+1\). Exact head sums use only those values by the disjoint supports. The union, including constants and the Boolean alphabet, is polynomial in \(N,M\), as required by `TraceWords.Fits`. All embedding and matrix entries in the binary version can be rational. If dyadic entries throughout are desired, take a power of two in \([M^2,2M^2)\) in the tilted logits and increase \(P\) by a constant factor, with the same argument.

## 5. Interpretation

This is a nonuniform coding theorem. The fractional-part argument gives no useful bound on the precision needed. The proof deliberately uses a different finite network for every \(N,M\) and table. It does not show how to beat square root in a model charging the bits of intermediate arithmetic. In particular none of the comparisons in this note turns `outputGrid` into `fixed`. On a constant value of one, the external-mean model returns exactly one for every input. The ordinary one-layer communication lower bound and the constructive bit-budget estimates are compatible with this example.

