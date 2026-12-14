# Removing an arbitrary low-rank completion on disjoint pairs

Let \(R_n(x,y)=[x\cap y=\varnothing]\) for subsets of \([n]\). Over **any field**, suppose \(M=R_n\odot W\) where \(W\) has rank at most \(r\ge1\) and never vanishes on disjoint pairs. It is enough to have a rank-\(r\) completion on this support. Write \(M=UV^\top\), with at most \(a,b\) nonzero entries per row of \(U,V\) respectively. We use the notation \(\operatorname{Factors}(M,a,b)\).

**Theorem.** If \(0\le d<m\le n\) and
\[
 r\sum_{i=0}^{m-d-1}\binom ni<\binom nm,
 \tag{1}
\]
then
\[
 \operatorname{Factors}\left(R_m,\ ar\sum_{i=0}^d 2^i \binom mi,\ b\right).
 \tag{2}
\]
The same holds with the sides exchanged. This replaces the block-count loss in [Fiber.lean](Fiber.lean). It uses the last derivative step from [the local-polynomial observation](../AB/A3/REPORT.md) after producing a low-degree section that preserves all the needed nonzero values.

## 1. One face with a common linear functional

Write \(W(x,y)=\langle u(x),v(y)\rangle\) with \(u,v\) valued in \(\mathbb F^r\). In the space of functions of \(x\), let \(\mathcal L\) be the span of \(u_j(x)\prod_{i\in T}x_i\), for \(1\le j\le r\) and \(|T|<m-d\). Its dimension is bounded by the left side of (1).

For an \(m\)-set \(S\), let \(F_S=\{x:x|_S=0\}\) and \(x^S=[n]\setminus S\). Call \(S\) bad if a function in \(\mathcal L\) supported inside \(F_S\) is nonzero at \(x^S\). Witnesses for distinct bad \(S\) are independent. Indeed \(x^S\notin F_{S'}\) whenever \(S'\ne S\) has the same size. So (1) gives a good \(S\).

On \(\mathcal L\), evaluation at \(x^S\) is a linear combination of evaluations outside \(F_S\). This follows by factoring through restriction to the complement of the face, since the kernel of that restriction vanishes at \(x^S\). Subtracting the combination gives numbers \(\lambda_x\) annihilating \(\mathcal L\), with
\[
 \lambda_{x^S}=1,\qquad \lambda_x=0\quad(x\in F_S\setminus\{x^S\}).
\]
This works simultaneously for all columns without a genericity assumption or a field extension.

## 2. Low degree after grouping rows

For each bit vector \(z\) on \(S\), form
\[
 h(z)=(-1)^{|z|}\sum_{x:x|_S=z}\lambda_x u(x).
\]
We have \(h(0)=u(x^S)\). The coefficient of \(z^T\) in its unique multilinear expansion is
\[
 \sum_{J\subseteq T}(-1)^{|T|-|J|} h(1_J)
 =(-1)^{|T|}\sum_x\lambda_x u(x)\prod_{i\in S\setminus T}(1-x_i).
\]
For \(|T|>d\) the product has degree \(<m-d\), so the coefficient vanishes. This identity includes characteristic two.

Embed columns \(y\subseteq S\) by putting zeros elsewhere. Use the same signed coefficients to combine the corresponding rows of \(M\), grouping by \(x|_S=z\). The resulting matrix is
\[
 B(z,y)=R_m(z,y)\langle h(z),v(y)\rangle.
\]
Within each group the vector \(h(z)\) is a combination of at most \(r\) of the original \(u(x)\), by choosing a basis of their span. Replace the combination with that sparse one. Thus \(\operatorname{Factors}(B,ra,b)\). Crucially \(\langle h(0),v(y)\rangle=W(x^S,y)\ne0\) for **every** retained \(y\). The other entries of the new weight need not be nonzero.

## 3. Eliminate the polynomial

In column \(y\), restrict \(p_y(z)=\langle h(z),v(y)\rangle\) by setting the coordinates in \(y\) to zero. This has degree \(\le d\) and nonzero constant. Choose a largest monomial \(T(y)\subseteq S\setminus y\) with nonzero coefficient \(c_y\). For each \(T\) of size at most \(d\) form the finite difference on the rows
\[
 \Delta_T B(z,y)=\sum_{J\subseteq T}(-1)^{|T|-|J|} B((z\setminus T)\cup J,y).
\]
For \(T=T(y)\) this equals \(c_yR_m(z,y)\). The disjointness predicate is constant on the indicated rows. On its support the derivative kills all monomials missing a coordinate of \(T\), and no strict superset of \(T\) survives by maximality. Stack one copy of the middle labels per \(T\). The row side uses at most \(2^{|T|}ra\) labels in that copy. Each column selects only its chosen copy and scales it by \(1/c_y\), using at most \(b\) labels. This proves (2).

## Consequence

For \(m=\lfloor n/4\rfloor\), take \(d=\lceil\log_3 r\rceil\) when \(d<m\). Successive binomial coefficients down from \(\binom nm\) have ratio at most \(1/3\), so the left side in (1) is at most half the right side. If \(\log_2 r=o(n)\), then \(d=o(n)\) and the loss in (2) is \(2^{o(n)}\) by the binomial tail bound. The [spectral disjointness estimate](Certificate.lean) therefore implies \(\log_2(ab)=\Omega(n)\). By taking a sufficiently small absolute constant in place of the little-o bound, one gets the uniform dichotomy
\[
             \log_2(2rab)=\Omega(n).
\]
It is enough to have the low-rank extension on any single disjointness restriction of the desired dimension.

For a learned first layer with exact means and monotone output rounding and a \(k\)-state table sum equal to \(R_nW\) on that restriction, the [record calculation](Records.lean) gives
\[
 k\big(\log(2N)+Hm(p+\log(2n))\big)+\log(2r)=\Omega(n).
\]
This handles exact normalized output \(P/Z=R_n\) when \(P\) has the indicated table form and \(Z\) has a rank-\(r\) completion on disjoint pairs. The argument also covers a weight that varies arbitrarily far above zero. It does not establish that an arbitrary rounded output has such a representation.
