# Nearly twice the quadratic bound for signed Boolean matrix products

**Result.** In the [shared-product model](README.md#scope-and-normalization) with real bilinear scores and arbitrary one-sided terms, the number $R$ of products for a square Boolean matrix product satisfies
$$
 R\ge \left(2-O\left(\frac{\ln\ln t}{\ln t}\right)\right)t^2 .
$$
The hypothesis is local. For each output, correctness is required on every input with zero or one witness at that output, without restricting the other outputs. No bound on the coefficient ratios or on the distinct NO values is needed. The [Gaussian inverse estimate](gaussian.md) improves the deficit to $O(1/\ln t)$. The exponent remains two.

The underlying result is a robust lower bound for ordinary matrix multiplication tensors with arbitrary matching weights at least one. It also holds for complex border rank. It tolerates small total squared error, even if the error is dense and the weights are unbounded. In particular it applies to $6t^2$ total squared error at inner dimension $\lfloor t/2\rfloor$, giving $(2-o(1))t\lfloor t/2\rfloor$. To get the factor two at inner dimension $t$ for threshold scores, Section 6 makes a separate reduction that retains all inner indices.

**Method.** Use an exterior flattening as in [Landsberg and Ottaviani](https://arxiv.org/abs/1112.6007). Restrict to a collection of small square blocks of outputs, and send each block of $s^2$ slices to $2s-1$ linear combinations. The hard point is to control the small singular values of the resulting square matrices *uniformly over the weights*. Sections 1–3 give an inverse formula and analyze its limits as the weights diverge. Section 4 uses those limits to compare minors with the determinant and then bounds the loss by averaging logarithms. Section 5 proves the quantitative rank bound.

The polynomial systems used in the argument are related to [boundary-format hyperdeterminants](https://arxiv.org/abs/math/0104281) and [determinantal formulas for resultants](https://arxiv.org/abs/math/0111040). We prove the needed facts directly. [Finite checks](check_wedge.py) · [Recorded output](wedge.txt)

## The exterior map

Fix $s\ge2$, $p=s-1$, $h=2p$, $V=\mathbb C^{h+1}$. Independently for each $(i,j)\in [s]^2$ draw $g_{ij}$ uniformly in the complex unit polydisc in $V$. For an arbitrary positive array $W$ with entries at least one, set
$$
 K_W:\mathbb C^s\otimes\Lambda^p V\longrightarrow
      \mathbb C^s\otimes\Lambda^{p+1} V,\qquad
 (K_W u)_i=\sum_{j=1}^s W_{ij}g_{ij}\wedge u_j .
$$
The dimensions agree, both $s\binom{2s-1}{s-1}$. Use the standard Hermitian norms in these coordinate bases.

**Uniform inverse lemma.** For every $\eta>0$ there is a $\delta(s,\eta)>0$ such that
$$
 \sup_{W\in[1,\infty)^{s\times s}}\Pr[\sigma_{\min}(K_W)<\delta]<\eta .   \tag{1}
$$
The order matters. The draw can be shared across arbitrarily many fixed arrays, with at most an $\eta$ fraction of bad arrays in expectation. The claim requires no upper bound on the weights.

## 1. Root count and nondegeneracy

Distinguish any one coordinate $e$ of $V$, and write $V=U\oplus \mathbb C e$. Write $g_{ij}=P_{ij}+e Q_{ij}$ where $P_{ij}\in U$ and $Q_{ij}\in\mathbb C$. Think of $P$ as an $h$-by-$s^2$ matrix, and $Q$ as a row. Let $x,y$ range over two copies of complex projective $(s-1)$-space. For each fixed $W$, put $z_{ij}=W_{ij}x_i y_j$, considered up to common nonzero scale. For almost all $P$ the equation
$$
 P z=0
$$
has exactly $L=\binom{2p}p$ solutions, all simple, with all coordinates of $x,y$ nonzero. At each solution $Qz\ne0$ almost surely.

Here are details of genericity, also needed for weight limits. Parametrize projective matrices on a fixed nonempty edge set $F\subseteq[s]^2$ by
$$
 z_{ij}=\lambda_{ij} a_i b_j \quad ((i,j)\in F),\qquad z_{ij}=0\quad\text{otherwise},
$$
with fixed nonzero complex $\lambda_{ij}$ and nonzero parameters $a_i,b_j$. Use the bipartite graph of $F$, counting only incident vertices. If it has $v$ vertices and $c$ connected components, arbitrary nonzero entries on a spanning forest determine the others by the products and ratios along paths. Set one forest entry to one. This is a smooth parametrization by $k=v-c-1\le h$ nonzero complex numbers. Equality requires a connected spanning graph. The variables occur as actual entries of $z$, so their partial derivatives are independent, also modulo the line of $z$.

For generic $P$, no solution on such a set exists for $k<h$. For $k=h$, all solutions are simple. To see this, in the space of parameters and matrices impose $Pz=0$ by solving for the column with normalized entry one, row by row. If $P$ has $D=h s^2$ complex entries, the resulting smooth parametrization has dimension $D-h+k$. When $k=h$, to include a failure of simplicity also specify a nonzero projective direction in the $h$ parameters killed by the derivative, with $h-1$ parameters. This imposes $h$ additional independent equations on $P$, since the tangent vector and $z$ are independent. Solve for two columns in a chart with a nonzero minor. In both bad cases the image in matrix space is covered by finitely many smooth parametrizations of complex dimension at most $D-1$, hence has real Lebesgue measure zero. A smooth map is Lipschitz on sufficiently small compact coordinate boxes, and one can use countably many such boxes. Specifying also $Qz=0$ costs one independent complex dimension in the joint space of $P,Q$, which gives the assertion about $Q$.

For fixed nonzero weights the count can be obtained without an intersection formula. The bad parameters for which some projective root is nonsimple are covered by images of real dimension at most $2D-2$, using the same incidence calculation on the usual projective charts for $x,y$. The projective parametrization is an immersion on these charts since its differential, modulo the scale direction, is injective. The complement of the bad parameters is path connected. In fact from either good endpoint the rays through the bad set have dimension at most $2D-1$ by adding a real parameter. A generic intermediate point joins the endpoints by two good line segments. The number of solutions is locally constant there by the implicit function theorem and compactness of the two projective spaces. To evaluate it choose the $h$ equations to be arbitrary products $\ell_a(x)m_a(y)=0$, $a=1,\ldots,h$, with any $s$ of the linear forms on each side independent. These products are available by dividing their coefficients by $W_{ij}$. Exactly $p$ equations vanish by their first factors, the others by their second factors, with the complementary factors all nonzero. The $L$ resulting roots are distinct and simple. This proves the count.

## 2. An inverse block from the roots

On a solution normalized as above let
$$
 r_i=\sum_j z_{ij}P_{ij},\qquad c_j=\sum_i z_{ij}P_{ij}.
$$
The sums of the $r_i$ and of the $c_j$ are both zero. Each list spans a $p$-space, and these two spaces are complementary in $U$. Indeed the tangent directions of the cone of scaled matrices are exactly the row and column scalings, whose images under $P$ are those two lists. Simplicity says the combined dimension is $h=2p$ because $Pz=0$. This argument applies also to the connected spanning supports of Section 1. Choose nonzero decomposable $p$-vectors $R_z,C_z$ spanning the top exterior powers of the two spaces. For instance wedge the first $p$ vectors of each list.

Identify the top exterior powers of $U,V$ with scalars using coordinate volume forms, with the orientation of $V$ chosen to place $e$ first. On the domain use the $L$ columns $u^z_j=y_j R_z$. On the range use the $L$ functionals
$$
 \phi_z(b)=\sum_i x_i [C_z\wedge b_i]_{V}.
$$
For a fixed $W$ and a generic draw, $K_W u^z$ has only components containing $e$, since $\sum_j W_{ij}P_{ij} y_j$ belongs to the span of the rows $r_i$. Similarly $\phi_z$ annihilates the images of all domain components containing $e$, using the column spans. Distinct roots $z,z'$ satisfy $C_z\wedge R_{z'}=0$. The vector
$$
 \sum_{ij}W_{ij}x_i y'_j P_{ij}
$$
belongs to both spaces. It cannot be zero, because the map $y'\mapsto\sum W_{ij}x_i y'_j P_{ij}$ has rank $p$ and kernel $\mathbb C y$, and the analogous map for fixed $y'$ has kernel $\mathbb C x'$. Thus
$$
 \phi_z(K_W u^{z'})=0\quad(z\ne z'),\qquad
 \phi_z(K_W u^z)=(-1)^p (Qz)[C_z\wedge R_z]_U\ne0 .             \tag{2}
$$
In these formulas take representatives $x,y$ that give the chosen normalization of $z$.

For completeness, the part of $K_W$ from $e$-free inputs to $e$-free outputs has kernel of dimension exactly $L$ for generic coefficients. The dimension difference is
$$
 s\left(\binom{2p}{p}-\binom{2p}{p+1}\right)=L.
$$
It suffices to know that $K_W$ itself is generically invertible. Here is a direct specialization. Choose $2s-1$ distinct real numbers $a_k$, set $v_k=(1,a_k,\ldots,a_k^{s-1})^\top$, and take the coefficient matrix along coordinate $k$ of the pencil $(W_{ij}g_{ij})$ to be $v_k v_k^\top$. In the component indexed by a $(p+1)$-set $T$, a kernel equation reads
$$
 \sum_{k\in T}\pm v_k(v_k^\top u_{T\setminus\{k\}})=0 .
$$
Any $s$ of the $v_k$ are independent. For each $p$-subset $I$, there are $s$ indices $k$ outside $I$, forcing $u_I=0$. Thus the determinant is a nonzero polynomial. Invertibility implies the asserted surjectivity onto $e$-free outputs. By (2) the $u^z$ are independent, so they span that kernel.

If $b$ is supported entirely on output coordinates containing $e$, the $e$-free part of $K_W^{-1}b$ is therefore exactly
$$
 \sum_z u^z\,\frac{\phi_z(b)}{\phi_z(K_W u^z)} .                \tag{3}
$$
This gives every inverse entry upon varying $e$. A domain basis coordinate uses $p$ indices, and a range basis coordinate uses $p+1$. At least one range index is absent from the domain index set.

## 3. Uniformity as weights diverge

Suppose (1) fails and take a sequence $W^{(n)}$ for which the bad probabilities at thresholds $1/n$ are bounded below by some fixed positive constant. Pass to a subsequence on which the alternating product ratios of weights on every simple even cycle have limits in $[0,\infty]$. This depends only on the sequence, before drawing any coefficients.

For each $n$ and choice of $e$ all the preceding generic assertions hold simultaneously almost surely, by a countable union. Consider any sequence of roots, normalizing $\max_{ij}|z_{ij}|=1$. Along a subsequence it converges to a nonzero array $z^*$ on some support $F$. The alternating product ratio around each cycle in $F$ is the corresponding weight ratio, since the $x,y$ factors cancel. Its limit is nonzero and finite. Consequently all possible limits on this support lie in a single family of the type in Section 1, chosen before the coefficients. Choose a spanning forest on the incident vertices and set its constants to one. On the fundamental cycle closed by each remaining edge, orient the ratio with that edge in the numerator. Its limiting ratio fixes that edge's constant. Discard supports with an infinite or zero ratio, or with inconsistent ratios on other cycles. For the others, solving successively along each tree realizes any admissible forest entries, and each remaining entry is forced by its cycle. Any other admissible array on the same support is obtained by nonzero row and column scalings. There are only finitely many supports.

Apply Section 1 simultaneously to those families. Almost surely every such limit with $Pz^*=0$ has connected spanning support, a simple root on that family, and $Qz^*\ne0$. Thus $[C_z\wedge R_z]_U$ stays bounded away from zero for the normalized roots along the sequence, using the first $p$ vectors in each list. The same holds for $|Qz|$. Otherwise compactness gives a contradicting limit. The entries of $C_z,R_z$ are bounded. The representatives of $x,y$ may be individually unbounded, but $|x_i y_j|=|z_{ij}|/W_{ij}\le1$ for every pair. Hence every summand of (3) is bounded entrywise, uniformly along the sequence for this draw. There are only $L$ summands and finitely many choices of $e$. This gives $\sup_n \|K_{W^{(n)}}^{-1}\|<\infty$ almost surely on the chosen subsequence. Bounded convergence contradicts the lower bound on the bad probabilities. This proves (1).

## 4. How many singular values can be small?

One can make the average deficit quantitative even though (1) used compactness. Write $n_s=s\binom{2s-1}{s-1}$ for the matrix size and $D_W(g)=\det K_W$. Every nonzero coefficient of $D_W$ is a nonzero integer times a monomial in $W$. Indeed each variable $g_{ij,a}$ always carries the same weight $W_{ij}$. The same holds for every minor. Define $H(W)$ to be the largest weight monomial among the nonzero coefficients of the determinant, ignoring the integer coefficient.

**Every monomial in every nonzero minor has weight at most $H(W)$.** A full-size minor is the determinant itself. For a minor of size $r<n_s$, suppose the assertion fails. Use weights $W_{ij}^k$ and let $k\to\infty$. The leading weight in each of the two polynomials has a coefficient which, after collecting terms of equal weight, is a nonzero polynomial in $g$. Thus the ratio of that minor to the determinant diverges almost surely. By the complementary-minor identity this is, up to sign, an $(n_s-r)$-minor of the inverse. Its magnitude is at most $\|K^{-1}\|_{\rm op}^{n_s-r}$, so the operator norm diverges almost surely. This contradicts (1). The identity follows for an invertible pivot from block elimination, and extends by continuity wherever the full matrix is invertible.

For the rest of this proof take the scalars $g_{ij,a}$ independent and uniform on the complex unit circle. A nonzero polynomial vanishes on a set of product measure zero there, by induction on the number of variables using the one-variable root bound. Write $\sigma_j$ for the singular values, $\log^+ t=\max(0,\ln t)$ and $\log^-t=\max(0,-\ln t)$. For every minor $M_W$, Parseval's identity and the preceding monomial estimate give
$$
 \mathbb E|M_W|^2\le H(W)^2\mathbb E|M_{\mathbf1}|^2.
$$
Indeed distinct monomials are orthogonal in these phases, and each coefficient for $W$ is its unit-weight coefficient times the corresponding weight monomial. Sum over all minors, including the empty minor. Cauchy–Binet gives
$$
 \mathbb E\det(I+K_W^*K_W)
 \le H(W)^2\mathbb E\det(I+K_{\mathbf1}^*K_{\mathbf1})
 \le H(W)^2(1+s^2)^{n_s}.
$$
The last step is Hadamard's inequality. Each unit-weight column has squared length $s^2$ from $s$ destinations and $s$ available wedge coordinates. Since $\max(1,\sigma_j)^2\le1+\sigma_j^2$, Jensen's inequality yields
$$
 \mathbb E\sum_j\log^+\sigma_j
 \le\ln H(W)+n_s L_s,\qquad L_s=\tfrac12\ln(1+s^2).
$$

Conversely,
$$
 \mathbb E\ln |D_W(g)|\ge\ln H(W).
$$
To see this, order the determinant monomials by the logarithm of their weight. This is a linear functional of their exponent vectors. Break ties by a sufficiently small generic perturbation, preserving all strict inequalities. Finiteness permits a rational perturbation of the resulting functional, then multiplication by a common denominator to give integer coefficients $a_v$ indexed by the scalar variables. Its unique maximizer still has original weight $H(W)$. For fixed phases $g_v$, replace every variable by $g_v z^{a_v}$. After clearing negative powers, the resulting polynomial in $z$ has leading coefficient of modulus at least $H(W)$, since the maximizer has a nonzero integer multiplier. The mean of its log modulus on the unit circle is at least the log modulus of that coefficient. Indeed each linear factor $z-\alpha$ contributes $\ln\max(1,|\alpha|)$ by the power series for the logarithm and the integrable limiting case $|\alpha|=1$. Clearing powers does not affect this mean. Average also over $g$. For each unit $z$, the shifted phases have the original law. This exchange of averages is justified by applying Tonelli to the difference from a finite uniform upper bound on the logarithm.

Subtracting the log determinant from the positive log sum gives the uniform estimate
$$
 \boxed{\mathbb E\sum_j \log^-\sigma_j
       \le n_s L_s.}                                      \tag{4}
$$
No estimate on the largest matching coefficient occurs. In particular the expected fraction of singular values below any $0<\tau<1$ is at most $L_s/\ln(1/\tau)$.

## 5. Robust rank for weighted multiplication

Consider tensors with $t$ outer rows, $t$ outer columns and $n$ inner indices. In slice $z=(i,j)$ the matrix $D_z$ is supported on $((i,k),(j,k))$, $1\le k\le n$, with arbitrary weights at least one. Suppose $A=D+E+B$ satisfies
$$
 \|E\|_F^2\le \rho\,t^2 n,\qquad \sum_z\operatorname{rank} B_z\le b t^2 .
$$
We count ordinary three-factor rank. All lower bounds below even apply to complex border rank, since they use matrix ranks of linear maps and closed determinantal conditions. Let $2\le s\le t$, $u=\lfloor t/s\rfloor$, and $\ell_s=\binom{2s-2}{s-1}$. For $0<\tau<1$ we have
$$
 \boxed{\displaystyle
 \operatorname{rank} A\ge
 (2s-1)un\left(1-\frac{L_s}{\ln(1/\tau)}-\frac{s^2\rho}{\tau^2}\right)
 -u s^2 b .}                                                         \tag{5}
$$

Randomly permute each outer index independently and group the first $su$ indices on each side into $u$ blocks of size $s$. Restrict the two input modes to these indices. Keep the output cells in the $u$ paired diagonal blocks only. Each cell is retained with probability $us^2/t^2$. Give every retained cell $z$ an independent vector $g_z$ with $2s-1$ unit-circle coordinates as in Section 4. Form the linear matrix
$$
 \Phi(A)=\sum_{z\ \text{retained}} A_z\otimes(g_z\wedge\cdot):
 \mathbb C^{sun}\otimes\Lambda^{s-1}V \longrightarrow
 \mathbb C^{sun}\otimes\Lambda^s V .
$$
A rank-one tensor maps to the Kronecker product of a rank-at-most-one matrix and exterior multiplication by one vector, even though many output slices may be used. That exterior map has rank at most $\ell_s$, as seen in a basis containing the vector. Thus $\operatorname{rank}\Phi(A)\le\ell_s\operatorname{rank} A$.

The signal $\Phi(D)$ is a direct sum of $un$ matrices $K_W$, one per block and inner index. Within each such matrix the coefficients have exactly the law in (4). Independence across the inner indices is unnecessary. Its expected number of singular values at least $\tau$ is at least $un\,n_s(1-L_s/\ln(1/\tau))$. Independence and centering across cells eliminate all cross terms of the squared Frobenius norm of the error. As $\|g_z\wedge\cdot\|_F^2=(2s-1)\ell_s$, we have
$$
 \mathbb E\|\Phi(E)\|_F^2
 \le (2s-1)\ell_s u s^2 \rho n,\qquad
 \mathbb E\operatorname{rank}\Phi(B)\le \ell_s u s^2 b.
$$
If $q$ singular values of a matrix are at least $\tau$, adding a matrix $F$ leaves rank at least $q-\|F\|_F^2/\tau^2$. Indeed on the intersection of the first $q$ right singular directions with the new kernel, $F$ must have norm at least $\tau$ on each unit vector. Sum over an orthonormal basis of that intersection. Apply this to $E$, subtract the rank cost of $B$ and take expectations. Since $n_s=(2s-1)\ell_s$, this proves (5).

In particular $\rho=o(1)$, $b=o(n)$ and $t\to\infty$ give $(2-o(1))tn$ by first fixing $s$ large, then $\tau$ small, and then taking sufficiently large sizes. If $n=\Theta(t)$, $\rho=O(1/n)$ and $b=O(1)$, take $s=\lceil\ln t\rceil$ and $\tau=t^{-1/4}$ to obtain
$$
 \operatorname{rank} A\ge \left(2-O\left(\frac{\ln\ln t}{\ln t}\right)\right)tn.       \tag{6}
$$
This covers the proposed Frobenius condition $\|E\|_F^2\le6t^2$ even without per-slice assumptions. Applied directly to the switched tensor with $n=\lfloor t/2\rfloor$, it loses half the inner dimension. To keep all $t$ inner indices in the signed model we use the following separate argument.

## 6. Application to signed Boolean outputs with arbitrary one-party terms

Assume $n\ge2$. For each fixed output assume the [local zero-or-one-witness promise](README.md). Write its original mixed matrix as $A$, with designated entries $(x_i,y_i)$ for all $n$ inner indices. For $i\ne j$ define
$$
 \Delta(i,j)=A[e_{x_i}-e_{x_j},e_{y_i}-e_{y_j}].
$$
For ternary arrays $a,b$ disjoint at the designated pairs, with the four displayed endpoints omitted, we have
$$
 \Delta(i,j)>0,\qquad |A[a,b]|<\Delta(i,j).
$$
Indeed add $\pm a,\pm b$ to the two displayed differences with independent signs. Split the resulting vectors into positive and negative parts, all binary. The alternating sum of the four original scores equals the resulting bilinear evaluation because both one-party functions cancel. The two like-sign evaluations have exactly one witness each, and both unlike-sign evaluations have none. Hence every such bilinear evaluation is positive. Average over equal signs and over opposite signs separately.

Choose a minimizing pair and scale the entire slice by the positive number $4/\min\Delta$. In the interior obtained by omitting the two designated rows and columns of the pair, the total squared mass off the matching is less than 64. To see this, retain independently one endpoint of each remaining designated pair, keep unmatched endpoints, and average the squared bilinear evaluation over independent signs on the retained rectangle. It is below 16. Every interior off-matching entry survives with probability at least $1/4$.

At most three of the remaining designated entries are less than one. If four were below one, split them into two sets $I,J$ of size two. For $i\in I,j\in J$ we would have
$$
 A_{x_i y_j}+A_{x_j y_i}=A_{x_i y_i}+A_{x_j y_j}-\Delta(i,j)<-2 .
$$
Summing over four pairs gives less than $-8$, while the two opposite rectangles $I\times J,J\times I$ each have absolute sum below four, a contradiction.

Replace all omitted strips by the desired matching pattern with weight one on their designated entries. Replace any of the at most three remaining bad designated weights by one as well. This costs matrix rank at most $2+2+3=7$ per output. The remaining error off the matching has squared mass below 64 per output. The rescaling of the output slices preserves joint rank. Applying (5) with $\rho=64/n$, $b=7$ and $n=t$ proves
$$
 \boxed{\displaystyle R\ge
 \left(2-O\left(\frac{\ln\ln t}{\ln t}\right)\right)t^2 .}               \tag{7}
$$
The one-party terms can be arbitrary and the real coefficient scales are unrestricted. This proves a leading-constant improvement. The superquadratic exponent for this model is still open.

One can also apply the [Gaussian version](gaussian.md) of (5) directly to this same unpaired reduction. This yields $R\ge(2-O(1/\ln t))t^2$.

## What the checks establish

[Unpaired.lean](Unpaired.lean) proves the local threshold reduction through the strict squared-error estimate and the bound of three on bad entries. The [clean replay](../../verification/unpaired.txt) checks 13 modules and audits 70 declarations, including the 17 reports from this module. Run `(cd work && lake env python3 -B ../tools/lean_replay.py unpaired)` in the [prepared environment](../../docs/reproduce.md). The rank-seven repair and the exterior-map estimates are separate mathematical arguments.

For $s=2,3$ the [exact test](check_wedge.py) uses factorized equations mixed by an invertible matrix. The roots are known from Section 1. The program verifies (2) and compares (3) entry by entry with independent rational inversion, including weights larger than $10^{20}$. For $s=2$ it expands all 924 minors symbolically, cancels equal monomials and checks domination of each remaining weight monomial. A last exercise checks the unpaired reduction on Boolean scores with nonlinear one-party terms. These checks cover finite examples. The genericity and asymptotic statements rely on the proofs above.
