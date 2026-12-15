# A first inverse moment for the exterior map

Use the notation and inverse formula (2)–(3) of [the exterior-map proof](wedge.md). This argument **replaces** Sections 3–4 of that proof. The null sets of Sections 1–2 remain null for complex Gaussians by absolute continuity. Throughout this variant the scalar entries of $g$ are independent standard complex Gaussians of density $\pi^{-1}\exp(-|z|^2)$ on $\mathbb C$. Use $p=s-1$, $h=2p$, $L=\binom{2p}p$, $n_s=(2s-1)L$ and arbitrary $W_{ij}\ge1$.

**Claim.** With the nuclear norm (sum of singular values) one has
$$
 \frac1{n_s}\mathbb E\|K_W^{-1}\|_*
 \le 2\sqrt{2\pi}\,(4\pi)^p\,\frac{\sqrt{(2p)!}}{s^s}
 \le 6(8\pi)^p .                                                   \tag{A}
$$
The bound is independent of the weight ratios. Thus, in (5), replace the logarithmic loss $L_s/\ln(1/\tau)$ by $6(8\pi)^p\tau$. In (5) the error estimate needs centering, independence across output cells and unit second moments. The identity $\|g_z\wedge\cdot\|_F^2=(2s-1)L$ from unit phases now holds in expectation. For $\rho=O(1/t)$, $b=O(1)$ and $n=\Theta(t)$ this gives
$$
 R\ge (2-O(1/\ln t))tn,                                             \tag{B}
$$
by taking $s=\lfloor(\ln t)/(4\ln(8\pi))\rfloor$ and $\tau=t^{-1/3}$. This applies also to the unpaired signed reduction in Section 6. Here is a proof of (A).

## Coordinates and a zero-count identity

On the full support chart $x_s=y_s=1$, parametrize the other $h$ entries of $x,y$ by exponentials of $u+i\theta$, for $u\in\mathbb R^h$ and angles on $(\mathbb R/2\pi\mathbb Z)^h$. Coordinate charts crossing the origin of an angle are included. For the real chart take the same positive magnitudes and fix arbitrary signs for these $h$ entries. Put
$$
 z_{ij}=W_{ij}x_i y_j,\qquad Z=\|z\|_2,\qquad a=z/Z .
$$
Let $B$ be the matrix with $h$ columns obtained by taking $a$ restricted to one of the first $p$ rows or first $p$ columns, as vectors in the full $s^2$-coordinate space, and projecting each orthogonally off the unit vector $a$. Write
$$
 C=B^*B,\qquad r_i=\sum_j |a_{ij}|^2,\qquad c_j=\sum_i |a_{ij}|^2 .
$$
Here $r_i,c_j$ are scalar marginal masses, distinct from the projected vectors denoted by the same letters in the exterior-map proof. This Gram matrix depends only on $u$. It is positive definite because the row and column indicator functions omitting the last row and column are linearly independent modulo constants on the full grid. The first principal $p$-block is $\operatorname{diag}(r_1,\dots,r_p)-r_{[p]}r_{[p]}^\top$, of determinant $\prod_{i=1}^s r_i$, by the rank-one determinant identity. The other block has determinant $\prod_{j=1}^s c_j$.

Let $P$ be the $h$-row random matrix of Section 1. In the complex calculation its entries are independent standard complex Gaussians. In the real calculation they are independent real $N(0,1)$. At a root $Pz=0$ the Jacobian of $Pz$ in logarithmic coordinates is $Z J$ with $J=P B$. In the complex case this is the holomorphic derivative with respect to $u+i\theta$, since projection off $a$ has no effect at a root. For a nonnegative root statistic $F$ we have
$$
 \begin{array}{ll}
 \mathbb E\sum_{Pz=0} F =
 (2\pi)^{-h/2}\int_{\mathbb R^h}\mathbb E_0[|\det J|F]\,du
    &\text{on one real sign chart},\\[3pt]
 \mathbb E\sum_{Pz=0} F =
 \pi^{-h}\int_{\mathbb R^h}\int_{[0,2\pi)^h}
          \mathbb E_0[|\det J|^2 F]\,d\theta\,du
    &\text{on the complex chart}.
 \end{array}                                                       \tag{C}
$$
Here the sum is over regular roots. In $\mathbb E_0$ take the Gaussian conditional law given $Pz=0$ at that parameter, with any extra independent randomness unchanged. On the span of the columns of $B$ this conditional $P$ acts as a standard $h$-by-$h$ Gaussian matrix $G$ in an orthonormal basis. Indeed the column directions of $B$ are orthogonal to $a$, and Gaussian evaluations on orthogonal vectors are independent. In the complex case the covariance vanishes by $B^*a=0$ and the unconjugated second moments vanish by circular symmetry. Thus the underlying real Gaussian vectors are independent.

To verify (C) directly, separate out the column $P_{ss}$ of the matrix and fix all others. Solve the equations for this column as a function of the parameters using $z_{ss}=W_{ss}$. Its derivative is $-ZJ/W_{ss}$ at a solution. Apply ordinary change of variables on the regular set, counting all inverse images. This follows by taking countably many local injectivity charts and partitioning them into disjoint measurable pieces. Use the absolute Jacobian for the real chart and its squared complex determinant for the complex chart. Integrate with the matrix density. Replacing $P_{ss}$ by $Pz$ with the parameters fixed contributes the density factor $|W_{ss}|^{-h}$ or $|W_{ss}|^{-2h}$. These are precisely the factors from the derivative. The density of $Pz$ at zero is $(2\pi Z^2)^{-h/2}$ or $(\pi Z^2)^{-h}$, respectively. All powers of $Z$ cancel. Use the identity first for bounded statistics and then by monotone convergence, defining the integrand to be zero on singular matrices. Only regular roots have been counted. Nonnegative integrals may be taken in either order.

## Bounding the geometric integral with real roots

For real $P$ the total number of regular roots across all $2^h$ sign charts is at most $L$. Any finite set of such roots persists under arbitrarily small complex perturbation by the implicit function theorem, and generic complex systems have exactly $L$ roots by Section 1. Since $|\det J|=\sqrt{\det C}\,|\det G|$, the first part of (C) gives
$$
 \int_{\mathbb R^h}\sqrt{\det C}\,du
 \ \le\ \frac{L(2\pi)^p}{2^{2p}\mathbb E|\det G_{\mathbb R}|}
 \ =\ \frac{\pi^p}{p!}.                                          \tag{D}
$$
Indeed the absolute real Gaussian determinant is the product of successive projected column lengths in Gram–Schmidt. A standard $k$-dimensional real Gaussian has expected length $\sqrt2\,\Gamma((k+1)/2)/\Gamma(k/2)$ by radial integration. Multiplying for $1\le k\le 2p$ gives $(2p)!/(2^p p!)$. Every sign chart has the same integral because $C$ depends only on the magnitudes.

## Applying the complex identity to the inverse

Fix a distinguished coordinate $e$ and write $A_e$ for the submatrix of the inverse from output coordinates containing $e$ to input coordinates omitting $e$, padded with zeros. It is given by (3). For a root write $J=[J_1\ J_2]$ with $p$ columns in each part. Set $V_i=\sqrt{\det(J_i^*J_i)}$. In the normalization $a$ the two $p$-vectors in (3) have lengths $V_1,V_2$ and the modulus of their top pairing is $|\det J|$. One rank-one summand has nuclear norm
$$
 F=\frac{\|x\|_2\|y\|_2}{Z}\frac{V_1 V_2}{|Qa|\,|\det J|}.
$$
This follows by using $x/Z,y$ as the representatives of $a$. The functional given by exterior pairing has the same norm as its coefficient vector. The first ratio is at most one because $W_{ij}\ge1$. Also $Qa$ is an independent standard complex Gaussian and $\mathbb E|Qa|^{-1}=\sqrt\pi$.

For $G$ standard complex Gaussian of size $h=2p$, $\mathbb E|\det G|^2=h!$. For an $h$-by-$p$ standard complex Gaussian the fourth moment of its column volume is
$$
 T=\prod_{k=p+1}^{2p}k(k+1)=\frac{(2p)!}{p!}\frac{(2p+1)!}{(p+1)!}.
$$
These identities again follow by projecting successive independent columns. The squared norm in complex dimension $k$ is a sum of $k$ independent mean-one exponentials, with second moment $k(k+1)$. Thus $\mathbb E_0 V_1^4=T(\prod r_i)^2$ and $\mathbb E_0 V_2^4=T(\prod c_j)^2$. In the integrand $|\det J|^2 F$ cancel one factor $|\det J|$ on the regular set before extending by zero. Hölder with exponents $2,4,4$ gives
$$
 \mathbb E_0[|\det J|^2 F]
 \le \sqrt{\pi}\sqrt{\det C}\sqrt{(2p)!}\sqrt T
           \sqrt{\prod r_i\prod c_j}
 \le \sqrt{2\pi}\sqrt{\det C}\sqrt{(2p)!}\frac{(2p)!}{p!}\,s^{-s} .
$$
In the last inequality both probability vectors have length $s$. No independence between $J_1,J_2$ was used. The complex formula in (C), the angular volume and (D) now imply
$$
 \mathbb E\|A_e\|_*
 \le \mathbb E\sum_{Pz=0} F
 \le \sqrt{2\pi}\,L(4\pi)^p\,\frac{\sqrt{(2p)!}}{s^s}.               \tag{E}
$$

## Combining overlapping submatrices

An inverse entry with input index set $I$ of size $p$ and output index set $T$ of size $p+1$ occurs in $d=|T\setminus I|$ blocks $A_e$, where $|I\triangle T|=2d-1$. For $0\le v\le1$, draw independent signs of mean $v$ on the $2p+1$ coordinates. Multiply each input and output basis vector by the product of signs over its index set. This changes no nuclear norm. In expectation this operation multiplies the given entry by $v^{|I\triangle T|}$. Apply it to the sum of all blocks, integrate from zero to one and multiply by two. The entry multiplier, including multiplicity, is $2d\int_0^1 v^{2d-1}dv=1$. Thus
$$
 \|K_W^{-1}\|_*\le2\sum_e\|A_e\|_* .
$$
Combining with (E) proves (A), using $\sqrt{(2p)!}\le(2s)^p$. Equation (B) follows by counting singular values below $\tau$ via $\tau\|K_W^{-1}\|_*$.

## An explicit asymptotic coefficient

Stirling's formula in the first inequality of (A) gives an upper bound $O(p^{-3/4}(8\pi/e)^p)$ for the normalized inverse moment. Write $a_*=8\pi/e$. For large $t$ take
$$
 \tau=t^{-1/2}(\ln t)^2,\qquad
 s=\left\lfloor\frac{\tfrac12\ln t-4\ln\ln t}{\ln a_*}\right\rfloor.
$$
Then $\tau a_*^p=O((\ln t)^{-2})$. Under the hypotheses of (B) the error term $s^2\rho/\tau^2$ is also $O((\ln t)^{-2})$. Rounding the number of blocks and subtracting the repairs costs $O(s/t+s/n)$ after division by $tn$. Thus
$$
 R\ge \left(2-\frac{2\ln(8\pi/e)+o(1)}{\ln t}\right)tn.
$$
In particular this applies to the local signed threshold problem with $n=t$.
