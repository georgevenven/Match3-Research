# Sharing the sender table without value spacing

This extension of [the common embedding theorem](shared.md) allows distinct sender values to be arbitrarily close. The issue is that each receiver may use a different public reference. Storing a separate table of log-value differences for every reference would charge the number of heads twice.

## 1. Result

**Theorem 2.** Use the assumptions of [Theorem 1](shared.md), with fixed sender dimension $d$ and only the upper range bound $\max v-\min v\le N^a\epsilon$. Put $u=\max(1,2d-2)$. For every fixed $\eta>0$ and all sufficiently large $N$, the conditions

$$
 r(C+r)\le N^{1-\eta},\qquad r^{2u}(C+r)\le N^{4-\eta}
$$

are incompatible. In particular $C\le rN^{o(1)}$ implies $r\ge N^{\min(1/2,4/(2u+1))-o(1)}$.

The proof uses a geometric cutting lemma and a finite-dimensional observation about the functions $\log(z+\delta)$ on the actual sender set. All constants below can depend on $a,d$. We use the same $\ell,\Delta,\lambda,\delta,R$ as in Theorem 1, reserving $\delta_x$ for a separate positive distance below. Take $n=\lceil(C+r)\ell^{K_d}\rceil$ with $K_d=4d+40$ to absorb the polynomial logarithmic factors.

## 2. Tests and reference selection

Use the ordinary sampled score maximum $z_0$ of [Section 2](shared.md). For a receiver and coordinate put

$$
 g_y=v(y)-v(z_0),\quad W_y=\exp s_x(y),\quad U_y=W_y|g_y|.
$$

Pick $z_1$ maximizing $U$ in the same sample. The two desired dominations are $W_y\le W_{z_0}$ and $U_y\le U_{z_1}$. The same sampling estimate applies, since for each possible $z_0$ we may order the whole alphabet by $W_y|v(y)-v(z_0)|$ before sampling. Test the two dominations, the near comparisons $W_y\ge e^{-\Delta}W_{z_0}$ and $U_y\ge e^{-\Delta}U_{z_1}$, and both weak signs of $g_y$.

For fixed $d$ these tests form a fixed definable family in the real exponential field. The following are the only additional geometric inputs.

1. The real exponential field is o-minimal by [Wilkie's theorem](https://personalpages.manchester.ac.uk/staff/marcus.tressl/papers/IntroductionO-minimalApplicationToNeuralNetworkLearning.pdf#page=19).
2. [Anderson, Theorem 4.1](https://arxiv.org/pdf/2104.07769#page=9) gives a distal cell decomposition of exponent $u$. The end of the proof on page 10 gives the exponent $2d-2$ for $d\ge2$.
3. [Chernikov, Galvin and Starchenko, Theorem 3.2](https://academicweb.nd.edu/~dgalvin1/pdf/journal/cutting_lemma_J.pdf#page=6) therefore gives $O_d(\lambda^u)$ cells with at most a $1/\lambda$ fraction of the tests crossing each.

Here the finite family can be combined into one formula with a real parameter indicating the test type. To use weights, first collapse tests with identical label patterns to one representative. Approximate their probabilities by rational masses with total variation at most $1/(2\lambda)$. Make copies using a dummy unused parameter so the parameters are distinct. Apply the theorem with $2\lambda$, assign each point to one of its covering cells and restrict to the labelled points. A crossing on these labels was also a crossing in that cell. This gives the requisite bound on original probability, even for coincident points or mass at exact equality.

Now select the two cells and construct the hard input by [Sections 4–5](shared.md), using $J=O_d(\lambda^u)$. The two numerical hypotheses absorb all fixed logarithmic factors. A good receiver-coordinate can be in any of the following cases.

* **Ordinary near.** Use the exact linear sum and the ordinary Taylor correction from Theorem 1 with pivot $z_0$. On occupied basis labels $W_{z_0}|v_y-\theta|\le e^\Delta R_\theta^*$. Choose a larger Taylor degree and smaller rounding step as in [the spacing-free argument](logarithmic.md).
* **Ordinary far.** Here $\rho\ge1-e^{-\Delta}$. In $W_y(v_y-\theta)=W_y(v_{z_0}-\theta)+W_y g_y$, drop the first part at cost at most $e^{-\Delta}W_{z_0}|v_{z_0}-\theta|$ per copy. If $g$ vanishes on the cell or if the lifted comparison is far, drop the second part too, at cost at most $e^{-\Delta}U_{z_1}$ per copy. The publicly known $U_{z_1}$ satisfies $U_{z_1}\le 2R_\theta^*$ since $W_{z_1}\le W_{z_0}$.
* **Ordinary far and lifted near with nonzero $g$.** The remaining signed term has magnitude at most $U_{z_1}$. Its logarithm is close to constant across the cell. A common Taylor representation for this case is the point of the next two sections.

## 3. A finite partition for logarithms with varying offsets

**Lemma.** Let $z_y\ge0$ be a finite list. For each index $x$ take $\delta_x>0$ and suppose $y\mapsto\ln(z_y+\delta_x)$ is within $\Delta$ in supremum norm of a single common linear space of functions of dimension at most $d+1$. Then one can partition the list into at most $2(d+2)+1$ groups independent of $x$ so that, on each group, at least one of the following holds for each $x$.

1. All $z_y\le\delta_x$.
2. All $z_y\ge\delta_x$.
3. All $z_y>0$ and $\max\ln z_y-\min\ln z_y\le B$, where $B=4(d+2)(\Delta+1)$.

**Proof.** Separate all zeros. Sort the distinct finite $s_y=\ln z_y$ and put $t_x=\ln\delta_x$. By the log-sum-exp identity, $\max(s_y,t_x)$ differs from $\ln(z_y+\delta_x)$ by at most $\ln 2$. Thus the matrix of maxima is within $\Delta+1$ entrywise of a matrix of rank at most $d+1$.

Greedily extend a consecutive group of $s_y$ until adding the next point would produce an interval $[a_j,b_j]$ of length $>B$ with some $t_{x_j}$ strictly inside. Close the group just before that point, then start the next group at $b_j$. Here $a_j$ is the group's first point. The failed intervals have disjoint interiors and ordered endpoints. The final groups have the claimed property.

Let $p=d+2$. If there were at least $2p$ failed intervals, take the $p$ rows indexed by the odd intervals' chosen $x_{2i-1}$. For each even interval $[a_{2j},b_{2j}]$, subtract the column at its left endpoint from the one at its right and divide by its length. On the exact maximum matrix the transformed entry is one for $i\le j$ and zero otherwise. On the approximating matrix, rank is at most $p-1$ and each entry differs by less than $2(\Delta+1)/B$. Subtract each next row from its predecessor simultaneously, retaining the last row. The resulting matrix is within $4(\Delta+1)/B$ entrywise of the identity. Each interval used has length strictly greater than $B$, so every absolute row-sum error is strictly below one. The matrix is invertible by strict diagonal dominance. This contradicts the rank bound. Fewer than $2p$ failed intervals give at most $2p$ positive groups and one zero group. ∎

[Hinge.lean](Hinge.lean) verifies the rank calculation. [HingeCover.lean](HingeCover.lean) proves the full grouping statement as `SharedHinge.positive_cover`, coloring a positive point by the maximum number of failed intervals starting at or after it. Two points of equal color cannot span a failed interval since that interval could be prepended to the later point's chain. A separate color handles zeros. See the [axiom report](../../verification/columns.txt).

## 4. Common moments for the lifted near case

Fix one scalar coordinate, the public tape, the surviving private sender alphabet and the sign of $g$. On the positive side write $a_0=\min_y v(y)$, $z_y=v(y)-a_0$ and $\delta_x=a_0-v(z_0(x))>0$. On the negative side apply this to $-v$. These quantities use the candidate alphabet including absent alternatives, so both parties can form them. In either case $|g_y|=z_y+\delta_x$ and lifted nearness gives

$$
 \ln U_{z_1}-\Delta\le s_x(y)+\ln(z_y+\delta_x)\le\ln U_{z_1}.
$$

The common space $\operatorname{span}(1,e_1,\ldots,e_d)$ satisfies the lemma. Its rows $x$ here are just the good candidates in this case, including reference receivers. Run the lemma separately once per coordinate and sign. If no such receiver exists no groups are needed.

On a group of type 1 or 3 the spread of $s_x(y)$ is at most $B+\Delta+1$. Indeed the variation of $\ln(z_y+\delta_x)$ is at most $\ln2$ in type 1 and at most $B$ in type 3. On a group of type 2, $z_y>0$ and $s_x(y)+\ln z_y$ has spread at most $\Delta+\ln2$. Accordingly evaluate one of the identities

$$
 W_y|g_y|=
 \exp(s_x(y))(z_y+\delta_x)
 =
 \exp(s_x(y)+\ln z_y)(1+\delta_x/z_y)
$$

using the first expression on groups of type 1 or 3, and the last expression on type 2. A zero group only uses the first. Fix one common label $y_*$ in each group. In these **lifted** groups subtract its exponent before approximating the exponential and restore the known scale afterwards. This label may be absent because we are in the ordinary far case with $\rho\ge1-e^{-\Delta}$ and there is at least one occupied private slot. By contrast, in the ordinary near case the pivot is the occupied $z_0$ from the public sample. This distinction preserves exactness when $\rho=0$. No logarithm or inverse of zero is needed.

For the first expression use ordinary monomials of degree up to $D+1$ since $z_y$ is affine. For the second, write $a_y=s_x(y)-s_x(y_*)$ and $b_y=\ln z_y-\ln z_{y_*}$. With $P_D(w)=\sum_{j=0}^D w^j/j!$ we have

$$
 P_D(a_y+b_y)=\sum_{j=0}^D \frac{a_y^j}{j!}P_{D-j}(b_y).
$$

Here $a_y$ is **homogeneous linear** in $e(y)-e(y_*)$. Use all monomials of degree exactly $j$ in that difference multiplied by $P_{D-j}(b_y)$, both with and without the factor $1/z_y$. This costs $2\binom{d+D}d$ features on positive groups. The total is $O_{a,d}(\ell^d)$ per group and the basis is independent of $x$. Only the sum $a_y+b_y$ has to be bounded. Individual features can be enormous and are never transmitted.

### Error and bits

Take $\xi=N^{-20a-100}$. The Taylor series through a sufficiently large $O_{a,d}(\ell)$ degree has relative error at most $\xi$ on $[-B-\Delta-1,B+\Delta+1]$. For example the remainder on $[-b,b]$ is at most $e^b(eb/(D+1))^{D+1}$ and the minimum exponential is $e^{-b}$. For ordinary near terms use the series for $e^u-1$, with relative error also at most $\xi$ and exactness at zero.

On each nonempty occupied group transmit the labels of a maximum-volume basis of its occupied columns and the coefficients of their multiplicity-weighted sum to absolute error $\xi$. Arbitrarily large local features pose no word problem for the **communication simulation**, since the coefficients are bounded by $N$. For a lifted near term the true magnitude is at most $U_{z_1}$ on every occupied sender. Thus a polynomial evaluation on any named basis column has magnitude at most $(1+\xi)U_{z_1}$. The sum of the approximation errors over all groups is at most $N\xi U_{z_1}$. The total coefficient-rounding error is at most $2N\xi U_{z_1}$ because there are at most $N$ occupied basis labels across groups for that sign. These bounds give computable radii. Together with the dropped terms they are below $N^{-4a-14}\rho R_\theta^*$ for large $N$.

For the ordinary near branch the common ordinary basis and the two exact endpoint searches of [Theorem 1](shared.md) suffice. On a named column the absolute Taylor correction is at most $4e^\Delta\rho R_\theta^*$, using $1-W_y/W_{z_0}\le2\rho$ and $W_{z_0}/W_y\le e^\Delta$. The radius $4Nb\xi$ times the maximum named correction, with $b\le N$ the basis size, still gives the desired bound. No step uses a gap from a grid cut.

There are $O_d(r)$ groups in total. The messages cost $O_{a,d}(r\ell^{d+1})$ bits and the ordinary searches cost $O_a(r\ell^3)$. Both are $o(n)$. The exact repair and protocol conclusion in [Section 5](shared.md) now apply. ∎

The cutting exponent concerns fixed dimension. The argument allows arbitrary value spacing and arbitrary score spread. It still needs the polynomial upper range in tick units and a common sender table fixed before sampling the network tape.
