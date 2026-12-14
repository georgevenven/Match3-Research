# Three-party diagonals under two simultaneous errors

A [shorter proof](syndrome.md) gives a stronger finite slice-rank estimate. The independent argument below also explains the tensor-power method and its precision costs.

Consider a compiler that takes a computed Boolean table and represents it by sums of site-local linear restrictions of pair wires. How much can it save if it only has to match the table up to a small Euclidean error and an arbitrarily large multiple of a power of two?

For the three-party diagonal the following results give an obstruction. They apply directly to [a small two-layer Match3 network](README.md#4-exponential-diagonal-for-rejection-with-a-small-actual-network) on a restricted family of inputs. This direction of the implication matters. A general compiler with a small budget would contradict the obstruction. It does not follow that the network needs a large budget in its own cost model.

- **Lean 4.24.** For a squared relative error of at most $1/2$, at most $2^r$ terms and at most $p$ bits of wires per term, the actual network's rejection tensor satisfies $3n\le 3r+2p+6b+6$. Here $b$ counts binary denominator bits. The [end-to-end theorem](Robust/RobustNet.lean) includes the network's word bound and correctness. [Replay log](../../verification/robust.txt).
- **Mathematical proof in Sections 3–6.** For every relative error $\rho<1$, the loss from denominator precision can be made logarithmic in $1+b/q$ instead of linear in $b$. In particular, at fixed error below one, even $q=1$ and polynomial $b$ give the full $3/2$ asymptotic wire cost per copy. The proof below does not invoke a spectral functional. The stronger statement has no end-to-end Lean certificate.
- **Follow-ups.** The [digit argument](digit-tradeoff.md) gives matching exponents with an elementary proof. The [modular collision argument](syndrome.md) gives a stronger finite inequality using field descent.
- **Scope.** This concerns one diagonal and its three singleton cuts. [Arithmetic Tensor Geometry, Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L302) treat the planar spectral price for products of shared labels. Our arguments do not establish that general theorem.

## 1. Setup and cost

All logs are base two. Take integers $d\ge1$, $b\ge0$ and $q\ge1$. On a set of $d$ labels let $D_{ijk}=[i=j=k]$. Assume
$$
 D=Z+G+E,\qquad Z\in2^{-b}\mathbb Z^{d\times d\times d},\qquad
 G\in 2^q\mathbb Z^{d\times d\times d},\qquad
 \rho^2=\|E\|_F^2/d<1,\qquad b\ge0,\quad q\ge1 .
$$
All divisibility conditions are entrywise. Individual factors of the representation of $Z$ can be arbitrary complex numbers. Only their sum must have the prescribed grid.

Write $R$ for the slice rank of $Z$, a nonnegative integer. Lower bounds on $R$ apply to every upper bound on this rank. A slice is one vector in any one of the three directions times an arbitrary matrix in the other two. A triangle of pair-wire dimensions $a,c,f$ gives
$$
 \sum_{u=1}^a\sum_{v=1}^c\sum_{w=1}^f X_{iuv}Y_{juw}Z'_{kvw}.
$$
Grouping around the cheapest vertex gives at most $\min(ac,af,cf)\le(acf)^{2/3}$ slices. Thus $s$ triangles of volume at most $2^W$ give $R\le s2^{2W/3}$, even when their cheapest vertices differ. Equivalently take $R$ equal to the sum of those minimum products. This step is [formalized](Robust/Triangle.lean).

The same slice bound works on paper for pair wires with auxiliary sites and three terminals one unit apart. A cut isolating one terminal gives at most the product of crossing alphabet sizes in slices by fixing the crossing indices. For $0<t<1/2$ cut around each terminal at radius $t$. For any edge, integrate over $t$ the number of these three cuts it crosses. If both endpoints belong to the same open half-radius ball, the integral is at most the edge length by the reverse triangle inequality. If they belong to different balls, the sum of the two depths below radius $1/2$ is at most the length by the triangle inequality between centers. With one or zero endpoints inside the balls the claim is immediate. Weighting by log alphabet sizes gives integral at most the total length-weighted cost $W$. Some isolating cut therefore has log capacity at most $2W/3$. This argument allows a different auxiliary network for each term.

## 2. The finite Lean result

Let $A=2^b Z$ and $C=4^b$. Let $v$ count diagonal entries of $A$ nonzero modulo $2^{b+q}$ and $h$ the analogous count off the diagonal. Then
$$
 C(d-v)+h\le C d\rho^2,\qquad v^2\le R(v+2h).
 \tag{1}
$$
For a lost diagonal entry, $Z+G$ is an even integer so the residual has magnitude at least one. A surviving off-diagonal residue forces magnitude at least $2^{-b}$. [Energy.lean](Robust/Energy.lean) works in integer ticks.

For each offending triple choose one pair of unequal indices. On the $v$ surviving vertices, join each such pair that lies inside the vertex set. An independent set of size at least $v^2/(v+2h)$ exists. For instance, choose vertices earlier than all their neighbors in a uniform ordering and use Cauchy–Schwarz. [CubePacking.lean](Robust/CubePacking.lean) uses minimum-degree deletion, and [BadTriples.lean](Robust/BadTriples.lean) passes from edges to triples.

On the resulting subcube divide each first-coordinate row by the largest power of two dividing its diagonal in $A$. This leaves odd diagonal and even off-diagonal entries. The slice factors themselves need not make sense modulo two. Instead extend the local ring at two to a valuation ring in the ambient characteristic-zero field with $2$ still a nonunit. To remove a slice, pivot at a largest singleton-vector coordinate for this valuation, subtract row multiples with integral ratios, and delete its index in all three directions. The old pivot row has only zero residues on the smaller cube, so the identity residues persist. Rotate the axes as necessary. A zero vector also permits deletion. Thus the clean cube size is at most the number of slices. See [ModSlice.lean](Robust/ModSlice.lean) and [Dyadic.lean](Robust/Dyadic.lean).

For $d>0$, (1) implies
$$
 R\ge d\frac{(1-\rho^2)^2}{1-\rho^2+2C\rho^2}.
$$
Here $v^2/(v+2h)$ increases with $v$ for fixed $h$. At $\rho^2\le1/2$ use both terms of the energy inequality to obtain $d\le2v$ and $v+2h\le2Cv$. Thus $d\le4CR$. [Budget.lean](Robust/Budget.lean) clears denominators, cubes and takes integer exponents to give the stated bit inequality when $d=2^n$. The argument pays for denominator bits even when $q=1$.

## 3. A stronger bound by taking powers

**Theorem.** Put $\eta=1-\rho^2$ and $C_*=1+b/q$. Then
$$
 \boxed{\displaystyle R\ \ge\
 \frac{\eta\,d}{768\,C_*^2\lceil\log_2(8/\eta)\rceil}.}
 \tag{2}
$$
In particular for $d=2^n$,
$$
 W+\tfrac32\log s\ \ge\ \tfrac32 n
 -\tfrac32\log\!\left(768\,C_*^2\lceil\log(8/\eta)\rceil/\eta\right).
 \tag{3}
$$
The full per-copy rate holds if $\log s+\log C_*+\log(1/\eta)=o(n)$. Neither a bound on the magnitude of $G$ nor a grid on individual slice factors is needed.

We first prove a local inequality. Restrict all three legs to the same nonempty subset of size $m$. Set $T=Z+G$ on this cube. Assume its diagonal $a_i=T_{iii}$ is positive. Let
$$
 a=\left(\prod_i a_i\right)^{1/m},\quad
 A_{ijk}=a_i[i=j=k],\quad F=T-A,\quad
 \epsilon^2=\frac1m\sum_i\sum_{j,k}\frac{|F_{ijk}|^2}{a_i^2}.
$$
Here $A$ denotes a weighted diagonal, distinct from the integer table in Section 2. With $\mathrm e$ the base of natural logarithms, we claim
$$
 \frac Rm\ \ge\ \frac{q-\log a}{b+q}-4\mathrm e\,\epsilon^2 .
 \tag{4}
$$
Only a lower bound on slice rank for the full tensor is sought. A restriction can use the original $R$ slices, with zeros allowed.

For $m=1$, the local claim follows directly. A nonzero $Z$ requires at least one slice and $a\ge2^{-b}$. If $Z=0$, positivity forces $a\ge2^q$. We henceforth take $m\ge2$.

Suppose (4) fails. Fix real numbers $\lambda>1/m$ and $\delta>4\mathrm e\,\epsilon^2$ so that
$$
 \delta+R\lambda<\frac{q-\log a}{b+q}\le1.
 \tag{5}
$$
The last inequality follows from $a_i\ge2^{-b}$. Keep the base instance fixed and take $k$ to infinity through multiples of $m$. At each site keep only the words $\mathcal W\subseteq[m]^k$ with $k/m$ occurrences of every symbol. Write $D_0=|\mathcal W|$. In particular $m^k/(k+1)^m\le D_0\le m^k$ by the multinomial theorem and the maximal balanced coefficient. On these words $A^{\otimes k}$ is $a^k$ times the diagonal.

### 3.1 An approximation with an integral expansion

Let $u=\lfloor\delta k\rfloor$. Truncate the expansion of $(T-F)^{\otimes k}$ at $u$ copies of $-F$ to obtain $P$. Restrict to the three copies of $\mathcal W$ throughout. We have
$$
 P=a^k D_{\mathcal W}+J,\qquad
 \|J\|_F=o(a^k\sqrt{D_0}).
 \tag{6}
$$
To see this, fix a first word $x$. At an entry with $h$ off-diagonal positions, the relative multiplier of the product of the corresponding entries of $T$ is $\sum_{j=0}^{\min(h,u)}(-1)^j\binom hj$. It is one for $h=0$, zero for $1\le h\le u$ and of magnitude $\binom{h-1}u\le2^h$ otherwise. This identity uses multiplication only and also holds when an entry vanishes.

For $i\in[m]$ put $e_i=\sum_{j,l}|F_{ijl}|^2/a_i^2$. Sum the squared errors over the other two words, relaxing their type constraints. For a fixed set of off-diagonal positions the squared sum before the multiplier is bounded by $a^{2k}$ times the product of their $e_{x_j}$. The elementary symmetric sum of degree $h$ is at most $(k\epsilon^2)^h/h!$ because $\sum_j e_{x_j}=k\epsilon^2$. Using $h!\ge(h/\mathrm e)^h$ gives a squared error per first word at most
$$
 a^{2k}\sum_{h>u}\left(\frac{4\mathrm e\,k\epsilon^2}{h}\right)^h=o(a^{2k}).
$$
The ratio in the parentheses is bounded below one by a fixed gap. The geometric mean and the divisions here enter only the real norm estimate. The tensor $P$ itself is formed by integer additions and multiplications of dyadic entries.

### 3.2 Few linear conditions kill repeated slices

Put $l=\lceil\lambda k\rceil$. For one site form the space $\mathcal B$ spanned by all vectors invariant under permutations of some $l$ positions. For a fixed choice of positions the orbit indicators form a basis of its invariant space. Choose a matrix $B$ of $t=\dim\mathcal B$ independent rows spanning $\mathcal B$ from this collection of zero-one vectors. We need
$$
 t\log(2D_0)=o(D_0).
 \tag{7}
$$
If $l>k$ take $t=0$. Otherwise order the words lexicographically. For a word with no weakly increasing subsequence of length $l$, group positions by the length of the longest weakly increasing subsequence ending at that position. Positions of any one group in increasing position order have strictly decreasing symbols. There are at most $l-1$ groups. Antisymmetrize the word vector within each group. Its lexicographically largest word is the original, with coefficient one. Every set of $l$ positions contains two from one group. Swapping them negates the vector, so it is orthogonal to every invariant vector on that set. All these antisymmetrized vectors are independent by their distinct leading words.

It remains to count the exceptional words. A weakly increasing subsequence agrees with a fixed symbol on each of $m$ consecutive intervals, allowing empty intervals. There are at most $(k+1)^m$ choices of endpoints. For any choice the number of agreements in a uniform unrestricted word has distribution $\operatorname{Bin}(k,1/m)$. Since $\lambda>1/m$, the probability of at least $l$ agreements is $\exp(-\Omega_{m,\lambda}(k))$ by the binomial tail bound. Passing to the balanced words costs at most another factor $(k+1)^m$. This proves (7).

### 3.3 Keeping the arithmetic and the norm on the same matrix

There is $y\in\{-1,0,1\}^{D_0}$ with $By=0$, at least $D_0/4$ nonzeros, and
$$
 \|J(\cdot,y,\cdot)\|_F=o(a^k\sqrt{D_0}).
$$
For an independent sign vector $z$, the expected squared norm after contraction is $\|J\|_F^2$. At least half of the signs have squared norm at most twice this. They give at most $(2D_0+1)^t=2^{o(D_0)}$ distinct vectors $Bz$. In a largest fiber two signs differ on at least $D_0/4$ coordinates, by the volume bound on a Hamming ball of radius $D_0/4$. Take their half-difference, which is integral.

Consequently $H=P(\cdot,y,\cdot)$ is $a^k\operatorname{diag}(y)$ up to the same small Frobenius error. It has rank at least $D_0/5$ for large $k$. Indeed, on the support of $y$ each lost rank costs at least $a^{2k}$ of squared error, by taking an orthonormal basis of the kernel of that square submatrix. Also $\|H\|_F\le(1+o(1))a^k\sqrt{D_0}$.

Expand the $T$ factors in $P$ as $Z+G$. Any term with more than $R(l-1)$ copies of $Z$ lies in the sum of the three spaces with $\mathcal B$ on one leg. To see this, expand its $Z$ copies into slices. Some one slice occurs at least $l$ times. Its singleton vector repeats in the same $l$ positions. Even with the other two words fixed, that leg is invariant under their permutations. Restriction to balanced words preserves this invariance. After contraction against $y$ the middle-leg part vanishes, and the other parts have the form $B^\top U+VB$.

In all other terms, **keep the $Z$ entries unexpanded**. At most $u+R(l-1)$ factors are $-F$ or $Z$, each with denominator dividing $2^b$. The others are divisible by $2^q$. The integral contraction gives
$$
 H=B^\top U+VB+H_*,\qquad
 H_*\in 2^{\nu}\mathbb Z^{D_0\times D_0},\qquad
 \nu=qk-(q+b)(u+R(l-1)).
 \tag{8}
$$
A negative $\nu$ denotes a dyadic grid. The unrestricted complex factors in $U,V$ have no arithmetic requirements.

### 3.4 A bordered determinant

Form the block matrix
$$
 \begin{pmatrix}H&B^\top\\ B&0\end{pmatrix}.
$$
Take a nonsingular minor of maximal order containing all $t$ bottom rows and all $t$ right columns. Such a minor exists because the specified rows and columns are separately independent. Extend each to a basis of its respective row or column space. The intersection of any such bases is nonsingular, as follows from a full-rank factorization of the block matrix. Write the minor's size as $h+2t$. Since its rank is at least that of $H$, $h=\Omega(D_0)$.

By subtracting multiples of the bottom rows and right columns, replace $H$ by $H_*$ in this minor without changing the determinant. Every nonzero term of its determinant has exactly $h$ entries of $H_*$. Thus its magnitude is at least $2^{\nu h}$. For the upper bound use the original $H$. Expanding along the border and using Hadamard's inequality gives
$$
 2^{\nu h}\le
 \binom{h+t}{t}^{2}\,t^t
 \left(\frac{\|H\|_F}{\sqrt h}\right)^h .
$$
For $t=0$ the border factor is one. The two $t$-minors have entries of magnitude at most one. The bound on any $h$-minor follows from the arithmetic-geometric mean inequality on the row norms. By (7) the border contributes $o(D_0)$ bits. Taking logarithms and dividing by $kh$ yields
$$
 q-(q+b)(\delta+R\lambda)\le\log a .
$$
This contradicts (5), proving (4). The determinant step is why coefficient heights of a symmetric-group projector are unnecessary.

## 4. From one subcube to any error below one

In the full tensor put $a_i=T_{iii}$, $z_i=2a_i-a_i^2$ and $f_i=\sum_{(j,k)\ne(i,i)}|T_{ijk}|^2$. We have
$$
 \sum_i (z_i-f_i)=\eta d .
$$
Keep the indices with $z_i>f_i$ and $a_i\ge\eta/4$. Their total $z_i$ is at least $\eta d/2$, since $z_i\le2a_i$ and the discarded positive contributions below the cutoff total at most $\eta d/2$. Every kept $a_i$ is in $[\eta/4,2)$. Divide this range into $L=\lceil\log(8/\eta)\rceil$ intervals $[c,2c)$, starting at $c=\eta/4$. Some class $I$ has $\sum_{i\in I} z_i\ge\eta d/(2L)$.

Write $w_i=1-a_i/2$. For $0<a_i<2$ and $q\ge1$,
$$
 \frac{q-\log a_i}{q+b}\ge\frac{w_i}{C_*}.
$$
For $a_i\le1$ this is immediate. On $[1,2]$, $\log_2 a_i\le a_i/2$ by differentiation. Also $f_i/a_i^2\le2w_i/c$ on $I$.

Take a random subset of $I$, retaining each vertex independently with probability $\pi=c/(48 C_*)$. Apply (4) multiplied by the subset size, with the empty subset giving a zero right side. Any off-diagonal triple uses at least two different vertices, so its inclusion probability is at most $\pi^2$. Taking expectations,
$$
 R\ge \frac{\pi}{C_*}\sum_{i\in I}w_i
      -4\mathrm e\,\pi^2\sum_{i\in I} f_i/a_i^2
 \ge \frac{\pi}{2C_*}\sum_{i\in I}w_i
 \ge \frac{\sum_{i\in I} z_i}{384 C_*^2}.
$$
Here $8\mathrm e/48<1/2$ and $z_i=2a_iw_i\le4cw_i$. This proves (2).

## 5. Limits and examples

**Exact modular case.** When $E=0$, the finite proof yields $R\ge d$ for all $b,q$, sharper than (2). When $G=0$, the familiar real argument also gives $R\ge(1-\rho^2)d$. Indeed, project each singleton leg away from the span of its slice vectors. This kills $Z$. The three commuting projections together discard at most $R$ squared norm of $D$, since each marginal Gram matrix of $D$ is the identity.

**Large denominators really matter.** For $0\le i,j,k<d$ set
$$
 Z_{ijk}=2^{L(i+dj-(d+1)k)},\quad q=L\ge1,\quad b=L(d^2-1).
$$
This is a single simple tensor. The exponent vanishes exactly on the diagonal by uniqueness of base-$d$ digits. Let $G=-Z$ at the positive exponents and zero elsewhere. Let $E=-Z$ at negative exponents and zero elsewhere. For each $k$ the integers $i+dj$ are distinct, so $\rho^2\le1/(4^L-1)$. Even an arbitrarily small fixed relative error is consistent with zero wire cost at sufficiently large $b/q$.

**A smaller denominator example.** Use distinct integers $a_i$ in $[0,H)$ forming a three-term-progression-free set. Replace the exponent by $L(a_i+a_j-2a_k)$ and take $b=2LH$. Each deficit at a fixed $k$ has at most $d$ ordered representations, so $\rho^2\le d/(4^L-1)$. The [digit-sphere construction](README.md#3-the-positive-diagonal-and-its-ceiling) allows $H=d^{1+o(1)}$. Taking $L=\lceil\log(2d)\rceil$ gives $\rho=o(1)$ and $b/q=d^{1+o(1)}$. The [graded digit proof](digit-tradeoff.md) closes the gap in the exponent between this example and the quadratic loss in (2).

## 6. Consequence for the actual network

Use the [distinct-token cyclic encoding](Cycle/Cycle.lean) with $N=3n+1+l$, $l\in\{0,1,2\}$ and $N\ge10$. The [network certificate](Model/EndToEnd.lean) gives a two-layer, one-head, six-coordinate model for either rounding rule, with cost $12(384\lceil\log_2 N\rceil+2)$ and a common polynomial-size word alphabet on all inputs. On the promise it outputs every Match3 bit correctly under either index rule. Its target rejects exactly when the three independent $n$-bit strings agree. Thus $d=2^n$.

For this network any triangle compiler of the specified kind with $s=2^{o(n)}$, $\log(1+b/q)=o(n)$ and $1-\rho^2\ge2^{-o(n)}$ must pay at least $3n/2-o(n)$ wire bits per term in the maximum-cost accounting. An acceptance representation can be subtracted from the all-ones tensor with one extra term. In that case one needs the **absolute** squared error below $d$ with the stated slack, since the normalization is by the sparse rejection tensor.

In particular, no conversion with all those guarantees follows from the architecture, its small stored words and its correctness on this promise alone. A conversion that uses correctness on additional inputs, a different target, or other cost accounting remains a separate question.

[Exact finite checks](robust_check.py) and [transcript](robust_check.txt) accompany the proof. They are distinct from the [Lean verification of Section 2](Robust/RobustNet.lean).
