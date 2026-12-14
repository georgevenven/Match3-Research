# Many first-layer heads on one shared embedding

A small sender dimension can force a large number of heads even with arbitrary learned embeddings, unlimited score spread and an unrestricted final decision. The argument uses one partition of the sender space for **all** first-layer reads. Most receiver coordinates behave uniformly on a chosen cell. It is affordable to evaluate the exceptions directly.

## 1. Statement

Use $N$ position-free rows, modulus $N^4$, arbitrary repetitions and either index convention. The model must give the correct Boolean Match3 bit at any designated row with probability at least $2/3$ on each input. Simultaneous correctness suffices. Take a fixed table

$$
e:\mathbb Z_{N^4}\longrightarrow\mathbb R^d,\qquad d\ge1 .
$$

Each of $r\ge1$ scalar reads in the first layer has scores $s_x(y)$ affine in $e(y)$ and values $v(y)$ affine in $e(y)$, shared over receivers $x$. The coefficients of the score can depend arbitrarily on the receiver. Scalar reads count head coordinates before mixing. We allow the coefficients, affine grids and local functions to depend on a public tape independent of the input. The common table $e$ must be fixed before drawing that tape.

The first layer takes the **exact** normalized exponential mean and then floors it on a grid of mesh $\epsilon>0$ and arbitrary offset. In each read and at every receiver assume, for a fixed $a\ge1$,

$$
 \max v-\min v\le N^a\epsilon,\qquad
 v(y)\ne v(z)\ \Longrightarrow\ |v(y)-v(z)|\ge N^{-a}\epsilon. \tag{1}
$$

There is no margin requirement. Local activations and head mixing after these reads are arbitrary. Write $C\ge1$ for a capped public-coin communication cost of the last layer on one public receiver, for any split of the other first-layer records between two parties, with error at most $1/100$. For monotone $p_2$-bit output quantization of exact means, $C=O(1+H_2m_2p_2\log^2(2N))$ by [the ranked comparison protocol](../interactive_depth.md). This permits arbitrary final decisions, including signed thresholds. The sender-by-sender internal floors of [`PosFree.fixed`](../../work/PosFree.lean) are outside our **first-layer** theorem.

**Theorem 1.** For fixed $d$, for every $\eta>0$, the following two inequalities are incompatible for all sufficiently large $N$.

$$
 r(C+r)\le N^{1-\eta},\qquad r^{2d}(C+r)\le N^{4-\eta}. \tag{2}
$$

In particular, if $C\le r\,N^{o(1)}$, then

$$
 \boxed{\displaystyle r\ \ge\ N^{\min\{1/2,\,4/(2d+1)\}-o(1)}.} \tag{3}
$$

For a two-layer [`PosFree.outputGrid` model](../../work/PosFree.lean) with common width $d$, $H$ heads in each layer and logarithmic precision, take $r=dH$. The embedding is the sender table and each projection is linear. For the value conditions, it suffices to have grid-aligned projections bounded by a polynomial number of ticks. A bound on the **number** of stored words by itself gives no such range guarantee. The polynomial range can be in any fixed power of $N$ and the original values can have either sign. At widths one through three the exponent in (3) is $1/2$. At width six it is $4/13$. Width growing as a power of $N$ is still open.

[Theorem 2](shared-values.md) drops the spacing condition in (1). In that version replace $d$ in the exponent of $r^{2d}$ by $u=\max(1,2d-2)$. Both theorems concern the full input domain including repeated labels. The [affine counterexample](../Arithmetic/Decoder/README.md) solves only a promise.

### A quantitative version

Write $\ell=\ln(2N)$, $\Delta=(6a+24)\ell$, $D=\lceil4\Delta\rceil$,

$$
 b_D=\binom{d+D+1}{d},\qquad F=C+r+b_D,\qquad n=\lceil F\ell^{22}\rceil .
$$

For variable $d$ the proof works whenever $rF\le N^{1-\eta}$ and $J^2 n=o(N^4)$, with $J$ as in Section 3. In particular $d\log(2r\ell)=o(\log N)$ and $rF\le N^{1-\eta}$ suffice. For fixed $d$, (2) implies both conditions. This replaces the product loss over independently treated heads in [the logarithmic argument](logarithmic.md) by a loss polynomial in $r$ at fixed $d$.

For example, take $r\le\ell^k$ for fixed $k\ge0$ and
$$
 d\le c\,\frac{\ln N}{\ln\ln N},\qquad 2c(k+15)<3 .
$$
Then $C\ge N^{1-o(1)}$. Indeed $b_D=N^{o(1)}$ by the binomial bound, and (5) gives $\ln J\le (k+15+o(1))d\ln\ell$. Any fixed power saving in $C$ would meet both conditions for the protocol. This conclusion holds for a growing number of heads, with no assumption that the product of dimension and head count is logarithmic.

## 2. Public references and receiver-specific tests

Let $L=\lfloor N^4/100\rfloor$, $A=4L+[0,L)$ and $B=12L+[0,L)$, using integer labels. Give each side $R=\lceil r\ell^{15}\rceil$ independent uniform reference slots drawn with replacement from its own alphabet. Set $\lambda=\lceil r\ell^{12}\rceil$ and $\delta=1/\lambda$. Slots and the private alphabets chosen later are fixed before the actual tape and bits.

For one direction, let $X$ denote the receiver alphabet and $Y$ the opposite sender alphabet. Fix a receiver $x$, a read and a tape. Write $s=s_x$. Pick $z_0$ of largest score in the **sample** on $Y$. If possible choose $z_1$ of largest sampled score among $v\ne v(z_0)$. Break score ties by a fixed label order and finally by slot index. The independent draws may repeat a label. This only adds copies of that label in the final input. The desired tests at sender $y$ are

$$
 s(y)\le s(z_0),\qquad
 v(y)=v(z_0)\quad\text{or}\quad
 (z_1\text{ exists and }s(y)\le s(z_1)).                       \tag{4}
$$

For a uniform $y$ the expected failure probability over samples is at most $2\delta+(L+1)e^{-R\delta}$. Indeed, for each of the lists ordered by score on $Y$ and on $\{v\ne v(z)\}$ for each possible $z\in Y$, hit the top $\lceil\delta L\rceil$ entries when the list has that length. A short list contains fewer than $\delta L$ labels. The union bound over all possible pivots handles the data-dependent choice of $z_0$. For large $N$ the bound is at most $3\delta$.

Average failures over the tape, a uniform coordinate and either a uniform receiver from $X$ or a uniform **opposite reference slot** in $X$. The latter sample is independent of the sample used for (4). By adding the four expectations for two directions and two populations, fix both reference lists with total average failure at most $12\delta$.

For each receiver, coordinate and tape take the following six affine tests on the common space of sender points.

* Two weak comparisons to test $v(y)=v(z_0)$.
* The score tests $s(y)\le s(z_j)$ and $s(y)\ge s(z_j)-\Delta$ for $j=0,1$.

Pad missing tests by constants. Give equal total probability to the two receiver populations, and average uniformly over coordinates and tests, with the actual tape law. A test **crosses** a set of labels if its truth value varies on that set. We only need its pattern on the finite alphabet. Equal feature vectors can retain distinct labels and masses.

## 3. One partition per sender alphabet

For each direction split the $L$ labels into at most $J$ cells, each crossed by tests of total probability at most $\delta$. The choices on the two sides need no compatibility at this stage. Here is a direct finite construction for the affine case. Set

$$
 s_*=\left\lceil\lambda\left((d+1)^2\ln(2L+1)+2\right)\right\rceil,\qquad
 J=(2(s_*+2d))^d .                                             \tag{5}
$$

1. On $L$ points, affine halfspaces give at most $(2L+1)^{d+1}$ patterns. Indeed a weak inequality can be moved slightly to preserve its finite pattern with no tie, then count regions of the $L$ coefficient-space hyperplanes by the usual add-one recurrence. A closed simplex, an intersection of $d+1$ halfspaces, gives at most $(2L+1)^{(d+1)^2}$ patterns.
2. Sample $s_*$ independent tests. The probability of missing every crossing of a fixed simplex pattern of crossing mass $>\delta$ is at most $e^{-s_*\delta}$. Fix a sample hitting every such pattern by a union bound.
3. Perturb the sampled hyperplanes so they preserve their finite patterns strictly and are in general position inside a box containing all the points in its interior. Constant tests may be ignored. Use a generic box and small perturbations so every vertex is incident to just $d$ facets of the arrangement. Parallel opposite box facets do not meet. Subdivide each full-dimensional cell by coning from a vertex to recursively triangulated facets not containing it. Each resulting simplex is indexed by a face flag beginning at a vertex. There are at most $\binom{s_*+2d}{d}$ vertices. At a vertex there are at most $2^d$ adjacent cells and at most $d!$ flags per such cell since the incident facets are independent. This gives (5). Every original point lies strictly on one side of each **perturbed** sampled hyperplane, even if it was a tie before perturbation. Thus no sampled test crosses the labelled points in any closed simplex. The union bound in step 2 applies to this full simplex pattern. Assign labels on shared triangulation boundaries arbitrarily and use heredity for the resulting subsets.

The perturbation is only a way to construct the partition. For a weak test with ties, first shift toward the accepting side by less than the least nonzero slack on the finite alphabet, or use a constant if every label ties. A smaller generic perturbation preserves all these strict patterns. For an equality use the two weak tests independently. This handles even a whole face of ties, since crossing is defined by the original Boolean tests on labels. Every score and value used in the simulation is unperturbed.

This argument uses the sender dimension only. No restriction on the complexity of a receiver as a function of its input label is needed.

## 4. Select the two cells together

For a chosen sender cell call a receiver-coordinate bad on the tape if any of its tests crosses that cell, or (4) fails somewhere in it. If no test crosses it, failure at one label means failure at every label.

Choose one cell on each side independently, with probabilities proportional to its original label count. For each direction measure

1. the expected **number** of bad coordinates per receiver in the selected opposite receiver cell, averaged uniformly over that cell and over tapes,
2. the analogous number per opposite reference slot, averaged over all $R$ such slots and over tapes.

The expectation of the sum of all four quantities is $O(r\delta)=O(\ell^{-12})$. For the crossing part the factor is at most twice the number of tests per coordinate for either population, times $r\delta$. For the remaining part a uniform label of a size-biased random cell is uniform on the original alphabet. Independence lets us use this identity for **both** the receiver and sender. The fixed-list failure estimate from Section 2 now applies. This joint averaging matters because a good fraction in the whole alphabet could miss a previously fixed receiver cell.

Each side has probability at most $1/8$ to select a cell with fewer than $L/(8J)$ labels. By [joint selection](JointCells.lean), fix cells of at least that size with the sum of the four quantities at most twice its expectation, still $O(\ell^{-12})$. On each side discard any private receiver whose expected number of bad coordinates exceeds $\ell^{-7}$. This removes only an $O(\ell^{-5})$ fraction. Remove all reference labels from the private sets. Since $L/J\gg\sqrt{Ln}$ and $R^2=o(N)$, each side retains $\Omega(L/J)$ labels. All certificates are hereditary on sender subsets. In the deterministic case every remaining private coordinate is good.

At a good receiver-coordinate use $z=z_0$ on an equal-value cell and $z=z_1$ otherwise. In the latter case $z_1$ exists and $v(z_1)\ne v(z_0)$. If $z_1$ is absent, the good case in (4) forces equality throughout. In either case $s(z_0)\ge s(z)\ge s(y)$ for every private sender, and the cell is uniformly near or far relative to $s(z)-\Delta$. The choices of $z$ and of side may vary with $x$.

## 5. The hard input and the simulation

Exclude offset sums of any two opposite reference labels. At most $R^2$ sums are excluded and each removes at most the size of the smaller private set. Since $L/J\gg R^2$ and $L/J^2\gg n$, averaging over fewer than $2L$ remaining sums gives an offset sum $t$ realized by at least $3n$ disjoint complementary pairs. Take both endpoints of the first $n$ pairs as the one-bit alternatives. The left endpoints of the next $n$ pairs and right endpoints of the last $n$ pairs are the zero-bit alternatives. The target is $-16L-t\bmod N^4$. Only an opposite-side pair can complement the target. Private endpoints have their unique complement in the private alphabet, and public pairs are excluded. The target bit is non-disjointness of the parties' $n$-bit strings, for either convention on indices.

There are $S=2n+2R+1$ formal slots, including all reference slots and one target. Give each slot an independent public count uniform from $1$ through $\lfloor N/S\rfloor$, and fill unused rows with the target. These counts give actual inputs independently of the network tape. The parties compute their **own** first-layer rows, including their own reference receivers. At any fixed transcript Alice's records depend only on her string and public information, and symmetrically for Bob. The last layer can therefore use the indicated split even though the labels of the references are public. Only the target record must be shared. Its $r$ reads and any bad coordinates on the other receivers are evaluated directly by exact comparisons of signed subtotals at grid cuts. Over $4n$ private candidates and $2R$ reference receivers, the expected total number of bad reads is

$$
 O(n\ell^{-7}+R\ell^{-12}).
$$

A direct read costs $O_a(\ell^3)$ bits including the grid search. Indeed each real subtotal ranges over a finite list indexed by at most $2^n$ private strings on a fixed tape and count vector. Rank the two lists together and use public fingerprints for binary search on prefixes of the ranks, allowing equality and inverse-polynomial error. The number of relevant cuts is polynomial by (1).

**Good reads.** Use [Sections 4–5 of the logarithmic proof](logarithmic.md) with the receiver's own references. To spell out why communication is shared, for each side form **one** maximum-volume basis of the occupied private columns of all monomials in $e(y)$ through degree $D+1$. The dimension is at most $b_D$. Send the labels of the basis and the coefficients of the multiplicity-weighted sum to absolute error $\xi=N^{-6a-24}$. Every occupied column has coefficients of magnitude at most one by determinant exchange. This message costs $O_a(b_D\ell)$ bits.

For a cut $\theta$ put $W_i=e^{s(i)}$, $R_\theta^*=\max_{\rm occupied}W_i|v_i-\theta|$ and $\rho=1-\min W_i/\max W_i$ over all occupied labels. Set $A_\theta=\max_j W_{z_j}|v(z_j)-\theta|$ over the available references. For each private label $W_z|v_y-\theta|\le4N^{2a}A_\theta$. In the equal case this is immediate with $z=z_0$. Otherwise at least one reference is at distance $\ge N^{-a}\epsilon/2$ by (1). Compare its weight to $W_{z_1}$ and use the range bound. For a far cell drop the private sum with computable radius $4N^{2a+1}e^{-\Delta}A_\theta$. For a near cell subtract the exact linear term $W_z\sum m_y(v_y-\theta)$. The remaining polynomial query on the common basis is

$$
 W_z\sum_{j=1}^D (s(y)-s(z))^j(v_y-\theta)/j! .
$$

The shift is a receiver-side coefficient, so no separate table is needed per pivot. Taylor error is relative to $|e^{s(y)-s(z)}-1|$ and vanishes at equality. As in the cited proof, if the basis has $b$ columns and $B_\theta$ is the maximum absolute polynomial query on them, a radius $4Nb\xi B_\theta$ covers both approximations. The near and far radii in original units are at most $N^{-4a-14}\rho R_\theta^*$. For each scalar coordinate the exact unknown $\sum m_yv(y)$ is shared over **all** near receivers. Two ranked binary searches place it against the polynomial list of lower and upper cut endpoints, in $O_a(\ell^3)$ bits per coordinate.

**Unresolved grid cuts.** The [count-line argument](../curvature.md) as applied in [the logarithmic proof](logarithmic.md) bounds the probability of a remaining comparison per receiver-coordinate by $N^{o(1)}S/N$. It applies to the additional reference receivers too. For fixed strings and tape all occupied symbols are fixed before the counts. The references are occupied, the slot count is $S=O(n)$, and candidate receivers need not be occupied. The estimate is unconditional on the transmitted messages. Repair by exact subtotal comparisons costs $N^{o(1)}rn^2/N=o(n)$ expected bits.

The other costs are $O_a((C+r+b_D)\ell^3+(n\ell^{-7}+R\ell^{-12})\ell^3)=o(n)$. As in the original protocol, cap the transcript at a small fixed fraction of $n$, use Markov's inequality on the ideal cost, and take a union bound on comparison errors along the capped paths. On success each side holds all its first-layer records and the target is public. The last-layer simulation costs $C$ bits. With the network's error at most $1/3$ the capped protocol succeeds above $3/5$, contradicting the linear randomized communication lower bound for set disjointness. ∎

## 6. Scope and tests

The argument exploits a shared **sender** representation. Separate arbitrary score tables can have much larger joint dimension. A new coordinate per head is harmless only when the joint dimension remains within the stated limits. The proof also uses the ability to vary multiplicities. It leaves the all-distinct input domain and a general internally rounded first layer open.

The [finite checks](shared.py) test selection, varying pivots and the interpolation step in the [spacing-free extension](shared-values.md). The asymptotic theorem is a mathematical argument. The [Lean replay](../../verification/columns.txt) checks [weighted cell selection](JointCells.lean), [the rank step](Hinge.lean) and [the common grouping lemma](HingeCover.lean). The full communication argument remains a paper proof.
