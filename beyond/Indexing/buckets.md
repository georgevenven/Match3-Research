# Pair sums near twice the input length

When the symbols are **distinct**, a set avoiding a given pair sum can contain at most one element from each complementary orbit. The gap between this capacity and the input size controls the cost of deciding if a match exists. At modulus $2N$, for instance, at most nine comparisons with public randomness suffice for strict last-symbol Match3. We give the protocol, a short one-way implementation, and matching lower bounds in the ranges below.

[Orbit identities](Orbit.lean) · [Counting argument](Buckets.lean) · [Additive encoding](BucketCode.lean) · [Lean replay](../../verification/buckets.txt) · [Finite checks](check_buckets.py)

## 1. Two protocols

Let $x_1,\ldots,x_n$ be distinct elements of $\mathbb Z_M$, partitioned arbitrarily between two parties. Given a public sum $z$, decide whether $x_i+x_j=z$ for some $i\ne j$. Pairs within either part count. For strict last-symbol Match3 take $n=N-1$ and $z=-x_N$. The designated symbol is public and excluded from the eligible positions.

Let $O(y)=\{y,z-y\}$ be the orbit of $y$ under complementation. Define
$$
 D=\frac{M+|\{y:2y=z\}|}{2},\qquad k=D-n .
$$
Here $D$ counts orbits, with each singleton counting once. A match is exactly a repeated orbit identifier. A fixed point can be used only once. If $k<0$ a match is forced. For $k\ge0$ a no-match input leaves exactly $k$ orbits empty and a match leaves at least $k+1$ empty.

**Theorem 1.** For $k\ge0$, either of the following public-coin protocols suffices.

* Use at most $3(k+1)$ comparisons of local integers. Both parties learn the answer.
* Send a single message of $12(k+1)$ bits from Alice to Bob. One further bit suffices if the answer must be public.

Neither protocol ever reports a spurious match. Each misses a true match with probability at most $1/3$ on every fixed input. Both work on the original symbols without a preprocessing pass. The one-way protocol allows an expensive local search by Bob. If $z$ must first be sent, charge for that separately.

**Comparison protocol.** Let $B=3(k+1)$. Independently place each orbit $O$ into a uniform public bucket $g(O)\in[B]$. Let $c_b$ count the orbits assigned to bucket $b$. Let $u_b$ and $v_b$ count Alice's and Bob's eligible positions in that bucket, with multiplicity. Report a match as soon as
$$
                           u_b>c_b-v_b
$$
for some $b$. These are local comparisons with a public answer. Counting takes $O(D+n+B)$ operations given orbit identifiers and the public table.

**Additive protocol.** Take weights $h_b$ in an abelian group and write $H(p)=\sum_b p_b h_b$ for a histogram $p$ of nonnegative integers. Require that $H$ separate every two different histograms of mass $2k+1$. Alice sends the sum of the weights of her positions. With this message Bob can evaluate
$$
 L=\sum_O h_{g(O)}-\sum_{i=1}^n h_{g(O(x_i))}.
$$
He reports no match exactly when $L=H(p)$ for some histogram of mass $k$. The histogram of the empty orbits works on every no-match input. With the coordinate vectors in $\mathbb Z^B$ as weights, $L$ is the vector of unused capacities. Its entries sum to $k$, so this test is precisely the comparison protocol.

### Why extra empty orbits reveal a match

Suppose a match exists. Fix **any** $k+1$ empty orbits $E$ before sampling the buckets. Condition on the bucket assignments outside $E$. The second sum in $L$ is now fixed, since no eligible position names an orbit in $E$.

If no completion reports no match, the conditional error is zero. Otherwise choose one such completion from the conditioned information alone, for example the lexicographically first. Let $r$ be the histogram of the $k+1$ assignments on $E$ in this completion and $p$ a corresponding mass-$k$ histogram with $L=H(p)$. Choose a bucket $b$ with $r_b>p_b$.

For any other completion reporting no match, use primes for the corresponding histograms. Subtracting the two discrepancy equations gives
$$
                    H(r+p')=H(r'+p).
$$
Both inputs have mass $2k+1$. Separation implies $r'_b=r_b-p_b+p'_b\ge1$. Thus every erroneous completion hits **the same bucket** $b$ somewhere in $E$. This bucket was fixed without looking at the actual random draws on $E$. The conditional probability of a miss is at most
$$
           1-(1-1/B)^{k+1}\le (k+1)/B=1/3.
$$
This also bounds the unconditional probability.

The first bound is exact whenever an input has just one doubled orbit. The $k+1$ empty orbits then comprise all of $E$. If any of them hits the doubled orbit's bucket, its weight cancels the excess, leaving a histogram of mass $k$. If none hits, equality with such a histogram is impossible by separation (add the same histogram of mass $k$ to both sides to compare at mass $2k+1$). In particular $k=0$ gives error exactly $1/3$ in this example.

### Fitting the message in the stated number of bits

Write $d=2k+1$. The number of histograms of mass $d$ is
$$
                J=\binom{B+d-1}{d}\le 2^{5k+3}.
$$
Choose independent integer weights uniformly from $[0,Q)$ with $Q=2^{10(k+1)}$. For two different histograms, fix all weights except one where their counts differ. At most one value of the remaining weight can give equal **integer** sums. Since $J^2<Q$, the union bound gives a table separating all these histograms. Fix such a table once for each $k$, independently of the input, target and random bucket assignments. Exhaustive search suffices.

Use the same weights in $\mathbb Z/2^{12(k+1)}\mathbb Z$. The mass-$d$ sums are smaller than $dQ<2^{12(k+1)}$, so they remain distinct. Alice's actual sum and the public sum may wrap arbitrarily many times. Only the two mass-$d$ sums in the preceding proof need separation. This gives the promised message size. $\square$

Compared with [enumerating the missing orbits](alphabet.md#a-short-protocol-at-the-threshold), the new local search enumerates $\binom{B+k-1}{k}$ histograms, independent of $D$. Neither the size of the public random table nor the preprocessing needed to select weights is charged as communication.

## 2. One bit per bucket from normalized attention

In the [frozen-record model](../Inference/README.md#generated-tokens-and-frozen-records), take a trivial first pass retaining each raw symbol and its address. Use a receiver immediately after the public target. The target row has value one and zero key. Each eligible row has value zero and the coordinate vector of its symbol as key. All further visible rows have zero key and value. For bucket $b$ give the query coordinate at $y$ the value
$$
                 (\ln 2)\,\mathbf 1[g(O(y))=b].
$$
Let $c$ be the known number of visible rows other than the $n$ eligible rows, including the target. With either causal mask the exact mean is
$$
                   \frac{1}{n+c+u_b+v_b}.
$$
A single monotone bit comparing this mean with $1/(n+c+c_b+1/2)$ detects overload. The mean is **below** the threshold exactly on overload, and the half-integer rules out ties. The capacity and the threshold can be computed from the public sum and tape.

This uses $B$ returned bits. With $w$ such bits available together, process the buckets in $\lceil B/w\rceil$ batches, updating $c$ for each position. Retain the running OR and use the public sum, tape and batch number to generate queries. The total number of returned bits is $O(B)$ if the last batch can omit unused tests, or $O(B+w)$ for fixed-size batches. At $M=2N$ one has $k=1$ or $2$, hence at most nine tests. This construction uses **$M$ key coordinates**, arbitrary public query formation and one-bit quantization of exact normalized means. It gives a bound on returned bits. The key width, public random table, and computation of capacities are separate resources.

## 3. How much communication is necessary?

Take $M=2N+s$ with $0\le s\le N$, and $n=N-1$ eligible positions. Here $s$ denotes alphabet surplus. There is no free advice. Uniformly in the target,
$$
                    k=1+\frac{s+|\{y:2y=z\}|}{2}
                      =\frac s2+O(1).
$$

**Proposition 2 (raw symbols).** If the communication budget $C$ covers every contiguous split of the eligible rows, then the optimal public-coin cost satisfies $C+1=\Theta(s+1)$ throughout this interval. The lower bound allows arbitrary interactive comparisons of locally computed reals as well as bits. The upper bound can use bits alone.

For growing $s$, choose a multiple of four $r=\Theta(s)$ small enough that $n+r+1\le D$ and $2r\le n$. Reserve the orbit of the designated symbol $-z$. Choose $r$ fresh two-element orbits. In each, give one endpoint to Alice as the label for her one-bit and the other to Bob as the label for his one-bit. Give each of the $2r$ zero alternatives a fresh orbit of its own. Use a fresh orbit per remaining filler address, taking one symbol from each. This uses $1+r+2r+(n-2r)=n+r+1$ orbits in all. There are at most two singleton orbits, so the initial choice is possible for large $N$. Place Bob's $r$ rows last among the eligible positions.

The labels are all distinct and a match exists exactly when the strings intersect. By the [comparison lower bound for disjointness](../../sprint/gt-product.md#from-rectangles-to-comparison-trees), $C=\Omega(r)$. In detail, amplify the protocol a constant number of times to error below $1/20$. The probability of declaring disjointness on disjoint inputs minus four times that on inputs with one intersection is then at least $3/4$ under the two fixed-weight distributions. The comparison-tree inequality forces depth $\Omega(r)$. The additive one in the statement covers bounded $s$. Theorem 1 gives the upper bound. $\square$

### After a causal attention pass

**Theorem 3.** Fix $0<\eta\le1$. Suppose $N^\eta\le s\le N$. Use the [causal distinct-input model](sets.md#statement) with fixed numbers of heads and fixed key and value dimensions, deterministic symbol tables, fixed positive sender factors and the stated affine-grid rounding assumptions. Allow either causal mask. The post-pass budget must cover the contiguous split immediately before Bob's private rows, as in [Corollary 3](alphabet.md#the-density-threshold-for-a-causal-target). Then
$$
                       C=\Omega_\eta(s).
$$
Constants may also depend on the fixed model bounds. In particular $(T+1)w=\Omega_\eta(s)$ for the generated-token simulation. Theorem 1 and Section 2 match the order in communication and in total returned bits when the later key width is unrestricted.

**Proof.** We record the scale changes in the [distinct-input proof](sets.md). The original $N$ still controls the value range, precision and vocabulary. We reduce the number of public choices and count only receivers on Bob's side.

1. **Selections.** Put $u=a+4$, $A=10^6u^2/\eta$ and $m_0=\lceil N^{\eta/32}\rceil$. Use the selections in [Section 1](sets.md#1-uniform-near-and-far-families) in the Alice-to-Bob direction. The two label alphabets each retain a fixed fraction, and the pins and far alternatives use $O(m_0)$ labels. Exclude their endpoints and sums between opposite references. At most $O(m_0^2M)=o(M^2)$ candidate pairs are lost to forbidden sums. Averaging gives a sum $z$ with a matching of size at least $c_0M$ for a fixed $c_0>0$. The designated symbol $-z$ is outside both alphabets. The [near groups](sets.md#2-candidate-pairs-and-disjoint-groups) remove one entire matched pair per possible group label. For fixed dimensions the Taylor and logarithm spaces have polylogarithmic size even with this $A$. Thus both the number of removed pairs and the total number of possible public labels are bounded by $N^{\eta/32+o(1)}=o(s)$.
2. **Layout.** Choose a multiple of four $r=\Theta(s)$ with $4r<\min(c_0M,s/4)$ and $3r<N-1$. Use $3r$ of the remaining matched pairs for the $r$ input coordinates. One pair gives the two one-labels, and each party takes its zero-label from a different pair whose other endpoint is discarded. These are $4r$ possible bit labels. Put Bob's $r$ positions immediately before the target. In the $2r$ positions before Bob mark the largest $\lfloor r/(4H)\rfloor$ sender factors for each head. Place the $o(r)$ public choices and pins in their heads' marks, giving each pin the largest factor among the positions used for its head. Put Alice's $r$ bit positions outside all marks. There is room even if marks overlap. Exclude every orbit meeting the designated symbol, any possible bit label or any possible public label. At least $D-1-4r-o(s)>N$ orbits remain. Fill all other positions on Alice's side with one fresh symbol per address, using a different remaining orbit each time. The resulting prompt has a match exactly on intersection.
3. **Rounding.** Alice's entire first pass is local. The public filler terms at each Bob receiver are known contributions to the numerator and denominator. They preserve the lower bound on the denominator supplied by the pin. Only the possible private labels enter the [private summaries](sets.md#4-communicating-the-private-summaries), which cost $(\log N)^{O(1)}=o(r)$ bits and comparisons in fixed dimensions. Scale the private positional factors to have maximum one separately in each head. Each public choice for that head has factor at least one and the pin dominates these choices. Apply the [switch estimate](switches.md#1-statement) with size parameter $N'=\lceil N^\eta\rceil$ and exponent $u'=u/\eta$. Its range $(N')^{u'}$ covers $N^u$. Except with probability $\exp(-\Omega(m_0))$, a batch requiring positive increments has at least $(N')^{1/40}$ useful choices and at most $2m_0\le N'$ choices. The tolerance divided by the lower bound on a useful increment is at least $N^{-81000u^2/\eta}$ for large $N$, since
   $$
             40u(\lceil2000u/\eta\rceil+2)<81000u^2/\eta.
   $$
   As in [the scaled proof](alphabet.md#a-nearly-linear-alphabet-with-arbitrary-advice), the choice of $A$ accommodates this tolerance. The [second batch and the far choices](sets.md#5-applying-independent-switches) handle the one exceptional cut with additional probability $O(m_0^{-1/2})$ of requiring repair. The same scaling works with the [lifted selections](sets-values.md) if unequal values have no minimum spacing. Those selections still cost a constant fraction of the alphabets and use only polylogarithmic feature spaces in fixed dimensions.
4. **Cost.** There are only $r$ private Bob receivers, each with constantly many coordinates. Including the $O(\log N)$-bit headers, the expected repair cost is at most $rN^{-\eta/2000+o(1)}$. Cap this phase at $\lceil rN^{-\eta/4000}\rceil$ units and abort on overflow. This adds $o(1)$ error by Markov's inequality. The last receiver and generated positions are charged to $C$. After fixing the public tape, the simulated records on each side are functions of the local string and transcript. Thus the simulation gives a disjointness protocol of cost $C+o(r)$ and error at most $1/3+o(1)$. The comparison argument of Proposition 2 gives $C=\Omega(r)$. $\square$

Theorem 3 concerns one causal pass. For a growing subpolynomial surplus, Theorem 1 still applies, but the scaled proof gives no matching post-pass lower bound. The protocols test for any pair in one set. They do not isolate cross-list pairs or allow arbitrary repetitions.

## 4. Verification scope

[Orbit.lean](Orbit.lean) gives the orbit count and distinctness reduction. [Buckets.lean](Buckets.lean) proves the forced bucket, counts the erroneous public tapes, and identifies the vector test with capacity comparisons. [BucketCode.lean](BucketCode.lean) proves the existence of the bounded table and the modular encoding. The theorem `Orbit.Buckets.orbit_protocol` combines the message alphabet size and the two error guarantees over finite abelian groups. Its bound on missed matches is $1/3$. The sharper expression, attention realization and asymptotic lower bounds above are mathematical arguments outside this formalization.

The [finite checks](check_buckets.py) exercise all assignments on small orbit profiles, both message types, half-integer thresholds and the raw lower-bound construction. [Results](buckets.txt) · [Three-module replay](../../verification/buckets.txt)
