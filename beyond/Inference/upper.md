# How many generated tokens suffice?

We use the [causal model](README.md) with tables chosen for the maximum length, arbitrary token-local maps and single-coordinate floors after exact means. No positional features are needed. The token vocabulary has polynomial size, so a token carries $O(\log N)$ bits. Constants in the bit bounds need not be small. Each construction uses a fixed number of heads, fixed key and value dimensions and polynomially bounded scores. The last section separately allows a query controller with unrestricted working memory. A [separate construction](tight.md) reaches $O(N/\log N)$ symbols for polynomial moduli with logarithmic-dimensional second-layer keys.

Let $N$ be the prompt length and $t=x_N$ the final symbol. Set $\sigma(y)=(-t-y)\bmod M$. In strict Match3 the desired pair uses different positions before the last one. Count3 uses ordered pairs with reuse, usually including the last position. Both conventions are addressed below.

| Computation | Assumptions | Worst-case generated positions or reads |
| --- | --- | --- |
| Count3 or Match3, $M=N$ | Deterministic, one causal layer | $O(N/\log N)$ |
| Strict Match3, $M=N^2,N^4$ | Deterministic first layer and randomized second-layer tables fixed before generation | $O(N\log\log N/\log N)$ with one-sided error |
| Match3 at all three moduli | Deterministic one-layer enumeration | $O(k+1)$ where $k$ is the number of distinct symbols |
| Late pair sum on polynomial alphabets | Arbitrary public controller and arbitrary query score tables | $O(N/\log N)$ reads with one-sided error |

The first and last rows attain the [comparison bound](README.md) for the moduli covered by that theorem in their respective models. Information stored in static tables and the time to evaluate arbitrary local maps are outside this cost measure.

## 1. Reading a short histogram

The following elementary coding device is useful. Suppose an integer histogram $a$ supported on $b$ bins has one of at most $N^c$ possibilities. We know the list of possibilities. Suppose further that a head assigns each bin $j$ a fixed weight $w_j\in[N^{-s},1]$. Then a single scalar
$$
 \sum_{j=1}^b a_j w_j f_j
$$
can distinguish the list to inverse-polynomial accuracy. To see this, choose $f_j$ independently on the mesh $1/Q$ in $[0,1)$ with $Q=N^D$. For any two different histograms, condition on all coefficients except one where they differ. Successive differences at that bin are at least $N^{-s}/Q$ apart. The probability that the absolute difference is below $N^{-s}/(3Q)$ is at most $1/Q$. Union bound over pairs. The same argument works simultaneously for $N^u$ lists with different fixed weights and a common table $f$ if $D>2c+u$. This is a deterministic existence proof. The first good table in lexicographic order can be used for every input of length $N$.

In a normalized head add one public anchor with weight one, distinguishing it by a value equal to one there and zero elsewhere. A second value is $f_j$ on bin $j$ and zero on the anchor. Dividing the second mean by the first recovers the scalar. If the denominator is at most $10N$, the error after flooring the two means with mesh $N^{-C}$ is $O(N^2 N^{-C})$. Indeed the first mean is at least $1/(10N)$ and both means belong to $[0,1]$. The same reasoning gives exact counts by rounding, using $f_j=1$ on the desired items and weights one there. Unwanted weights of total mass $\rho$ perturb the decoded sum by at most $\rho$.

The anchor is the first generated token. At a prompt position the local output map emits an anchor labelled by its own symbol. Only the final prompt position actually generates a token. Following the anchor, an initial control token starts the reads, so both an inclusive and an exclusive mask can see the anchor. Generated rows other than the anchor can be suppressed by a separate type coordinate. Only polynomially many token states are needed. Signed, polynomial-height rational keys and queries can be used throughout. A rational multiple of $\lceil\log_2 N\rceil$ in a logit gap can replace any indicated sufficiently large multiple of $\ln N$.

## 2. Exactly matching the token bound at the linear modulus

Take $M=N$ and $B=2^{\lfloor\log_2\log_2 N\rfloor}$ for large $N$. Partition the residues in increasing order into blocks of length $B$, shortening the last one. For each block $I$ its image under $\sigma$ is a reversed cyclic interval meeting at most three blocks. Conversely a fixed block is in the images of at most three source blocks, by the involution. For a source block read the masses of $I$ and every block meeting $\sigma(I)$, with multiplicities in the entire prompt. List each actual opposite block once. A head assigned to an unused slot contributes zero to the local sum. If the source block is also an opposite block it can contribute once in each role. These are ordinary equality queries on the block number using a score proportional to the negative square of its difference from the requested block number. They take one token with a constant number of heads. Denote their sum by $h$. Over all source blocks $\sum h\le 4N$.

Subdivide $I$ into $q$ aligned equal subblocks, ignoring padded bins, where $q$ is the smallest power of two at least $1+\log_2(1+h/B)$, capped at $B$. Subdivide the at most three opposite blocks at the same scale. Each source subblock meets, under $\sigma$, at most three opposite subblocks. For each source subblock use one token to fetch its histogram and all those opposite histograms. A token can retain $h$, the block and subblock numbers, the target and a running answer. Its local map decodes the histograms, performs the updates and advances the indices.

**List sizes.** If $q=B$, a histogram has a single bin and at most $N+1$ possibilities. Otherwise let $b=B/q$. There are at most $\binom{b+h}b$ histograms of mass at most $h$. The logarithm in base two is bounded by
$$
 b\log_2(e(1+h/b))\le (B/q)\bigl(2+\log_2 q+\log_2(1+h/B)\bigr)\le 4B.
$$
In particular the list size is at most $N^4$. Every requested histogram has mass at most $h$, even when the opposite subblock crosses the target or the end of the universe. There are fewer than $N^4$ choices of subblock and bound $h$ for large $N$.

**Selecting subblocks.** Encode the binary digits of each residue by an integer $E(y)$ with the same digits in base 16, leading zeros allowed. For the dyadic interval $J$ of length $2^j$ beginning at $a$, use
$$
 s_J(y)=-256\lceil\log_2 N\rceil\,\frac{(E(y)-E(a))^2}{16^{2j}} .
$$
It is a dot product in three sender features $1,E(y),E(y)^2$. Its magnitude is polynomial in $N$. Within $J$ the distance divided by $16^j$ is below $1/15$. Outside $J$ the scaled distance is at least $14/15$ by comparing the first differing digit. Thus for sufficiently large $N$, the weights in $J$ are at least $N^{-3}$ and the weights off $J$ are at most $N^{-200}$. Partial final blocks use the same padded grid. Apply Section 1 with a common table indexed by the residue modulo $B$, $s=3$, $c=u=4$, $D=16$, and mesh $N^{-30}$. Each query uses distinct such indices inside its subblock. For offsets $r,r_a$ within a block starting at $kB$,
$$
 E(kB+r)-E(kB+r_a)=E(r)-E(r_a).
$$
Thus all full blocks use the same relative weights, and truncation at the end is equivalent to adding zeros. The separation exceeds twice the worst-case decoding error. Finitely many small $N$ can use individual lookups. In particular the values lie on a polynomial mesh and satisfy the value range and spacing hypotheses of the lower bound.

One can find the table in polynomial time for this choice of $B$. Order its $B$ entries. For every pair of different candidate histograms, forbid the small interval of values that makes their scalar difference too small when the last differing entry is assigned. The step size in that difference is at least $N^{-3}/Q$. Use a forbidden radius $N^{-3}/(3Q)$ and compute differences to within $N^{-3}/(100Q)$. This forbids at most one mesh value per pair and leaves separation greater than $N^{-3}/(4Q)$. On each list the weights that enter these comparisons are exponentials of rationals of magnitude $O(\log N)$, so sufficiently many Taylor terms, $O(\log N)$ with a large constant, give the required precision after allowing for the histogram mass. The number of candidate pairs is less than $Q$.

**Accounting.** Given the actual histogram $c_y$ including the last token, write $c'_y=c_y-\mathbf1[y=t]$. For strict Match3 decide whether any $y$ has $c'_y>0$ and $c'_{\sigma(y)}>\mathbf1[y=\sigma(y)]$. For Count3 sum $c_y c_{\sigma(y)}$ modulo $N$, once per source residue. Use $c'$ for counts excluding the target. Each local calculation uses only the four histograms of the current query and the saved state. Finally
$$
 \sum_I (1+q_I)\le O\!\left(\left\lceil N/B\right\rceil +\sum_I h_I/B\right)=O(N/\log N)
$$
by $\log_2(1+x)\le x/\ln 2$. This is a worst-case upper bound, including on inputs consisting of copies of a single symbol.

## 3. Deterministic enumeration for arbitrary polynomial moduli

For $y$ in the prompt use the key $(1,y,y^2)$. On an integer interval $[L,R]$, query the closest prompt value to $u=(L+R)/2-1/4$ by a negative squared-distance score. The squared distances of distinct integers differ by at least $1/2$ since $2u$ is half-integral. Every integer inside the interval is closer than any integer outside. Suppress generated rows below all prompt scores. With a sufficiently large $O(\log N)$ multiplier, the real mean of the symbol values differs from the closest symbol by less than $1/8$. Flooring on mesh $1/4$ followed by nearest-integer decoding recovers it exactly. If it is outside the requested interval, that interval contains no prompt symbol.

Start with $[0,M-1]$. For each found value $y$, read its count and its complement's count by two equality heads with the anchor, and update exactly as in Section 2. Recurse on the parts strictly to either side of $y$. Each count-query token also records the deferred right subinterval, its pointer to the old stack, and a fresh integer ID equal to the running step counter. A later token retrieves a pending interval by an equality head on the ID. The current token carries the counter and the stack pointer. A stack read uses a separate head with the same rounding convention and a squared-distance penalty on IDs, reading the interval and pointer as three integer values. Popping can run in parallel with an interval search since the outcome is used only on a failed search. Empty child intervals can be treated as failed searches as well. These IDs are part of generated symbols, never prompt positions.

There are $k$ successful searches and at most $k+1$ failures, with at most $k$ count tokens and a constant number for initialization and termination. This gives $3k+O(1)$ tokens. The same closest-symbol method enumerates the members of a specified class if a stronger score penalty first enforces equality of the class label. Explicitly, use prompt scores $-\lambda(y-u)^2$, $\lambda=C\lceil\log_2 N\rceil$, and subtract $\lambda(M^2+2)$ times the sum of squared discrepancies from the required integer labels. Place the anchor at score
$$
 -\lambda\big((R-L)/2+1/2\big)^2.
$$
Every in-class symbol in the interval is at distance at most $(R-L)/2+1/4$, and every in-class symbol outside it is at distance at least $(R-L)/2+3/4$. All other generated rows can receive the same large suppression as a wrong class. Thus the winner has a constant squared-distance gap even against the anchor. Give the anchor a separate indicator value. After flooring on mesh $1/4$, the decoded indicator decides emptiness. Ties among copies of a symbol are harmless. Only a constant number of dot-product features and polynomial logit magnitude are required.

## 4. A short-token algorithm at larger moduli

Let $M=N^2$ or $N^4$. The following bound uses public randomness in the second layer only. Both attention layers can have fixed key and value dimensions. The first layer uses the **exclusive** causal mask so that a prompt symbol $y$ can learn whether it occurred earlier. Query its closest preceding symbol to $y-1/4$ as in Section 3. Use the mesh-$1/4$ decoding just described. The answer equals $y$ exactly when a previous copy exists. A special empty value outside the alphabet handles position one. Retain just the first occurrence of each symbol for the hash queries, by excluding the other rows via a score penalty. The final prompt symbol is initially included in these marks. All generated queries can see the entire prompt. A generated row retains its own state through the first layer. The second layer keys and values of a prompt row use only its raw symbol and first-occurrence flag. Its bucket and tag below are functions of that symbol and the public hash parameters.

First test the at most two solutions of $2y=-t\bmod M$ individually, using the raw prompt counts with the target occurrence subtracted. Stop with YES if either count is at least two. Also read the count of $t$ itself. If $t$ occurs only at the last position, exclude that label in the local update below. Its presence in the hash queries costs at most one extra marked label.

Put $B=\lfloor\log_2 N/\log_2\log_2 N\rfloor$ for sufficiently large $N$, $J=\lceil N/B\rceil$ and $K=\lceil B^2\rceil$. Draw two independent public random functions
$$
 g_L(y)=\lfloor L\{\alpha y+\beta\}\rfloor,\qquad L\in\{J,K\},
$$
where braces denote fractional part. Each function uses fresh independent uniform $\alpha,\beta$ on the unit circle. Call the two outputs the bucket and the tag. Only the finite lookup tables and a small number of target-dependent integer bins are used by the network. A discrete version with logarithmic-bit parameters is given below.

For either possible ordinary sum $s=(-t\bmod M)$ or $s=(-t\bmod M)+M$, if $y+z=s$ then
$$
 g_L(y)+g_L(z)\ \equiv\ \lfloor L\{\alpha s+2\beta\}\rfloor-e \pmod L,\qquad e\in\{0,1\}.
$$
For every $y,z$ with $y+z\ne s$, the probability of passing this necessary test is at most $4/L$. Indeed, it requires the circular distance of $\alpha(y+z-s)$ to zero to be at most $2/L$. This holds also at $y=z$. For distinct $y,z$, the two circle values at the bucket hash are independent uniform, since the linear map of the two-torus has nonzero integer determinant. Thus the bucket loads $h_j$ for marked labels satisfy $\mathbb E h_j\le B$ and $\sum_j\operatorname{Var}(h_j)\le N$.

**A fixed sequence of local operations.** Walk through the $J$ source buckets. Read the source load and at most four partner loads allowed by the two sums and two carries. An equality head on bucket number, the first-occurrence flag and the anchor implements each count. A given bucket serves as a partner for at most four source buckets. Call a bucket heavy if its load exceeds $2B$. If the source is heavy, enumerate its marked labels as in Section 3, test their complements by exact raw lookups and advance. If the source is light, skip just its heavy partners. Any pair touching a heavy bucket is tested when that bucket is the source. Process every light partner of a light source, even when another partner is heavy.

For a light pair of buckets, read both histograms of their $K$ tags using Section 1 with weight one on the bucket and negligible weight elsewhere. A fixed value table indexed by tag works because
$$
 \#\{\text{histograms}\}\le\binom{K+2B}{2B}\le (e(K+2B)/(2B))^{2B}=N^{O(1)} .
$$
Keep the two encoded histograms, the sum and carry choices and a small counter. For every nonempty source tag with an allowed nonempty partner tag, enumerate its marked labels, one class at a time, and test each by an exact raw complement query. The bucket and tag constraints for enumeration are two more squared-difference terms in the score. Always require $c'_y>0$ and $c'_{\sigma(y)}>\mathbf 1[y=\sigma(y)]$ in an exact test, including those on heavy sources. Keep the global step counter across class changes to avoid reusing an ID for a stored interval. Each of the constant number of histograms fits in a token as an index, and all subsequent decisions are local maps on a polynomial-size state space. The primitive maps do not require storage of the preceding histogram list. Only a genuine distinct-position witness gives a positive answer before the final budget check.

**Why few reads suffice.** On a NO input the expected number of marked labels in heavy buckets is bounded by
$$
 \mathbb E\sum_j h_j\mathbf1[h_j>2B]\le(2/B)\sum_j\operatorname{Var}(h_j)\le 2N/B .
$$
Every nonempty source class selected for enumeration contributes at most a constant times its size in token cost. Charge that size to the ordered pairs passing both tests. Indeed if the source and selected partner classes have positive sizes $c_1,c_2$, then $c_1\le c_1c_2$. For any ordered pair and sum choice the two required carry bits are determined once the hashes are fixed, for $J,K>1$. Distinct false sums contribute at most $32N^2/(JK)=O(N/B)$ in expectation by independence of the two hash functions. Genuine equalities on a NO input involve one of the at most two fixed points of $\sigma$ or the extra label $t$ paired with its unique complement. They contribute $O(1)$ since only one row per label is marked. The separate checks and all bucket scans cost $O(J)$. Thus the expected cost on every NO input is $O(N/B)$.

Truncate after a sufficiently large constant times $N/B$ tokens and **answer YES on truncation**. A valid pair cannot be missed. By Markov's inequality false positives have probability at most $1/3$. This gives $O(N\log\log N/\log N)$ worst-case tokens, on every input including YES inputs. The architecture can keep the budget in the generated state.

**Discrete coins.** For each hash use a prime $P$ between $N^{10}$ and $2N^{10}$ and take $\alpha,\beta$ independently uniform on $\{0,1/P,\ldots,(P-1)/P\}$. The determinant for two distinct labels is invertible modulo $P$. Bucket probabilities differ from $1/J$ by at most $1/P$, and each nonzero false difference has magnitude below $P$. The collision estimate becomes $4/L+2/P$. For the heavy-load estimate replace $2B$ by $3B$ and use $\mathbb E h_j\le B+N/P$. All list sizes and bounds keep the same order. The finite network may use these integers to choose its second-layer tables and local maps once, before it sees the prompt. The first layer and its de-duplication rule are deterministic. A guarantee for a single deterministic choice of these hash tables on every input is not claimed.

## 5. Optimal adaptive reads with unrestricted public state

Consider a frozen array of the original symbols followed by a public anchor. The late target may be external. For strict Match3 use the first $N-1$ prompt symbols with the last symbol as target. If the cache contains the entire prompt, subtract the known contribution of the last occurrence from every decoded count or coded sum. Allow one extra item in the mass bound when choosing the mesh. The anchor still supplies the full denominator. A controller can specify arbitrary scores on symbols at each step, keep all earlier responses and use public random coins. It receives only a constant number of logarithmic-bit quantized means per read. This is a stronger read interface than a short generated token. The shrinking-set idea is related to [sparse disjointness protocols](https://arxiv.org/abs/1304.1217). Here both histograms must be obtained by actual quantized reads. It can use a fixed one-hot key per symbol with a query vector containing a score for each possible symbol. No charge for that dimension, local computation or query storage is included in the read count.

Check fixed points directly. On the other labels, split the symbols by $y<\sigma(y)$ and $y>\sigma(y)$ and give them the common identifier $\min(y,\sigma(y))$. A hit is an identifier present on both sides. Keep a public set of possible identifiers, initially all. Obtain the surviving total multiplicity $u$ across the two sides with a count read and stop with NO if it is zero. Otherwise hash the remaining identifiers with a fresh public function to $4u$ bins, using the same function on both sides. Recover both entire bin histograms in $O(1+u/\log N)$ reads. Retain exactly the identifiers whose bins are occupied on both sides. A witness survives every step.

To recover a histogram, split the $4u$ bins into windows of length $B$ as in Section 2, read their masses and use the same $q$ subdivision rule, here without opposite windows. For a requested subwindow give the symbols of bin $j$ weight $1+f_j$, the anchor weight one, and every unwanted item negligible weight. The coefficient argument in Section 1 applies equally to $1+f_j$. The inverse anchor mean minus one gives the coded sum. Exact integer counts of the whole windows use unit weights. It suffices to choose logarithmic-bit approximations to $\ln(1+f_j)$, since the separation proved there is inverse polynomial. All the choices are functions of the public history and the local symbol. No updates of stored data are involved.

On a NO input every surviving occurrence has probability at most $1/4$ of colliding with any opposite identifier by a union bound. This is true conditional on the full history and with arbitrary multiplicities. The expected surviving mass decreases geometrically. Also $\Pr[u_i>0]\le\min(1,N4^{-i})$ after $i$ iterations. Consequently the expected number of reads on NO inputs is $O(N/\log N+\log N)$. Truncate as in Section 4. This yields a worst-case $O(N/\log N)$ read algorithm with one-sided error. Exact rounded reads of this type cost $O(\log N)$ comparisons each, so the [comparison lower bound](README.md) makes the read bound tight even after the allowed single causal prefill. This statement concerns reads. It places no comparable bound on wall time, index probes, or the amount of local memory needed to synthesize a query.
