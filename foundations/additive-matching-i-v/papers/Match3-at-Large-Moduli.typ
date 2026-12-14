#import "style.typ": *
#show: book.with("II", "Large moduli", "Match3 at cubic and quartic moduli")
#let mr = "https://arxiv.org/pdf/1905.01748#page=8"
#let fk = "https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.49/LIPIcs.ITCS.2024.49.pdf#page=10"
#let bd = "https://people.csail.mit.edu/mip/papers/3sum/3sum.pdf#page=4"
#let zx = "https://ijcai.org/proceedings/2020/194"
#let E = math.op("E")
#let rng = math.op("rank")
#let err = math.op("err")
#let dig = math.op("digit")
#let hit = math.op("hit")
#let bits = math.op("bits")
#let ex = math.op("exact")
#let lab = math.op("tag")

#tag[Volume II   /   Position-free computation and reductions]
#hero[Match3 at cubic \ and quartic moduli]
#lead[Five layers count every matching pair. A separate set of reductions shows what a faster solver for a smaller alphabet would buy.]

Given $N$ integers modulo $M$, find, for every row, the number of ordered pairs that complete its value to a zero sum. At $M=N^4$, assigning one Fourier coefficient to every possible residue would require $N^3$ slots per row. We instead distribute work over the values that actually appear.

#note([Unconditional result], [For $1<=M<=N^4$, five bidirectional softmax layers suffice for exact counts using only the $N$ input rows, with no position labels. The construction has at most 33 heads per layer, width $O(sqrt(N))$ and word length $O(log N)$. It handles repeated values and either convention for index reuse.])

== What changes when the alphabet grows?

#gridtable((26%,35%,39%),
  [Approach],[What it gives],[What it assumes],
  [Sorted blocks],[Exact counts for all rows],[Arbitrary row-local maps and either specified rounding rule],
  [Uniform replication],[Equivalent subpolynomial questions across alphabet sizes],[A position-free network with exact internal averages],
  [Random filters],[One-sided error or certified counts],[Hashes allow Boolean replies. Prime certificates need counts at $N^2$],
  [Adaptive primes],[Deterministic transfer to modulus $N^2$],[An exact all-row counting oracle at that modulus])

#note([Open problem], [The direct construction costs $O(sqrt(N) log N)$ in the product $m p H D$. Achieving $N^(o(1))$ for worst-case cubic or quartic inputs in this model remains open here. The reductions isolate sufficient conditions.],caution:true)

#checked[Start with `CountSafe.certified`, `CountGap.separation`, `AlphabetTransfer.equivalence`, `RandomQuadratic.transfer` and `QuadraticBridge.transfer`.]

#pagebreak()
#tag[01   /   Problem and conventions]
= How sparse is the cubic regime?

Write $x_i in \{0,dots,M-1\}$ and $S_(i j k)=x_i+x_j+x_k$ as an ordinary integer. For a specified index rule $A$, the output at $i$ is
$ C_i = sum_(j,k) bold(1)[A(i,j,k)] thin bold(1)[S_(i j k) equiv 0 " mod " M]. $
The *reuse* rule permits any ordered $(j,k)$. The *strict* rule requires three different indices. The latter counts twice the unordered subsets of Volume I. Testing $C_i>0$ gives the corresponding Boolean answer. Both rules preserve repeated values at different indices.

== The factor of six

Suppose the inputs are independent uniform residues. Each triple of different indices sums to zero with probability $1/M$, since the third symbol is uniform conditional on the other two. The expected number of ordered triples is exactly
$ E [sum_i C_i^("strict")] = (N(N-1)(N-2))/M. $
Each successful three-element subset contributes six orderings. A union bound gives $prob("any strict match") <= binom(N,3)/M$, without an independence assumption between triples.

#gridtable((21%,35%,44%),
  [Modulus],[Expected ordered triples],[Possible residues at $N=1,024$],
  [$N^2$],[About $N$],[1 048 576],
  [$N^3$],[About one],[1 073 741 824],
  [$N^4$],[About $1/N$],[1 099 511 627 776])

#note([A testing pitfall], [At $M=N^3$ even the always-negative classifier gets the entire strict vector right with probability at least $5/6$ under this distribution. At $M=N^4$ that bound becomes $1-1/(6N)$. Planted triples and explicit negative controls are essential.])

Worst-case correctness makes a different demand. For example, a list of $N$ zeros has $N^2$ reuse witnesses per row even at quartic modulus. Every theorem below states what happens on a fixed input or on all inputs. The average-case calculation above is only motivation.

#checked[`CountOracle.policy` and `CountOracle.spec` specify the ordered outputs. `CountGap.threshold` proves the equivalence to Boolean matching. The expectation is a paper calculation.]


#pagebreak()
#tag[02   /   Unconditional construction]
= Five passes without row indices

#lead[The key resource is a supply of workers. Each different input value gets a rank. All copies of that value run the same job, and we remove the duplication when they report their results.]

The network knows $N$ and $M$. Its initial state depends only on the row's symbol. Each layer uses a shared local encoding, ordinary query, key and value matrices, a full bidirectional softmax over the $N$ rows and a shared local decoder. No hidden row data skips a layer. A head copies any needed state. The parameters may depend on $N$ and $M$.

#gridtable((12%,27%,61%),
  [Pass],[Purpose],[What one row recovers],
  [*1*],[Multiplicity],[The number of rows with its value, from conditional digit distributions.],
  [*2*],[Rank],[Its rank among different values and the total number of different values.],
  [*3*],[Block endpoints],[The largest value and total population of each block, enough to choose its jobs.],
  [*4*],[Local counting],[Three blocks per candidate job, enough to count all pairs assigned to it.],
  [*5*],[Delivery],[The sum of contributions addressed to its own value, corrected for duplicate senders.])

== Why an arbitrary row-local map matters

A worker can inspect all triples in a small collection of blocks after fetching them. That search may take many arithmetic operations. The complexity measure here charges for attention depth $D$, maximum embedding width $m$, maximum head count $H$ and scalar word length $p$. Its product $m p H D$ does not charge for the size of a circuit realizing the local map.

#note([Scope of the separation], [The one-layer lower bound allows arbitrary local readout as well. It permits real arithmetic inside the head, then requires each individual head coordinate to be quantized monotonically to at most $2^p$ values before the readout.])

The five-pass construction is invariant under every renaming of positions in the following sense. Reordering the inputs reorders the outputs the same way. It also gives identical intermediate states to identical symbols. The placement of the work will depend entirely on the data.

#checked[`FiveWire.layer` and `FiveWire.coord` specify the matrix interface. `CountStage.run` composes the five passes. `CountSafe.stages` names the inputs of each actual matrix.]

#pagebreak()
#tag[03   /   Getting exact integer sums]
= When a softmax mean suffices

Set $B_0=max(2,ceil(log_2 (max(N+1,M))))$, $L=6 B_0$, $R=2^L$ and $S=R^192$. Write $q(y)=floor(S y)/S$. We use two arithmetic rules.

- *Output rounding* computes the exact normalized head coordinate, then applies $q$ once.
- *Grid arithmetic* applies $q$ to each exponential, each normalized probability and each probability-times-value product before the final sum.

== Selecting rows by an integer label

For the query label $a$ and key label $b$, use the projections
$ Q(a)=192 L (-a^2,2a,-1), quad K(b)=(1,b,b^2). $
Their dot product is $-192L(a-b)^2$. Equal labels have weight one before normalization. Every other weight is bounded by $exp(-192L)<1/S$. All denominators used for recovery have at least one exact match.

Suppose $c>=1$ rows match, each with an integer payload $v_j in [0,R]$. Let $mu$ be their mean. Write $y$ for the returned coordinate. For either rule,
$ abs(y-mu) < 1/(4R). $
For grid arithmetic, unmatched exponentials vanish. Each selected probability is $q(1/c)$ and its product with an integer is already on the grid. Total error is at most $N R/S$. For output rounding, the extra mass is bounded by $N/S$. Its contribution and the change to the denominator together cost at most $2N R/S$, followed by less than one tick. Both bounds suffice since $N<=R$ and $R>=4$.

#note([Two ways to recover an integer], [If $c$ is known, round $c y$ to the nearest integer to recover the sum. If all selected payloads are equal, round $y$ directly to recover the common value. This second operation copies a state even when its multiplicity is unknown.])

Every head writes to separate columns. A single row can therefore read many such means in parallel, using the same probabilities for a vector of payloads.

#checked[`ExactGather.dot`, `MeanBound.error`, `FixedMean.error`, `MeanOps.scaled` and `MeanOps.copy_eq`. The two matrix implementations are `GatherMatrix.realize` and `MeanMatrix.realize`.]


#pagebreak()
#tag[04   /   Passes 1 and 2]
= Assign a rank to every different value

Let $A=floor(sqrt(N))+1$. Since $A^8>N^4$, eight base-$A$ digits suffice. At each digit $u=0,dots,7$, the query and key are the higher prefix $floor(x/A^(u+1))$. A value vector indicates the next digit $floor(x/A^u) mod A$ in one of $A$ coordinates. In a single pass all eight heads return conditional digit frequencies.

== Pass 1. Count copies

The empty prefix has population $N$. Starting with the most significant digit, multiply the known parent population by the returned mean for the row's digit and round. This gives the exact population of the next prefix. All the means have already arrived. Repeating this calculation locally gives the multiplicity $n_x$ of the row's full value.

== Pass 2. Count values instead of rows

Repeat the same heads, keeping the raw frequencies and adding a second histogram. Each copy of value $z$ contributes $floor((N+1)/n_z)$ in its digit coordinate. Now a cell containing a set $U$ of different values has exact integer sum
$ Y_U = (N+1) abs(U) - sum_(z in U)((N+1) mod n_z). $
The loss is at most $N$, since the multiplicities in any cell sum to at most $N$. Consequently $ceil(Y_U/(N+1))=abs(U)$. All parent populations needed to turn means into sums come from the raw histograms.

#note([Where the rank comes from], [At each prefix of $x$, count the different values using a smaller next digit. Add these numbers. Each smaller value contributes exactly once, at its most significant differing digit. The sum is the zero-based rank. The total at the root gives the support size $D_0$.])

For example, take $(1,1,2,3,5,5,5,8,9,12)$ at $M=18$. Here $A=4$. The prefix containing the three copies of $5$ has population three. Their second-pass weight totals $3 floor(11/3)=9$, which decodes to one value. The smaller values are $1,2,3$, so every copy of $5$ receives rank three.

#checked[`FiveRank.run_eq`, `MeanRank.rows_eq`, `IntegerHistogram.exact_card`, `RadixCounts.rank` and `RadixCounts.size`.]

#pagebreak()
#tag[05   /   Pass 3]
= Locate a triple of blocks by its endpoints

Partition the $D_0>=1$ different values in increasing order of rank. Set
$ G=floor(sqrt(D_0)), quad b=ceil(D_0/G), quad W=floor(sqrt(N))+2. $
There are $G$ consecutive blocks, each of capacity $b<=G+2<=W$. Rank $r$ belongs to block $floor(r/b)$ at offset $r mod b$. The last block is nonempty. Indeed, write $D_0=G^2+u$ with $0<=u<=2G$. For $u=0$, $1<=u<=G$, and $G<u<=2G$, the widths are $G,G+1,G+2$ respectively, and in each case $(G-1)b<D_0$.

A uniform head broadcasts the population of every block, counting copies. It also broadcasts the count and sum at each block's top rank $min(D_0,(g+1)b)-1$. Divide the sum by the count to get its largest value $E_g$. A second head retains the row's symbol, rank and support size.

== One search per diagonal

Start at a block triple $q$ with one coordinate zero. Inspect $q+(s,s,s)$ for $s>=0$ while all three indices remain below $G$. For an integer target $t in \{0,M,2M\}$, pick the first such triple whose three endpoints sum to at least $t$.

#flow(([Earlier triples],[Every sum is below $t$]), ([First crossing],[Inspect these blocks]), ([Later triples],[Every sum exceeds $t$]))

Why can we skip the rest? Advancing one step increases all three blocks. Every value at the next step is larger than the previous endpoint in that coordinate. Once the endpoint sum reaches $t$, all later sums exceed it. If there is no crossing, the implementation fetches a safe default triple and rejects unrelated contributions.

#note([Related technique], [The geometry comes from sorting and partitioning 3SUM inputs, as in #link(mr)[MapReduce Meets Fine-Grained Complexity]. Here one must also assign workers without public indices, recover block contents from normalized means and return counts to every target.])

#checked[`BlockShape.bounds`, `BlockShape.last`, `FiveThird.run_eq`, `MeanCells.third_eq` and `BlockChain.found`.]


#pagebreak()
#tag[06   /   Assigning work]
= One owner for every ordered triple

For a triple of block labels $(a,b',c)$, subtract the minimum label from all three coordinates. Choose the first minimum in case of ties. The result belongs to one of three faces of the cube of block labels. The other two coordinates $u,v$ determine the worker.

#gridtable((29%,30%,41%),
  [First minimum],[Starting point],[Worker and target],
  [First coordinate],[$(0,u,v)$],[Rank $G u+v$, target $w M$],
  [Second coordinate],[$(u,0,v)$],[Rank $G u+v$, target $w M$],
  [Third coordinate],[$(u,v,0)$],[Rank $G u+v$, target $w M$])

Because $0<=u,v<G$, we have $G u+v<G^2<=D_0$. A row of this rank always exists. The worker tries all three faces and all three choices $w=0,1,2$. In total each worker has nine jobs. A rank beyond the first $G^2$ values has no genuine job and can only return zero.

== Why a valid triple is counted once

Take a value triple with integer sum $w M$. The subtraction above identifies a unique originating face, pair of offsets and step along its diagonal. At that step its endpoint sum reaches $w M$. Every earlier step has all its endpoints strictly below the corresponding actual values. Thus the first-crossing search finds exactly this block triple.

A local test reconstructs the owner from the three block labels and the integer sum. Only the correct rank, face and $w$ are allowed to report it. This removes overcounting at tied faces and at default requests. Duplicate rows of the same rank still report identical contributions. Pass 5 will account for them.

#note([Example], [In the ten-row example, $G=2$ and the blocks are $\{1,2,3,5\}$ and $\{8,9,12\}$. The ordered triple $(1,5,12)$ is in blocks $(0,0,1)$. Both the first and second faces could find it. The tie rule chooses the first face and worker rank one.])

#checked[`BlockChain.job`, `Owner.code`, `Owner.normalize`, `Owner.identifies` and `JobTotal.once`.]

#pagebreak()
#tag[07   /   Pass 4]
= Fetch the blocks and count locally

The fourth pass is the widest. It uses 27 heads to fetch the three blocks of each of the nine jobs, two copy heads to carry state and labels, one head to read multiplicities within the worker's own block and three heads to count senders by destination. This makes 33 heads total.

== A block in a vector

Query the block label against each source row's block label. The source places a marker and its symbol in the two coordinates for its own offset, leaving other offsets zero. The population of the requested block is known from pass 3. The integer-sum rule recovers, for each offset,
$ (n_z, n_z z). $
When $n_z>0$, division recovers the value. A zero count marks an unused slot. A separate marker is what distinguishes padding from the genuine symbol zero.

== Turning values into index counts

For each target value $a$ in the first requested block, inspect ordered pairs $(b',c)$ in the other two. Discard nonmatches and triples owned by other jobs. With reuse, the contribution is $n_(b') n_c$. Under the strict rule it is
$ (n_(b') - bold(1)[b'=a])_+ (n_c-bold(1)[c=a]-bold(1)[c=b'])_+, $
where $z_+=max(0,z)$. The first factor removes the fixed target index. The second removes that index and the chosen first witness. If $a=b'=c$ and there are $n$ copies, this gives $(n-1)(n-2)$ for $n>=2$, and zero for a single copy.

#note([What goes into the outgoing message], [Each job has a destination block, the first block in its triple, and a vector of partial counts indexed by offset within that block. The three sender histograms use one head per face and a separate set of coordinates per wrap. Each recipient learns how many rows will send to it for each job type.])

The histograms can be collected before local counting because destinations are determined by the endpoints alone. A worker with no matches still sends a zero vector.

#checked[`CountFourth.decode`, `CountAux.correct`, `ValuePairs.counts`, `JobTotal.total` and `CountStage.payload`.]

#pagebreak()
#tag[08   /   Pass 5]
= Undo duplicate work exactly

Let $T=N^3+1$. Suppose a distinct worker value $z$ occurs $n_z$ times. Each copy sends its partial count multiplied by $floor(T/n_z)$. The multiplier is integral and can be formed locally using the own-block marker head from pass 4.

For each of the nine job types, the recipient queries its own block against the workers' destination labels. The number of senders is known. It recovers the sum at its own offset by multiplying a mean by that number and rounding. If the sender count is zero, the head queries its own outgoing label, which guarantees a nonempty selection. The decoder ignores this fallback and records zero.

== Why the rounding loss cannot change the answer

For a fixed target, let $f_z$ be the total contribution of the worker of value $z$ before duplication. By unique ownership, $sum_z f_z=C_i<=N^2$. Adding all received integers gives
$ Y = sum_z f_z n_z floor(T/n_z) = T C_i - sum_z f_z (T mod n_z). $
The subtracted quantity is nonnegative and at most $N C_i<=N^3<T$. Hence $ceil(Y/T)=C_i$. The result also holds at $C_i=0$.

== The ten-row example, completed

At target $1$ modulo $18$, both policies count the same eight ordered pairs. The worker of rank three has value $5$ and occurs three times. Its two contributions share the same job type.

#gridtable((28%,22%,22%,28%),
  [Pair values],[Worker rank],[Count],[Received integer],
  [$(5,12)$],[1],[3],[$3 dot 1001$],
  [$(12,5)$],[2],[3],[$3 dot 1001$],
  [$(8,9),(9,8)$],[3],[2],[$3 dot 2 dot 333$])

The total is $8004$. Dividing by $1001$ and rounding up gives eight. Sending unscaled contributions would give twelve, since the final worker would contribute six in place of two.

#checked[`CountLast.run_eq`, `WeightedReturn.recover`, `JobTotal.decode`, `CountStage.deliver` and `CountStage.correct`.]


#pagebreak()
#tag[09   /   Cost and separation]
= What five layers buy

Each head uses three query and three key coordinates plus $3W+39$ possible output fields. Unused coordinates are zero. The five actual head counts at eight digits are $9,9,2,33,10$. Padding to a common width and allocating a conservative word length gives
$ m = 33(3W+45), quad p=768L, quad H=33, quad D=5, $
$ m p H D = 25 thin 090 thin 560 (3 W + 45) B_0 = O(sqrt(N) log N). $

== Which parts of this accounting are formal?

Every transmitted integer is at most $R$, including the largest possible outgoing payload $N^2(N^3+1)$. The query and key components and all partial dot products have integer magnitudes at most $2^(22L)$. There is a common alphabet of size at most $2^(384L+2)$ for the returned head coordinates in both modes.

For a direct implementation, a grid numerator uses scale $S=2^(192L)$. Integer sums of at most $N$ such payloads need at most $R^2 S$ in magnitude. Even a probability division using numerator $S^2$ fits in $768L$ signed bits. Local counts, labels and packet weights are integers of polynomial magnitude. These temporary-register observations are paper bounds. The exact internal mean in output-rounding mode is a mathematical primitive.

== Comparison with a single layer

For $N>=48$ and $M>N$, a single exact-softmax layer deciding even the first row under either index convention must satisfy $N<=8192 H m p$. The lower bound grants up to $m$ individually rounded coordinates per head and arbitrary local decoding, as detailed in Volume I. Consequently, for all sufficiently large $N$, the five-pass counting construction costs less than a single such decision layer throughout $N<M<=N^4$.

#note([What the comparison leaves open], [The asymptotic separation concerns representability. The constants are large, and the result neither proves that five passes are necessary nor bounds the cost of training.],caution:true)

#checked[`CountDimensions.resource`, `GatherWords.sum`, `CountSafe.polynomial`, `FiveGap.lower` and `CountGap.separation`.]

#pagebreak()
#tag[10   /   A restricted lower bound]
= Why smaller blocks alone run into trouble

Consider an approach in which each of $N$ workers receives a set of at most $b$ values. Require that for every matching ordered triple of values there be at least one worker whose set contains all its members. This requirement captures explicit enumeration of all witnesses from locally gathered values.

== A worst-case support at both large moduli

Take $M=N^e$ for $e=3$ or $4$. Let $t=N^(e-1)$ and use as input the $N$ different values
$ 0,t,2t,dots,(N-1)t. $
These form a copy of the cyclic group of size $N$. For every ordered pair of group elements $a,b'$, there is a third element $-a-b'$ in the group. With index reuse, the covering requirement forces some worker to hold both $a$ and $b'$.

A single worker can cover at most $b^2$ ordered pairs. By counting the union of the workers' rectangles,
$ N^2 <= sum_(i=1)^N abs(S_i)^2 <= N b^2, quad "so" quad b>=sqrt(N). $
The same reasoning with $J$ sets per worker gives $J b^2>=N$. Counting a union this way allows arbitrary overlap and fully data-dependent choices of sets.

#note([The hypothesis matters], [This proves a barrier for explicit witness covers. The all-subgroup example itself has a very short description. An algorithm could infer counts from the subgroup structure or encode groups of pairs implicitly. The argument gives no comparable lower bound for arbitrary attention networks.],caution:true)

== Why the Fourier method also needs a new idea

For fixed target $x$, the matrix $bold(1)[a+b'=-x]$ is a permutation matrix of size $M$. Any exact sum of separable terms requires at least $M$ terms. The same is true for uniform entrywise error strictly below $1/M$, by strict diagonal dominance after permuting the columns. This concerns a fixed decomposition over the whole alphabet. Input-dependent sketches can behave differently.

#checked[`CoverBarrier.cover` and `CoverBarrier.lift` prove the single-set argument. `KernelRank.lower` and `KernelRank.exact` establish the separable-kernel statement.]

#pagebreak()
#tag[11   /   Changing the problem size]
= Why the missing position labels matter

Suppose we had a position-free solver at every sufficiently large length $T$, with alphabet size $T+1$, using exact softmax internally. Could we run it on a much shorter input and a much larger alphabet? A symmetry of normalized attention makes this possible.

#note([Family equivalence], [Fix the task to be reuse decision, reuse counting or strict ordered counting. In the model below, existence of a family of cost $N^(o(1))$ for alphabet $N+1$ is equivalent to existence for $N^3$, for $N^4$, and indeed for all polynomially bounded alphabets.])

== The exact model

A row starts from its symbol alone. Each block uses linear query, key and value projections, followed by an exact softmax mean per head coordinate, a scalar map $q$ with $q(0)=0$, addition across heads and a shared row-local map. Any fixed admissibility condition on $q$ may be imposed. One finite set of size at most $2^p$ containing zero must cover the stored row states, matrix entries, projections, logits, returned head coordinates and sums across heads. Local calculations and the final decoder are unrestricted.

== Replicate the whole input uniformly

Imagine replacing each of the $n$ rows by $r$ identical copies. For a query at any copy of row $i$, each numerator term and each denominator term occurs $r$ times. The exact head mean is therefore unchanged,
$ (sum_j r exp(s_(i j)) v_j)/(sum_j r exp(s_(i j))) =
   (sum_j exp(s_(i j)) v_j)/(sum_j exp(s_(i j))). $
Quantization gives the same answer. Induct over all blocks. We may take parameters designed for $T=n r$ rows and execute them on $n$ rows. Every quantity charged to the finite alphabet already occurred in the larger execution.

#caption[The normalization symmetry is related to #link(zx)[Zhang and Xie's analysis of cardinality in attention aggregation]. Here we use it to change the length parameter while retaining a common alphabet across all layers.]

#checked[`PosFree.exactMean`, `TraceWords.Fits`, `ReplicateLayers.boundary`, `ReplicateLayers.output_eq` and `TraceWords.fits`.]


#pagebreak()
#tag[12   /   The length transfer]
= Recover the answer before replication

Take $M<=n^4$, $r=9n^3$, $T=n r$ and $B=T+1$. For $w=0,1,2$, transform each original symbol using
$ y_j^((w))=(3x_j-w M) mod B. $
Its transformed triple sum is zero modulo $B$ exactly when $S_(i j k)=w M$. Indeed, $3(S_(i j k)-w M)$ has absolute value strictly below $9M<=B$. The unwrapping argument also works for general $B>=9M$, even when $3$ divides $B$. The three integer targets partition all genuine modular matches.

Use the larger solver on each transformed list, still executing only $n$ rows. Equivalently we are reading answers for an $r$-fold replicated list. For reuse decision, simply take the OR. For either count, add the three answers and take the remainder modulo $r-1$.

== Why the remainder works even for strict counts

Fix a target index. Write $U$ for its reuse count, $A$ for the number of solutions of $2x_i+x_j equiv 0$, $C$ for those of $x_i+2x_j equiv 0$, and $e=bold(1)[3x_i equiv 0]$, all modulo $M$. Inclusion-exclusion gives
$ D_1=U-2 A-C+2e. $
For any fixed replica of the target, the corresponding strict count after replication is
$ D_r=r^2 U-r(2 A+C)+2e equiv D_1 " mod " (r-1). $
This follows because each free index has $r$ copies. The expression applies also when some values are equal. The unrestricted count scales by $r^2$, so its remainder is $U$. Both original counts are at most $n^2<r-1$.

#note([Strict Boolean answers lose information], [A single zero at the target can supply an all-zero triple after replication if $r>=3$. The original input may have no strict match. The count contains enough information to correct the effect. An OR of replicated strict decision bits can give a false positive.],caution:true)

#checked[`TargetShift.transfer`, `ReplicateCounts.ordered`, `ReplicateDiagonal.split`, `ReplicateDiagonal.copies`, `CountRemainder.restore` and `LengthBridge.pointwise`.]

#pagebreak()
#tag[13   /   Resource preservation]
= The same number of attention layers

Run the three shifted instances in disjoint channels. Triple the row width and head count. For each branch, use the original matrices on that branch and zero elsewhere. Since $q(0)=0$, inactive outputs vanish. Perform the final OR or remainder calculation in the readout. The depth stays fixed and the product $m p H D$ grows by a factor of nine relative to the solver at the *larger* length $T$.

#flow(([Choose parameters],[Length $T=9n^4$]), ([Execute],[Three branches, $n$ rows]), ([Decode],[One answer per row]))

If a cost bound $f(T)$ is smaller than $T^epsilon$ eventually for every $epsilon>0$, then $9 f(9n^4)$ is smaller than $n^delta$ eventually for every $delta>0$. For general $M<=n^j$, use $T=9n^(max(j,3))$. The argument needs only $B=U(T)>=T$ for the large solver's alphabet size. Conversely, a bound for all polynomial alphabets applies to each such $U$ that is polynomially bounded.

== Where this argument stops working

A positional solver can distinguish the copies and assign them unrelated jobs. In particular, the Fourier construction in Volume I can store many more frequencies at length $T$. Nothing in the replication argument lets $n$ unlabelled rows simulate those different roles.

Grid arithmetic also needs care. If each individual probability is floored at scale $S$ before aggregation, $r$ equal copies give a combined weight
$ r q(y/r) = floor(y S/r)/(S/r). $
To reproduce this on the compact input, keep the exponential grid unchanged and use the coarser step $r/S$ for both probabilities and weighted products. This yields a simulation with adjusted arithmetic. The equivalence on page 12 uses the unchanged output-rounding rule.

#note([Quantifier], [A solver at one isolated small length does not supply a solver at a large length. The equivalence assumes a family for every sufficiently large length and permits parameters to depend on that length.])

#checked[`TileWords.fits`, `LengthBridge.linear`, `AlphabetTransfer.iff_all`, `AlphabetTransfer.equivalence`, `GridReplication.scale` and `ReplicateLayers.grid`.]


#pagebreak()
#tag[14   /   Randomized reduction]
= From quartic to cubic with three carries

Assume $N$ is a power of two. We have an exact all-row Boolean solver for modulus $B=N^3$ and want to solve modulus $M=N^4$. Put $K=N$, so $M=K B$. The following proof works for powers of two $K$ and $B$ generally. It uses the high bits of an odd product, as in #link(bd)[Baran, Demaine and Pătraşcu's 3SUM hashing].

For each trial, draw one uniform seed $u$ modulo $M$ for the whole sequence. Set $alpha=2u+1$ modulo $M$. This samples each odd multiplier equally. Write
$ (alpha x_j mod M) = K h_j + ell_j, quad 0<=ell_j<K. $
For each $c in \{0,1,2\}$, query the smaller solver on the $N$ symbols
$ y_j^((c))=(h_j + 3^(-1) c) mod B. $
Here $3^(-1)$ is the modular inverse. The same shift on all three symbols adds $c$ to their sum. Take the OR of the three answers at each row. After $r$ independent trials, keep a row exactly when it passes every trial.

== No true witness can disappear

For a triple summing to zero modulo $M$, its low-part sum $ell$ is divisible by $K$ and belongs to $[0,3K)$. Thus $ell=c K$ for some $c=0,1,2$. The corresponding high-part sum plus $c$ is zero modulo $B$. This applies to the same three indices under either convention, for every multiplier.

#note([Small example], [Let $K=4$, $B=64$, $M=256$ and $alpha=1$. The triple $(3,3,250)$ sums to 256. Its high parts sum to 62 and the low parts sum to 8. Only $c=2$ recognizes the match. The triple $(1,1,254)$ needs $c=1$.])

False positives require more care. A different pair can pass at each repetition. We must bound the probability that some pair passes within a trial before using independence between trials.

#checked[`Carry.hashed`, `Carry.test_iff`, `Carry.expand`, `HashReduction.trial_iff` and `HashReduction.no_false_negative`.]

#pagebreak()
#tag[15   /   The collision lemma]
= Bounding a false triple’s chance of passing

#lead[Each false triple passes the three-carry test with probability at most $5/B$. No randomness assumption on the input is needed.]

Fix a triple and let $delta$ be its nonzero sum modulo $M=K B$. A pass means that for some $c in \{0,1,2\}$ the high sum plus $c$ is divisible by $B$. Therefore
$ alpha delta equiv ell-c K " mod " M, quad 0<=ell<3K. $
Adding $2K$ places every passing product in a single interval of length $5K$ modulo $M$. Odd multiplication need not be uniform over all residues. We handle that issue explicitly.

== Case 1. $K$ does not divide $delta$

The power of two $gcd(2delta,M)$ divides $K$. Choose $a$ such that $2delta a equiv K$ modulo $M$. Replacing the seed $u$ by $u+j a$, $0<=j<B$, advances the product by $j K$. Among these $B$ equally spaced products at most five lie in the interval. Each translation is a permutation of the uniform seeds. Averaging proves the bound.

== Case 2. $K$ divides $delta$

The low sum is a multiple of $K$. Odd multiplication preserves divisibility by $K$. If all three symbols are divisible by $K$, the low sum is always zero. Otherwise it is always $K$ or $2K$. In the first case add $2K$ to the product and in the second add $K$. Either way, every successful product lies after translation in $[0,4K)$.

For $4 ∣ B$ and $4K$ not dividing $delta$, choose $a$ with $2delta a equiv 4K$. The same averaging proof gives $4/B$. If $4K ∣ delta$, a hit would require a multiple of $4K$ in $[-2K,3K)$, forcing $alpha delta=0$ modulo $M$. This contradicts invertibility of $alpha$. When $B<4$, the original bound is automatic.

#note([Sharpness for a single triple], [At $B=16$, $K=32$, the triple $(10,19,499)$ has nonzero sum modulo 512. Exactly 80 of the 256 odd multipliers pass, attaining $5/16$. This example was checked by exhaustive enumeration.])

#checked[`DyadicSplit.split`, `OrbitPacking.count`, `CarryExceptional.short`, `CarryExceptional.avoid` and `HashCollision.bound`.]


#pagebreak()
#tag[16   /   Error over all output rows]
= A guarantee for the entire vector

Fix the input before sampling the multipliers. At a row with no true match, at most $W_0$ unordered witness pairs could yield a false hit. Swapping two witnesses never changes the sum. For $N>=2$ we can take
$ W_0 = (N(N+1))/2 quad "with reuse", quad
   W_0 = ((N-1)(N-2))/2 quad "under the strict rule". $
The collision lemma and a union bound give probability at most $(5 W_0)/B$ that any one pair passes at this row in a trial. The events for different pairs may be heavily correlated. Independent trials and another union bound over the $N$ rows yield
$ prob("any incorrect output") <= min(1, N ((5 W_0)/B)^r). $

#note([Quartic to cubic], [At $B=N^3$ the reuse bound is $N ((5(N+1))/(2 N^2))^r$. It combines the single-triple calculation with symmetry between the two witnesses.])

== What the numbers mean at 1,024 rows

#gridtable((27%,25%,48%),
  [Independent trials],[Cubic calls],[Upper bound on any error],
  [3],[9],[0.001495%],
  [4],[12],[0.000003653%],
  [5],[15],[0.000000008926%])

#caption[Percentages rounded upward. These are worst-case bounds for a fixed input with fresh randomness. The smaller solver is assumed exact on every query.]

The quantifier order matters. The proof controls the chance that sampling fails on the input in hand. A list chosen once and then exposed to an adversary has a different guarantee. Even if every particular pair fails on most multipliers, the OR within each trial can select a different passing pair each time.

#checked[`WitnessPairs.twice`, `WitnessPairs.twice_strict`, `HashReduction.probability`, `HashReduction.cubic` and `RepeatBound.probability`.]

#pagebreak()
#tag[17   /   Limits of fixed multipliers]
= A short public list can be defeated

Assume $M=K B$ with $K,B$ powers of two and $K>=2$. Fix odd multipliers $alpha_1,dots,alpha_r$ with $r+2<=N$. An adversary inserts the following residues and pads with ones,
$ 1,1, alpha_1^(-1)-2, dots, alpha_r^(-1)-2. $
All are odd. Three odd residues cannot sum to zero modulo the even number $M$. Yet for each multiplier there is a pair for the first row whose multiplied triple sum is one modulo $M$.

== Why one survives the carry test

If the low-part sum of these three multiplied symbols is $ell$, then $ell equiv 1$ modulo $K$ and $0<=ell<3K$. Thus $ell=1+c K$ with $c in \{0,1,2\}$. Subtract the low sum from the full sum. The high parts now add to $-c$ modulo $B$, exactly the condition for a passing query. The construction uses different positions for the two ones and the multiplier-specific symbol. It works under both index rules.

#note([Consequence], [The specific AND of three-carry trials needs at least $N-1$ public multipliers for deterministic correctness on all inputs. This is consistent with a small error bound when fresh seeds are sampled after the input is fixed.])

== A linear list exists for the cubic reduction

For power-of-two $N>=32$ and a fixed witness policy, choose $10N$ independent multipliers. There are $(N^4)^N$ inputs. The probability of an error for at least one of them is bounded by
$ (N^4)^N N (5/N)^(10N) <= N^(1-N) < 1, $
using $(5/N)^2<=1/N$. Some list works on all inputs. Together with the lower bound this determines the order of the minimum list length for the two usual policies. It does not give a fast algorithm to find such a list.

#checked[`FixedSeeds.trap`, `FixedSeeds.negative`, `FixedSeeds.obstruction`, `UniversalScalar.bound` and `UniversalList.exists_list`.]

#pagebreak()
#tag[18   /   Adaptive Boolean queries]
= What if the next seed depends on replies?

Consider a deterministic decision tree for row zero. It sees that row's symbol and can choose any odd multiplier and any desired high-part sum $q$ modulo $B$ at each step. The reply provides *both* full Boolean vectors, with and without index reuse. The next query may depend on all previous replies. This includes the three translated queries of each carry test.

#note([Restricted lower bound], [Under the same power-of-two assumptions with $K>=2$, a correct tree of depth $r$ needs $N<12r+10$. The tree can see the whole transcript. Its only direct access to the original input is the target symbol.])

== Two lists that give identical transcripts

Fix the target symbol to one and follow the path where every reply is entirely positive. For each query $(alpha,q)$ on that path, include the two residues
$ alpha^(-1)(K y+1) mod M, quad y in \{q, q+1 mod B\}. $
Add one and close under negation. This set $S$ has at most $4r+2$ elements, all odd. Consider two inputs with supports $S$ and $S union \{0\}$, each starting with one. Allocate three copies of each support element and pad by repetitions. The condition $12r+10<=N$ suffices.

For any symbol $z$, the high parts of the multiplied pair $z,-z$ add to zero or $-1$ modulo $B$. The two inserted symbols provide high parts $q$ and $q+1$. One of them completes the requested high sum. Three copies guarantee distinct indices even with coincident values. Hence every reply on both inputs really is entirely positive.

The first input has no genuine match by parity. On the second input, $1,-1,0$ is genuine. With identical target symbols and transcripts, the tree must fail on one of the two inputs.

#note([Scope], [This proof allows arbitrary adaptive choices within this query family. It leaves open the power of exact counts, other encodings and networks that can inspect additional features of the input.],caution:true)

#checked[`HashSupport.witness`, `HashAdversary.indistinguishable`, `HashAdaptive.same` and `HashAdaptive.lower`.]


#pagebreak()
#tag[19   /   A fixed smaller modulus]
= How to ask for two congruences at once

We now want queries at exactly $C=N^2$, even for non-power-of-two lengths. An oracle accepts one list of $N$ residues modulo $C$ and returns one count per row. Every query preserves the original index policy. The oracle receives no extra labels, weights or masks.

Choose $b>=1$ with $90b<=C$. Fix an integer target $t$ and a second modulus $p>=1$. We want to count the pairs satisfying *both*
$ S_(i j k) equiv t " mod " b, quad S_(i j k) equiv t " mod " p. $

== Restrict the two witness residues

For each $0<=u<=v<p$, give every row an auxiliary digit $s$ based on its value modulo $p$. Use one for residue $u$, three for residue $v$ if $u!=v$, and zero otherwise. The witness digits must sum to two when $u=v$, or four when $u!=v$. Exactly the intended unordered residue pair has that sum. At row $i$, use this case only if $x_i+u+v equiv t$ modulo $p$.

== Put the digits into ordinary symbols

For $c=0,1,2$ and $h=0,dots,9$, query the symbols
$ z_j = (3 ((x_j mod b)+3 b s_j) - ((t mod b)+c b+3 b h)) mod C. $
The triple sum is zero modulo $C$ precisely when the three residues modulo $b$ sum as integers to $(t mod b)+c b$ and the three digits sum to $h$. Indeed the expression before the final reduction is, after summing, three times a difference of two quantities in $[0,30b)$. Its absolute value is strictly below $90b$. Equality then separates the digits at radix $3b$.

Each row selects $h$ equal to its own digit plus the desired witness digit sum. Add the answers over carries and eligible residue pairs. Each valid ordered pair contributes once. At most $30 p^2$ queries suffice. Replacing sums by OR also preserves existence. For the first congruence alone, use zero digits and just three carry queries.

#checked[`CubicTags.test`, `CubicTags.unique`, `TaggedOracle.pair`, `TaggedOracle.refine_eq` and `SupportOracle.refine`.]

#pagebreak()
#tag[20   /   Arbitrary input moduli]
= Randomized transfer to exactly $N^2$

Let $N>=19$ and $M>=1$. Take $B$ to be the least power of two at least $10 N^2$ and $K$ the least power of two at least $9 M$. Set $T=K B$. We first reduce to the convenient dyadic modulus $B$.

+ For each $w=0,1,2$, map $x_j$ to $(3x_j-w M) mod T$. Since $T>=9M$, a transformed triple is zero modulo $T$ exactly when its integer sum before transformation was $w M$.
+ Run the three-carry test down to $B$. Add the three carry counts. A true triple contributes exactly once because $B>=3$. False triples can only increase the total.
+ Take the minimum across $r>=1$ independent trials *separately for each row and each $w$*. Sum those three minima. All wraps and rows may share the same random seed in a trial.

For one row and one $w$, the chance of even one spurious pair is at most $(5N^2)/B<=1/2$. The probability of any incorrect answer is therefore at most $(3N)/2^r$. Replacing addition and minimum by OR and AND yields the corresponding one-sided Boolean procedure.

== Fixing the oracle alphabet

Put $C=N^2$, $b=2 floor(C/180)-1$ and $p=32768$. We have $0<b$, $90b<=C$, $gcd(b,p)=1$ and $b p>=3B$. For a list modulo $B$, all integer triple sums are below $3B$. The two congruences on page 20 force equality with each target in $0,B,2B$ by the Chinese remainder theorem. Sum the three results.

#note([A large constant], [The fully padded nonadaptive table has $810 dot 32768^2 r=869 thin 730 thin 877 thin 440 r$ queries at modulus $N^2$. This is linear in the trial count but prohibitive at practical sizes. At the slightly larger dyadic modulus $B$, only $9r$ queries are needed.],caution:true)

#checked[`HashedCounts.rate`, `MinTrials.aggregate`, `DyadicTrials.correct`, `ConstantBridge.transfer`, `RandomQuadratic.transfer`, `RandomBatch.realize` and `RandomBatch.card`.]


#pagebreak()
#tag[21   /   Deterministic reductions]
= Use the counts to choose the next prime

We can remove the randomness if the smaller solver supplies exact counts. This construction uses both adaptive queries and sums across rows. It has different premises from the high-digit decision tree on page 19.

For one target $t in \{0,M,2M\}$, call $Delta=S_(i j k)-t$ the residual of an eligible triple. Assume $3M<2^L$. For a prime pool $P$, a nonzero residual is divisible by at most $L$ different members of $P$, since their product divides $abs(Delta)$ and each is at least two.

== Start small and refine

Here $L$ measures the residual bit length, independently of the precision schedule on page 4. Let $I$ be a set of output rows. Initially take all rows. Let $F_I (b)$ be the number of eligible triples with $i in I$, $Delta!=0$ and $b ∣ Delta$. Start at $b=1$. For every $p in P$, measure the count at modulus $b p$ by the first-congruence queries of page 20, assuming $90 b p<=C$. Add over $i in I$, keeping the whole input available as witnesses.

The true triples contribute the same total for every $p$. Choose the least prime attaining the smallest measured total. This minimizes false hits without knowing how many true triples exist. Each false survivor of the old modulus can pass for at most $L$ choices of $p$. Thus
$ sum_(p in P) F_I (b p) <= L F_I (b), quad
   F_I (b_"next") <= L/abs(P) F_I (b). $
Repeated primes in the successive products cause no problem. Divisibility by $b p$ always implies divisibility by both $b$ and $p$.

#note([After $s$ choices], [Starting with at most $abs(I) N^2$ eligible triples gives $F_I (b) <= abs(I) N^2 (L/abs(P))^s$. All three targets can run concurrently. Each target may choose its own modulus.])

#caption[The greedy prime strategy is related to Fischer, Kaliciak and Polak, #link(fk)[Deterministic 3SUM-Hardness, Lemma 11]. The transfer here needs per-row counts with duplicates and uses only a fixed smaller oracle alphabet.]

#checked[`PrimePool.few`, `PrimeLoss.shrink`, `CountGreedy.step`, `CountGreedy.bound` and `ActiveRows.bound`.]

#pagebreak()
#tag[22   /   From global to local guarantees]
= How a row can certify its own answer

Define $Y_i (b,p)$ as the count with $b ∣ Delta$ and $p ∣ Delta$, obtained from the two-congruence procedure. Let $E_i$ be the desired exact count for the current integer target. Then $Y_i (b,p)>=E_i$ for all $b,p>=1$.

== If there is enough room at cubic modulus

For a second prime pool $Q$, the number of false hits summed over $p in Q$ and all rows in $I$ is at most $L F_I (b)$. If $abs(Q)>L F_I (b)$, at least one $p$ leaves no false hits anywhere in $I$. Each row can take its own minimum over $Q$ to recover $E_i$. For $C=N^3$ a suitable schedule achieves this in one attempt.

== At quadratic modulus, certify or retry

Now it may be impossible to guarantee one clean prime for all rows. For each row independently choose a minimizer $p in Q$. Assume $abs(Q)>L$. The following test is exact,
$ Y_i (b,p)=E_i quad arrow.l.r.double quad
   Y_i (b,p q)=Y_i (b,p) " for every " q in Q. $
Refinements keep all true triples and cannot add new triples. If even one false triple remains, choose $q$ in the pool that does not divide its nonzero residual. That refinement drops the triple, strictly decreasing the count. Hence no incorrect answer can be certified.

#note([The cost of an unresolved row], [If the minimizing prime fails the test, every prime in $Q$ has at least one false hit for that row. Summing these charges yields $abs(I_"next") abs(Q)<=L F_I (b)$, where $I_"next"$ consists of the unresolved rows.])

Freeze certified rows. Restart the greedy modulus at one for the others. The active set changes the totals used for choosing primes. No input row is deleted. Even a row whose own answer is known can still be a witness for someone else. The whole procedure is repeated separately for each of the three integer targets.

#checked[`PrimeBridge.clean_prime` and `PrimeBridge.finish_eq` cover the global minimum. `PrimeCertify.iff_exact`, `PrimeTrial.outcome` and `PrimeTrial.residual` give the local certificate and charging argument.]


#pagebreak()
#tag[23   /   Choosing the parameters]
= Enough primes to make progress

Here is one explicit schedule for all $M<=N^4$. It is designed to certify asymptotic bounds. Choose the largest $a$ with $2^(a^3)<=N$. Define
$ L=4(a+1)^3+2, quad R=2^(a^2-1), quad V=2^(64 a^2). $
Use every prime up to $R$ for $P$ and every prime up to $V$ for $Q$. We have $3 M<2^L$. The two oracle sizes lead to different schedules.

#gridtable((29%,34%,37%),
  [Parameter],[Cubic $C=N^3$],[Quadratic $C=N^2$],
  [Minimum length],[$2^27$],[$2^64$],
  [Greedy stages $s$],[$3a$],[$2a$],
  [Attempts $J$],[One],[$2(a+1)^2$],
  [Last moduli tested],[$p in Q$],[$p$ and $p q$, $p,q in Q$])

== An elementary supply estimate

For $n>=1$ and $2n<=2^k$, the number of primes up to $2n$ is at least $n/k$. Indeed, $binom(2n,n)>=2^n$. For every prime $p$, the exponent of $p$ in this coefficient is a sum of terms $floor(2n/p^j)-2 floor(n/p^j)$, each zero or one. Thus each prime power in the factorization is at most $2n$. Comparing the lower and upper estimates gives the claim.

In particular, $abs(P)>=2^(a^2-2)/a^2$ and $abs(Q)>=2^(64a^2-1)/(64a^2)$. Use $L<=2^(3a+3)$ and $2^(a^3)<=N<2^((a+1)^3)$. Substituting these bounds gives
$ N^3 L^(3a+1) < abs(Q) abs(P)^(3a) quad (a>=3), $
$ 2^a N^2 L^(2a+1) < abs(Q) abs(P)^(2a) quad (a>=4). $
Also $90R^s<=C$ in either schedule, so every call fits the oracle modulus. The last tests use the tag encoding. Only the greedy product $b$, rather than its product with the final test modulus, must fit inside $C/90$.

#checked[`PrimePool.supply`, `PrimeBudget.room`, `PrimeBudget.final`, `QuadraticBudget.room` and `QuadraticBudget.enough`.]

#pagebreak()
#tag[24   /   A deterministic reduction]
= Exact counts from quadratic queries

At cubic modulus the first inequality on page 24 gives $L F_I (b)<abs(Q)$ even when all $N$ outputs are active. One round of cleanup by rowwise minima is enough.

At quadratic modulus the second inequality and the certificate on page 23 give, for any nonempty active set,
$ abs(I_"next") <= (abs(I) N^2 L^(s+1))/(abs(Q) abs(P)^s) < abs(I)/2^a. $
Since $a J>= (a+1)^3$ for $a>=4$ and $N<2^((a+1)^3)$, no row remains unresolved after the stated $J$ attempts. Sum each row's three certified answers to obtain its original modular count.

== Number and shape of the queries

In one greedy stage all three target cases, all candidates up to $R$ and all three carries can run in parallel. In an attempt's last batch, enumerate the refinement modulus up to $V^2$, the two witness residues, ten tag sums, three carries and three targets. This includes unused coordinates. Every oracle invocation has exactly $N$ rows at the same modulus $N^2$. The total number of invocations is bounded by
$ J (9 s (R+1) + 90(V^2+1)^3) <= 2^(420 a^2)=N^(o(1)). $
There are $J(s+1)<=8 floor(log_2 N)$ sequential batches. For the cubic version use $V$ in place of $V^2$, $s=3a$ and $J=1$, giving at most $2^(210 a^2)$ calls.

#note([What the reduction assumes], [This is a deterministic reduction between counting tasks. It requires counts at every output and sums over active outputs between stages. The batch depth counts oracle rounds. If each oracle consumes several attention layers, that depth enters the final network cost too.],caution:true)

One may substitute the direct five-layer counter at modulus $N^2$. This supplies a genuine exact oracle, but it already uses square-root width. It does not turn the reduction into a subpolynomial network.

#checked[`Deterministic.transfer`, `RetryWire.algorithm_eq`, `QuadraticCalls.bound`, `QuadraticBridge.transfer` and `CountGap.instantiate`.]


#pagebreak()
#tag[25   /   Certified random trials]
= An exact answer or an explicit failure

The deterministic count test also offers a third choice. Instead of selecting $b$ by a long sequence of greedy steps, sample it directly from a pool of primes close enough in size to the quadratic alphabet. A trial at a row either reports a certified exact answer or marks the row unresolved.

Let $N>=16$, $M<=N^4$, $k=ceil(log_2 N)$ and $L=4k+2$. Use the prime sets
$ P=\{b " prime": b<=2 floor(N^2/180)\}, quad
   Q=\{p " prime": p<=2^20 k^4\}. $
Every $b$ fits the fixed alphabet $C=N^2$. The supply estimate on page 24 implies $abs(Q)>L$ and $abs(P) abs(Q)>=2 N^2 L^2$.

== Count how many primes can fail a row

Fix one row $i$ and one integer target $t$. Each false residual has at most $L$ prime divisors in $P$ and at most $L$ in $Q$. Even if the prime pools overlap, the number of ordered pairs $(b,p)$ that it can contaminate is at most $L^2$. At most $N^2$ witness pairs are involved. Hence
$ sum_(b in P) sum_(p in Q) (Y_i (b,p)-E_i) <= N^2 L^2. $
Each unresolved $b$ costs at least $abs(Q)$ such excess hits by the minimum test. A uniform $b$ therefore leaves this row and target unresolved with probability at most $1/2$.

#note([Zero incorrect reports], [Use $r$ independent draws, shared across rows. For each row and wrap, keep any certified result. If all three are present, add them. Otherwise return an explicit failure symbol. Every numeric answer is correct. The probability that any row is unresolved is at most $(3 N)/2^r$.])

Ask all $p$ and $p q$ tests at once. With $V=2^20 k^4$, the padded batch uses $90 r (V^2+1)^3$ calls. Even at $k=4$ this exceeds $10^52 r$, making the bound purely asymptotic. Taking $r=ceil(log_2 (6N))$ gives success probability at least one half. Independent repetition takes at most two batches in expectation.

#checked[`RandomBudget.schedule`, `RandomResidual.bound`, `CertifiedTrials.decode`, `CertifiedQuadratic.certified`, `CertifiedBatch.realize` and `CertifiedBatch.card`. The expected retry count is a paper corollary.]

#pagebreak()
#tag[26   /   An obstruction for congruence filters]
= Why stop at a quadratic alphabet?

There is an explicit obstruction to pushing the same rowwise minimum method arbitrarily far. Let $m>=1$, $N>=2m+1$ and $M>=4(m^2+3)$. Set $D=m^2+3$. Fill the list with the following values.

#gridtable((24%,43%,33%),
  [Part],[Symbols],[Number of rows],
  [Left],[$D+1+u$, $0<=u<m$],[$m$],
  [Right],[$M-D+1+m v$, $0<=v<m$],[$m$],
  [Anchors],[1],[$N-2m$])

Consider a row with value one. Any pair made up of anchors and left values gives a positive sum below $M$ after the target is added. A right value with a second anchor still gives a sum below $M$. Two right values give a sum strictly between $M$ and $2M$. The remaining case, one left and one right value, gives
$ S_(i j k)=M+3+u+m v. $
This is also strictly between $M$ and $2M$. There is no original match at the anchor under either policy.

== A full range of false residuals

The last display supplies every integer from $3$ through $m^2+2$ as a residual, using distinct indices. Therefore for every pair of positive moduli $b,p$,
$ Y_i (b,p) >= floor(m^2/(b p)) quad "at target " t=M. $
Every multiple of $b p$ suffices, even if $b,p$ share a factor. In particular, if $b p<=m^2$ for every tested pair, the minimum is always positive and a sound minimum certificate keeps rejecting the row.

#note([What this rules out], [Taking $m$ proportional to $N$ creates a quadratic threshold for this particular family of minimum filters. The argument leaves open techniques that recover an exact answer by combining nonzero counts, changing the encoding, or exploiting structure in the set of residuals.],caution:true)

#checked[`GridInput.gap`, `ResidueGrid.many`, `ResidueBarrier.barrier` and `ResidueBarrier.stuck`.]


#pagebreak()
#tag[27   /   Reproducibility]
= What to check first

The companion project has a modular Lean edition, a standalone file with the same proofs, a dependency audit and independent Python checks. Inspect the predicates before the proof bodies. In particular, an assumption called `implements` means that a smaller solver is being supplied.

#gridtable((34%,66%),
  [Question],[Where to look in the formalization],
  [Do the five passes use row indices?],[`FiveRank.enc` reads the symbol and multiplicity. `FiveWire.layer` takes a single encoder shared by all rows. Follow `CountStage.run` through all five matrices.],
  [What is being separated?],[`CountGap.separation` states the asymptotic comparison. `Anchored.bits` specifies what the lower bound allows the readout to see.],
  [Do the copies need space?],[`LengthBridge.compile` runs only three parallel branches. `AlphabetTransfer.feasible` specifies the model and stored alphabet.],
  [Are the smaller queries ordinary Match3?],[`CountOracle.implements`, `CubicTags.test` and `RandomBatch.realize` distinguish the input transformation, the oracle and the rowwise readout.],
  [Is the count certificate sound?],[Read `PrimeCertify.iff_exact` and `PrimeTrial.outcome`. `CertifiedQuadratic.certified` bounds the fraction of seed lists on which a row remains unresolved.])

== Finite checks

- The five-pass count simulator checked 1,310 inputs and 6,572 outputs. It evaluated 831,769 head channels using integer grid arithmetic and enclosures for output rounding. Seven negative controls detected missing ownership or multiplicity corrections.
- The dyadic tests included 60 end-to-end schedules totaling 1,620 rows, and small cases with exhaustive multipliers. The fixed quadratic expansion was tested with provably empty residue cases skipped. The full padded table was not materialized.
- The deterministic quadratic tests included 14 runs through the actual tagged oracle, with 867,018 oracle calls. The random-prime suite checked 126 runs, including 48 tagged runs. Small tests check the prime pools directly.

#caption[See `check_block_counts.py`, `check_hash.py`, `check_dyadic_trials.py`, `check_replication.py`, `check_quadratic.py` and `check_random_primes.py`. These tests check implementation choices. The all-input guarantees come from the proofs.]

#pagebreak()
#tag[28   /   Research boundary]
= The remaining mathematical question

#lead[Can a position-free family solve every worst-case instance with $m p H D=N^(o(1))$?]

The five-pass counter provides an explicit baseline. It works at both cubic and quartic modulus, with no extra tokens and no false positives. Its width still grows as the square root of the input length. The oracle reductions move the problem to smaller moduli while keeping the length fixed. They do not supply an inexpensive oracle by themselves.

== Three routes that would change the conclusion

+ *A small position-free solver at $M=N+1$.* With exact internal averages and output rounding, the length transfer would give all polynomial alphabets. Public row indices defeat the symmetry the proof uses.
+ *A small exact counter at $M=N^2$.* The deterministic reduction would supply subpolynomially many count queries for any $M<=N^4$. An architectural conclusion additionally requires implementing the controller and composing the calls within the model.
+ *A new way to summarize possible pairs.* The block barrier applies when workers explicitly cover all matching triples. The rank barrier applies when one fixed low-rank kernel handles the whole alphabet. A data-dependent scheme could use a representation that satisfies neither hypothesis.

== Relation to the original conjecture

Sanford, Hsu and Telgarsky's #link(sht+"#page=9")[Theorem 7] gives a one-layer limitation. Their #link(sht+"#page=23")[Conjecture 19] addresses more layers. The induction on replication, the restrictions on the hash decision tree and the five-pass upper bound concern different mathematical statements. The cubic and quartic results here do not prove or disprove a general multilayer impossibility theorem.

#note([A useful test for a proposed breakthrough], [Specify which symbols a row sees, how head coordinates are rounded, whether an additional token is introduced, and how width, precision, head count and attention depth scale. Then prove correctness for every sequence, including arbitrarily repeated values.])

#caption[Volume I gives the positional construction and a self-contained lower bound for quantized head outputs. This volume treats the same order-three predicate in the large-alphabet setting and separates the direct construction from each conditional transfer.]
