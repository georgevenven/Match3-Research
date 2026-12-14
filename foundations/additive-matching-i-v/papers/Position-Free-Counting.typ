#import "style.typ": *
#show: book.with("IV", "Position-free counting", "Position-free counting with a cube-root alphabet bound")
#set text(size: 13.1pt)
#set par(leading: .74em, spacing: 1.14em)
#let mr = "https://arxiv.org/pdf/1905.01748#page=8"
#let rank = math.op("rank")
#tag[Volume IV   /   Five attention layers]
#hero[Position-free counting with a \ cube-root alphabet bound]
#lead[Repeated values reduce the number of different processors. They also make the counting problem smaller. One network uses both effects.]

Let $N$ rows hold residues modulo $M$. At each row, count the ordered pairs that complete its value to zero. The same construction works if all three indices must be distinct. It needs no public positions or additional rows.

#note([Main theorem], [For every $N,M>=1$, five layers of ordinary softmax attention suffice with
$ W = O((M^(1/3)+log(N+M)) log^3(N+M)). $
Here $W$ is width times word length times head count times depth. The theorem allows arbitrary local maps and either of two specified rounding rules.])

== The switch that gives the exponent

Let $D$ be the number of distinct values. Give each row $B$ slots, up to a constant factor. Two passes determine $D$ and the rank of each value. All rows can then make the same choice.

#gridtable((24%,30%,46%),
  [Condition],[Last three passes],[Why the slots suffice],
  [$D<=B^2$],[Sorted blocks],[Each required block contains at most $B+2$ values.],
  [$M<=B D$],[Fourier sums],[$D$ ranks hold $B$ frequencies each. Equal tokens share a rank.],
)
Taking $B=ceil(M^(1/3))$ leaves no gap between these cases. When $M=O(N)$ this gives a cube-root bound in the input length, up to logarithms. At $M=N^3$ or $N^4$, the same bound in $N$ still needs a promise. Page 12 gives the precise scope.

#checked[Start with `CubeModel.unconditional`, `CubeModel.certified` and `CubeGap.exponent`.]

#pagebreak()
#tag[01   /   Statement]
= What the counter returns

Use residues $0<=x_i<M$. With $d=0$ permit reuse and with $d=1$ require $i,j,k$ to be pairwise distinct. Let $P_d(i,j,k)$ denote this rule. The output at every physical row is the integer
$ C_i^d = sum_(j,k) bold(1)[P_d(i,j,k)] bold(1)[x_i+x_j+x_k equiv 0 mod M]. $
Thresholding at zero solves the decision problem. The strict count is ordered. Dividing it by two counts unordered witnesses.

== Theorem 1  ·  A uniform network

Fix $N,M>=1$, $1<=B<=M$ and $d$. Let
$ ell = max(2, ceil(log_2(max(N+1,M)))), quad L=6 ell. $
There is a single position-free network with the following parameters, independent of the input and its number of distinct values.
$ H=192(L+1)+1, quad m=H(2(L+3)+3B+48), $
$ p=768L, quad W=5 m p H <= 10^10 (B+L)L^3. $
Its output is $C^d$ for every input satisfying
$ D<=B^2 quad "or" quad M<=B D. $
For both arithmetic rules on page 3 the same network works. All stored scalars in the trace of its attention layers belong to a single explicitly defined alphabet with at most $2^(384L+2)$ elements.

#note([All inputs], [Choose the least $B$ with $M<=B^3$. Then $B<=M$ and $B^3<=8M$. If $D>B^2$, multiplication by $B$ gives $M<=B^3<B D$. This proves the unconditional bound.])

The network uses arbitrary functions of the information at one row. The theorem does not bound the time or parameter count of those functions. The stated constants are for proof and reproducibility.

#checked[`CubeChain.covered`, `CubeChain.correct`, `CubeModel.root_bounds`, `CubeModel.budget` and `CubeModel.unconditional`.]

#pagebreak()
#tag[02   /   Arithmetic and architecture]
= What a layer can see

The initial embedding is a function of one symbol. At later layers the input to each row is a function of that row's previous attention output. A head has square real matrices $Q,K,V$ and scores $s_j = (Q u_i) dot (K u_j)$. For a scalar value column $v_j$ of $V u_j$ the following rules specify the returned coordinate. Write $R=2^L$, $S=R^192$ and $q(t)=floor(S t)/S$. Apply $q$ componentwise to complex numbers.

== Fixed-grid attention

Form $e_j=q(exp(s_j))$, $Z=sum_j e_j$ and return
$ H_s(v)=sum_j q(q(e_j/Z) v_j). $
The exponential is rounded before normalization. This is the unshifted rule. All the constructed scores are nonpositive. The proof uses exact sums of grid values, with the floor operation also on negative numbers.

== Output-rounded attention

Compute the exact real mean internally and return
$ H_s(v) = q((sum_j exp(s_j) v_j)/(sum_j exp(s_j))). $
This second convention allows unlimited precision inside the head. Both conventions expose finite information at the layer boundary.

== No auxiliary state

The outputs of the $H$ heads are summed. We give them disjoint columns so each surviving column has exactly one contributor. Three classes of data travel through these columns. They are the quantities being aggregated, the information needed to recover sums from means, and copies of any state used later.

#note([Local maps], [Any temporary record in the description stands for the composition of a decoder and the next encoder. The compiled model has only the attention outputs between these two functions.])

#checked[`PosFree.Model`, `FullHead.head`, `RealHead.head`, `PortMatrix.primitive`, `PortMatrix.raw_eq` and `PortCompiler.output`.]

#pagebreak()
#tag[03   /   Addressing]
= Ranks without positions

A row holding $a$ learns its multiplicity $n_a$, its rank $r(a)$ among the $D$ different values, and $D$ itself. The rank is zero based. Equal tokens receive the same state. For every rank from $0$ through $D-1$ there is at least one physical row.

== A read from an equality class

Integer labels $a,b$ admit the score
$ -192 L(a-b)^2 = (-192 L a^2,384 L a,-192 L) dot (1,b,b^2). $
In grid arithmetic the off-class exponential vanishes and the on-class exponential is one. In real arithmetic the off-class mass is tiny. For a nonempty class of known size $c$, multiplying the returned mean by $c$ and rounding recovers the sum of integer payloads between $0$ and $R$. The error is below $1/4$ in both conventions. When the payload is constant within the class, rounding the mean suffices.

== First pass

Use $L$ heads for the binary prefixes. At bit $u$ the label is $floor(x/2^(u+1))$. The payload indicates the next bit in one of two columns. Starting with $N$ rows at the empty prefix, multiply each returned mean by the current prefix count and round. Descending locally gives $n_x$. Another head copies the token.

== Second pass

Repeat the raw counts and include a parallel histogram weighted by $floor((N+1)/n_x)$. For a cell containing the set $U$ of different symbols, the recovered integer sum is
$ Y=(N+1) abs(U)-sum_(a in U)((N+1) mod n_a). $
The remainder sum is at most $N$, so $ceil(Y/(N+1))=abs(U)$. The root yields $D$. Sum all counts of smaller sibling digits along the path to obtain $r(x)$. Each smaller symbol contributes once.

#checked[`MeanOps.recover`, `MeanOps.copy_eq`, `RankInit.correct`, `RankInit.onto` and `PortGather.init`.]

#pagebreak()
#tag[04   /   Small support]
= Three passes on sorted blocks

Suppose $D<=B^2$. The ordered values can be partitioned locally by their ranks. Set $G=floor(sqrt(D))$ and $b=ceil(D/G)$. Form $G$ blocks of capacity $b$, with the last possibly shorter. Then $G<=B$ and $b<=G+2<=B+2$.

== Third pass  ·  Find the candidate blocks

Broadcast the largest value and the population of each block. For a desired sum $t in \{0,M,2M\}$, follow a diagonal of block triples
$ (a+s,b'+s,c+s), quad min(a,b',c)=0. $
Keep only the first triple whose endpoint sum is at least $t$. Earlier triples are too small. In every later triple even the least value in each block exceeds the earlier endpoint in that coordinate.

Put the zero coordinate in one of three places. The other two indices give $G^2<=D$ assignments, one per available rank, with nine combinations of zero position and $t$. A fixed tie rule for the first zero, the assigned rank and the sum together identify one owner for each valid ordered triple.

== Fourth and fifth passes  ·  Count and return

Fetch the chosen blocks in parallel. At target value $a$ the weight of a valid ordered pair of values $(b',c)$ is $n_(b') n_c$ with reuse. In the strict case it is
$ (n_(b')-bold(1)[b'=a])_+ (n_c-bold(1)[c=a]-bold(1)[c=b'])_+. $
If an owner has $m_0$ physical copies, each sends its local count times $floor(T/m_0)$, where $T=N^3+1$. Route these numbers to the target block. Their sum loses at most $N dot N^2 < T$ relative to the true count times $T$. Ceiling division recovers the count.

The full block algorithm is in Volume II. Here all slot columns from index $B+2$ onward are identical when used for the first two block passes. One representative retains the whole suffix. The return reads only the target offset. The smaller matrices thus need just $B+3$ slots.

#checked[`SmallBank.sizes`, `TrimWire.exact`, `SmallCount.after_rank` and `PortSparse.correct`. See also #link(mr)[MapReduce Meets Fine-Grained Complexity] for sorted block partitioning.]

#pagebreak()
#tag[05   /   Large support]
= A reference shared by all copies

Suppose now that $M<=B D$. Each different value can serve as a processor for a group of frequencies. Two problems arise. A softmax head returns a normalized mean, and several rows can represent the very same frequency. We first address the normalization.

== Third pass  ·  Center the input

The query for rank zero returns the minimum $a$ of the input. This query always has a match. An equality head also copies the row's state. Put $z_j=x_j-a mod M$ and set
$ A_j=bold(1)[x_j=a]/n_a, quad sum_j A_j = 1. $
Every row with $A_j>0$ now has $z_j=0$. The same holds if the sources are doubled or replaced by ranks.

== A data row can supply the reference

Design the Fourier logits $s_j$ to be nonpositive and exactly zero at source zero. Before rounding, the reference column is
$ H_s(A)= (sum_j exp(s_j) A_j)/(sum_j exp(s_j)) = 1/Z. $
At the same head, another column with payload $v$ returns $H_s(v)$. Their ratio gives the unnormalized sum $sum_j exp(s_j)v_j$. All copies of the minimum continue to contribute their full payloads.

#flow(([Reference column],[One unit across copies]),([Value columns],[All sources contribute]),([Local ratio],[Recover each sum]))

In finite precision the reference payload is $q(A_j)$. Its weighted mass stays close to one even if the minimum has many copies. The error estimate on page 7 handles both rounding rules.

#note([Why center], [If the minimum were left at a nonzero source, its score could vary with the query. Subtracting it makes the anchor independent of the query. The final targets compensate for this subtraction.])

#checked[`RankCenter.correct`, `RankCenter.reference`, `RankJobs.zero` and `AnchorRaw.flag`.]
#pagebreak()
#tag[06   /   A Fourier sum from softmax]
= Why the reference is stable

Let $chi_u(z)=exp(2 pi #ci u z/M)$. We recall the approximation in Volume I and give the error of the new reference. For $0<=u,z<M$ use
$ T(u,z)=sum_(t=0)^(L-1) "bit"_t(u) ((2^t z) mod M), quad theta=T/(4L M). $
Then $T equiv u z mod M$ and $0<=theta<=1/4$. Put $w=8 pi #ci L$, $v=exp(-theta)$. The identity $v^(-w)=chi_u(z)$ permits approximation by a polynomial. Expand the first $48L+1$ terms of the binomial series in $1-v$ into powers of $v$. Denote the resulting coefficients by $alpha_h$. The uniform error is at most $R^(-10)$ and $sum_h abs(alpha_h)<=2 R^128$.

== What each head computes

Use slope $q(-h/(4 L M))$ times each query bit and integer keys $(2^t z_j) mod M$. These dot products give logits $s_j<=0$. With $E_j$ the exponential actually used, $abs(E_j-exp(-h theta_j))<=R^3/S$. The reference ensures $1<=Z=sum_j E_j<=R$.

#gridtable((58%,42%),
  [Quantity compared],[Absolute error at most],
  [$Z H_s(v)$ against $sum_j E_j v_j$],[$R^6/S$],
  [$Z H_s(v)$ against $sum_j exp(-h theta_j)v_j$],[$R^8/S$],
  [$Z H_s(q(A))$ against $1$],[$R^8/S$],
  [Rounded ratio against the ideal complex sum],[$R^(-170)$],
)

In the first two rows $v_j$ is a real signal coordinate. To obtain the fourth, take the ratio separately on the real and imaginary parts. The rescaled denominator is at least $1-R^8/S$. Combining these estimates with the coefficient bound, including coefficient and final rounding, gives the following error for any signal of magnitude at most $V<=4R^2$.
$ abs(hat(F)(u) - sum_j chi_u(z_j) v_j) <= 2/R^24 + N V/R^10. $

#checked[`PhaseKernel.kernel_error`, `PhaseKernel.weight_budget`, `AnchorRaw.scaled`, `AnchorRaw.signal`, `AnchorHead.error` and `AnchorBank.error`.]

#pagebreak()
#tag[07   /   Frequency storage]
= One base query, many offsets

Each rank $p$ is responsible for the frequencies $p+c D$ for $0<=c<B$. Each frequency below $M$ occurs at exactly one logical rank and offset. Every physical copy at that rank performs the same calculation. Write $p_j=r(x_j)$ and $n_j=n_(x_j)$.

== Fourth pass  ·  Forward transform

For the main job take $z_j=x_j-a$ modulo $M$. A row at rank $p$ uses the same query $p$ for all $B$ channels. For channel $c$ the payload at row $j$ is $q(chi_(c D)(z_j))$. The ideal result is
$ F_(p+c D) = sum_j chi_p(z_j) chi_(c D)(z_j)
             = sum_j chi_(p+c D)(z_j). $
The phase on the value side saves an entire factor of $B$ in head count. The same real attention probabilities multiply all of these columns.

== Fifth pass  ·  Synthesis

Let $g(y)=y^2$ for the main job and $g(y)=y$ for the corrections on page 9. Physical row $j$ sends column $c$ with value
$ V_(j c)=q((bold(1)[p_j+c D<M] g(hat(F)_(p_j+c D)))/n_j). $
Use keys from $p_j$ and query $u$. Call the measured transform $hat(Y)_c(u)$. Return the nearest natural number to the real part of
$ q(1/M sum_(c=0)^(B-1) q(chi_u(c D)) hat(Y)_c(u)). $

In exact arithmetic, summing over the $n_j$ copies cancels the divisor. Then $chi_u(c D) chi_u(p_j)=chi_u(p_j+c D)$ gives
$ 1/M sum_(f=0)^(M-1) chi_u(f) g(F_f). $
The two phases enter at different places. The first multiplies the values on the way to the spectrum. The second is applied after the return to the querying row.

#checked[`RankPacking.pack`, `RankPacking.split`, `RankPacking.read`, `RankFourier.signal`, `RankFourier.send` and `RankReadout.finish`.]

#pagebreak()
#tag[08   /   Integer recovery]
= Three jobs suffice

The same two transforms run in parallel for all three jobs. The shift $a$ always denotes the minimum. Each job uses sources that vanish on the copies of this minimum. All arithmetic in the first two data columns is modulo $M$.

#gridtable((14%,24%,23%,13%,26%),
  [Job],[Source $z_j$],[Query $u$],[$g(y)$],[Counts],
  [$C$],[$x_j-a$],[$x_i+2a$],[$y^2$],[$x_i+x_j+x_k=0$],
  [$U$],[$x_j-a$],[$2x_i+a$],[$y$],[$2x_i+x_j=0$],
  [$V$],[$2(x_j-a)$],[$x_i+2a$],[$y$],[$x_i+2x_j=0$],
)
Indeed $M^(-1)sum_f chi_f(t)$ is one at zero and zero elsewhere. Expanding the powers in the previous display therefore gives the indicated counts. If $E_i=bold(1)[3x_i equiv 0 mod M]$, inclusion-exclusion gives
$ C_i^0=C_i, quad C_i^1=C_i-2 U_i-V_i+2 E_i. $
Each pairwise equality contributes one subtraction. All three intersections of two equalities give the same self-triple, which must then be counted back twice. Equal values at different positions remain available.

== A margin for every rounded job

The forward estimate on page 7 with $V=2$ and the rounded input phases give error at most $R^(-7)$. Since $abs(F_f)<=N<=R$, squaring, dividing by the multiplicity and truncating leave at most $R^(-5)$ error per sent value. The sent magnitudes are at most $4 R^2$. The backward transform is within $2/R^4$ of its ideal channel sum, which has magnitude at most $R^3$. The final phase multiplication raises the channel error to at most $5/R^4$. After division and rounding to the grid, the total is bounded by
$ 1/R^10 + (5B)/(M R^4) < 1/2. $
Round the jobs separately before applying the integer correction.

#checked[`RankMargins.final`, `RankFourier.forward_error`, `RankFourier.payload`, `RankReadout.close`, `RankJobs.correct` and `RankStack.counting`.]

#pagebreak()
#tag[09   /   One fixed architecture]
= How the two branches fit

Reserve $192(L+1)$ ordinary heads and one control head. Give each head $L+3$ query coordinates, $L+3$ key coordinates and $3B+48$ payload coordinates. Put all these groups in the same row vector. The square matrices copy coordinates or set them to zero. The query and key projections land in matching coordinates. The value projection lands in the head's own output group.

#gridtable((29%,28%,43%),
 [Part],[Heads used],[Payload columns per head],
 [Binary prefixes],[$L+1$],[$3 dot 2+39=45$],
 [Block branch],[At most 33],[$3(B+3)+39$],
 [Centering],[2],[5],
 [Three Fourier jobs],[$3(48L+2)$],[$2B+6$],
 [Control],[1],[One repeated bit],
)
Unused heads and columns are zero. In each of the last three passes, all rows encode the same bit for the branch in use. A uniform head copies the bit. Rounding its output to the nearest natural number tells the local map which decoder applies.

== Checking the word budget

The row encoder supplies grid queries and integer keys of magnitude at most $R^10$. Values are on the grid with magnitude at most $4R^2$. An invalid port is replaced by zeros. The bounds on reachable states show this leaves the required computations unchanged. Every partial score lies on the grid within $(L+3)R^20 <= R^22$. Every stored scalar belongs to
$ {z/S : z in ZZ, abs(z)<=2^(384 L)}. $
The grid probability division uses numerator at most $S^2$. The reference division multiplies a tick value bounded by $R^384$ by $S$. These fit in $768L$ signed bits. The trace certificate covers stored quantities. These temporary division estimates are arithmetic on paper. The model assigns no bit limit to computation inside arbitrary local maps.

#checked[`PortStage.branch`, `PortStage.left`, `PortStage.right`, `PortMatrix.score_eq`, `PortCompiler.dimensions`, `PortAlphabet.partial_dot` and `PortTrace.fits`.]

#pagebreak()
#tag[10   /   Worked example]
= One changed token switches the method

Fix six tokens modulo six, $B=2$. Both inputs fit the same five-layer model. In each case it receives a single symbol per row.

== Four different values

For $x=(1,1,1,2,3,4)$, the rank vector is $(0,0,0,1,2,3)$. Here $D=4=B^2$. The two blocks are $(1,2)$ and $(3,4)$. The first row has eight ordered completions. The two occurrences of the target index among those pairs leave six after exclusion.

== Five different values

Change one occurrence of $1$ to $5$ and order the rows for display. Now $x=(1,1,2,3,4,5)$, so $D=5$. The first rank holds frequencies $0$ and $5$. The other four ranks hold frequencies $1$ through $4$ in their first channels. Their second channels are padding. Both copies of $1$ use reference weight $1/2$ and send half the spectral payload in each live channel.

#gridtable((19%,15%,14%,14%,14%,24%),
  [Target],[$C$],[$U$],[$V$],[$E$],[Strict count],
  [$1$ twice],[6],[1],[0],[0],[4],
  [$2$],[6],[1],[2],[1],[4],
  [$3$],[6],[0],[0],[0],[6],
  [$4$],[7],[1],[3],[1],[4],
  [$5$],[4],[1],[0],[0],[2],
)
For target $4$, the self-triple satisfies $3 dot 4 equiv 0 mod 6$. The correction gives $7-2 dot 1-3+2=4$. Deleting every copy of a repeated value would lose valid completions at the first two rows.

#note([Finite checks], [The independent oracle agreed on 368 inputs and 1,797 rows under both policies. The block branch ran on 358 inputs, the grid Fourier branch on ten. On $(7,6,4,1,1,2)$ modulo eight, deleting either the division by the copy count or the return phase changed the answer.])

#checked[`check_cube.py` uses integer ticks and certified Arb floors in the Fourier branch. The tests complement the proof over all lengths and both arithmetic rules.]

#pagebreak()
#tag[11   /   Scope and limitations]
= Alphabet size and input length

The cube root in Theorem 1 applies to $M$. Its translation into a length bound depends on the alphabet. The general five-layer construction of Volume II is still available when its bound is smaller.

#gridtable((28%,30%,42%),
  [Alphabet],[This schedule],[Best general bound here],
  [$M=2N$],[$tilde(O)(N^(1/3))$],[$tilde(O)(N^(1/3))$],
  [$M=N^(3/2)$, rounded],[$tilde(O)(N^(1/2))$],[$tilde(O)(N^(1/2))$],
  [$M=N^2$],[$tilde(O)(N^(2/3))$],[$tilde(O)(N^(1/2))$],
  [$M=N^3$],[$tilde(O)(N)$],[$tilde(O)(N^(1/2))$],
  [$M=N^4$],[$tilde(O)(N^(4/3))$],[$tilde(O)(N^(1/2))$],
)
Here $tilde(O)$ suppresses powers of logarithms. More precisely, for any $delta>0$, for all large $N$ and $1<=M<=N^4$, the explicit budget satisfies $8192 W < M^(1/3) N^delta$. In particular when $N<M<=N^2$ it eventually beats the one-layer bound $H m p>=N/8192$ for exact softmax with individually and monotonically quantized head coordinates. See Volume I for the lower-bound model.

== What remains at large moduli

Choose $B=ceil(N^(1/3))$. The small branch works for $D<=B^2$ even for cubic or quartic alphabets. Volume III gives different promises based on digits or selected sums. For unstructured inputs with $D$ close to $N$, the full spectrum of $N^3$ or $N^4$ frequencies is much too large for $B$ slots per rank.

#note([Conjecture 19], [The exponent $1/3$ is positive. This result leaves room for a smaller universal lower-bound exponent in #link(sht+"#page=28")[Sanford, Hsu and Telgarsky, Appendix C.5]. The proof uses the explicit finite-precision conventions on page 3.],caution:true)

#checked[`CubeGap.exponent`, `CubeGap.separation`, `CountGap.threshold`, `CubeModel.small_support` and `CountSafe.quartic`.]
