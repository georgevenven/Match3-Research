#import "style.typ": *
#show: book.with("I", "Two attention layers", "Higher-order additive matching in two attention layers")

#tag[Volume I   /   The positional construction]
#hero[Higher-order additive matching \ in two attention layers]
#lead[How a pairwise softmax network can count witnesses of any prescribed order, even when every index must be different.]

For each element of a list, ask whether it belongs to a combination of $k$ elements whose sum is zero. How many rounds of communication between rows are needed? The central observation is that the rows can temporarily represent *frequencies* instead of input elements. All combinations can then be counted without listing them.

#note([Main result], [Let $G$ be a finite abelian group of order $M$, with $N>=2$ input rows and $C=ceil(M/N)$. For every prescribed $k>=1$, two bidirectional attention layers with public positions recover every count exactly. The resource product $m p H D$ is $O(C^2 k^3 log^3 (M+N))$. This holds for ordered witnesses with reuse and for unordered witnesses with distinct indices.])

#flow(([Layer 1],[Measure power sums]), ([Local arithmetic],[Combine witnesses]), ([Layer 2],[Return all counts]))

For $N<M<=2N$, the cost is polylogarithmic even when $k$ grows like $log N$. In a model with exact softmax arithmetic and monotone rounding of individual head coordinates, for $3<=k<=ceil(log_2 (2N))$ one layer needs $Omega(N/(k-1))$ resources over cyclic groups in this range. We give the precise hypotheses and a self-contained proof.

== What the result buys

The network uses ordinary real dot products, exponentials, normalization and row-local maps. It never adds a row. The number of attention layers stays two because the order-dependent arithmetic is local. Width, word length and head count grow with the requested order. The construction is specified by hand. Its existence alone makes no prediction about whether training will discover it.

#note([Scope], [The frequency assignment uses the public row index. It leaves open the strict position-free, subpolynomial question, especially at $M=N^3$ and $M=N^4$. Volume II treats those cases directly.],caution:true)

#caption[*Reading guide*   Pages 2-5 define the counts and derive the identities. Pages 6-11 implement them with softmax. Pages 12-14 establish the lower bound. The final pages address scope, references and verification.]

#checked[Start with `FiniteGroups.abelian`, `FiniteGroups.Good` and `AnchoredGap.separation`. The accompanying Lean project includes the definitions, proof terms and audit log.]

#pagebreak()
#tag[01   /   The problem]
= Counting positions, including duplicates

Let $x_0,dots,x_(N-1) in G$. Set $d=k-1$. An output at row $i$ asks for witnesses to
$ x_i + x_(j_1) + dots + x_(j_d) = 0. $
Two interpretations deserve separate treatment.

#gridtable((27%,48%,25%),
  [Convention],[What counts as a witness],[Range of count],
  [*Reuse*],[An ordered $d$-tuple. It may use $i$ and may use an index repeatedly.],[$0$ to $N^d$],
  [*Distinct*],[A subset of $d$ indices excluding $i$. Any remaining row with value $x_i$ is eligible.],[$0$ to $binom(N-1,d)$])

The Boolean output is the test that the count is positive. When $k>N$, the distinct count is zero. At $k=1$ there is a single empty witness precisely when $x_i=0$. Ordering distinct witnesses instead multiplies their count by $d!$.

== A small example with a real ambiguity

In $ZZ slash 5 ZZ$, take $x=(1,1,2,2,3)$ and target $i=0$. The two witness values must add to $4$ modulo $5$. Each pair of positions below is shown in zero-based notation.

#gridtable((26%,46%,28%),
  [Rule], [Eligible pairs for the target], [Answer],
  [Reuse],[$(0,4),(1,4),(4,0),(4,1)$ and all four pairs from $\{2,3\}^2$],[8 ordered pairs],
  [Distinct],[$(1,4)$ and $(2,3)$],[2 subsets],
  [Delete all ones],[$(2,3)$ only],[1 subset, incorrect])

The other copy of $1$ at position $1$ is essential. The deletion formula on page 5 removes exactly one factor, even when many factors are numerically identical. For the full list the distinct counts are $(2,2,2,2,1)$.

#note([Relation to Match3], [The #link(sht+"#page=3")[original definition, equation (2)], allows reuse and requests a Boolean output at every row. Throughout this volume, a count supplies that decision by thresholding.])

#checked[`SharedRepeat.tuples` and `DistinctIdentity.count` define the outputs. `TripleEquiv.ordered` and `TripleEquiv.distinct` translate the order-three predicates.]

#pagebreak()
#tag[02   /   Computational model]
= What counts as one layer

Each row may apply the same arbitrary local function to its stored numbers. Initially these include a public position $i$ and a code for $x_i$. The functions, word sizes and matrices may depend on $N,G,k$ and the witness convention. They are fixed before seeing the input. The only interaction between different rows occurs in attention.

For a query row $i$, set $s_j = chevron.l Q X_i, K X_j chevron.r$ and let $v_j$ be one coordinate of $V X_j$. For an integer $L>=2$ put $R=2^L$, $S=R^192$ and define $qop(x)=floor(S x)/S$. The same notation on complex arguments means flooring each real coordinate separately. We prove both of the following head semantics.

#note([Boundary rounding], [The head uses real exponentials and a real normalized weighted sum, then rounds each scalar output independently.
$ qop((sum_j exp(s_j) v_j)/(sum_j exp(s_j))) $])

#note([Internal grid], [Each exponential, probability and weighted term is rounded. Write $e_j=qop(exp(s_j))$ and $Z=sum_j e_j$. Return
$ sum_j qop(qop(e_j/Z) v_j). $
All constructed denominators are positive. There is no shift of the logits before the first rounding.])

Several heads may run in parallel. Their contributions are added in disjoint output coordinates. Thus a local map can read each head separately. Every complex value is a pair of real channels. The construction uses no complex score or negative attention probability.

== Resources

Write $m$ for the largest of the relevant feature, inner and output widths, $H$ for the maximum head count, $p$ for a word budget, and $D$ for the number of attention layers. Zero padding gives common dimensions. As in #link(sht+"#page=5")[Sanford, Hsu and Telgarsky, Section 2.1], we track $m p H D$. This product does not measure total operations, local circuit size, training cost or wall-clock speed.

#checked[`GenericHead.head`, `RealHead.head`, `FullHead.head` and `SharedMatrix.layer` specify the arithmetic and linear projections.]
#pagebreak()
#tag[03   /   The algebra]
= A sum over frequencies counts tuples

An additive character of $G$ is a function $chi:G -> CC$ with $abs(chi(x))=1$ and $chi(x+y)=chi(x)chi(y)$. Enumerate the $M$ characters by $r$. Orthogonality gives the zero test
$ 1/M sum_r chi_r(y) = bold(1)[y=0]. $
For $y!=0$, multiplying the entire sum by a character value different from one permutes the terms and forces the sum to vanish. At zero each term is one. For a cyclic group the characters are $chi_r(x)=exp(2 pi ci r x/M)$.

== Ordered tuples with reuse

For each frequency, form $F_r=sum_j chi_r(x_j)$. In the expansion of $F_r^d$, every ordered tuple of indices contributes one product. An index may appear several times. Multiplying by the character of the target and summing gives
$ A_i = 1/M sum_r chi_r(x_i) F_r^d
      = sum_(j_1,dots,j_d) bold(1)[x_i + sum_(a=1)^d x_(j_a)=0]. $

This explains the two directions of communication. First, send the input information to frequency rows. Next, send frequency information back to the targets. Raising a number to a power in between needs no exchange between rows.

At order three this is ordinary cyclic convolution of the input histogram with itself, read at $-x_i$. For example, the histogram on page 2 has masses $(0,2,2,1,0)$. At residue $4$, the contributions are $2 dot 1+2 dot 2+1 dot 2=8$.

== Where the frequencies fit

Take $C=ceil(M/N)$. A row with position $j$ owns slots $j+c N$ for $0<=c<C$. Positions beyond the end of the frequency list supply a zero value in the return pass. The division is always by $M$.

#gridtable((25%,15%,15%,15%,15%,15%),
  [Example $M=8$],[Row 0],[Row 1],[Row 2],[Row 3],[Row 4],
  [Slot $c=0$],[$r=0$],[$r=1$],[$r=2$],[$r=3$],[$r=4$],
  [Slot $c=1$],[$r=5$],[$r=6$],[$r=7$],[zero],[zero])
#caption[Two identical input symbols still occupy different positions. An index-free network cannot assign those two rows different jobs from their values alone.]

#checked[`SharedRepeat.tuple_identity`, `CharacterChart.dual`, `KIdentity.exact_count` and `Packing.sum_zmod_packed`.]
#pagebreak()
#tag[04   /   Distinct witnesses]
= How to exclude just the target

Fix $r$ and put $z_j=chi_r(x_j)$. Introduce a formal variable $u$ and write
$ product_j (1+u z_j) = sum_(a=0)^N e_a u^a. $
Each factor can contribute its index at most once. Hence $e_a$ counts products over subsets, with equal symbols retaining separate factors. Set $e_a=0$ for $a>N$.

== Compute the coefficients from power sums

Let $P_t(r)=sum_j z_j^t$. The Newton identities give
$ e_0=1, quad e_a=1/a sum_(t=1)^a (-1)^(t-1) e_(a-t) P_t(r). $
One proof counts each size-$a$ subset $a$ times by marking an element $j$. Its remaining product belongs to the polynomial with factor $j$ deleted. If $e_b^(-j)$ denotes the coefficient after deletion, $e_b^(-j)=e_b-z_j e_(b-1)^(-j)$. Substitution into $a e_a=sum_j z_j e_(a-1)^(-j)$ and expansion give the recurrence.

== Delete one occurrence

Use that same recursion at the target $i$ and expand through degree zero. The factor $z_i$ for the target sits outside the deletion.
$ z_i e_d^(-i)= sum_(t=0)^d (-1)^t z_i^(t+1) e_(d-t). $
Averaging over the characters turns every subset product into a zero-sum indicator.
#note([Distinct count], [
$ D_i = 1/M sum_r sum_(t=0)^d (-1)^t chi_r(x_i)^(t+1) e_(d-t)(r). $
The chosen subset is disjoint from $i$, even if another symbol has the same group value.])

For triples, $e_2=(P_1^2-P_2)/2$ and the target contribution is $z_i e_2-z_i^2 e_1+z_i^3$. Computing $P_1$ alone loses the diagonal correction. The next pages show how the same heads obtain every $P_t$.

#checked[`Elementary.remove`, `Elementary.double`, `Newton` and `DistinctIdentity.exclusion`. The proof is valid also for $d=0$ and $d>=N$.]

#pagebreak()
#tag[05   /   From characters to dot products]
= A short integer representation

The algebra uses complex phases, while the scores available to the network are real dot products. The first step is to express the exponent of each character using a short dot product with a provable range. Set
$ B=max(2,ceil(log_2(max(M,N+3)))), quad L=k B, quad R=2^L. $
We seek binary features $a_l(x)$ and integer features $b_l(r) in [0,P)$, over at most $2B$ coordinates, such that
$ T(r,x)=sum_l a_l(x)b_l(r) <= B P, quad chi_r(x)=exp(2 pi ci T(r,x)/P). $

== Modular addition

Use the $B$ binary digits of $x$ for $a_l$. Set $P=M$ and $b_l(r)=(2^l r) mod M$. Then $T equiv r x mod M$, with every summand smaller than $M$. Reducing each key separately keeps the range small even when $r x$ is large.

#note([Example], [Take $M=13$, $x=11$ and $r=8$. The nonzero bits of $x$ have weights 1, 2 and 8. Their key residues are 8, 3 and 12, so $T=23$. Both $23$ and $8 dot 11=88$ have residue 10. The phases agree.])

== Bitwise XOR

Represent the group by $b$ bits, so $M=2^b$. For $P=2$, take $a_l(x)=x_l$ and $b_l(r)=r_l$. The integer $T$ counts overlapping ones, so $chi_r(x)=(-1)^T$. If $x!=0$, flipping one frequency bit under a set bit of $x$ pairs every term with its negative. This proves the required cancellation directly.

== Any finite abelian group

Choose a maximal set $E$ whose subset sums are all distinct. There are $2^(abs(E))$ such sums, hence $abs(E)<=log_2 M$. Adding any new $x$ produces a collision. Cancelling terms expresses $x$ as a sum of elements of $E$ with coefficients in $brace.l -1,0,1 brace.r$.

Give each element two coordinates, one per sign. At most one sign is active. The key for a signed element $a$ is the integer exponent of $chi_r(a)$ among the $M$th roots of unity, since $M a=0$. Thus $P=M$ works. This existence argument allows a fixed local encoding table. It does not require a decomposition algorithm for the group.

#checked[`CyclicChart.chart`, `Walsh.system`, `ShortBasis.exists_basis`, `CharacterRoot.represent` and `CharacterChart.abelian`.]
#pagebreak()
#tag[06   /   Real exponential features]
= One set of scores for all powers

For $0<=T<=B P$, let $s=T/(4 B P)$, so $s in [0,1/4]$. For any $1<=t<=k$, define $w=8 pi ci t B$. The desired phase is $exp(w s)$. We will approximate it by a combination of $exp(-h s)$ for $h=0,dots,K$, where $K=48L$. Only the coefficients depend on $t$.

== A finite expansion with a controlled remainder

Put $c_0=1$ and $c_(a+1)=c_a (w+a)/(a+1)$. Define
$ F(s)=sum_(a=0)^K c_a (1-exp(-s))^a. $
Differentiating makes every term except the last cancel.
$ dif/(dif s) (exp(-w s) F(s))
   = -exp(-w s)(K+w)c_K (1-exp(-s))^K. $
For $A=32L$ we have $abs(w)<=A$ and $abs(c_a)<=binom(A+a,a)<=2^(A+a)$. At zero the product is one. Since $w$ is imaginary and $1-exp(-s)<=s$, the derivative bound over the interval gives
$ abs(F(s)-exp(w s)) <= (K+A) 2^(A+K) 4^(-K-1)
    =20L dot 2^(-16L) <= R^(-10). $

The cancellation is useful here because a large imaginary $w$ makes a direct Taylor estimate expensive. The recurrence replaces $(a+1)c_(a+1)$ by $(a+w)c_a$. In the derivative of $F$, the terms of degree below $K$ therefore equal $w$ times the corresponding terms of $F$.

== Changing basis matters for precision

Expand each power of $1-exp(-s)$ by the binomial theorem. The coefficient of $exp(-h s)$ is $alpha_(t,h)=(-1)^h sum_(a=h)^K binom(a,h)c_a$. Summing absolute values costs a factor $2^a$ per term.
$ sum_(h=0)^K abs(alpha_(t,h)) <= 2^(A+2K+1) = 2 R^128. $

#note([Shared heads], [All $k$ powers use the same $K+1$ real kernels. Their signed complex coefficients enter only the local arithmetic or the values. The large coefficient bound explains the conservative precision.])

#checked[`PhaseBounds.poly_expansion`, `PhaseApprox.approximation`, `SharedPhase.weights`, `SharedPhase.error` and `SharedPhase.grid_error`.]
#pagebreak()
#tag[07   /   Softmax normalization]
= Recovering a sum from a mean

A softmax head divides by the sum of its exponential weights. The Fourier computation instead needs $sum_j exp(-h s_j) v_j$. We make the missing denominator recoverable through one more value channel.

== A reference set already present in the sequence

Split the rows by public position into two parts of sizes $floor(N/2)$ and $ceil(N/2)$. First use one part as active and the other as a reference of size $b$. Then exchange their roles. Each reference has at least $N/3$ elements. All $N$ rows participate in every head.

#gridtable((26%,25%,30%,19%),
  [Source], [Logit], [Two value channels], [Reference],
  [Active],[$-h s_j$],[$("Re" v_j,"Im" v_j)$],[$0$],
  [Reference],[$0$],[$(0,0)$],[$1$])
Let $Z=b+sum_("active" j) exp(-h s_j)$. Ignoring rounding for the moment, the complex output $u$ and the flag $a$ obey
$ u=1/Z sum_("active" j) exp(-h s_j) v_j, quad a=b/Z, quad 1/3<=a<=1. $
Hence $b u/a$ is the required active sum. Adding the two recovered sums gives a full unnormalized moment. Every flag is bounded away from zero, even when almost all active weights are tiny.

== Ordinary projections suffice

Set reference key features to zero in the local embedding. For an active pair the dot product of the features from page 6, with one side scaled by $qop(-h/(4B P))$, yields the implemented score. The head's three output coordinates belong to it alone. The second layer exchanges the roles of input and frequency features.

A separate copy head uses $-192 L(i-j)^2$, a dot product in three coordinates using $1,i,i^2$ and $1,j,j^2$. Its correct-row weight dominates. In grid mode the off-diagonal exponentials floor to zero, so the index and input code are exact. In boundary mode the total off-diagonal mass is at most $N exp(-192L)$. Multiplying by the largest code $R$ and adding one tick still gives an error below $1/2$. Round to the nearest integer. This carries the target forward without a residual connection.

#checked[`SoftmaxSums.split_softmax_recovery`, `GenericHead.error`, `SharedMatrix.route_eq`, `SharedRows.copy_eq` and `Balanced.halves`.]

#pagebreak()
#tag[08   /   A reusable transform]
= Precision through the first layer

Fix a query. For source $j$ use a valid integer dot product $T_j$, $s_j=T_j/(4 B P)$ and a complex payload $v_j$. Let $U_h$ be the recovered moment formed by the two heads on page 8. Write $eta=R^(-192)$. The estimates below hold for both rounding rules.

== Error in a single moment

The score error is at most $T_j eta<=R^2 eta$. On nonpositive scores, the derivative of the exponential is at most one. Including the grid floor gives exponential error at most $R^3 eta$. Each active and reference denominator is at least one before normalization. For $abs(v_j)<=4R^2$, elementary subtraction gives the following conservative bounds per real coordinate.

#gridtable((46%,18%,36%),
  [Quantity],[Error bound],[Reason],
  [Partition sum],[$R^4 eta$],[At most $R$ active terms],
  [One normalized probability],[$R^5 eta$],[Subtract the ratios],
  [Reference flag],[$R^6 eta$],[Sum reference probabilities],
  [Active weighted coordinate],[$R^10 eta$],[Include the product floors],
  [Recovered active sum],[$R^13 eta$],[Use $a>=1/3$ and $hat(a)>=1/6$])

For the last step, put $Y=b u/a$. The division error before its final floor is bounded by $6(b abs(hat(u)-u)+abs(Y)abs(hat(a)-a))$. Combining two halves and the two real coordinates gives
$ abs(U_h-sum_j exp(-h s_j) v_j)<=R^(-170). $

#note([Transform lemma], [For $abs(v_j)<=1$ and $1<=t<=k$, the common samples satisfy
$ abs(qop(sum_(h=0)^K qop(alpha_(t,h)) U_h) - sum_j exp(2 pi ci t T_j/P) v_j) <= R^(-8). $
This follows by exchanging the sums. The rounded kernel contributes at most $2N R^(-10)$, the $K+1<=R^5$ moment errors cost at most $R^5 R^130 R^(-170)$, and the last complex floor costs at most $R^(-190)$.])

#checked[`Coord.bound`, `RealCoord.coord_err`, `SharedBank.sample_error` and `SharedBank.analyze`.]
#pagebreak()
#tag[09   /   The second layer]
= Combining the powers before attention

In the first layer use $v_j=1$ to recover approximations $hat(P)_t(r)$ for all required powers. A local rule at frequency $r$ prepares $k$ coefficients $u_t(r)$ indexed from zero. Their ideal values are
#gridtable((29%,33%,38%),
  [Witness rule],[$u_0(r)$],[$u_t(r)$ for $1<=t<=d$],
  [Reuse],[$P_1(r)^d$],[$0$],
  [Distinct],[$e_d(r)$],[$(-1)^t e_(d-t)(r)$])

== The local recurrence is stable

For reuse multiply by $hat(P)_1$ repeatedly, rounding after each product. For distinct witnesses, apply the recurrence from page 5 with one complex floor after division by the degree. At degree $a$ both algorithms have magnitude at most $(N+3)^a$ and error at most $(N+3)^a R^(-8)$.

Indeed, write $F=(N+3)^(a-1)$. A product with a power sum has magnitude at most $F(N+1)$ and error at most $F(N+1)R^(-8)$ by adding and subtracting the computed factor times the exact power sum. Newton's division by $a$ bounds the average by the worst term. The remaining slack absorbs the complex floor. Since $(N+3)^d<=R$, every computed coefficient has magnitude at most $R$ and error at most $R^(-7)$.

== One value per sample

The desired sum at a target uses $sum_t chi_r(x_i)^(t+1) u_t(r)$. The exponential samples are independent of $t$. Swap the order of the sums and put the coefficients into the values. With $D_0=R^132$, give sample $h$ at frequency $r$ the value
$ V_h(r)=qop(1/D_0 sum_(t=0)^d qop(alpha_(t+1,h)) hat(u)_t(r)). $
Set $V_h=0$ on padding. Each magnitude before flooring is at most $R dot R^130 dot R / D_0 = 1$. The query now represents $x_i$ and a source represents $r$. Recover the moments as before, add over $h$ and the slots, multiply by $D_0$, divide by $M$ and apply a final complex floor.

#note([Why the width stays small], [The return value depends on the sample number $h$, so a row stores one complex value for each of the $48L+1$ samples of a slot. Making a fresh bank for every power would add an avoidable factor of $k$.])

#checked[`NewtonError.propagate`, `SharedRepeat.power_size`, `Blend.value`, `SharedNetwork.middle` and `SharedNetwork.last`.]
#pagebreak()
#tag[10   /   Correctness and resource bounds]
= From approximate phases to exact counts

For each source, the error of the return kernel acting on the *computed* coefficients is bounded by
$ D_0 R^5 R^(-190) + R (2 R^(-10) R) <= R^(-7). $
The first term comes from rounding the scaled values. The second comes from replacing each character by its rounded exponential expansion. Including the moment error and all $N$ sources, one slot contributes at most $D_0 R^5 R^(-170)+R dot R^(-7)<=R^(-5)$ of error.

We sum $C<=M$ slots and divide by $M$. The error in the local coefficients contributes at most $k R^(-7)$ after the same normalization. If $Y_i$ is the complex output and $c_i$ is the true count, then
#note([Exact decoding], [
$ abs(Y_i-c_i)<=R^(-190)+R^(-5)+R dot R^(-7)<1/2. $
Thus $floor("Re" Y_i+1/2)=c_i$ and $"Re" Y_i>1/2$ decides existence.])

== Accounting for the matrices

Write $J$ for the number of integer features per character, so $J<=2B$. Each sample has two heads and each head owns three outputs. Both passes use the same projections with different local inputs.

#gridtable((36%,64%),
  [Object],[Number of coordinates or heads],
  [Heads],[$H=2 C(48 L+1)+1$],
  [Input features],[$3 C J+288 C L+6 C+4$],
  [Inner width and output width],[$J+3$ and $3 H$, respectively],
  [Common width],[$m<=300 C L$],
  [Budget at $p=768L$],[$m p H D<=50,000,000 C^2 L^3$ for $D=2$])

A single alphabet of at most $2^(384L+2)$ values suffices for the boundary-rounded head outputs. The grid proof bounds integer numerators of masses, weighted summands and outputs by $2^(384L)$ in absolute value. The $768L$ allowance is deliberately loose. Page 15 distinguishes the machine-checked statements from local implementation details.

#checked[`Blend.row_error`, `SharedCorrect.recover`, `SharedWidth.bound`, `SharedCertificate.budget` and `FiniteGroups.two_layers`.]

#pagebreak()
#tag[11   /   Lower bound]
= Why one layer cannot do the same job

Fix the target position and its symbol. Let Alice and Bob each supply a disjoint set of the remaining rows. Allow scores and values to be arbitrary real functions of the source position and its symbol, with full knowledge of the fixed target. This includes public positions and arbitrary preprocessing of a single row. In the stronger result, a different layer is allowed for every possible target symbol. The family must solve all inputs. Within each target choice, grant each head up to $m$ visible coordinates, which also covers the case of total output width $m$ with disjoint channels.

For one head coordinate, split the weighted numerator and denominator between the two parties. The exact output before rounding has the form
$ y=(A+B)/(C+D), quad C+D>0. $
Alice knows $A,C$ and Bob knows $B,D$. For any threshold $t$,
$ y>=t quad <==> quad A-t C >= t D-B. $
This is one comparison of private real numbers. Neither number has to be transmitted bit by bit.

== Why monotone quantization matters

Suppose each head coordinate is rounded by a nondecreasing map with at most $2^p$ attained outputs. On a finite input set, rank these outputs in increasing order. For each possible rank threshold the corresponding exact means form an upper interval of attainable values. Use the smallest included mean as the cutoff. A threshold above the maximum handles the empty interval. This handles ties without a continuity assumption.

Binary search takes at most $p$ comparisons per coordinate. Recover all $H m$ codes and then apply the arbitrary readout. Hence a one-layer answer with the fixed target is reproducible by a deterministic comparison tree of depth at most $H m p$.

#note([Boundary of the argument], [The readout may use all rounded coordinates jointly. If several exact real ratios are mixed before the first rounding, a threshold on the mixture need not reduce to one comparison of two private reals. Unlimited access to unrounded coordinates is also outside this argument.],caution:true)

This condition is satisfied by the boundary-rounded upper construction because its heads occupy disjoint output channels. A lower bound for this comparison model alone would say little about grid rounding of probabilities inside a head. The separate grid result `OneLayer.lower` concerns reuse Match3 for $M=2N$, with bounded mass and weighted-term numerators.

#checked[`Anchored.Family`, `Anchored.bits`, `RankCode.code`, `RatioProtocol.ratio`, `RatioProtocol.simulate` and `RealLower.lower`.]
#pagebreak()
#tag[12   /   A self-contained comparison lower bound]
= A rectangle argument with ties

Give each party an $n$-bit set. They must decide whether the sets intersect, using adaptive comparisons of arbitrary private real functions. For a rectangle of $a$ Alice inputs and $b$ Bob inputs write $z$ for the number of disjoint pairs. If a depth-$h$ tree is correct on this rectangle, then
$ z^9 <= 16^n (100^9)^h (a b)^5. $
The proof uses the comparison-rectangle idea of #link(clv+"#page=6")[Chattopadhyay, Lovett and Vinyals]. We supply the constants and the induction here.

== Base cases

If $a b<=2^n$, use $z<=a b$. At a leaf either $z=0$ or every pair is disjoint. In the latter case the union map on pairs is injective. No bit can occur on both sides anywhere in the rectangle. Thus $a b<=2^n$.

== Inductive step

Use induction first on $h$, then on $a$ at fixed $h$. Suppose the bound fails. Split Alice at a median $w$ of her comparison scores into low and high parts of sizes differing by at most one, breaking ties arbitrarily. Both fractions are at most $2/3$ because $a b>2^n$ implies $a>=2$. Split Bob at $<=w$ versus $>w$.

Consider the test $f(x)>=g(y)$. On Alice-low, Bob-high it is false. On Alice-high, Bob-low it is true.

#gridtable((26%,37%,37%),
  [The first test],[Bob low, $g<=w$],[Bob high, $g>w$],
  [Alice low, $f<=w$],[Same tree, fewer rows],[False, depth falls by one],
  [Alice high, $f>=w$],[True, depth falls by one],[Same tree, fewer rows])

Each settled rectangle has fewer than $z/100$ disjoint pairs by induction on depth. On each remaining rectangle reuse the same tree and induct on the smaller number of Alice inputs. If the side fractions are $u,v$, its disjoint mass is at most
$ z (u v)^(5/9) = z sqrt(u v) (u v)^(1/18)
  <= 0.49 z (u+v), $
since $u v<=2/3$ and $(2/3)^(1/18)<=0.98$. On summing the two diagonal rectangles, the fractions $u+v$ sum to two. The total mass is strictly less than $0.98 z+0.02 z=z$, a contradiction.

#note([At the root], [There are $3^n$ disjoint pairs and $2^n$ inputs per side. Thus $(19683/16384)^n <= 100^(9h)$, implying $n<=256 h$. The proof only uses exact deterministic correctness.])

#checked[`DisjointCounts.all_count`, `DisjointCounts.rectangle`, `MedianSplit.split`, `Potential.combine` and `GT.lower`.]
#pagebreak()
#tag[13   /   Encoding the hard inputs]
= Which rows force a separation?

In a cyclic group, the one-layer target can encode set intersection. Let $d=k-1>=2$, $M>N$ and $N>=8d(d+1)$. Choose
$ t=floor(N/(4d(d+1))), quad w=(d+1)t, quad n=w-1. $
Then $4d w<=N$, $2n+d-1<=N$ and $N<=16d n$. Give every row the base value $-6t$ modulo $M$, including the target. For bit $j$ from $1$ through $n$, reserve one Alice row and one Bob row. A set bit adds the indicated increment. An unset bit adds zero.

#gridtable((27%,31%,42%),
  [Row], [Increment when set], [Location],
  [Alice],[$2w+j$],[Strictly between $2w$ and $3w$],
  [Bob],[$4w-j$],[Strictly between $3w$ and $4w$],
  [Other rows],[$0$],[Target and at least $d-2$ spare rows])

The $d+1$ base values sum to $-6w$. The sum of witness increments is below $4d w<M$, so a match requires exactly $6w$. One nonzero increment is too small and three are too large. Two reach $6w$ precisely when they come from opposite sides with the same bit number. Fill the remaining witness slots with distinct spare rows. This proves the equivalence under either convention.

#note([Quantitative lower bound], [Combining $n<=256 H m p$ with the chosen length gives
$ N <=4096 (k-1) H m p. $
For reuse Match3, a separate construction yields $N<=1024 H m p$ for every $N>=8$ and $M>N$. It fixes the target at 1 and pairs low labels $j+1$ with $M-1-(j+1)$, for $1<=j<=floor((N-3)/2)$.])

== The gap

Uniformly for $N<M<=2N$ and $3<=k<=ceil(log_2(2N))$, the two-layer cost is $O(log^6 N)$ while the one-layer lower bound is $Omega(N/(log N))$. For fixed $k$ these become $O(log^3 N)$ and $Omega(N)$. The gap holds for all sufficiently large $N$. It uses the target-dependent family above. The earlier `BothGap.separation` uses a fixed target of 1 and the weaker bound $N<=1024d^2 H m p$. Both versions rule out a single layer at the two-layer budget.

#checked[`IntervalTags.sound`, `IntervalTags.complete`, `IntervalLower.linear`, `ExactMatch3.linear` and `AnchoredGap.separation`.]

#pagebreak()
#tag[14   /   Precision and implementation]
= What the word bound covers

The local functions in this model are arbitrary maps on finite words. The formal resource expression assigns $768L$ bits per word. Lean verifies the head alphabets, matrix dimensions, stated error inequalities and this expression for the product. The following account of local temporary registers is a mathematical implementation argument.

== Use signed integers with a common denominator

Represent a grid value by its signed numerator over $S=R^192$. Local products of two grid values use denominator $S^2$. A complex product uses two real products per output coordinate. Floor only where the algorithm specifies it, including after the whole Newton division. Integer floor division handles negative numbers correctly.

#gridtable((32%,68%),
  [Calculation],[A conservative bound],
  [Dot products],[Each $T$ is at most $R^2$. Use an integer $T$ times the grid slope. The position head uses integer products of $O(L)$ bits.],
  [Normalization],[Probability division uses numerator at most $S^2$. Recovering the active sum from the flag uses at most $R dot 2^(384L) S$ in numerator magnitude.],
  [First combination],[$abs(qop(alpha_(t,h)))<=R^130$, at most $R^5$ terms, and recovered moments bounded by $R^6$. A partial sum needs less than $R^143 S^2$ in numerator magnitude.],
  [Newton and powers],[Each factor has magnitude at most $R$ or $N+1$, and there are at most $R$ terms. Use integer division by $a S$ to store the grid value of a degree-$a$ mean.],
  [Return values],[Before scaling, a sum of at most $R$ products has magnitude at most $R^132$. With denominator $S^2$, divide its numerator by $S R^132$ to obtain a tick.],
  [Last combination],[At most $R$ slots and $R^5$ moments per slot, each at most $R^6$. Multiplying by $R^132$ before dividing by $M$ uses at most $R^144 S$ in numerator magnitude.])

Each displayed bound fits within $768L$ signed bits. For example $R^143 S^2=2^(527 L)$. Integer quotient and remainder can be computed by long division. Public constants may be precomputed for the family. The grid exponential is a specified rounded mathematical operation. No bound on the cost of generating its table or an implementation of correctly rounded transcendental arithmetic is implied.

#checked[`SharedCertificate.alphabet` and `SharedBounds.val_bound` cover the shared heads. `RangeBudget` checks related accumulator estimates for the original triple construction.]
#pagebreak()
#tag[15   /   Consequences]
= What the transform can compute

The construction has a reusable part. Given cyclic input keys $b_j$ and complex payloads $v_j$, a query $a$ asks for $sum_j exp(2 pi ci a b_j/M) v_j$. Repeated keys are allowed. Assume $N>=2$, $L>=2$, $N,M<=R=2^L$ and $M>=1$. For $abs(v_j)<=V<=4R^2$ the single-frequency error of the basic transform is bounded by
$ 2 R^(-24) + N V R^(-10). $
This is an approximation to a dense Fourier matrix-vector product. Exact retrieval in the matching theorem comes from a separate integer margin.

== A two-pass transfer principle

Take any row-local spectral map $phi(r,z)$ and apply it to the computed transform at each frequency. Suppose its outputs have magnitude at most $4R^2$ and deviate from desired values $B_r$ by at most $delta$. With inputs bounded as above and $M<=C N$, $C<=M$, the second pass at target $a_i$ approximates
$ 1/M sum_r exp(2 pi ci r a_i/M) B_r $
within $R^(-5)+delta$. The application must supply its own stability estimate for $phi$. For the conventional inverse Fourier sign, negate the query. With two input arrays and a product in the middle, this is the algebra of circular convolution. Linear convolution also needs enough zero padding to prevent wraparound.

The cyclic transfer implementation includes a local offset of $1/2$ before flooring the boundary-mode copy code. In the shared implementation the same correction is in the middle map. Neither correction touches a Fourier coordinate.

== A barrier to shrinking the frequency list

For fixed $x$, the kernel $K(a,b)=bold(1)[a+b=-x]$ on a cyclic group is a permutation matrix. If a sum of $s$ separable products approximates it entrywise to error *strictly below* $1/M$, then $s>=M$. Permute columns to make the target the identity. If a nonzero vector were annihilated, a coordinate of maximal absolute value would have to be strictly smaller than itself by the triangle inequality. The approximant therefore has full rank.

#note([Limit of that argument], [The rank statement concerns a fixed separable approximation on the entire vocabulary. It gives no lower bound of this kind on an adaptive multilayer network acting only on the observed input.],caution:true)

#checked[`FourierLayer.matrix`, `Spectral.transfer`, `KernelRank.lower` and `KernelRank.exact`.]
#pagebreak()
#tag[16   /   Reading the evidence]
= How to audit the result

The companion project contains a single-file version for reading and a modular build for development. It pins Lean 4.24.0 and mathlib v4.24.0. Start from the definitions of `FiniteGroups.Good` and `OrderBudget.bits` as well as the named conclusions. A successful axiom report checks proof dependencies. It cannot decide if a formal model is the one intended by another author.

#gridtable((32%,68%),
  [Question],[Where to look],
  [Are these actual matrices?],[`SharedMatrix.layer` and `SharedNetwork.network_eq` identify the projections with the algorithm.],
  [Do distinct indices work?],[`SharedCorrect.distinct` and `FiniteGroups.abelian` include the exact subset count, even for repeated symbols.],
  [Which layer is impossible?],[`IntervalLower.linear` covers both policies. `AnchoredGap.separation` combines a one-layer obstruction with the two-pass cyclic network.],
  [Can the grid code be tested?],[`check_shared.py` uses certified coefficient and exponential floors. `check_distinct.py` tests the algebra alone over cyclic, product and XOR groups.])

The shared grid check matched all 21 outputs of six targeted examples. The separate floating-point identity test examined 7,523 multisets, including 6,120 with duplicates. These tests exercise implementations. Universal correctness in the specified models rests on the proofs.

== Relationship to previous work

#link(sht+"#page=9")[Sanford, Hsu and Telgarsky, NeurIPS 2023, Theorem 7] prove a one-layer bound. Their #link(sht+"#page=23")[Conjecture 19] addresses multiple layers. The notation there uses scalar input, while their general framework also discusses positional information. This manuscript makes the index explicit. The paper does not establish impossibility for multiple layers, and our positional theorem leaves the scalar, position-free formulation open.

The proof uses classical #link("https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/counting.pdf#page=59")[Newton identities, discussed by Peter J. Cameron], and the comparison method of #link(clv+"#page=6")[Chattopadhyay, Lovett and Vinyals, CCC 2019, Sections 3-4]. The self-contained proof on page 13 adapts the rectangle method to an explicit integer inequality. We make no claim of priority for those ingredients.

#note([Next question], [Can a position-free network also beat every positive power of $N$? Volume II explains why the answer for short vocabularies would matter even for the cubic and quartic cases.])
