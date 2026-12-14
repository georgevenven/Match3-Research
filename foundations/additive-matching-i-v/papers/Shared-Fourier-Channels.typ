#import "style.typ": *
#show: book.with("III", "Shared Fourier channels", "Shared Fourier channels for Match3")
#set text(size: 12.95pt)
#set par(leading: .69em, spacing: 1.08em)
#let bn = "https://arxiv.org/pdf/2107.07625"
#tag[Volume III   /   Exact counting on structured inputs]
#hero[Shared Fourier channels \ for Match3]
#lead[Two attention layers can count quadratically many witnesses without placing every triple together at a row. Which feature of the input controls the width?]

For a length-$N$ input modulo $N^3$ or $N^4$, splitting a token into a low digit and a high digit leads to two different answers. One construction pays for the number of high digits in use. The other pays for how many different pair sums can reach a given row after a low-digit test.

#note([Main result], [If either quantity is at most $N^(1/3)$, the product of width, precision, head count and depth is $O(N^(1/3) log^3 N)$. The first construction can learn its high digits from the input. The second can be polylogarithmic even with $N$ different high digits.])

#gridtable((27%,34%,39%),
  [Parameter], [Sufficient condition], [Outcome],
  [High digits $K$], [At most $K$ different quotients by $N$], [Exact counts in two or three layers],
  [Selected sums $S$], [At most $S$ different sums per low-digit test], [Exact counts in two or three layers],
  [Sumset factor $B$], [At most $N B$ different integer pair sums], [Certified counts or abstention, with public random primes],
)
The constructions handle both index conventions. Public positions allow repeated values. Distinct input values suffice without positions. Pages 17–18 also give a deterministic test that identifies every row within its support budget. Full coverage by these bounds requires input structure. For unrestricted cubic and quartic moduli, the five-layer construction in Volume II still supplies the general guarantee.

#checked[Start with `DigitTheorem.cube`, `MomentTheorem.cube` and `SumsetTheorem.cube`. Each statement includes the condition under which the exponent follows.]

#pagebreak()
#tag[01   /   Problem and model]
= What a channel can buy

Let $N>=2$, $M>=1$ and $0<=x_i<M$. At every row compute
$ C_i = sum_(j,k) bold(1)[x_i+x_j+x_k equiv 0 mod M]. $
The indices $j,k$ are ordered. The strict version requires $i,j,k$ pairwise distinct. Both decisions follow by testing for positive counts. We use $0$-based indices throughout.

== Resources

A bidirectional softmax head forms scores $s_(i j)=Q_i dot K_j$ and uses the same normalized weights on all its value coordinates. Rows may apply arbitrary functions of their finite local data between layers. The quantity of interest is
$ W=m p H D, $
where $m$ bounds the layer dimensions, $p$ is the word budget, $H$ bounds the number of heads and $D$ counts attention layers. We use only the original $N$ rows. A large local lookup table can make the algorithm expensive even for small $W$.

#flow(([Pass 1],[Transform many value coordinates]),([Local map],[Mix channels at each frequency]),([Pass 2],[Return only the requested entries]))

For instance, if $K$ signals use the same source and query addresses, one head can transform all of them in parallel. The width grows by a factor of $K$. Replicating the heads too would pay that factor a second time in $W$.

== Why an algebraic count helps

Suppose $N$ workers must each explicitly hold a set of at most $b$ values and every matching triple must be held together by some worker. On a cyclic subgroup of size $N$, every ordered pair belongs to a matching triple. A worker covers at most $b^2$ pairs, forcing $b>=sqrt(N)$. A Fourier coefficient can contribute to many pair counts without storing those pairs individually.

#checked[`CoverBarrier.cover` and `CoverBarrier.lift` concern explicit covers. The score-sharing identity is `ChannelMatrix.realize`. For the resource model and the open question, see #link(sht+"#page=23")[Sanford, Hsu and Telgarsky, Conjecture 19].]
#pagebreak()
#tag[02   /   Shared scores]
= The two matrix passes

Fix a transform length $U$ and $C$ slots with $C<=U<=C N$. Put $chi_t(z)=exp(2 pi ci t z/U)$. A row of address $a$ owns frequencies $t=a+c N$, $0<=c<C$. Unused slots carry zero. Let $b_j$ be a source, $q_i$ a query and $v_(j,u)$ the value for channel $u$. The ideal two-pass operation is
$ F_u(t) = sum_j chi_t(b_j) v_(j,u), quad
  y_(i,u) = 1/U sum_t chi_t(q_i) G_u(t), $
where the row owning $t$ computes $G(t)$ locally from $F(t)$. A positive exponent in both passes tests whether the sum of the arguments is zero.

== Which matrices are shared?

Write $X_(j,u)$ for a scalar transform’s input features in channel $u$. Choose an anchor channel $u_0$. Extend each row of a query or key projection by zeros outside $u_0$. For output channel $u$, extend each value projection by zeros outside $u$. Then every dot product is taken from $u_0$ while each output sees its own payload. This works whenever all channels agree on row addresses, sources and queries.

Different tasks can require different addresses. Group them into a fixed number of separate banks of heads and place their outputs in disjoint coordinates. This second operation increases both the head count and width. The distinction is reflected in the dimensions on pages 8 and 12.

== Returning the row’s own data

A copy head uses the address in both passes to return the token and any auxiliary data. When the addresses form a permutation, the two passes commute with reindexing. We can therefore use a permutation obtained from token values. A pair of identical tokens cannot be given different addresses by this rule.

#checked[`ChannelLayer.realize`, `ChannelBatch.realize`, `ChannelNetwork.reindex` and `MatrixPerm.perm`. The last identity applies to both rounding conventions.]

#pagebreak()
#tag[03   /   Numerical contract]
= From real heads to exact integers

The following estimates adapt the scalar Fourier construction of Volume I. For an integer $L>=2$ put $R=2^L$, $N,U<=R$, and let $q(z)=floor(z R^192)/R^192$. Apply $q$ separately to real and imaginary coordinates. In grid mode, truncate exponentials, normalized weights and weighted value terms. In boundary mode, truncate only the output of a real softmax head. Local operations use the specified quantizations in both modes.

== Implementing the phases

Use the binary digits of $t$ and keys $2^a z mod U$ for digit $a$. Their dot product $T$ satisfies $T equiv t z mod U$ and $0<=T<=L U$. Put $s=T/(4L U)$. For $w=8 pi ci L$, expand
$ sum_(b=0)^(48L) ((w)(w+1) dots (w+b-1))/(b!) (1-exp(-s))^b $
in the basis $exp(-h s)$, taking the empty product to be one. The uniform phase error is at most $R^(-10)$ and the absolute coefficient sum is at most $2 R^128$. This is where the generous precision matters.

Use the grid slope $q(-h/(4L U))$ for score calculations. Each exponential gets two heads per frequency slot. Split the addresses in halves. On one half use the desired scores and payloads. On the other use score zero and a unit flag. With $b$ flag rows, divide the weighted payload output by the flag output and multiply by $b$. This recovers the unnormalized sum on the active half up to rounding. Add the result with the halves exchanged. No extra rows are needed.

== Error through a local operation

For the first-pass inputs used here the spectral error is at most $R^(-8)$ per coordinate. Suppose a local operation produces complex values of magnitude at most $4R^2$, each within $delta$ of its ideal value. The return pass costs at most $R^(-5)+delta$ at any requested entry, since its ideal coefficients have total absolute weight one. Below, $delta=R^(-4)$ suffices for nearest-integer recovery.

#checked[`FourierLayer.matrix`, `ChannelFilter.coordinate`, `WeightedEngine.accuracy`, `ChannelRead.transfer` and `ChannelMargins.half`. The half-unit copy adjustment in boundary mode is a local operation in `ChannelLayer.adjust`.]

#pagebreak()
#tag[04   /   The high-digit construction]
= Carry and channel labels

Let $M=N Q$ with $Q>=1$. Write $x_j=r_j+N h_j$, where $0<=r_j<N$ and $0<=h_j<Q$. Split a zero-sum triple into two tests. There is a unique carry $w in brace.l 0,1,2 brace.r$ for a match, with
$ r_i+r_j+r_k=w N, quad h_i+h_j+h_k+w equiv 0 mod Q. $
Indeed, the low sum is less than $3N$. Divisibility by $N$ forces the first equality, then division by $N$ gives the second congruence. The converse follows by addition.

#note([Why the transform has length $3N$], [Testing the low equality modulo $N$ cannot distinguish carries. Modulo $3N$ the two sides lie in the same interval of length $3N$, so a residue test is exact. Three slots per address accommodate every frequency.])

== One coordinate per high digit

Suppose a list $D_0,dots,D_(K-1)$ in $[0,Q)$ covers all high digits. Give each row a single label $u_j$ such that $D_(u_j)=h_j$. Repeated list entries are allowed. Use a fixed choice among them, so one occurrence contributes to exactly one coordinate. Set
$ F_b(t)=sum_(j : u_j=b) chi_t(r_j), quad U=3N. $
All coordinates use the same sources and the same frequencies. At frequency $t$ form one answer channel for each possible target label $a$,
$ G_(a,w)(t)=sum_(b,c) bold(1)[D_a+D_b+D_c+w equiv 0 mod Q] F_b(t) F_c(t). $

The displayed sum tests $K^2$ ordered label pairs per target. A direct evaluation can use a table of the needed complementary labels when the list has no repetitions. These products are evaluated locally. Only the $K$ results per carry have to travel to other rows. This distinction is essential to the resource bound.

#checked[`DigitCarry.exists_iff`, `DigitCarry.unique`, `DigitCounts.wraps`, `Palette.covers` and the first case of `DigitJob.identity`.]

#pagebreak()
#tag[05   /   What the second pass counts]
= Readout and both diagonals

In the return pass, use $q_i=r_i-w N$ and read the coordinate $a=u_i$. Expanding its Fourier sum gives
$ 1/(3N) sum_t chi_t(q_i) G_(a,w)(t)
 = sum_(j,k) bold(1)[h_i+h_j+h_k+w equiv 0 mod Q]
    bold(1)[r_i+r_j+r_k=w N]. $
The equality follows from character orthogonality. Round each carry’s answer separately. Summing gives the ordered count $C_i$.

== Enforcing distinct indices

Define $A_i$ as the number of indices $j$ with $2x_i+x_j equiv 0 mod M$, and $B_i$ as the number with $x_i+2x_j equiv 0 mod M$. Every pair with $j=i$ or $k=i$ belongs to one of two copies of the first count. Pairs with $j=k$ give the second. All intersections consist of the self triple if it matches. Inclusion–exclusion gives
$ C_i^("strict") = C_i-2A_i-B_i+2 bold(1)[3x_i equiv 0 mod M]. $

#gridtable((18%,16%,23%,43%),
  [Job],[Source],[Query],[Local operation for target $a$],
  [All pairs],[$r_j$],[$r_i-w N$],[Combine $F_b F_c$ for admissible $b,c$],
  [Target repeated],[$r_j$],[$2r_i-w N$],[Sum $F_b$ when $2D_a+D_b+w equiv 0 mod Q$],
  [Other repeated],[$2r_j$],[$r_i-w N$],[Sum the transformed channels when $D_a+2D_b+w equiv 0 mod Q$],
)
#caption[For a linear operation use one extra coordinate fixed to one after the first pass. Each job runs for all three carries. The nine branches use disjoint heads, with shared weights across the label coordinates within each branch.]

#checked[`ChannelIdentity.pairs`, `ChannelIdentity.singles`, `DigitJob.correct`, `ReplicateDiagonal.split` and `DigitStack.eq_solve`. The strict answer counts both orders of each unordered pair.]

#pagebreak()
#tag[06   /   Learning the labels]
= Two preparations in one layer

The list and the row addresses solve different problems. The list tells a row which products to add. The address assigns ownership of frequencies. Both can be derived from the original input under the following hypotheses.

== Learn the list from $2K$ measurements

Pick a public prime $ell>N$ with $ell>=Q$. One uniform head carries the least nonnegative representatives of $h_j^t mod ell$, for $0<=t<2K$, with $h_j^0=1$. Multiply each returned mean by $N$, round to an integer, and reduce modulo $ell$. A second head retains the original token. Thus each row knows
$ m_t = sum_j h_j^t quad "in" thin FF_ell. $
If two histograms on at most $K$ values have equal measurements, their difference is supported on at most $2K$ residues. For $u$ residues the matrix of powers $0$ through $u-1$ is an invertible Vandermonde matrix. Equivalently, subtracting $a m_t$ from $m_(t+1)$ eliminates the point $a$ and multiplies every other coefficient by a nonzero difference. Induction gives equality. The bounds on $ell$ ensure that digits and multiplicities lift uniquely. A finite local map recovers the sorted high-digit list and pads it to $K$ entries.

== Obtain a permutation

If the low digits are distinct, use $r_i$ as the address. If just the full values are distinct, compute the rank of $x_i$ using all binary prefixes in parallel. For each prefix, gather the mean of the next-bit indicators among the rows sharing it. Starting with $N$ at the root, multiply by each known parent size and round. Along the path of $x_i$ add the size of a left sibling whenever the next bit is one. This counts precisely the smaller values.

These rank heads and the two list heads read the same original input and can use disjoint output coordinates in one layer. With public positions one may instead retain repeated tokens and use the positions as addresses.

#checked[`PaletteLayer.correct`, `PaletteMoments.recover`, `Palette.discover` and `UniqueRank.bijective` prove the preparations. Their parallel packing follows by placing their projection matrices in separate coordinate blocks.]
#pagebreak()
#tag[07   /   First theorem]
= Cost proportional to the label count

Fix $K>=1$ before seeing the input. Let $b=max(2,ceil(log_2(max(N,Q,K))))$, $L=6b$, $R=2^L$. The construction chooses the measurement prime in $(2^b,2^(6b)]$. The inequalities $3N<=R$, $N Q<=R$ and $(K+1)(N+1)<=R$ follow from $b>=2$.

#gridtable((37%,20%,22%,21%),
  [Assumption on input], [High digits], [Addresses], [Layers],
  [Distinct low digits], [Given list], [Low digit], [2],
  [Distinct full tokens], [Discovered], [Rank], [3],
  [Arbitrary repetitions], [Discovered], [Public index], [3],
)
#caption[Each row of the table gives an exact theorem, for all allowed inputs and both choices of index policy. With a known list and public indices the two Fourier passes also suffice.]

== Error and budget

The $K+1$ ideal spectral coordinates have magnitude at most $N$. Each approximation differs by at most $R^(-8)$. For any product, the error is at most $(2N+1)R^(-8)$. Even summing $(K+1)^2$ such errors costs at most $R^(-6)$. One componentwise truncation then fits within $R^(-4)$, and the local payload has magnitude at most $4R^2$. The final error is below $1/2$.

The following common dimensions allow all three layers, including both preparations.
$ m=9(K+1)(864L+21), quad H=9(288L+7), quad p=768L. $
Consequently $W<=5 dot 10^10(K+1)L^3$. The extra channel accounts for the linear forms and token metadata. When $K^3<=N$ and $Q$ is polynomial in $N$, this gives $W=O(N^(1/3) log^3 N)$. Setting $Q=N^2$ or $N^3$ gives the cubic or quartic modulus.

#checked[`DigitTheorem.two_layers`, `DigitTheorem.no_positions`, `DigitTheorem.with_positions`, `ChannelMargins.bound`, `DigitBudget.dimensions` and `DigitTheorem.cube`.]

#pagebreak()
#tag[08   /   Beyond a short list]
= Which pair sums can reach a row?

Suppose every high digit is different. Instead of predicting which values should be grouped, consider the ordinary integer sums that the final row could see. Assume $N divides M$. For each target $i$ define
$ cal(S)_i = brace.l x_j+x_k : x_i+x_j+x_k equiv 0 mod N brace.r,
quad S >= max_i abs(cal(S)_i). $
The set discards multiplicity but keeps distinct integer sums separate. Every true match modulo $M$ passes the test modulo $N$.

#note([Second theorem], [The entire histogram on $cal(S)_i$ is determined by $2S$ finite-field moments. All rows receive these measurements in two Fourier passes. The bound $S$ is public. The contents of every set may depend on the input.])

== A small example with no short high-digit list

Take $N=6$, $M=216$ and $x_i=58+7i$. The six high digits are all different. For $i=0$ the low test requires $j+k equiv 0 mod 6$, so $j+k$ is zero or six. The ordinary pair sums and their counts are
#gridtable((23%,24%,23%,30%),
 [Pair index sum],[Value sum],[Multiplicity],[Full test at row 0],
 [$0$],[$116$],[$1$],[$58+116=174$],
 [$6$],[$158$],[$5$],[$58+158=216$],
)
Only $158$ contributes. The ordered answer is five. The strict answer is four because $(j,k)=(3,3)$ must be removed. For any other target there are again at most two possible values of $j+k$. The same four measurements per row suffice throughout.

This example scales to a family with a quadratic number of strict triples, as shown on page 13. Many different pairs can make one histogram entry large without increasing the number of channels.

#checked[`MomentDecode.support_eq`, `MomentDecode.keep` and `MomentDecode.unfilter` distinguish the low test from the full integer histogram.]
#pagebreak()
#tag[09   /   Producing the measurements]
= Lift the binomial expansion

Choose a prime $ell>max(N^2,2M)$ and write $[z]_ell$ for the representative of a field element in $[0,ell)$. At the source send $v_(j,t)=[x_j^t]_ell$ for $0<=t<2S$. Use a transform of length $N$ with source $x_j mod N$. At frequency $r$ compute
$ F_t(r)=sum_j chi_r(x_j) v_(j,t), $
$ G_t(r)=sum_(a=0)^t [binom(t,a)]_ell F_a(r) F_(t-a)(r). $
The products and additions shown are ordinary complex arithmetic on lifted coefficients. Even if $t$ is large, each input and binomial coefficient fits in one residue word.

== The order of arithmetic

Return $G_t$ at query $x_i mod N$. Orthogonality makes the exact complex readout the nonnegative integer
$ Z_(i,t) = sum_(j,k : N divides (x_i+x_j+x_k))
    sum_(a=0)^t [binom(t,a)]_ell [x_j^a]_ell [x_k^(t-a)]_ell. $
First recover this integer by rounding the real coordinate. Then reduce modulo $ell$. The binomial theorem now gives
$ [Z_(i,t)]_ell
   = [sum_(j,k : N divides (x_i+x_j+x_k)) (x_j+x_k)^t]_ell
   = [sum_(z in cal(S)_i) c_i(z) z^t]_ell, $
where $c_i(z)$ counts ordered pairs of sum $z$ in the selected set.

#note([Two kinds of arithmetic], [Real attention and complex arithmetic implemented with real coordinates evaluate the lifted sums. Finite-field identities apply after the exact integers have been recovered. Reducing an approximate phase as if it were a field element would lose this justification.])

#checked[`BinomialLift.mod_lift`, `MomentIdentity.pairs`, `MomentNetwork.pairs` and `WeightedEngine.correct` implement the ordered pair branch.]

#pagebreak()
#tag[10   /   Inverting the measurements]
= Recover the counts exactly

Let $m_t$ be the $2S$ measurements for a fixed target. A valid explanation is a histogram on $FF_ell$ with at most $S$ nonzero entries, each in $[0,ell)$, whose power sums are $m_t$. The actual pair histogram is valid because $ell>N^2$ and all sums are below $2M<ell$.

== Why the explanation is unique

Take two explanations and let $c$ be their difference in the field. Let $E$ be the union of their supports, $u=abs(E)<=2S$. For any $a in E$, the polynomial
$ P_a(X)=product_(b in E without brace.l a brace.r) (X-b) $
has degree $u-1$. The first $u$ zero moments of $c$ imply $sum_(z in E) c(z)P_a(z)=0$. Only the term at $a$ remains, and $P_a(a)!=0$. Hence $c(a)=0$ for every $a$. Equality in the field lifts to equality of integer multiplicities. If $E$ is empty, both histograms are already zero.

A finite lookup may now pick any valid explanation and return the multiplicity at each $0<=z<2M$ satisfying $x_i+z equiv 0 mod M$. There are exactly two candidate residues in this integer interval. A field-based implementation can instead solve a recurrence and evaluate the requested coefficients.

== Recovering the two diagonal terms

For $A_i$ take moments of $x_j$ at low query $2x_i$. A selected value $x_j$ maps injectively to $x_i+x_j$ in $cal(S)_i$. For $B_i$ take moments of $2x_j$ at query $x_i$. Each selected $2x_j$ already lies in $cal(S)_i$. Thus both branches have the same support bound, including when the inputs have repeated values. Use the inclusion–exclusion formula on page 6.

#checked[`SparseMoments.recover`, `MomentDecode.recover`, `MomentDecode.target`, `MomentDecode.other` and `MomentMatch.correct`. The formal decoder uses finite choice. The numerical tests also exercise constructive algorithms.]
#pagebreak()
#tag[11   /   Second theorem]
= Width depends on distinct sums

Take $b=max(2,ceil(log_2(max(N,M,S))))$, $L=30b$ and $R=2^L$. Choose $ell$ prime in $(2^(2b),2^(12b)]$. This makes the moduli and lifted weights small enough for
$ N ell<=R, quad (2S+1) ell (N ell+1)<=R. $

== Controlling the lifted products

Each ideal $F_t$ has magnitude at most $N ell$, and the per-coordinate error is at most $R^(-8)$. A nonnegative weight at most $ell$ can be bounded as a sum of at most $ell$ copies. This estimate applies only to the error calculation. The actual circuit multiplies by the weight.

There are at most $(2S+1)^2$ products in any component. The total perturbation before the last truncation is at most
$ (2S+1)^2 ell (2N ell+1) R^(-8) <= R^(-6). $
The same argument bounds the magnitude by $R^2$ before truncation. The rounded complex value has magnitude at most $4R^2$ and error at most $R^(-4)$. The readout margin on page 4 applies to the lifted integer, even when that integer exceeds $ell$.

== Three branches, one frequency slot

Use $2S$ channels and a constant coordinate for each of the pair, repeated-target and repeated-other branches. A common size bound is
$ m=3(2S+1)(288L+9), quad H=3(96L+3), quad p=768L, $
$ W<=1.2 dot 10^9(S+1)L^3. $
With public positions, or distinct low digits, this takes two layers. For distinct full tokens, a third layer supplies the rank. For polynomial $M$ and $S^3<=N$ the resource bound is $O(N^(1/3) log^3 N)$. If $S=0$ only the constant coordinate remains and every selected set is empty under the promise.

#checked[`MomentSize.valid`, `WeightedMargins.bound`, `MomentStack.eq_solve`, `MomentBudget.dimensions` and `MomentTheorem.cube`. The formulas pay for the optional preparation.]

#pagebreak()
#tag[12   /   Two families at the cubic modulus]
= When the compression works

Both examples below have $N$ distinct low digits and $N$ distinct high digits. Their conditional supports differ by a linear factor.

== An affine family

For $3 divides N$ and $N>=3$, set
$ a=(N^3-N(N+1))/3, quad x_i=a+(N+1)i. $
The low digits cycle through every residue. Increasing $i$ by one increases the quotient by at least one. In a fixed low bucket, $j+k$ lies in a single residue class modulo $N$ and is between $0$ and $2N-2$. Thus $S<=2$. Moreover,
$ x_i+x_j+x_k=N^3+(N+1)(i+j+k-N). $
The correction term has magnitude less than $N^3$. Matching is equivalent to $i+j+k=N$. For $t=floor(N/6)$ choose $0<=i<t$, $t<=j<2t$ and $k=N-i-j$. If $N>=6$, these are distinct valid indices. This gives at least $t^2$ strict ordered triples.

#note([Consequence], [On this family the position-free, two-layer network uses $O(log^3 N)$ resources. Each row uses the same four moment channels per branch even as the number of matching triples grows quadratically.])

== A quadratic family

For $N>=2$ take $x_i=N i^2+i<N^3$. At the target $i=0$, each pair $(j,N-j)$ for $1<=j<=floor(N/2)$ passes the low test. Its ordinary sum is
$ N(j^2+(N-j)^2)+N. $
These sums strictly decrease on the indicated integer range. Consequently the conditional support parameter is at least $floor(N/2)$. This invalidates a blanket cube-root estimate for the low-bucket method. It gives no lower bound against a different way of computing Match3.

#checked[`MomentExamples.dense`, `MomentExamples.many`, `AffineExample.hit_iff` and `MomentExamples.obstruction`. The input examples in this proof all lie in the cubic alphabet.]
#pagebreak()
#tag[13   /   An alternative to recovering every sum]
= Certify the requested count

The low-bucket method can be costly if many sums fall in a single residue. Consider the set $X+X=brace.l x_j+x_k : j,k brace.r$ of all distinct integer pair sums. We will count just the entries requested by each row. Random choices can leave a row unresolved. Every number returned is certified.

== Three ordinary targets

For $w=0,1,2$ put $t=w M$. The total of the three ordinary counts $x_i+x_j+x_k=t$ is the desired modular count. Fix a preliminary divisor $d>=1$. For a modulus $v$ let $Y_i(v,t)$ count the allowed pairs satisfying $x_i+x_j+x_k equiv t mod v$. Assume public $A,B>=1$ satisfy $d A<=N B$, and that for each $i,t$ there are at most $A$ different false sums in
$ brace.l s in X+X : x_i+s equiv t mod d, quad x_i+s != t brace.r. $
Taking $d=1$ and $A=N B$ suffices if $abs(X+X)<=N B$. Neither $d$ nor $N$ needs to divide $M$.

== Verify a trial by refinement

Choose an integer $L>=2$ with $N+1,A,B<=2^L$ and $3M<2^L$. Choose a primary prime $p_0$ and a set $cal(Q)$ of more than $L$ different secondary primes. Accept $Y_i(d p_0,t)$ exactly when
$ Y_i(d p_0 q,t)=Y_i(d p_0,t) quad "for every" quad q in cal(Q). $

Every true pair survives all filters. If a false pair survives the base test, its positive residual $abs(x_i+s-t)<2^L$ has at most $L$ different prime divisors. Some $q$ eliminates that pair. A refinement can only remove pairs, so the count falls. This proof uses counts, since an existence bit can stay positive after losing a false pair.

#checked[`SelectedSums.sound`, `PrimeCertify.iff_exact` and `SumsetTrial.sound`. The bound on the number of false sums is needed only to control the frequency of abstention.]

#pagebreak()
#tag[14   /   Public randomness]
= A separate certificate for each target

Choose $p_0$ uniformly from the primes up to $32A L^2$. For $cal(Q)$ use all primes up to $V=32L^2$. The central-binomial estimate from Volume II gives at least $2A L$ primary choices and at least $2L$ secondary choices.

Each of the at most $A$ distinct false sums can make at most $L$ primary primes bad. Counting these primes once per distinct sum is enough, even if a sum arises from many index pairs. Thus at a fixed row and ordinary target, the probability of abstention in a single trial is at most $1/2$.

Use the same $r$ independent primary draws for every target and row. Take any successful report separately for each of the three targets. Sum if all three have reports. Otherwise return an unresolved flag. By independence across trials and a union bound across rows and targets,
$ prob("at least one unresolved row") <= 3N 2^(-r). $
This is a guarantee for each input fixed before the draws. For any public choices and any input, even outside the promise, an accepted response is exact.

== One row, two useful but incomplete trials

Take $x=(0,2,2,10)$, $M=18$, $d=1$ with index reuse. At the first row, possible pair sums are $0,2,4,10,12,20$. Only zero gives a true match.
#gridtable((22%,26%,26%,26%),
 [Primary prime], [$t=0$], [$t=18$], [$t=36$],
 [$5$], [Abstain], [Certify 0], [Certify 0],
 [$7$], [Certify 1], [Abstain], [Certify 0],
)
For $p_0=5$, both $10$ and $20$ are spurious at the first target. For $p_0=7$, the value $4$ is spurious at the second target. Taking reports separately gives $1+0+0=1$ although neither prime succeeds everywhere at this row.

#checked[`SumsetPool.pool_lower`, `SumsetTrial.local_bound`, `CertifiedTrials.decode`, `SumsetTrial.probability` and `SumsetTrial.small_sumset`.]
#pagebreak()
#tag[15   /   Implementing all trials]
= A two-pass certificate network

Set $Q_*=92160 B L^4$ and $C_*=N Q_*$. For a trial modulus $v=d p_0 q$, allow $q=1$ for the base count as well as $q in cal(Q)$. We have
$ 90v <= 90 d (32 A L^2)(32L^2)<=C_*. $
For each ordinary target $t$ and carry $c in brace.l 0,1,2 brace.r$, transform each token independently into
$ y_j = (3(x_j mod v) - (t mod v + c v)) mod C_*. $
Three such tokens sum to a multiple of $C_*$ exactly when the sum of their three residues modulo $v$ equals $t mod v+c v$ as integers. Indeed, the signed difference after multiplication by three has magnitude below $9v<C_*$. This avoids any need to divide by three inside a residue ring. Sum the counts across the three carries to obtain $Y_i(v,t)$.

== Compile the jobs

Use the high-digit network with a public list of all $Q_*$ high digits. These transformed tokens can coincide. Compute rank from the *original* tokens when they are distinct, or supply positions. In both cases every job uses that same permutation. All $J=9r(V+1)$ jobs run in parallel, including unused padding for integer indices outside the secondary set. The decoder ignores the padding.

For a digit precision parameter at most $84L$, pad the widths and head counts to $J$ times the corresponding dimensions on page 8. Since $J<=297 r L^2$, the product is bounded by
$ W <= C_0 B r^2 L^11, quad C_0=297^2 dot 5 dot 10^10 dot 92161 dot 84^3. $
#note([Size of the guarantee], [Choosing $r=c L$ for a positive integer $c$ gives $O(B log^13 N)$ for polynomial moduli and polynomially bounded parameters with logarithmic $L$. This is an asymptotic construction. The padded batch is far too large for routine execution.],caution:true)

#checked[`SumsetBatch.realize`, `DigitParallel.counts`, `SumsetWires.realize`, `SumsetBudget.bound` and `SumsetTheorem.certified`.]

#pagebreak()
#tag[16   /   A deterministic certificate]
= Checking the support assumption

The guarantee on page 12 assumes every selected set has size at most $S$. We can instead recognize *exactly which rows* satisfy that bound. This costs one logarithmic factor and no additional attention layer.

#note([Example of aliasing], [For $x=(0,1,2)$ modulo $27$, target zero selects integer sums zero once and three twice. The first two moments are $(3,6)$. They also describe mass three at the single point two. A decoder that simply assumes $S=1$ could miss the self-match.])

Keep the set $E_i=brace.l (j,k) : x_i+x_j+x_k equiv 0 mod N brace.r$ unchanged. For $h>=0$ form the integer truncations
$ a_j(h)=floor(x_j/2^h), quad
  T_h=brace.l a_j(h)+a_k(h) : (j,k) in E_i brace.r. $
For $M<=2^b$, $T_b$ contains only zero or is empty. At the other end $T_0=cal(S)_i$.

== Two bounds in opposite directions

- On revealing one bit, a pair sum $z$ can yield only $2z$, $2z+1$ or $2z+2$. Therefore $abs(T_h)<=3 abs(T_(h+1))$.
- For a full sum $z=x_j+x_k$, the sum of the truncated terms is either $floor(z/2^h)$ or $floor(z/2^h)-1$. The difference is the carry out of the discarded bits. Therefore $abs(T_h)<=2 abs(T_0)$.

All truncations are functions of individual input tokens. They can be sent as separate payloads under exactly the same scores. The addresses must still come from the original low digits or the original rank or position. Truncating the addresses too would change $E_i$ and invalidate both bounds.

#checked[`PrefixSums.base`, `PrefixSums.refine` and `PrefixSums.coarse`. The use of successively finer candidates is related to the halving strategy in #link(bn+"#page=5")[Bringmann and Nakos, Deterministic and Las Vegas Algorithms for Sparse Nonnegative Convolution].]
#pagebreak()
#tag[17   /   Parallel verification]
= Detect the first overflow

Set $T=6S+1$, $b=max(2,ceil(log_2(max(N,M,T))))$ and $L=30b$. Apply the moment construction with capacity $T$. For every $h=0,dots,b$ use payload $a_j(h)$ and the original low address. Recover a tentative histogram from $2T$ moments at each level and let $u_h$ be the number of its nonzero entries. A failed sparse inversion may give an arbitrary default.

#note([Acceptance rule], [Require $u_h<=2S$ at every level and $u_0<=S$. If the row passes, return the count from the full-resolution channels, with the same two diagonal corrections. Otherwise flag the row.])

== Why both directions hold

If $abs(T_0)<=S$, every level has support at most $2S<=T$. Every decoded width is therefore correct and the row passes.

Conversely, suppose the row passes. At level $b$, support is at most one, so the decoder is reliable. If it is reliable at $h+1$, acceptance implies $abs(T_(h+1))<=2S$. The next support is at most $6S<=T$. Its decoder is therefore reliable too. At zero the support is at most $S$, and we can use the per-row counting result. This reasoning handles $S=0$ since the measuring capacity is still one.

== The price of checking

The network computes all levels at once, with three branches as on page 12. The number of heads stays $3(96L+3)$. Width becomes $(b+1)3(12S+3)(288L+9)$. Thus
$ W<= 3.888 dot 10^14 (S+1)b^4. $
The deterministic outcome is exact counts on qualifying rows, with no assumption on the other rows. This is distinct from the random-prime guarantee on page 15, where an eligible row can remain unresolved by chance.

#checked[`PrefixCheck.exact`, `PowerBatch.slice`, `RowMatch.correct`, `PrefixNetwork.detects`, `PrefixStack.correct`, `PrefixBudget.dimensions` and `PrefixTheorem.cube`.]

#pagebreak()
#tag[18   /   Precision and interpretation]
= What the word budget includes

The widths count feature, dot-product and output dimensions. Head count includes all reference halves and copy heads. Each product bound uses $768L$ bits per word for the associated grid parameter. For the padded prime jobs this parameter is at most 84 times the public bit bound of page 14. The network formulas are conservative. Their constants are not estimates for a trained model.

== Temporary registers

Write $Z=R^192$. A stored real coordinate is an integer divided by $Z$. Complex multiplication can use denominator $Z^2$ and two signed products per real coordinate. In grid mode, softmax probability division needs at most $Z^2$ in the numerator. Even bounding a returned head numerator by $2^(384L)$, recovery of a flag-normalized sum uses at most $R dot 2^(384L) Z$.

For each Fourier combination there are at most $R^5$ terms per slot. Coefficients have magnitude at most $R^130$ after rounding, and a recovered complex moment has magnitude at most $R^6$. The triangle inequality bounds a partial numerator by $R^141 Z^2$. There are at most three slots per branch. The local channel products on pages 8 and 12 have a smaller bound of $R^2 Z^2$ on the sum of product magnitudes. The integer weights are already included in that estimate. These quantities fit the stated budget with a sign bit to spare.

When evaluating powers and binomial coefficients, use modular multiplication and Pascal addition, reducing between operations. A residue product is below $ell^2$. A finite inverse table can replace the entire histogram calculation. Its size is uncharged.

#note([Verification boundary], [Lean checks the numerical inequalities used for recovery, the attention identities, and the dimension and cost formulas. The register accounting here is a paper argument. Exact internal real operations in boundary mode are part of the model. Neither model bounds the gate count of the local map.],caution:true)

#checked[For the inherited scalar estimates see `HeadError.head_error`, `RangeBudget.approxMoment_bound`, `HeadWords.output` and `RealWords.alphabet`. Volume I gives the derivation of the phase coefficients.]
#pagebreak()
#tag[19   /   Reproduction and scope]
= What the independent checks exercise

The companion project includes one combined Lean source, separate modules, axiom reports and numerical checks. The finite experiments use independent count oracles. The two grid simulations use integer arithmetic for dyadic operations and interval arithmetic for the transcendental constants. They use smaller valid grid parameters than the worst-case schedules.

#gridtable((32%,68%),
  [Script],[Observed checks],
  [`check_channels.py`],[9,130 inputs, 42,276 rows and 380,484 Fourier readouts. All nine ablations triggered discrepancies.],
  [`check_channels_grid.py`],[15 inputs and 2,322 channel readouts, including 195 comparisons of vector and scalar transforms.],
  [`check_moment_sums.py`],[5,755 inputs and 20,983 rows. Two independent field decoders agreed on 2,461 inputs.],
  [`check_moment_grid.py`],[15 inputs and 46 rows. All 690 lifted integer checks passed before field reduction.],
  [`check_sumset.py`],[538 inputs. The integer tests exercised 925,200 encoded carry jobs, including examples exceeding the promise.],
  [`check_prefix.py`],[869 inputs and 3,939 rows. The check certified 1,413 rows and flagged 2,526. In 243 inputs the two outcomes coexisted.],
)
#caption[The prime checks use integer count subroutines and omit ignored padding. The prefix checks use exact field convolutions. Neither test materializes the full bank of Fourier matrices. The source proofs connect those operations to attention.]

== What remains open

The quadratic family on page 13 defeats a fixed low-residue support bound. Arbitrary inputs can also have quadratically many different pair sums. A method for all rows at $M=N^3$ or $N^4$ must handle these cases too. The results above establish restricted cube-root bounds. They do not resolve the unrestricted depth question or a depth–width tradeoff for every exponent.

#checked[For an audit, inspect the definitions of `DigitTheorem.small`, `MomentDecode.support` and `SelectedSums.sparse` next to the theorem statements. `PrefixTheorem.answer` specifies exactly which rows receive counts.]
