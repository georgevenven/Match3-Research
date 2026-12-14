#import "style.typ": *
#show: book.with("V", "Vocabulary and diversity", "The cost of Match3 as input diversity changes")
#set text(size: 13pt)
#set par(leading: .69em, spacing: 1.02em)
#let clv = "https://doi.org/10.4230/LIPIcs.CCC.2019.14"
#let bfn = "https://arxiv.org/pdf/2107.07625"
#tag[Volume V   /   Depth, diversity and vocabulary]
#hero[The cost of Match3 as \ input diversity changes]
#lead[Repeated symbols shrink a search space. They also reduce the number of distinct rows available to share work. The balance between these effects determines the largest capacity used by a five-layer construction.]

An input of length $N$ contains $D$ distinct residues modulo $M$. For every row, count the ordered pairs completing its value to zero. We consider two rules, one allowing reuse and one requiring three different indices.

#note([Five layers], [For inputs of diversity $D$, a position-free transformer suffices with
$ W = tilde(O) (min(sqrt(D), M/D)). $
Without any diversity promise, one fixed network suffices with
$ W = tilde(O) (min(sqrt(N), M^(1/3))). $
The product $W$ charges width, word length, heads and depth. The tilde suppresses powers of $log(N+M)$.])

== A comparison with one layer

With exact softmax means followed by individual coordinate rounding, the one-layer cost of *exact counting* is, up to logarithmic factors,
$ 1+min(D,(M-D)+(N-D)). $
The two differences count missing symbols and extra copies. With rounding inside attention we also obtain a sharp transition for the *Boolean* problem. Above half the alphabet, a match can be forced by diversity alone.

#note([Scope], [The five-layer bound is an upper bound. Its integer optimum is exact for the two capacity tests used here. Optimality among all multilayer transformers and subpolynomial cost on general inputs remain open.],caution:true)

#checked[Start with `DiversityModel.worst`, `HistogramMatrix.sandwich`, `GridMatrix.decision` and `WindowGap.separation`. All five-layer results allow arbitrary shared local maps.]

#pagebreak()
#tag[01   /   The scaling law]
= Where the two costs meet

Write $M=N^alpha$ and $D=N^beta$ for $N>1$. Feasibility means $0<=beta<=min(1,alpha)$. For the continuous upper bound, the exponent of $N$ is
$ gamma(alpha,beta)=min(beta/2,alpha-beta). $
It increases until $beta=(2 alpha)/3$ and then decreases, provided the meeting point is feasible. The maximum is $min(1/2,alpha/3)$.

#let plot(caption, xmax, ymax, step, knots, xlabels, ylabels, tip, xp, yp, axis) = block(width: 100%)[
  #set text(font:sans, size:9.3pt, fill:muted)
  #text(size:10.4pt,weight:800,fill:ink,caption)
  #v(9pt)
  #box(width:220pt,height:159pt)[
    #let X(x) = 24pt + x/xmax * 181pt
    #let Y(y) = 120pt - y/ymax * 111pt
    #for j in range(0,5) {
      let y = j * step
      place(top+left,dx:X(0),dy:Y(y),line(length:181pt,stroke:.54pt+stroke1))
      place(top+left,dx:0pt,dy:Y(y)-5pt,box(width:19pt,align(right,ylabels.at(j))))
    }
    #for (x,label) in xlabels {
      place(top+left,dx:X(x)-15pt,dy:126pt,box(width:30pt,align(center,label)))
    }
    #place(top+left,dx:X(xp),dy:Y(yp),line(length:120pt-Y(yp),angle:90deg,stroke:(paint:orange,thickness:.75pt,dash:"dashed")))
    #for j in range(1,knots.len()) {
      let (x0,y0)=knots.at(j - 1)
      let (x1,y1)=knots.at(j)
      place(top+left,line(start:(X(x0),Y(y0)),end:(X(x1),Y(y1)),stroke:(paint:sea,thickness:2.35pt,cap:"round")))
    }
    #place(top+left,dx:X(xp)-3pt,dy:Y(yp)-3pt,circle(radius:3pt,fill:orange))
    #place(top+left,dx:X(xp)-39pt,dy:Y(yp)-17pt,box(width:78pt,align(center,text(fill:orange,weight:700,tip))))
    #place(top+left,dx:24pt,dy:143pt,box(width:181pt,align(center,axis)))
  ]
]
#grid(columns:(1fr,1fr),gutter:19pt,
  plot([For a fixed vocabulary, $alpha=1$],1,.42,.1,((0,0),(2/3,1/3),(1,0)),((0,[0]),(.333,[1/3]),(2/3,[2/3]),(1,[1])),([0],[.1],[.2],[.3],[.4]),[peak 1/3],2/3,1/3,[Diversity exponent $beta$]),
  plot([Worst case at each vocabulary size],3,.60,.125,((0,0),(1.5,.5),(3,.5)),((0,[0]),(.75,[.75]),(1.5,[1.5]),(2.25,[2.25]),(3,[3])),([0],[1/8],[1/4],[3/8],[1/2]),[cap 1/2],1.5,.5,[Vocabulary exponent $alpha$]))
#caption[Both vertical axes show the exponent in the five-layer upper bound. On the right, the length constraint first becomes active at $M=N^(3/2)$. The curves omit logarithmic factors.]

#gridtable((21%,31%,24%,24%),
  [Vocabulary],[Diversity at peak],[Five layers],[One layer#super[1]],
  [$N$],[$N^(2/3)$],[$N^(1/3)$],[$N^(2/3)$],
  [$N^(6/5)$],[$N^(4/5)$],[$N^(2/5)$],[$N^(4/5)$],
  [$N^(3/2)$],[$N$],[$N^(1/2)$],[$N$],
  [$N^2, N^3, N^4$],[$N$],[$N^(1/2)$],[$N$],
)
#caption[#super[1] One-layer exact counting at the indicated diversity, up to logarithms. At fixed $M=N$, a permutation with $D=N$ has a known histogram. The one-layer counting cost there is only polylogarithmic.]
== A fixed length

Take $N=M=2^30$. At $D=2^10$ the block method needs 32 slots. At $D=2^20$ the two methods each need 1,024. At $D=2^30$ a single Fourier slot per distinct symbol suffices. The last comparison uses three differently sized networks.

#checked[`DiversityScale.regime`, `DiversityScale.crossover_exact`, `DiversityScale.exponents`, `DiversityGap.local_rates` and `DiversityGap.uniform_rates`.]

#pagebreak()
#tag[02   /   Definitions]
= What the bound measures

Take $N,M>=1$, $x in (ZZ/M ZZ)^N$, and write $n_a$ for the multiplicity of residue $a$. Let $X=\{a:n_a>0\}$ and $D=abs(X)$. The two outputs at $i$ are
$ C_i = sum_(j,k) bold(1)[x_i+x_j+x_k=0], quad
  C'_i = sum_(j,k) bold(1)[x_i+x_j+x_k=0] bold(1)["distinct"(i,j,k)]. $
The equality is modular. Both sums count ordered pairs. A Boolean answer tests positivity. Two copies of the same symbol can occupy different indices.

== Architecture

Each row starts with a function of its own value. Every attention block has $H$ heads and matrices of side $m$. For row states $u_i$, the scores are $s_j=(Q u_i) dot (K u_j)$, and $v_j$ is a coordinate of $V u_j$. Heads use every source row. Sum the head outputs, then apply a shared local map. Disjoint columns allow the map to see the individual head coordinates.

There is no positional input, extra row, masking oracle or external memory. A state needed later travels through a head. The mathematical model permits arbitrary functions of the data at one row. This includes finite lookup tables. Their size, evaluation time and training cost are outside $W=m p H ell$, where $p$ is the scalar word budget and $ell$ the number of attention blocks.

== Two numerical conventions

Set $R=2^L$, $S=R^192$, $q(y)=floor(S y)/S$. For the output-rounded head return
$ q((sum_j exp(s_j) v_j)/(sum_j exp(s_j))). $
For the fixed-grid head set $e_j=q(exp(s_j))$, $Z=sum_j e_j$, and return
$ sum_j q(q(e_j/Z)v_j). $
The latter uses unshifted logits. The constructions ensure positive denominators. Floor acts on each real coordinate, including negative ones.

#checked[`PosFree.Model`, `PosFree.cost`, `FullHead.head`, `RealHead.head`, `PortCompiler.output` and `TraceWords.Fits`. The trace counts stored scalars. It excludes arithmetic inside a local map or a primitive.]

#pagebreak()
#tag[03   /   A common layout]
= One capacity, two ways to use it

For $1<=B<=M$, set
$ L=6 max(2,ceil(log_2(max(N+1,M)))), quad H=192(L+1)+1. $
Volume IV constructs a five-block network of width $m=H(2(L+3)+3B+48)$ and word budget $p=768L$. Its cost is bounded by
$ 5 m p H <= 10^10(B+L) L^3. $
The network counts at every position if $D<=B^2$ or $M<=B D$. It works for either policy and either numerical convention. Here is how the two inequalities arise.

#flow(([1 · Multiplicity],[Copies per value]),([2 · Addresses],[Rank and diversity]),([3–5 · Parallel work],[Blocks or Fourier sums]))

== The first two blocks assign addresses

An equality head uses the three-dimensional dot product
$ (-192 L a^2,384 L a,-192 L) dot (1,b,b^2)=-192 L(a-b)^2. $
With grid rounding, sources off the label have zero mass. With exact internal means, their mass is exponentially small. For a known nonempty class of $c$ rows and integer payloads in $[0,R]$, multiply the mean by $c$ and round. The certified error is below $1/4$. For a constant payload within the class, rounding its mean suffices.

In the first block, heads compare all binary prefixes simultaneously. Their two value columns indicate the next bit. Starting with the public population $N$, a local descent recovers the child counts and eventually the multiplicity $n_x$. In the next block, add columns weighted by $floor((N+1)/n_x)$. On any complete prefix cell with distinct support $U$, their sum is
$ (N+1)abs(U)-sum_(a in U)((N+1) mod n_a). $
The loss is at most $N$. Ceiling division by $N+1$ recovers $abs(U)$. The root gives $D$. The smaller sibling cells along the path give the rank of the symbol.

All copies of a value have one address. Every address $0,...,D-1$ is represented. The remaining blocks switch together using the computed value of $D$.

#checked[`CubeModel.certified`, `CubeModel.budget`, `MeanOps.recover`, `RankInit.correct`, `RankInit.onto` and `PortTrace.fits`.]

#pagebreak()
#tag[04   /   The increasing branch]
= The cost of gathering blocks

Suppose $D<=B^2$. Set $G=floor(sqrt(D))$, $b=ceil(D/G)$. The sorted support has $G$ consecutive blocks of capacity $b$, with a possibly shorter last block. Since $G^2<=D<(G+1)^2$, we have $G<=B$ and $b<=G+2<=B+2$.

== Why there are enough workers

For a fixed ordinary sum $t in \{0,M,2M\}$, consider triples of block indices. Subtract the minimum index from each coordinate. This leaves a triple with one or more zeros, the origin of a diagonal
$ (u+s,v+s,w+s), quad min(u,v,w)=0. $
In block three every row receives the maximum and the population of every support block. Along any diagonal only the *first* triple whose maxima sum to at least $t$ can work. Earlier ones are too small. At every later triple each minimum exceeds the corresponding maximum at the chosen triple.

There are three choices of zero coordinate and $G^2<=D$ choices of the other two indices. Each rank supplies one worker running the three faces and three possible sums in parallel. A fixed rule assigns each valid ordered triple to just one of these jobs, including when several indices tie for the minimum.

== Fetching and returning counts

Block four gathers the candidate blocks. A worker can inspect all values in its three blocks using local computation. For target value $a$, a pair of values $b',c$ has weight $n_(b') n_c$ under reuse. The strict weight is
$ (n_(b')-bold(1)[b'=a])_+ (n_c-bold(1)[c=a]-bold(1)[c=b'])_+. $
In block five, each of $h$ identical workers sends its contribution times $floor(T/h)$ with $T=N^3+1$. Total loss relative to $T$ times the true answer is at most $N dot N^2<T$. Ceiling division gives the exact result.

#note([Capacity], [The increasing cost comes from gathering whole blocks. Volume II gives the ownership and routing details. The worker argument limits exhaustive covers of this form. It does not limit algorithms that aggregate pairs algebraically.])

#checked[`SmallBank.sizes`, `TrimWire.exact`, `SmallCount.after_rank`, `PortSparse.correct`, `WeightedReturn.recover` and `CoverBarrier.cover`.]

#pagebreak()
#tag[05   /   The decreasing branch]
= A frequency per rank and channel

Suppose $M<=B D$. Put $a=min X$, $z_j=x_j-a$ and $chi_f(z)=exp(2 pi #ci f z/M)$. Block three fetches $a$ and $n_a$ from rank zero. The copies of $a$ split a reference payload of one equally. Their source coordinate is zero, so each Fourier head assigns them score zero. Dividing a data coordinate by the reference coordinate undoes the softmax normalization.

== One score matrix serves many columns

Write $r$ for a rank and $c=0,...,B-1$ for a channel. Each frequency $f<M$ has one representation $r+c D$. At block four a row queries $r$, and the source for channel $c$ sends $chi_(c D)(z_j)$. The ideal output is
$ F_(r+c D) = sum_j chi_r(z_j) chi_(c D)(z_j). $
Only the values vary with $c$. Thus $B$ multiplies the width once. It leaves the head count unchanged.

In block five let a row of rank $r$ and multiplicity $h$ send $F_(r+c D)^2/h$ when $r+c D < M$, and zero otherwise. Query $u=x_i+2a$ against rank keys. Multiply each returned column by $chi_u(c D)$, sum and divide by $M$. The copies cancel the factor $1/h$. Orthogonality gives
$ 1/M sum_(f=0)^(M-1) chi_u(f) F_f^2 =
  sum_(j,k) bold(1)[u+z_j+z_k=0] = C_i. $

== Correcting for repeated indices

Two linear versions in parallel count $U_i=abs(\{j:2x_i+x_j=0\})$ and $V_i=abs(\{j:x_i+2x_j=0\})$. The first uses sources $z_j$ and query $2x_i+a$, the second sources $2z_j$ and query $x_i+2a$. Return
$ C'_i=C_i-2 U_i-V_i+2 bold(1)[3x_i=0]. $
This removes the three equality events on indices. Multiplicities of equal values survive wherever the chosen indices differ.

#checked[`RankCenter.correct`, `RankPacking.pack`, `RankFourier.signal`, `RankReadout.finish`, `RankJobs.correct` and `RankStack.counting`.]

#pagebreak()
#tag[06   /   Numerical guarantee]
= The real softmax implementation

For clarity, the complex expressions on the previous page describe sums to approximate. Each head uses ordinary real scores and real payloads. For $0<=u,z<M$ put
$ T = sum_(t=0)^(L-1) "bit"_t(u) ((2^t z) mod M), quad theta = T / (4 L M). $
We have $T equiv u z mod M$ and $0<=theta<=1/4$. Hence $chi_u(z)=v^(-8 pi #ci L)$ for the positive real $v=exp(-theta)$.

== Approximation and normalization

Expand the degree-$48L$ binomial truncation in $1-v$ into powers of $v$. The sum of coefficient magnitudes is at most $2R^128$, and the uniform error is at most $R^(-10)$. For degree $h$, a score uses the dot product above with the slope $q(-h/(4 L M))$. The exact reference mass is one before payload rounding. After multiplying by the normalizer, its returned coordinate differs from one by at most $R^8/S$. Thus the local division is safe.

For complex grid payloads bounded by $V<=4R^2$, the rounded linear combination approximates the desired Fourier sum within $2/R^24 + N V/R^10$. Volume IV gives the estimates for both head rules.

#gridtable((66%,34%),
  [Error after each operation],[Bound],
  [Forward sum, including input phase rounding],[$R^(-7)$],
  [Squaring, copy division and payload rounding],[$R^(-5)$],
  [Synthesis, before the final phase],[$2/R^4$],
  [Synthesis, after multiplying by the final phase],[$5/R^4$],
)
With $B<=M$, the last grid rounding and the $B$ channels cost at most
$ 1/R^10+(5 B)/(M R^4)<1/2. $
Round each job to the nearest integer before subtracting the diagonals. The proof treats the rounded exponential as a numerical primitive. An implementation of that primitive in bounded time is a separate issue.

#checked[`PhaseKernel.kernel_error`, `PhaseKernel.weight_budget`, `AnchorHead.error`, `AnchorBank.error`, `RankMargins.final` and `RankReadout.close`.]

#pagebreak()
#tag[07   /   Exact capacity]
= A worst case on the integer lattice

For a known diversity, the least integer passing either test is
$ b(M,D)=min(ceil(sqrt(D)),ceil(M/D))=ceil(min(sqrt(D),M/D)). $
The first continuous term is smaller exactly when $D^3<=M^2$. They coincide at $D=M^(2/3)$. For the unrestricted problem the feasible integer range ends at $min(N,M)$.

== Theorem 1  ·  No promise on diversity

Define $c(M)$ as the least positive integer $b$ such that $M<=b(b^2+1)$. Then
$ U(N,M) := max_(1<=D<=min(N,M)) b(M,D)
   = min(ceil(sqrt(N)),c(M)). $
Indeed, $N<=B^2$ guarantees the block test everywhere. Otherwise the first diversity above the block cutoff is $B^2+1$. If $M<=B(B^2+1)$, the Fourier test holds there and at every larger diversity.

Conversely, suppose $B>=1$ and both inequalities fail. Then $D=B^2+1<=min(N,M)$ is feasible and fails both tests. Realize this diversity by cycling the symbols $0,...,D-1$ until the length is $N$. The case $B=0$ fails already at $D=1$. In particular, one maximizing diversity is
$ D_*=(U(N,M)-1)^2+1. $

#note([The integer correction], [Writing $V=min(sqrt(N),M^(1/3))$, we have $ceil(V)-1<=U<=ceil(V)$. The first inequality uses $B(B^2+1)<=(B+1)^3$. The second uses $B^3<=B(B^2+1)$.])

For $N=5, M=10$, capacity two handles $D<=4$ by blocks and $D=5$ by ten Fourier slots in total. Rounding up $root(3,10)$ would allocate three. This extra slot is unnecessary.

#checked[`Diversity.local_le`, `Diversity.maximum`, `Diversity.minimax`, `DiversityBand.attainable`, `DiversityScale.upper`, `DiversityScale.lower` and `DiversityModel.necessary`. Minimality refers to the capacity predicate.]

#pagebreak()
#tag[08   /   What must be known in advance]
= A network for a range of diversities

Given $1<=A<=Z<=min(N,M)$, promise only that $A<=D<=Z$. The network knows $N,M$ and the chosen capacity. It learns the actual diversity through its first two blocks.

== Theorem 2  ·  A sharp interval formula

The smallest capacity passing the construction's test throughout the interval is
$ B_(A,Z) = min(ceil(sqrt(Z)), c(M), ceil(M/A)). $
If $Z<=B^2$ every input takes the block path. Otherwise the smallest diversity needing the Fourier path is $max(A,B^2+1)$. The condition there is
$ M<=B max(A,B^2+1). $
This is equivalent to $M<=B A$ or $M<=B(B^2+1)$. These three tests give the formula, including the cases of a singleton interval and of no advice.

== How precise must the promise be?

For $Z<=2A$, every $D$ in the interval satisfies
$ b(M,D)<=B_(A,Z)<=2 b(M,D). $
To see the upper bound, put $b=b(M,D)$. If $D<=b^2$, then $Z<=2D<=(2b)^2$. If $M<=b D$, then $M<=2b A$. Either way $2b$ suffices.

#note([Dyadic advice], [One can select the architecture using only $floor(log_2 D)$. The number of choices is at most $1+floor(log_2 N)$, so the selector takes $O(log log N)$ bits as $N$ grows. This is external size advice.])

A single fixed network for *all* diversities always pays for its full width. Computing $D$ allows a common choice of work inside that width. A saving in the architecture's charged size comes from selecting a smaller network before execution. The unrestricted schedule uses $U(N,M)$ and needs no advice.

#checked[`DiversityBand.iff_inputs`, `DiversityBand.near`, `DiversityBand.dyadic_range`, `DiversityModel.band`, `DiversityModel.pointwise`, `DiversityModel.worst` and `DiversityModel.price_eq`.]

#pagebreak()
#tag[09   /   The one-layer benchmark]
= Count the symbols that differ

The quantity controlling the one-layer bound is
$ K(N,M,D)=min(D,(M-D)+(N-D)). $
A sparse input is close to the zero histogram. A nearly full, nearly repetition-free input is close to the histogram that contains one of every symbol. Each viewpoint gives a different short description of the same data.

== Theorem 3  ·  Counting at a fixed diversity

With $L$ as on page 4, an actual one-block network has $H=2$, $m=4K+14$ and $p=768L$. It counts under either arithmetic convention. Conversely, any one-layer solver with nondecreasing coordinate quantizers of at most $2^p$ levels applied to exact means satisfies
$ K <= 1536 H m p + 6. $
The fixed-grid version, with the term bound defined on page 14, satisfies
$ K <= 12 H (m+1) (p+ceil(log_2 N)+2) + 6. $
Both lower bounds require only the output at a specified zero target on inputs of exactly the promised diversity. They allow position-dependent scores and values. The final integer readout may use every quantized coordinate of every head.

== How many coordinates can disagree?

Compare the histograms $f,g$ of two possible inputs. Each contains $D$ nonzero entries, so the difference is supported on at most $2D$ symbols. On the other hand, $M-D$ symbols are absent from $f$ and at most $N-D$ have multiplicity at least two. The same holds for $g$. Their difference therefore has support at most $2K$.

#note([A small example], [At $N=M=1000$ and $D=998$, only two symbols are absent and at most two are repeated. Thus $K=4$. Eight modular moments suffice, even though almost every symbol occurs. At $D=N=M$ the histogram is known and no moments are needed.])

#checked[`HistogramGap.defects_le`, `HistogramGap.disagreement`, `HistogramModel.upper`, `HistogramLower.lower`, `HistogramGrid.lower` and `HistogramMatrix.sandwich`.]

#pagebreak()
#tag[10   /   One-layer upper bound]
= Recovering the entire histogram

Choose a prime $P>N$, $P>=M$, $P<=2^L$. The existence proof uses an elementary prime count from central binomial coefficients. All powers in this section are reduced modulo $P$ before transmission.

#flow(([Each row],[Powers of its symbol]),([Uniform head],[Mean per power]),([Local readout],[Histogram and count]))

== An injective sketch

Use the $2K$ moments
$ s_t=sum_j x_j^t = sum_(a=0)^(M-1) n_a a^t quad "in" quad FF_P, quad 0<=t<2K. $
Powers at exponent zero equal one, including at zero. Suppose two histograms agree on this vector. Let $T$ be their disagreement set and $u=abs(T)<=2K$. The first $u$ equations read
$ sum_(a in T)(f(a)-g(a)) a^t = 0, quad 0<=t<u. $
This Vandermonde system is nonsingular since the elements of $T$ are distinct in the field. The weights agree in the field and hence as integers, because every multiplicity is at most $N<P$. The empty system is harmless when $u=0$.

== Two heads and no positions

An all-zero score head returns the mean of the reduced power representatives in each column. Multiply by $N$, round to the nearest integer and reduce modulo $P$. As on page 4, all integers are recovered exactly. The other head copies the query symbol, using the equality score with all copies sending the same value.

The local map can select any valid representative of the observed moment vector. All such representatives give the same multiplicities. It then uses the weight formula on page 5. No assumption on local inversion time enters the theorem.

#note([Fixed-grid bookkeeping], [The network has nonpositive scores and payloads of magnitude at most $4R^2$. Its integer mass and weighted-term ticks fit the hypotheses of the fixed-grid lower bound at $384L$ bits in the magnitude bound.])

#checked[`PalettePrime.choose`, `PaletteLayer.correct`, `HistogramGap.unique`, `MomentTree.recover`, `HistogramRead.correct`, `HistogramModel.trace` and `GridAttain.upper`.]

#pagebreak()
#tag[11   /   Counting lower bound]
= A hard family at exactly the promised diversity

Let $r=max(0,floor((K-1)/6))$. Alice and Bob hold two $r$-bit strings. Their goal is to detect a common one. The case $r=0$ is trivial. Put one fixed zero at the target. For $1<=j<=r$ assign one position to each party.

#gridtable((30%,35%,35%),
  [Private bit],[Alice's value],[Bob's value],
  [One],[$j$],[$-j$],
  [Zero],[$r+j$],[$-(2r+j)$],
)
Residues are taken modulo $M$. Since $6r+1<=K<=D<=M$, the region $plus.minus\{1,...,3r\}$ consists of $6r$ distinct nonzero symbols. The $2r$ variable positions always use different symbols. Among them, inverse pairs occur precisely at common one bits.

== Two choices for the fixed positions

*Many missing symbols.* If $M-D>=4r$, choose $D-2r$ different symbols outside the entire region, including zero. There is room since $M-6r>=D-2r$. Pad with $N-D$ more zeros. No variable symbol has an inverse among these fixed positions.

*Many extra positions.* Otherwise $N-D>=2r$, because $(M-D)+(N-D)>=6r+1$. Choose $D$ different fixed symbols including zero and the entire region. Pad with $N-D-2r$ zeros. Now every variable symbol has exactly one fixed inverse. This contributes $4r$ mixed ordered pairs for every choice of the two strings.

== Why the count reveals intersection

The fixed positions contribute a publicly known count under either policy. Add the constant mixed contribution. The answer strictly exceeds this baseline exactly when a common one exists. Every such pair uses two different, nontarget positions. Every input in either family has length $N$ and diversity exactly $D$.

#checked[`OrbitFrame.supply`, `OrbitTags.intersects`, `OrbitInput.diversity`, `OrbitInput.split`, `OrbitCount.unswitched`, `OrbitCount.detect` and `OrbitInput.count`.]

#pagebreak()
#tag[12   /   An exact mean with finite output]
= From one head to a comparison tree

At a fixed query, Alice and Bob can split the numerator and denominator of one softmax mean according to their private positions. Public positions are assigned once. With $C+E>0$,
$ (A+B)/(C+E)>=t quad "if and only if" quad A-t C >= t E-B. $
The left side of the last comparison is private to Alice, the right to Bob. The numbers may have arbitrarily high precision. On the finite family, ranking a monotone quantizer's attained outputs turns every rank test into an upper interval of attainable means. Binary search recovers the coordinate in at most $p$ comparisons. The readout thus costs at most $h=H m p$ comparisons.

== Why $r<=256h$

We recall the comparison-rectangle argument in Volume I, following an idea of #link(clv)[Chattopadhyay, Lovett and Vinyals]. For an $a$ by $b$ rectangle with $z$ disjoint pairs, a correct depth-$h$ tree satisfies
$ z^9 <= 16^r (100^9)^h (a b)^5. $
The claim is immediate for $a b<=2^r$. It holds at a leaf because an all-disjoint rectangle has at most $2^r$ pairs, by injectivity of bitwise union.

Assume failure. Bisect Alice's first comparison scores at a median, assigning ties to balance the sizes. Put Bob's scores at or below the median in one part and the rest in the other. Two opposite subrectangles have known answers to the first comparison. Induction on depth puts fewer than $z/100$ disjoint pairs in each.

The others use fewer Alice inputs. By induction at the same depth, their mass for side fractions $u,v$ is at most $z(u v)^(5/9)<=0.49z(u+v)$, since $u v<=2/3$. The fractions in this last bound sum to two over the two rectangles. Total mass is strictly below $z$, a contradiction.

At the root $a=b=2^r$ and $z=3^r$. Thus $(19683/16384)^r<=100^(9h)$ and $r<=256h$. Substituting the choice of $r$ gives the first lower bound on page 10.

#checked[`RankCode.code`, `RatioProtocol.simulate`, `DisjointCounts.rectangle`, `MedianSplit.split`, `Potential.combine`, `GT.lower`, `RealLower.lower` and `HistogramMatrix.lower`.]

#pagebreak()
#tag[13   /   Rounding inside the attention head]
= Two exchanges of integer sums

The comparison argument used the linear numerator and denominator of an exact mean. Fixed-grid attention rounds each normalized weight before applying it to the value. We can instead communicate the actual sums.

Let $e_j=q(exp(s_j))$. Assume the magnitude of each integer tick
$ S e_j quad "and" quad S q(q(e_j/Z) v_j) $
is bounded by $2^p$ on the promised inputs. Here $p$ is a bound on the magnitude exponent. Two extra bits and $ceil(log_2 N)$ bits provide sign and summation space. Write $lambda=p+ceil(log_2 N)+2$.

== A deterministic transcript

1. Both parties send one partial mass per head. The denominator is then public.
2. Both send one partial weighted sum per head and coordinate, applying the prescribed floors locally.
3. Adding the messages recovers every returned coordinate. The final map has everything it needs.

The total is at most $2H(m+1)lambda$ bits. For set intersection, the $2^r$ inputs $(a, overline(a))$ with a string and its complement must give different transcripts. If two coincide, both crossed inputs also share that transcript, because each second message depends only on one private input and the first exchange. At least one crossed input intersects. Hence $r<=2H(m+1)lambda$ and
$ K <= 12 H(m+1)lambda + 6. $

#note([Which precision assumption matters?], [The fixed-grid proof bounds intermediate integer summands. The exact-mean proof bounds the number of attained outputs of each monotone coordinate quantizer. Mixing multiple exact ratios before any coordinate rounding would require a different comparison argument.])

The two-head histogram upper bound admits both accounting conventions. For fixed-grid attention, its projected values and scores give the required tick bounds directly. No approximation to a communication transcript is needed.

#checked[`Message.unpack_sum`, `GridVisible.split`, `GridVisible.diagonal`, `GridVisible.lower`, `GridMatrix.natural`, `GridMatrix.count` and `GridAttain.safe`.]

#pagebreak()
#tag[14   /   Counting on an interval]
= One network without an exact diversity

Write $Q=N+M$. Over $A<=D<=Z$ the hardest one-layer parameter is
$ K_* = max_(A<=D<=Z) K(N,M,D)
     = min(Z,Q-2A,floor(Q/3)). $
To see this, $K$ increases up to the intersection of $D$ and $Q-2D$ and decreases thereafter. A maximizer is $max(A,min(Z,floor(Q/3)))$. Use this diversity in either lower bound.

== One sketch works throughout

Let $f,g$ be two possible histograms, with diversities $D_f,D_g$, and put $s=D_f+D_g$. The number of symbols on which they differ is at most
$ min(s,2Q-2s)<=min(2Z,2Q-4A,floor((2Q)/3)). $
Indeed the first term counts possible nonzero symbols, the second possible deviations from one. Thus $2K^+$ moments suffice for the whole interval, where
$ K^+ = min(Z,Q-2A,floor((Q+1)/3)), quad K_*<=K^+<=K_*+1. $
Use the same uniform and copy heads and permit representatives anywhere in the interval. Only two extra moment columns can be needed beyond the budget for the hardest individual diversity. On a singleton interval $K^+=K$.

== Theorem 4  ·  A depth separation on every costly interval

For $K_*>=4$ the five-layer capacity satisfies $B_(A,Z)<=ceil(sqrt(K_*))$. For each admissible $D$ either $D<=K_*$ or $M+N-2D<=K_*<D$. The latter implies $M<=2D$ since $N>=D$. Two Fourier slots suffice in that case.

Fix $e$ and $epsilon>0$. Uniformly for $M<=N^e$ and $K_*>=N^epsilon$, once $N$ is large enough the five-layer cost is strictly below every one-layer counting cost in the output-rounded matrix model. The upper product is $tilde(O)(sqrt(K_*))$, while the lower bound is linear in $K_*$. Both the matrix dimensions and the scalar alphabet are charged.

#checked[`HistogramWindow.maximum`, `HistogramWindow.bound`, `HistogramWindow.unique`, `WindowModel.upper`, `WindowModel.lower`, `WindowModel.fixed`, `WindowGap.slots_le_root` and `WindowGap.separation`.]

#pagebreak()
#tag[15   /   Decision versus counting]
= When every answer is yes

For Boolean Match3 there is no public baseline to subtract. A single match already answers yes. This makes the high-diversity end qualitatively different.

== Theorem 5  ·  The fixed-grid transition

Assume the one-layer tick bound on page 14, and write $lambda=p+ceil(log_2 N)+2$. We have the following alternatives for every fixed diversity. The first column gives the regime where the one-layer lower bound applies.

#gridtable((25%,20%,32%,23%),
  [Index policy],[Regime],[Lower bound],[Always yes],
  [Reuse],[$2D<=M$],[$D<=4 H(m+1)lambda+3$],[$2D>M$],
  [All distinct],[$2D<=M+4$],[$D<=4 H(m+1)lambda+7$],[$2D>M+4$],
)
Below the transition, thresholding the one-layer histogram count supplies the matching $tilde(O)(1+D)$ upper bound. Above it, a constant output suffices. Additive constants allow tiny exceptional sizes.

== A proof of forced matches

Fix a target $t=x_i$. The map $tau(a)=-t-a$ is an involution on the alphabet. If $2D>M$, then $X$ and $tau(X)$ intersect. A point in the intersection and its inverse supply a valid pair when indices can repeat.

For the strict policy remove the target *symbol* from $X$ as a sufficient precaution. Let the remainder be $Y$. It has $D-1$ elements and
$ abs(Y ∩ tau(Y))>=2(D-1)-M. $
A fixed point satisfies $2a=-t$. There are at most two such residues, since the ordinary representatives $2a$ lie in $[0,2M)$ and have one prescribed remainder. If $2D>M+4$, the intersection has at least three elements and therefore contains a nonfixed point. Its inverse is a different symbol and neither equals $t$. The resulting three positions are distinct.

#note([An important distinction], [At the same diversity, a Boolean answer can be constant while exact counts still encode many independent bits. The argument applies to every target, with arbitrary repetitions.])

#checked[`DecisionDense.overlap`, `DecisionDense.few`, `DecisionDense.reuse`, `DecisionDense.strict` and `GridMatrix.forced`.]

#pagebreak()
#tag[16   /   Tightness for grid heads]
= A single differing bit makes a match

In the two-exchange protocol of page 14, all $2^r$ equal-input pairs $(a,a)$ must have different transcripts if the function is inequality. A repeated transcript on $(a,a)$ and $(b,b)$ would give the same reply on $(a,b)$. Thus $r<=2H(m+1)lambda$. Two encodings prove Theorem 5.

== Reuse, up to half the alphabet

Suppose $2D<=M$ and $D>=2$. Let $r=floor((D-2)/2)$ and $c=D-2r in \{2,3\}$. Include $0,...,c-1$, targeting $1$. For $0<=j<r$, add
$ u_j=c+2j+a_j, quad M-1-v_j, quad v_j=c+2j+1-b_j. $
The low symbols are below $D$. The high ones are at least $M-D$. They give exactly $D$ distinct symbols. Repeat the list to fill $N$ positions. A complementary pair for target $1$ has the form $u,M-1-u$. It must cross the two sides and have $u_j=v_j$, equivalent to $a_j!=b_j$. This pair already has three distinct indices including the target.

== Strict, up to two more symbols

Suppose $2D<=M+4$ and $D>=6$. Put $q=D-2$, $r=floor((D-6)/2)$ and $c=q-2r in \{4,5\}$. Work in coordinates $x=y+1$. Target $y=-3$, so a match requires $y_j+y_k=0$. Include $q$, the interval $0,...,c-1$, and the variable symbols $u_j,-v_j$ from the same formulas. Use extra copies of $y=1$ for padding.

These $D$ symbols are distinct before padding, since $2q<=M$ and the negative variable symbols have magnitudes in $[4,q)$. The target is excluded. Zero appears once, as does $q$ if $2q=M$. Neither can form a fixed-point pair. Padding has no inverse. The only remaining possibility is $u_j=v_j$. Thus both encodings realize inequality, and inserting $r$ gives the two constants on page 16.

#checked[`GridVisible.diagonal`, `HalfTags.injective`, `HalfLine.correct`, `HalfLine.lower`, `StrictTags.inj`, `StrictLine.correct` and `StrictLine.lower`.]

#pagebreak()
#tag[17   /   Where the model matters]
= What survives exact internal arithmetic

Two comparisons of unrestricted real numbers decide equality of bit strings, by comparing their integer codes in both directions. Consequently the preceding transcript count gives no comparable lower bound for exact means. An intersection family still gives a quantitative result under both index rules.

== Theorem 6  ·  Boolean output from rounded exact means

With the head semantics of page 13, suppose the layer decides Match3 on every length-$N$ input of diversity $D$. Then
$ min(D,max(0,M-2D)) <= 512 H m p + 6. $
In particular, if $M>=(2+epsilon)D$ for fixed $epsilon>0$, one layer requires order $D$ visible bits up to constants and the additive allowance.

*Proof.* The result is immediate when $M<2D+5$. Otherwise put
$ r=min(floor((D-1)/2),floor((M-2D-5)/2)). $
Use the $2r$ variable symbols from page 12 in centered coordinates $y$. Take $D-2r$ consecutive fixed symbols beginning at $3r+3$, and cycle through them for padding. Set $x=y-(r+1)$ and target the first fixed symbol. Its new value is $2(r+1)$, so an accepting pair must sum to zero in the centered coordinates.

The largest fixed symbol is $D+r+2<M/2$. Every magnitude is strictly below half the modulus and none is zero. No fixed symbol or its negative occurs among the variable tags. Thus the target accepts exactly when Alice and Bob share a one. Apply $r<=256 H m p$ from page 13 and undo the floors.

#note([At the boundary], [Take $N=D=8$, $M=12$. In the strict encoding on page 17, use $q=6$, $r=1$, $c=4$. Equal zero bits give the centered list $(-3,6,0,1,2,3,4,-5)$. The target has no legal pair. Changing Bob's bit replaces $-5$ by $-4$ and creates the pair $4,-4$. Reuse always succeeds at this diversity.])

#checked[`DecisionTags.answer`, `DecisionLine.diversity`, `DecisionLine.correct`, `DecisionLower.reduction` and `DecisionLower.lower`.]

#pagebreak()
#tag[18   /   A separate algebraic test]
= How many different sums are there?

Diversity alone says little about the number of sums of two symbols. For example, $D$ consecutive integers give $2D-1$ distinct sums. In a large alphabet, $D$ symbols can instead give $D(D+1)/2$. A second formal result tests this property directly.

== Proposition  ·  Reconstruction with an exact overflow signal

Use ordinary representatives and write $S=X+X$ for their integer sumset. Let $T=b D$. From $X$ and its multiplicities, a deterministic finite-field procedure returns all ordered counts if $abs(S)<=T$ and reports overflow exactly otherwise. For $b^3<=N$ the formal schedule uses a prime of $O(log(N+M))$ bits.

*Proof.* Choose a prime $P>N^2$ with $P>=2M$. For successively finer prefixes $a_j=floor(x_j/2^h)$, form the power sums $F_t=sum_j a_j^t$ by expanding $sum_(z in X) n_z/(1-floor(z/2^h)Y)$ at $Y=0$. The moments of the ordered pair sums are
$ sum_(j,k) (a_j+a_k)^t = sum_(u=0)^t binom(t,u) F_u F_(t-u). $
At the coarsest level the only candidate is zero. Refining one bit maps a previous sum $z$ to $2z,2z+1$ or $2z+2$. Discard candidates outside $[0,P)$. From as many moments as remaining candidates, invert the Vandermonde system. Distinct candidates stay distinct modulo $P$ and each count is at most $N^2$, so zero tests and all integer counts are exact.

Each final sum $s$ can give only $floor(s/2^h)$ or that number minus one at level $h$. Thus a table with more than $2T$ live keys proves overflow. Otherwise the next candidate list has size at most $6T$. At the finest level test $T$ directly. Read the counts at $w M-x_i$ for $w=0,1,2$ and apply the diagonal correction from page 6 if needed.

#note([Scope], [This is an algebraic procedure. Its tables and moment inversion have no end-to-end attention cost certificate here. For related sparse convolution techniques see #link(bfn + "#page=9")[Bringmann, Fischer and Nakos, Theorem 5].],caution:true)

#checked[`RationalMoments.correct`, `DoubleMoments.double_eq`, `MomentTree.recover`, `GlobalStep.coarse`, `GlobalRecover.exact`, `GlobalAccess.exact`, `GlobalReadout.correct` and `GlobalMatch.cube`.]

#pagebreak()
#tag[19   /   Verification and limits]
= What the results establish

The main conclusion holds without any promise on repetitions. At $M=N^alpha$, up to rounding the modulus, the exponent in the five-layer upper bound is $min(1/2,alpha/3)$. For polynomial vocabularies larger than $N$, these networks eventually beat the one-layer Boolean comparison bound of Volume II, even while producing exact counts. The proof uses one architecture for each $N,M$ and index policy.

== Independent checks

#gridtable((34%,66%),
  [Check],[Result],
  [Integer capacities],[1,063,120 pointwise cases, 24,960 uniform budgets and 231,990 intervals agreed with direct enumeration. The integer correction saved one slot in 1,575 uniform cases.],
  [One-layer arguments],[24,301 multisets and 336,266 histogram decodings passed. The two inequality encodings passed 43,648 and 4,080 string-pair checks.],
  [Five-layer arithmetic],[At the exact limits, 11 block inputs and 7 Fourier inputs gave 464 correct counts on 232 rows across both policies. Ball arithmetic certified 50,002 exponential floors.],
  [Sumset procedure],[Across 1,280 runs, all 551 returned tables were correct. The other 729 runs correctly reported overflow, including 137 early exits.],
)
#caption[See `check_diversity.py`, `check_capacity_grid.py` and `check_global.py`. The finite checks exercise arithmetic and edge cases. The general statements follow from the proofs.]

== The unresolved case

At $M=N^4$ and $D=N$, the Fourier path would require $N^3$ slots per rank. The block path still uses $ceil(sqrt(N))$. The capacity argument on page 9 constrains only this construction. It gives no obstruction to a different multilayer algorithm.

#link(sht + "#page=28")[Sanford, Hsu and Telgarsky, Conjecture 19] asks for a polynomial lower bound on a resource product. An upper bound with a positive exponent remains compatible with a smaller lower-bound exponent. The question of position-free subpolynomial cost for arbitrary input remains open here.

#checked[`DiversityGap.separation`, `WindowGap.separation` and `CubeModel.certified`. The companion project includes the modular Lean sources, one standalone edition, axiom reports and numerical checks.]
