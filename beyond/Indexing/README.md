# A linear query lower bound after one bidirectional attention pass

**Question.** If an encoder mixes the entire database once before seeing the query, how much must a later query read? We give a comparison lower bound for a position-free, rounded encoder. At modulus $N^2$ or $N^4$ it gives $Tw=\Omega(N)$ for $T$ adaptive probes returning $w$ bits each. It also covers dense adaptive reads with quantized outputs. At either modulus, giving the query an arbitrary additional $s$-bit summary of the entire input for free still forces $(s+1)(Tw+1)=\Omega(N)$.

This first construction uses repetitions. The [distinct-input theorem](sets.md) gives the same communication bounds when every label is different, including across two sets of prescribed sizes. It uses a smaller constant in the logarithmic feature budget. See also [the alphabet threshold](alphabet.md), [communication near twice the input length](buckets.md) and [the extension to low-rank position factors](rank-bias.md). The result concerns a restricted preprocessing model for [3SUM-Indexing](https://arxiv.org/abs/2203.09334). The usual problem allows arbitrary global preprocessing. The number of returned bits, local running time and total memory traffic are different resources.

[Positional extension](positions.md) · [Logarithm lemma](log-family.md) · [Lean proof for integer lines](SwapLine.lean) · [Replay](../../verification/swap-line.txt) · [Finite checks](check.py)

## 1. Model and conclusions

Given $x\in\mathbb Z_M^N$, a late query $z\in\mathbb Z_M$ asks if some $x_i+x_j=z$ modulo $M$. We allow either convention on reusing an index. The following encoder runs once before $z$ is supplied.

* Each of $H\ge1$ heads has fixed tables on the alphabet. For receiver $u$, sender $y$, head $h$ and scalar coordinate $o$ the score and value are
  $$
    s_h(u,y)=b_h(u)+q_h(u)\cdot k_h(y),\qquad v_{ho}(y).
  $$
  There are $d_h$ key coordinates and $m_h$ value coordinates, with $1\le d_h,m_h\le m$. Scores can be arbitrary real numbers. No positions enter the tables. A sender bias can be included in the key dimension.
* Each scalar is the exact normalized exponential mean over the whole array, followed by a floor on an affine grid. The offset and positive mesh $\epsilon$ may depend on receiver symbol, head, coordinate and public coins. The grid is fixed independently of the database given those arguments. For fixed $a\ge1$, the full value range is at most $N^a\epsilon$ and any distinct values differ by at least $N^{-a}\epsilon$. Section 7 removes the spacing assumption with a change of feature budget. No margin from a cut is assumed.
* Store an arbitrary local function of the symbol, address, public tape and quantized coordinates at each fixed address. It can retain the symbol. An optional extra $s$-bit string can be **any** function of the entire database and preprocessing tape. All access to this string is free. An input-dependent permutation of the fixed addresses is outside this model unless encoded in the string.
* For any public partition of the addresses, give the parties their respective records and the extra string. Suppose the query algorithm can be run using $C$ transmitted bits or comparisons in total. Each comparison asks if one party's arbitrary real number is at least the other's. Public coins and previous answers can be used throughout. The simulated query must have error at most $1/3$ on every database and every query, including any simulation error. Randomized preprocessing and query errors can be correlated across queries. The score and value tables of the first pass are deterministic.

Put $g=\log_2(256(a+4))$ and assume
$$
   Hm\le \frac{\log_2 N}{2g}.                                         \tag{1}
$$

**Theorem 1.** If $s=0$ and $M=N^2$ or $N^4$, then $C=\Omega(N)$. The same holds at $M=N$ with fixed head count and dimensions. The bound also holds in the designated-row version of bidirectional Match3, in which the query is minus the public designated symbol present in the input.

**Theorem 2.** At $M=N^2$ or $N^4$ we have $(s+1)(C+1)=\Omega(N)$ for late queries.

For fixed-address probes chosen from the public transcript, both parties know the address and only its owner needs to send the returned word. This gives $C\le Tw$ even with adaptive probes. For a dense normalized positive-weight read, compare the two signed subtotals at a cut, negating one. Binary search simulates a monotone $p$-bit scalar quantizer in $O(p)$ comparisons with exact ties. Each next query is public by induction. The bounds thus apply to the sum of returned bits in a mixture of such reads and probes. They also hold for any other controller satisfying the stated communication hypothesis.

### The point of the proof

The [earlier bidirectional simulation](../../sprint/Columns/logarithmic.md) varies the multiplicity of every private symbol. This leaves less room for disjointness bits. Here each private choice gets exactly one row. After making the choices we name a small number of **already occupied** labels, then randomize only their extra multiplicities and those of fixed references. The labels cost $o(N)$ bits and repetitions do not change a Boolean pair-sum answer.

The difficulty is to control ties when a change of multiplicity swaps two almost identical weighted contributions. A [relative approximation lemma](log-family.md) keeps the approximation error small even compared with their **difference**. A second approximation and one comparison search handle columns that are exactly or nearly uniform. We count unresolved cuts by an integer determinant, as in the [causal case](../Inference/README.md#invert-the-possible-cut). Here every direction preserves the total number of rows.

## 2. A family of inputs

Write $A=a+4$, $\Delta=8A\ln N$, $L=\lfloor M/100\rfloor$. Take the two integer alphabets $4L+[0,L)$ and $12L+[0,L)$. Use the [finite selection lemmas](../../sprint/Columns/logarithmic.md#2-two-finite-consequences-of-yaoyao) successively for every head in both directions. For clarity, a direction sends symbols from one alphabet to receivers in the other. With $W_y=\exp s_h(u,y)$, for all surviving senders and receivers, there are two fixed sender labels $z_0,z_1$ per head and direction such that
$$
 W_0\ge W_1\ge W_y,\quad W_i=W_{z_i}\ (i=0,1).
$$
The first domination selects $z_0$. Restrict senders to a most common pattern of equalities to its $m_h$ values. The second domination selects $z_1$ within that pattern. Threshold selection at $s_h(u,z_1)-\Delta$ makes *all* private senders near ($W_y\ge e^{-\Delta} W_1$), or all far ($W_y\le e^{-\Delta}W_1$), on the retained rectangle. In each coordinate either all values coincide with both reference values or the two reference values differ. The two references need not be distinct labels.

Per head and direction the receiver and sender losses are factors at most $2^{5d_h+1}$ and $2^{3d_h+m_h}$. Earlier conditions survive restriction. Thus each final alphabet has at least $L2^{-P}$ labels before removal of all reference labels, where
$$
 P=\sum_h(8d_h+1+m_h)\le 10Hm,\qquad 2^{2P}\le N^{10/g},\quad 10/g<1 .
$$
Remove the references and exclude the at most $4H^2$ offset sums arising from pairs of opposite references. Each excluded sum removes at most the smaller surviving size in pairs. Averaging over fewer than $2L$ sums gives an offset sum $v$ with $\Omega(L2^{-2P})$ disjoint pairs. This is $\omega(N)$ at $M\ge N^2$ and $\Omega(N)$ at $M=N$ with fixed dimensions.

Choose $n=4\lfloor cN/4\rfloor$ for sufficiently small fixed $c>0$, with $2n\le N/4$ and at least $3n$ pairs. Use both endpoints of the first $n$ pairs for the one alternatives of the parties' two $n$-bit strings. Use the left endpoints of the second $n$ pairs and right endpoints of the third $n$ pairs for their respective zero alternatives. At query $z=16L+v$ the only possible matching pairs are the first $n$. Each chosen endpoint's only potential partner belongs to its private pair. No two references match. Any multiplicities of the chosen symbols and references preserve the answer. Fill unused space with $37L$. The interval tags rule out any additional pairs even modulo $M$. For designated-row Match3 use $-z\bmod M$ for all filler positions, including the designated last row. It cannot participate in a matching pair either.

The layout starts with the two parties' $n$ private choices each, one occurrence per bit. Everything else will be public. After fixing the strings, each party communicates the labels and coefficients described next. The public extra slots include each fixed reference, each basis label, and one arbitrary active private label from each side. They can repeat, even if another slot has the same label. If there are $J$ slots, use independent public multiplicities uniform on $1,\ldots,B$ with
$$
 B=\left\lfloor N/(4J)\right\rfloor.
$$
Then insert the filler. If desired pad the list with reference slots to $J=\lfloor N^{0.85}\rfloor$ before sampling, making $B$ independent of the strings. We prove $J\le N^{0.85}$ for large $N$, so $B\ge N^{0.1}$. This random construction of the database precedes the model's own coins. It never depends on them or on any query answer.

For each public receiver label its coordinates are computed publicly by binary searches costing $O_a(\log N)$ exact comparisons per scalar, aggregating identical rows. One party includes all public terms. Put $r=\sum_h m_h$. The total cost of these searches is $O_a((J+1)r\log N)=o(N)$. Each side still has to compute the private records at its own addresses.

## 3. Uniform approximation at occupied labels

Fix a direction, head and coordinate. In the near case let $Y$ consist of the actually occupied private labels of that sender, together with $z_1$. Scale weights by $W_1$. Use
$$
 u_y=\ln(W_y/W_1)\in[-\Delta,0],\quad
 F_y=e^{u_y}(v_y-\theta),\quad
 H_y=F_y-F_{z_1},\quad
 G_y=H_y-(v_y-v_{z_1}).
$$
The letter $H_y$ denotes a difference, with unsubscripted $H$ reserved for the head count. Here $\theta$ can be any real cut in the range. We use raw table units for the construction of the functions. Rescaling to any receiver's mesh units multiplies the differences by a common factor.

**Lemma 3.** There is a common space of sender functions on $Y$ approximating each of $H_\bullet,G_\bullet$ within $\xi=N^{-4A}$ times *its own* sup norm, simultaneously for every retained receiver and cut. Its dimension $K$ is at most $N^{0.8}$ for large $N$. Naming $O(d_h+1)$ labels and a dimension suffices to specify all the functions.

**Proof.** Include monomials of degree at most $D=\lceil12\Delta\rceil$ in the differences of keys from $k_h(z_1)$, with multipliers $1$ and $v_y$. The degree-$D$ Taylor polynomial of the exponential on $[-\Delta,0]$ has error at most $(e/12)^{D+1}\le N^{-100A}$. Its error in approximating $e^u-1$ after subtracting one is at most $(1+\Delta)(e/12)^D$ times $|e^u-1|$, by $1-e^{-|u|}\ge |u|/(1+|u|)$ and the Taylor remainder. This handles $G_y=(e^{u_y}-1)(v_y-\theta)$.

Write $S=\|H_\bullet\|_\infty$, $M_0=\max_Y |v_y-\theta|$. If $M_0=0$, use zero. For $S\ge N^{-16A}M_0$ ordinary Taylor approximation suffices. Otherwise
$$
 |F_{z_1}|\ge N^{-8A}M_0-S\ge \tfrac12 N^{-8A}M_0,
 \qquad S/|F_{z_1}|\le2N^{-8A}.
$$
Thus all $v_y-\theta$ have the same strict sign. The logarithmic difference
$$
 h_y=u_y+\ln|v_y-\theta|-\ln|v_{z_1}-\theta|
     =\ln(1+H_y/F_{z_1})
$$
has norm at most $2S/|F_{z_1}|$, and $\|F_{z_1}h-H_\bullet\|_\infty\le 4N^{-8A}S$.

Let $b_0$ and $R_0$ be the midpoint and half-range of the values on $Y$, determined by two labels. If $R_0=0$ then $h=u$. Otherwise put $a_y=(v_y-b_0)/R_0$ and $t=R_0/(\theta-b_0)$. We have $|t|\le1-N^{-10A}$, since the distance from the cut to the nearest value is at least $|F_{z_1}|/2$ and $|\theta-b_0|\le M_0$. Now $\ln|v_y-\theta|$ differs from $\ln(1-ta_y)$ by a constant. Apply [the logarithm lemma](log-family.md) with $b=c=10A$ to the span of constants and key coordinates. The distance of that logarithm to this span is at most $\|h\|_\infty$. Adding the resulting functions gives the asserted relative bound, including when $S=0$.

There are at most $2\binom{D+d_h}{d_h}$ monomial functions, plus $\operatorname{polylog}(N)$ others. For large $N$, $D\le 67A\log_2 N$. The standard binomial estimate and monotonicity in $d_h$ yield
$$
 \log_2\binom{D+d_h}{d_h}
 \le \frac{\log_2 N}{2g}\log_2\big(e(1+134Ag)\big)<0.75\log_2 N.
$$
For the strict inequality use $A=2^g/256$, $g>10$ and $\log_2 g+0.6<g/2$. This proves the claim. $\square$

## 4. Transmitting the approximations

Take the feature matrix of Lemma 3 on $Y$. On any maximal independent set of rows of the matrix choose a column basis of maximum absolute determinant. Denote the basis labels by $P_0$ and call them pivots. Every column expands in them with coefficients bounded in absolute value by one, by replacing a column in the determinant. Transmit the pivot labels and the coefficients for the sum of the $n$ private columns, rounded to absolute error $\xi$. Each coefficient has magnitude at most $n$ before rounding. The reference is included in the basis selection but is not counted in this sum.

Here is why we may **evaluate the true functions at the pivots** without communicating any choice of approximation. For either $f=H_\bullet$ or $G_\bullet$, put $S=\|f\|_\infty$, $D_f=\max_{P_0}|f|$. An approximation in the span within $\xi S$ gives per-column interpolation error at most $(K+1)\xi S$, so $S\le K D_f+(K+1)\xi S\le K D_f+S/2$. The error on the whole private sum using the rounded coefficients is at most
$$
 n(K+1)\xi S+K\xi D_f\le 8NK^2\xi D_f\le \varepsilon D_f,
 \qquad\varepsilon=N^{-4A+4}.
$$
In particular if $D_f=0$ the sum is known exactly.

The communication and number of extra slots so far are $O_a(rN^{0.8}\log N)$ and $O(rN^{0.8}+H+1)$ respectively, including the extra labels for far cases. This proves the bound on $J$. All labels determining a feature space, including extrema and the greedy representatives from the logarithm lemma, are chosen before multiplicities or model coins. These auxiliary labels need not be sent, since the receiver evaluates only the true functions at the transmitted pivots. The receiver only needs to evaluate functions on the pivot labels. The construction is a communication protocol with unrestricted local computation.

Normalize each receiver's grid separately. Translate and divide values and cuts by the mesh so all in-range cuts are integers $k$ in $[0,U]$ for $U=\lceil N^a\rceil+2$, and each value has distance at most $U$ to each such cut. The order test for the floor is whether the full signed sum $\sum_y W_y(v_y-k)$, counting multiplicities, is nonnegative.

The receiver knows its own and all public terms. In a near coordinate the unknown private sum in $W_1$ units is
$$
 n(v_{z_1}-k)+\sum_{\rm private} H_y
   =n(v_{z_1}-k)+\sum_{\rm private}G_y+V_*/\epsilon,
$$
where $V_*=\sum_{\rm private}(v_y^{\rm raw}-v_{z_1}^{\rm raw})$ in original units is one real number shared across all receivers and cuts of that coordinate. Use intervals of radii $\varepsilon D_H$ and $\varepsilon D_G$ respectively. For the second test the receiver sorts both lists of implied endpoints for $V_*$ over all its actual receivers and cuts. There are polynomially many, and locating $V_*$ among them takes $O_a(\log N)$ comparisons, including equality. At each step the receiver knows its selected endpoint and the sender knows $V_*$. Exact real values are never sent. A lower endpoint at least zero accepts and an upper endpoint strictly below zero rejects. Thus a zero radius always resolves a cut. An unresolved cut has true full signed sum $F_k$ in $W_1$ units satisfying
$$
 |F_k|\le 2\varepsilon\min(D_H,D_G),\qquad D_H D_G>0.                 \tag{2}
$$

## 5. Why only a small number of comparisons need repair

Fix the two strings, model tape, private receiver, head and coordinate. All pivots are now fixed. Only the independent public counts vary. The argument counts a necessary condition for ambiguity, without conditioning on any protocol transcript or on any answers to earlier comparisons.

**Integer lines.** Exchange copies between two distinct formal slots, one of weight $W_i$ and the other of smaller weight $W_j$, keeping their sum fixed. There are fewer than $2B$ lines in the square of counts, and the filler stays fixed on each line. Divide the entire signed sum by $W_i-W_j$. With integer parameter $l$ denoting the first count, the result is
$$
 Q(k,l)=a_0+a_1 k+l(c_0-k).
$$
The total denominator in these units is at least one. Set $\lambda=8\varepsilon U$. Consider hits with $|Q(k,l)|\le\lambda$ and $|c_0-k|\ge 1/2$. For sufficiently large $N$ each $k$ determines at most one $l$, and each $l$ at most one $k$. No three hits are collinear. Indeed, on a line $l=\alpha k+\beta$ through three hits we would have $|\alpha|\ge1/U$. Interpolation at three distinct integers bounds the absolute leading coefficient $|\alpha|$ of $Q(k,\alpha k+\beta)$ by $3\lambda<1/U$.

For four hits the determinant with rows $(1,k,l,kl)$ is integral. Replacing the last column by $Q$ negates the determinant and bounds its absolute value by $24UB\lambda<1$. Thus it vanishes. With at least three hits, cofactors of three rows give a common integer relation $(ck+d)l=ek+f$ of polynomial height. Noncollinearity forces $c\ne0$. If $cf-de=0$ then $(ck+d)(cl-e)=0$, impossible at three hits with both coordinates distinct. Hence each hit gives a different signed divisor of the fixed nonzero integer $cf-de$. This gives $N^{o(1)}$ hits per line by the [elementary divisor bound](../Inference/README.md#invert-the-possible-cut). The coefficients $a_0,a_1,c_0$ need no height bounds.

**Near receivers.** Put $b=\max_{y\in P_0}(1-W_y/W_1)$. If $b=0$, then $D_G=0$ and the second test is exact. Otherwise choose a maximizing pivot $j$ before examining any cut. Exchange $z_1$ with $j$. Since $D_G\le bU$, (2) implies $|Q|\le2\varepsilon U$. The integer-line argument counts all but at most one exceptional integer $k$ with $|c_0-k|<1/2$. This possible exception is fixed before the counts since
$$
 c_0=(W_1 v_{z_1}-W_j v_j)/(W_1-W_j).
$$
At that single cut choose a pivot attaining $D_H$. If this vanishes, there is no ambiguity. Otherwise exchange that pivot with $z_1$. In $W_1$ units the absolute signed slope on each such line is exactly $D_H$, even when its two weights coincide. By (2) at most one count on each line can be unresolved.

**Far receivers.** Put $A_k=\max_{i=0,1} W_i|v_{z_i}-k|$ in grid units. Either all private values agree with the references, or the spacing gives $A_k\ge W_1 N^{-a}/2$. In both cases $W_1|v_y-k|\le 4N^{2a} A_k$ for every private sender. Drop all private terms with radius $4N^{1+2a-8A}A_k\le\varepsilon A_k$. If unresolved, $A_k>0$ and the true sum has magnitude at most $2\varepsilon A_k$ in original weight units. Take either maximizing reference $i$ and exchange it with the arbitrary active private label $j$ named in Section 2. We have $W_i-W_j\ge W_i/2$ and
$$
 |W_i(v_{z_i}-k)-W_j(v_j-k)|\ge A_k/2.
$$
After division $|Q|\le4\varepsilon U$. On each of the two possible directions the integer-line argument applies except for at most one integer cut. At that cut the last slope bound again gives at most one unresolved count per line for the hits assigned to this direction.

In each case the number of ambiguous cuts averaged over all counts is at most $N^{o(1)}/B$. To see this, fix all but the relevant two counts for each of the constantly many directions. The $O(B)$ lines contain $O(B)N^{o(1)}$ hits among $B^2$ choices. The exceptional direction is fixed by the exceptional cut before sampling, so it incurs no union bound over all cuts.

## 6. Finishing the simulation, with and without advice

For each unresolved test the receiver sends the symbol, head, coordinate and cut in $O_a(\log N)$ bits. A comparison of exact private subtotals, with the public terms assigned once and the second subtotal negated, decides the test including ties. The expected total cost of this list is at most $N^{1+o(1)}/B$ plus a constant for delimiters. Abort the simulation if it exceeds $\lceil N^{0.96}\rceil$. The abort probability is $o(1)$ by Markov's inequality. Otherwise both parties have their exact records. All preliminary costs are $o(N)$. Once the transcript is fixed, each party can compute its records from its own string, so arbitrary later comparisons remain legal.

For one query, run the controller and cap it at its promised budget. The single non-disjointness answer has success at least $2/3-o(1)$, since for each fixed array the model coins are independent of its construction. Constant repetition with independent tapes and majority gives error below $1/10$. The [comparison corruption inequality](../../sprint/gt-product.md#from-rectangles-to-comparison-trees) on disjoint versus singly intersecting subsets forces total cost $\Omega(n)$. Indeed the difference between disjoint acceptance and four times its value on a single intersection is at least $1/2$, and is at most $100^{\text{cost}}(n+1)^3 2^{-\gamma n/8}$ for a fixed $\gamma>0$. This proves Theorem 1.

### Packing many sums at quadratic modulus

We give a construction that works already for $M=N^2$. Let $X,Y\subset[0,L)$ be the two surviving offset alphabets after removal of the reference labels. Assume
$$
 |X||Y|/L\ge N^{1+\kappa}                                             \tag{3}
$$
for some fixed $0<\kappa<1$. This follows from (1) at either $N^2$ or $N^4$ by taking any $0<\kappa<1-10/g$. There are at most $O(\log N)$ fixed references on the two sides. For $1\le t\le N$ and $tq=\Theta(N)$ we need $t$ distinct target sums, each with $3q$ disjoint private pairs. Endpoints from different blocks may not meet at any of those sums. The same prohibition applies to any pair involving a reference.

Use $Q=\lceil t N^{\kappa/3}\rceil$ bins. Choose a set $D\subset [0,Q/4)$ of integers divisible by three with no nontrivial three-term arithmetic progression and size $Q^{1-o(1)}$. For completeness, set $d=\lfloor\sqrt{\ln Q}\rfloor$, $b=\lfloor (Q/16)^{1/d}/2\rfloor$. Encode $d$ digits in $\{0,\ldots,b-1\}$ in base $2b$ and multiply by three. Restrict to the largest class with a fixed sum of squares. It has size at least $b^d/(1+db^2)=Q^{1-o(1)}$. An equality of two sums of two codes is digitwise after canceling the factor three. On a sphere the midpoint of distinct vectors has smaller squared norm, proving the progression claim.

With independent uniform $\alpha,\beta,\gamma\in[0,1)$ put
$$
 h_X(x)=\lfloor Q\{\alpha x+\beta\}\rfloor,\qquad
 h_Y(y)=\lfloor Q\{\alpha y+\gamma\}\rfloor,\qquad
 h_Z(v)=\lfloor Q\{\alpha v+\beta+\gamma\}\rfloor
$$
where braces denote fractional part. The first two maps apply to the references as well. For every pair
$$
 h_Z(x+y)\in\{h_X(x)+h_Y(y),\,h_X(x)+h_Y(y)+1\}\pmod Q.               \tag{4}
$$
Each of the first two maps has pairwise independent uniform values on distinct arguments. Indeed, the phase difference is a nonzero integer multiple of the uniform $\alpha$ modulo one, hence uniform. Given $\alpha$ the first phase is uniform because of the independent shift.

For fixed $i\in D$, the counts in the two $i$-bins have means $|X|/Q,|Y|/Q$ and variances at most those means. Both means diverge uniformly by (3) and $|X|,|Y|\le L$. The expected number of integer sums $0\le v<2L$ with $h_Z(v)\in\{2i,2i+1\}$ is at most $4L/Q$. By Chebyshev and Markov there is a choice of the maps such that at least half of $D$ has both counts at least half their means and at most $16L/Q$ possible sums. These maps are just an existence proof. The final finite lists can be fixed in advance.

Delete every good bin $i$ whose two possible sum bins contain $h_Z(x+y)$ for a pair of opposite references. This costs at most the number of reference pairs. To handle one reference, draw an undirected edge between good bins $i,j$ whenever, for some reference bin $r$ on either side,
$$
                 r+j-2i\in\{-1,0,1\}\pmod Q,
$$
or the same holds after exchanging $i,j$. Delete bins with loops first. A fixed reference creates at most three loops. For any fixed vertex and reference, there are at most three possible $j$ as written and at most six in the reverse role. The maximum degree is $O(\log N)$, so a greedy independent set retains $\Omega(|D|/\log N)$ bins. This exceeds $t$ for all large $N$ uniformly, since $Q/t\ge N^{\kappa/3}$ and $Q$ is polynomial in $N$.

Choose $t$ surviving bins. In each such $i$, some sum $v_i$ of private endpoints in the two $i$-bins has at least
$$
 \frac{|X||Y|}{64LQ}\ge \frac{N^{1+2\kappa/3}}{128t}
$$
representations, by averaging over its possible sums. These pairs form a matching. If endpoints from selected bins $j,k$ meet at $v_i$, (4) gives $j+k-2i\in\{-1,0,1\}\bmod Q$. The range of $D$ removes wraparound and divisibility by three forces equality. Hence $j=k=i$. The reference deletions exclude every remaining unintended pair. In particular the sums are distinct and no endpoints are reused across blocks. Assign the $3q$ private pairs within each block as in Section 2, and use queries $16L+v_i$. The $o(N)$ simulation works unchanged with $n=tq$. The extra copies of pivots are always copies of occupied labels.

### Simultaneous queries with free global advice

Use the [comparison direct-product theorem](../../sprint/gt-product.md) with constants $\alpha,\beta>0$, giving worst-input joint success at most $2^{-\alpha t}$ at cost at most $\beta tq$. To use only marginal correctness, choose a small constant $0<\delta<1/2$ with binary entropy $h_2(\delta)<\alpha/4$. Run a fixed odd number $k_0$ of independent preprocessing and query tapes to make each majority error at most $\delta/4$ given the database. A preprocessing tape is shared across targets in each run. Use the same public database for all runs. Abort of any first-pass simulation has probability $o(1)$. Thus with probability at least $1/2$ all passes work and at most $\delta t$ majority answers are wrong, by Markov's inequality. No independence across targets is used.

The actual protocol guesses the $k_0$ advice strings by independent public uniform bits, reusing each string across all queries on that tape. It caps each execution even for a false guess. It then flips a uniformly guessed error pattern of Hamming weight at most $\lfloor\delta t\rfloor$. For every input its joint success is at least
$$
 2^{-1-k_0s-h_2(\delta)t}.
$$
Indeed on the preceding good event one choice of the strings and pattern suffices. Take $t=\lceil c_1(s+1)\rceil$ for a sufficiently large absolute constant $c_1$ so this is greater than $2^{-\alpha t}$ and $t$ exceeds the fixed direct-product threshold. Fix a sufficiently small constant $c_2>0$. If $s+1\ge c_2 N$, the claimed result is immediate from $C+1\ge1$. Otherwise take $q=4\lfloor cN/(4t)\rfloor$ so that $q$ is sufficiently large and $tq=\Theta(N)$. Consequently
$$
 o(N)+k_0 t(C+1)>\beta tq=\Omega(N),
$$
which proves Theorem 2. The extra unit allows a private output bit to be shared. This argument also handles $s=0$.

## 7. Without any separation of values

Theorems 1 and 2 continue to hold with only the range bound if (1) holds and
$$
 P_*=\sum_h\big(5d_h+1+m_h+m_h(5(d_h+1)+1)\big)
 \quad\text{satisfies}\quad 2^{2P_*}\le N^{1-\eta} .
$$
Here $0<\eta<1$ is fixed. For $M=N$ we continue to assume fixed head count and dimensions for Theorem 1. At $M=N^4$ both results work under $2^{2P_*}\le N^{3-\eta}$ instead, since (3) still holds with any $\kappa<\eta$. At $M=N^2$ Theorem 1 alone needs only $2^{2P_*}\le N$, by choosing $c$ sufficiently small.

Apply ordinary domination once, with reference $z_0$, restrict to one equality pattern, then select a near or far rectangle relative to $z_0$. Ordinary near is exactly Sections 3–5 with $z_0$ in place of $z_1$. For ordinary far let $g_y=v_y-v_{z_0}$. If these differences vanish throughout the sender set, the far proof works with just $z_0$. For each remaining coordinate all these differences are nonzero. Use the lifted scores
$$
 s_h(u,y)+\ln|g_y|
$$
in raw table units. These are affine on the keys augmented by one coordinate. Again apply domination and one threshold, obtaining a reference $z_1$ from the retained ordinary-far sender set, now separately for each coordinate. Write $L_y=W_y|g_y|$ and $L_1=W_1|g_{z_1}|$. Switching to mesh units multiplies all these quantities by the same positive factor. We have $W_y,W_1\le N^{-8A}W_0$, $L_y\le L_1$, and either $L_y\le N^{-8A}L_1$ throughout or $L_y\ge N^{-8A}L_1$ throughout. The finite selections cost at most $P_*$ in the base-two log loss on each alphabet after both directions, by the same counting as in Section 2. We keep all ordinary and lifted references as public slots.

**Lifted far.** Use $F_y=W_y(v_y-k)$ in original weight units and $A_k=\max(|F_{z_0}|,|F_{z_1}|)$. Then
$$
 L_1\le |F_{z_1}|+N^{-8A}|F_{z_0}|,\qquad
 |F_y|\le L_y+N^{-8A}|F_{z_0}|\le 3N^{-8A}A_k.
$$
Drop the private part with radius $\varepsilon A_k$ as before. For a maximizing reference $i$ and the fixed active private label $j$, the signed slope has magnitude at least $A_k/2$. For $i=0$ the weight difference is at least $W_0/2$. For $i=1$ we have no such guarantee. The following split handles this explicitly. If $|F_{z_0}|\ge A_k/4$, always use $i=0$, giving slope at least $A_k/8$ and $|Q|\le4\varepsilon U$ since $A_k\le W_0U$. Otherwise
$$
 |v_{z_0}-k|\le N^{-8A}U
$$
since $A_k=|F_{z_1}|\le W_1 U$. There is at most one such integer $k$. Exchange $z_1$ with $j$ directly at this one cut. The nonzero signed slope suffices, even if the weights are equal. All zero-radius cases are already resolved.

**Lifted near.** Let $Y$ contain just the active private labels, $w_y=W_y/W_0\le N^{-8A}$, $f_y=w_y(v_y-k)$, $f_0=v_{z_0}-k$. We only need to approximate $H_y=f_y-f_0$ to $4\xi$ times its own norm $S$. This harmless factor fits Section 4 since $32NK^2\xi\le\varepsilon$ for sufficiently large $N$. Put
$$
 M_*=\max\left(|f_0|,\max_{Y}w_y |g_y|\right)>0.
$$
For $S\ge N^{-4A}M_*$, drop $w_y f_0$ with error at most $N^{-8A} M_*$. Approximate $w_y g_y$ by multiplying the Taylor polynomial in the lifted difference $\ln(L_y/L_1)\in[-\Delta,0]$ by $\operatorname{sign}(g_y)L_1/W_0$. Its error is at most $N^{-100A}N^{8A}M_*$. The two errors together are at most $2\xi S$. The feature space uses the lifted monomials with the sign multiplier, as well as constants. Raising the key dimension by one adds a factor at most $D+1=O_a(\log N)$ to the monomial count, harmless in the estimate of Section 3.

For $S<N^{-4A}M_*$ we have $|f_0|\ge M_*/2$, since $w_y g_y=H_y+(1-w_y)f_0$. Thus every $w_y|g_y|\ge |f_0|/2$, and $|f_0/g_y|\le 2N^{-8A}$. Take $b_*=\min_{Y}|g_y|>0$, $a_y=b_*/g_y$, $t=-f_0/b_*$. These numbers $a_y$ do not change under positive rescaling, and $|t|\le 2N^{-8A}$. Now
$$
 \ln(1+H_y/f_0)
 =\ln w_y+\ln |g_y|-\ln |f_0|+\ln(1-ta_y).
$$
Use the logarithm lemma with constants, keys and $\ln|g_y|$ as the initial space. The left side has sup norm at most $2S/|f_0|$. Explicitly, $|\ln(1+x)-x|\le x^2$ for $|x|\le1/2$. The error of multiplying the left side by $f_0$ to recover $H_y$ is at most $S^2/|f_0|\le2\xi S$. The logarithm lemma with $b=c=10A$ costs at most another $2N^{-10A}S$, giving the required $4\xi S$ total. This includes $S=0$. One extra label specifies $b_*$ when defining the space.

Transmit the resulting pivot summary for $H_\bullet$ as in Section 4. For an unresolved test the true full sum in $W_0$ units has magnitude at most $2\varepsilon D_H\le4\varepsilon U$. Exchange $z_0$ with the arbitrary active private label. The normalized weight difference is at least $1/2$, so $|Q|\le 8\varepsilon U$. The only possible exceptional integer cut is handled by exchanging $z_0$ with the pivot maximizing $|H_y|$, using the exact signed slope $D_H>0$ as in Section 5. This completes both results.

## 8. Two fixed lists

Both late-query results apply to two lists of fixed sizes $\lfloor N/2\rfloor$ and $\lceil N/2\rceil$ with repetitions, testing only cross-list pairs. The first pass still reads the whole concatenation. Its tables can depend on list membership as well as symbol. Use the left and right offset alphabets on their respective lists, treating the list tag as part of the label. Both selections are between the two lists. Keep each reference, pivot and active-label slot on its own list, and fill the unused positions of each separately with its tagged $37L$. The $n$ fixed private positions plus $JB\le N/4$ extra positions fit on each side. Every line argument exchanges slots on **one** side, so neither filler multiplicity changes along it. Public filler receivers are computed by comparison as before. The two-party partition here can be exactly the split between the two lists.

## 9. Variants and verification

The packing proof uses only polynomial $M$ and the product condition (3). For fixed head count and dimensions the advice bound therefore holds for every $N^{1+\delta}\le M\le N^{O(1)}$ with fixed $\delta>0$, by choosing $0<\kappa<\min(1,\delta)$. It does not depend on $M$ being a perfect power.

The [positional extension](positions.md) allows arbitrary real biases on the sender positions, including causal ALiBi. It requires a smaller constant in the first-layer feature budget. The [Lean certificate](SwapLine.lean) proves finite integer-line bounds, the split at the single possible exceptional cut, the near and far swap inequalities and the decomposition of a count square. The geometric selection, relative approximation, asymptotic divisor bound, probability estimates and communication argument are mathematical proofs. To reproduce the finite checks and Lean replay in the [prepared environment](../../docs/reproduce.md), run

```sh
python3 -B beyond/Indexing/check.py
(cd work && lake env python3 -B ../tools/lean_replay.py swap-line)
```

The stored [finite check transcript](check.txt) includes the case split in Section 7, and the [Lean audit](../../verification/swap-line.txt) covers all four local modules.

## Scope

The extra public copies are an input construction in the lower bound. They explain why the proof uses repetitions. The communication protocol allows unbounded local computation, including nonuniform finite tables for auxiliary functions. The protocol does not ask an implemented model to compute logarithmic approximants. The proof leaves open arbitrary learned positions, internal floors on attention probabilities in the first pass, unrestricted preprocessing and a second full mixing pass. Neither result is a general cell-probe lower bound for 3SUM-Indexing.
