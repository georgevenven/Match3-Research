# A deterministic projection filter with logarithmic words

This is a partial solver for quartic Match3. It is inspired by the modular listing question in [Liu's preprint](https://hexagonmath.org/2612.02029v1). The construction uses integer moduli and no fast matrix multiplication. The proof is independent of the preprint's algorithm and exponent certificate.

## Guarantee

Let $U$ be the set of $d$ distinct residues in $N$ input rows, with multiplicities $m_x$. Let
$$
 M=N^4,\qquad L=\lceil\log_2(2N)\rceil,\qquad
 u=\lceil L^{2/3}\rceil,\qquad A=2^u,\qquad T=d^{2/3}/A.
$$
For a row of value $t$, split the possible pair sums into ordinary integer requests $w=hM-t$ in $[0,2M-2]$ for $h=0,1,2$. At most two are valid. Count **ordered pairs of symbols** once per pair, allowing $x=y$ and ignoring the number of copies for this count. Write $H_0(w)$ for the number of $(x,y)\in U^2$ with $x+y=w$ and $H(w)$ for the number feasible under the chosen index convention.

**Theorem.** For every $N$ a deterministic position-free model with arbitrary row maps, $O(\log(2N))$ layers, $O(\log(2N))$-bit words, $2^{O(u)}$ heads and width $N^{1/3}2^{O(u)}$ provides the following information simultaneously. The product of width, heads, bits and depth is $N^{1/3+o(1)}$. The same weights work for [internal and output rounding](../../../work/PosFree.lean).

1. Each request gets a certified integer interval of width at most $\lfloor T/(4A)\rfloor$ containing $H(w)$. Both endpoints lie in $[0,d]$.
2. For a selected modulus $Q\le d^{4/3}2^{O(u)}$, the model recovers all projected pairs if their number is at most $A$. This yields an exact answer on those requests, even if many symbols project to the same residue.
3. The readout can report **yes**, **no** or **unresolved**. There are no incorrect yes or no reports. A request still unresolved has $H(w)\le T/(4A)$ and more than $A$ but at most $T+3$ projected pairs. The claim concerns the moduli selected by this construction. A row with any yes is positive. A row with only no reports is negative.
4. If at most $\lceil N^{1/3}\rceil$ distinct rows by value remain unresolved, the [small-target pass](small.md) decides them all. The model can also settle a fixed promise that every positive row has more than $T/(2A)$ ordered feasible symbol pairs in total, by returning zero on unresolved rows. No promise about the degree of negative rows is needed for this last statement.

These promises leave a gap. Section 6 constructs **all $2^n$ patterns** of planted zero triples on $N=3n$ rows for which the interval and short-list rules leave every value unresolved. All those triples are isolated.

## 1. A certificate that can be computed without the answer

Define
$$
 g_Q(w)=|\{(x,y)\in U^2:Q\mid x+y-w\}|,\qquad f_Q=g_Q-H_0.
$$
Let $c=\lceil\log_2(2M)/u\rceil$ and $r=4cA$. Use $r$ distinct check primes $p_j>A^2$ and a separate menu of $2cA$ distinct trial primes above $A$. Choose the smallest available primes beyond each cutoff, choosing the trial menu first. All sizes and primes can be fixed from $N$ alone. Compute
$$
 S_Q(w)=\sum_{j=1}^{r}(g_Q(w)-g_{Qp_j}(w)),\qquad
 L_Q=\left\lceil S_Q/r\right\rceil,\quad
 U_Q=\left\lfloor S_Q/(r-c)\right\rfloor .
$$
For a false pair counted by $g_Q$, the nonzero integer $(x+y-w)/Q$ has absolute value below $2M$. At most $c$ distinct primes above $A$ divide it. Every true pair passes all the checks. Thus $(r-c)f_Q\le S_Q\le r f_Q$, even if $Q$ has repeated prime factors. In particular
$$
 L_Q\le f_Q\le U_Q\le 2 f_Q,\qquad
 U_Q-L_Q\le (c/r)U_Q=U_Q/(4A).
 \tag{1}
$$

For strict indices compute $e(w)=H_0(w)-H(w)$ exactly. Inspect $(t,w-t)$ and its reversal if the complement is present, and $(w/2,w/2)$ if $w$ is even and the half is present. Discard duplicate tests and count only pairs whose demand in $(t,x,y)$ exceeds a known multiplicity. These are the only possible failures. Thus $0\le e\le3$. Under reuse put $e=0$. An interval is
$$
 [\max(0,g_Q-U_Q-e),\ \min(d,g_Q-L_Q-e)].
 \tag{2}
$$
If the upper endpoint is zero, report no. If the lower endpoint is positive, report yes. Otherwise $g_Q\le U_Q+3$.

## 2. Choosing projections deterministically

Treat each wrap separately. Each new pass starts with the active distinct targets that have not received a sufficiently small certificate in previous passes. Begin with $Q=1$. At each step choose a single trial prime $p$ minimizing the sum of $U_{Qp}$ over active targets, with fixed tie breaking. Update $Q\gets Qp$. Reusing a prime at another step is permitted.

For a fixed false pair, at most $c$ trial primes let it survive. By (1) the average sum of the next upper estimates over all $2cA$ primes is at most $1/A$ times the current sum. Use
$$
 h_*=\left\lceil\frac{4\log_2 d}{3u}\right\rceil+2
$$
steps per pass. Initially each upper estimate is at most $2d^2$. The final average is at most
$$
 2d^2 A^{-h_*}\le 2d^{2/3}/A^2.
$$
Assign this modulus and its interval to all active targets with $U_Q\le T$. This test is integer arithmetic, $(A U_Q)^3\le d^2$. By Markov at most a $2/A$ fraction remain. For $N\ge2$ this is at most $2^{-u/2}$, so $\lceil2L/u\rceil+1$ passes suffice. Equation (1) bounds the width by $T/(4A)$. When (2) contains zero, its upper endpoint is at most this width.

The integer $h_*$ depends only on the support size, known globally. Compare $2^{3u(h_*-2)}$ with $d^4$ to determine the ceiling. A fixed model for $N$ pads every pass after $h_*(d)$ through $h_*(N)$ with self-copy and zero unused payloads. It does **not** keep multiplying the modulus. Pad unused passes and surplus butterfly stages the same way. For $d=1$ use the identical-input branch.

The first $a$ primes are $O(a\log(2a))$. For example $\binom{2l}{l}\ge2^l$, and each prime contributes a power at most $2l$ by the factorial valuation formula. Thus $\pi(2l)\ge l/\log_2(2l)$, which suffices. At most $A$ primes are skipped for the trial menu. The logarithm of each trial prime is at most $u+O(\log(2L))$. Each check prime has $O(u+\log(2L))$ bits and occurs just once in a checked length. Consequently every intermediate modulus, including checks, is at most $d^{4/3}2^{O(u)}$ because $(L/u+1)\log(2L)=O(u)$. The constants in these sizes can be large. This is an asymptotic construction.

## 3. Recovering a short list without injective buckets

Do this in the pass that assigns a modulus, while it is still common to the active batch. Let $B_0=(N+1)M$ and $a(x)=(N+1)x+m_x$. In a prime field of order $P>B_0^2$ with $P=N^{O(1)}$, every ordered pair has a distinct code
$$
 z(x,y)=B_0 a(x)+a(y).
$$
The prime estimate above gives such a field, and $P>A$ for $N\ge2$. For $j=0,\ldots,A$ form a length-$Q$ array
$$
 C_j[v]=\sum_{x\in U,\ x\equiv v\bmod Q}a(x)^j\pmod P.
$$
By the binomial theorem, the $k$-th power sum of all codes at a projected request $w$ equals
$$
 \sum_{j=0}^k \binom{k}{j} B_0^j (C_j * C_{k-j})[w\bmod Q]\pmod P
$$
where $*$ denotes cyclic convolution. Use the separately computed integer count $g=g_Q(w)$. If $g\le A$, the first $g$ power sums determine the monic root polynomial by Newton's identities. Division by $1,\ldots,g$ is valid. One may test every field element locally and decode the roots by integer quotient and remainder. Both multiplicities are present in the code. Check the original sum and strict demand exactly. This takes no additional attention reads. It can take substantial local time, which the model does not charge.

There are $O(A^2)$ convolutions. A common residue containing many symbols causes no ambiguity. The number of **pairs** determines whether recovery is attempted. No algorithm for long lists is inferred from the identity.

## 4. Implementing the parallel calculations

Here are details relevant to whether a RAM construction can be charged at this width.

- **Physical rows.** Use blocks 1–14 of [the small-support construction](../CubeRoot/README.md) to get multiplicities, $d$, ranks, a copy head and two complementary anchor classes. When $d=1$ solve directly. Every distinct rank acts as one worker. All copies of a value do the same work. For sums over distinct symbols transmit $\lfloor4N t/m_x\rfloor$ per occurrence for a nonnegative integer contribution $t$, then divide the recovered sum by $4N$ and round. This also handles many senders at a bin and global minimization over a changing active set. Separate positive and negative parts as needed.
- **Addressing and heads.** An equality read uses two heads with complementary anchors, integer quadratic scores and a guard coordinate, as proved in [the read lemma](../CubeRoot/README.md). Give different reads disjoint value slots and charge the heads individually. Copy the state by symbol in each block. Use dummy keys and zero payloads for unused lanes. All scores are nonpositive. A query for an exact complement returns a presence bit and its multiplicity, also on a miss.
- **Array layout.** In one convolution of length $Q'$ let $D$ be the least power of two at least $d$ and let $B$ be the least power of two at least one with $J=DB\ge2Q'$. Thus $D<2d$ and $B\le d^{1/3}2^{O(u)}$. Physical rank $i$ hosts virtual worker $i$ and, if present, $i+d$. Virtual worker $v$ holds a length-$B$ vector of consecutive indices $Bv+b$. Scatter by quotient key and remainder slot. One anchored sum per virtual destination worker collects its entire vector, however crowded the bins. Zero-pad to $J$. After linear convolution fold the entries at $w\bmod Q'$ and $(w\bmod Q')+Q'$ to get a cyclic coefficient. Two block lookups suffice. Field convolution uses representatives in $[0,P)$, integer convolution and local reduction.
- **FFT stages.** For each slot $b$ run a length-$D$ transform along $v$. Multiply frequency $\ell$ by the twiddle $\exp(-2\pi i\,\ell b/J)$, then run a local length-$B$ transform. Store frequency $\ell+D j$ at slot $j$ of worker $\ell$. This is the length-$J$ transform by expanding the exponent. Use this order for pointwise multiplication and undo the steps in reverse order with conjugated roots, dividing by $J$. A bit permutation of the outer index costs a single gather. Group at most $u$ consecutive radix-two butterfly stages. Deleting their changing bits in the worker index gives a common key for the group. Each sender contributes its vector in one of at most $2^u$ disjoint slots indexed by those bits. For each receiver alias, query both possible sender aliases separately. This costs four anchored reads or eight heads per lane in parallel, since a physical sender can issue only one key per head. Use the same rule for bit permutations and the final two lookups. The distinct-symbol correction applies to every such gather, splitting signed FFT coordinates into two nonnegative parts before transmission and copying. Compute the group's local stages and keep the member's own output. The size charged is $O(AB)$ per lane. Two hosted aliases and a final partial group cost constant factors.
- **Schedule.** Evaluate all trial primes, checks and moment convolutions in parallel within each batch. There are $2^{O(u)}$ lanes after counting every such read. Give each its own storage and heads. Sizes and bit permutations are functions of the global state, so the preceding local map can prepare the active keys and slots in a fixed padded model. A convolution batch uses $O(1+L/u)$ layers. So do all extra lookups and global sums within one prime trial step. There are $O(1+L/u)$ sequential steps per pass, plus one moment batch at the end of each pass, and $O(1+L/u)$ passes. Thus the depth is $O((1+L/u)^3)=O(L)$. Even after charging both heads and their separate coordinates, their extra factors multiply to $2^{O(u)}$.

## 5. Exact integer convolution with short words

The array argument need not assume exact irrational Fourier coefficients or an unproved small-prime progression. For integer input arrays bounded by $H\ge1$ in absolute value, use a power-of-two grid denominator $S_0\ge 2^{14}J^5 H^2$ rounded up to the next power of two. Use rounded complex roots of unity, and round products or butterfly outputs to that grid. Each complex rounding has modulus error at most $1/S_0$ using nearest real and imaginary parts. All stored real and imaginary parts are represented by scaled integers. The split transform uses at most $\log_2 J+1$ stages including one twiddle-only stage. An exact input bounded by $H$ has intermediate bound $2^i H$ after $i$ stages.

With one rounding of the product per butterfly and exact integer additions, the maximum error obeys
$$
 e_{i+1}\le3 e_i+4\cdot2^i H/S_0,\qquad
 e_j\le3^j(e_0+4H/S_0).
$$
Indeed the exact and rounded right factors differ by at most $1/S_0$, and the rounded root has magnitude at most $1+1/S_0$. An inverse butterfly can add or subtract first, then multiply the difference by its conjugated root. The two input errors are then multiplied by at most $2(1+1/S_0)\le3$. Use $3^j\le3J^2$. Forward error is at most $12J^2H/S_0$. Each exact transform coordinate has modulus at most $JH$. Including one rounding, the pointwise product error is at most $30J^3 H^2/S_0$. Running the inverse with exact reference input bounded by $J^2 H^2$ gives error at most $102J^5 H^2/S_0<1/4$ **before** dividing by $J$. Integer rounding after division is therefore exact.

All exact inputs, denominators, scaled intermediates and their pairwise products have polynomial magnitude, including field computations reduced after each operation. A common polynomial upper bound for $J,H$ suffices on every lane. Use a separate attention scale $S=(2^{C L})^{192}$ with a sufficiently large fixed $C$ and score gap $192CL+4$. The guard-read estimates with maximum payload $V$ polynomial in $N$ then have error below $1/4$ on all integer recoveries. This includes copying the scaled FFT state. The stored attention coordinates, scores, projections and layer states belong to a signed dyadic grid of polynomial range and polynomial denominator as in [TraceWords](../../../work/TraceWords.lean). Exact exponentials inside the primitive are governed by that primitive. No exponential length integer is hidden in a row.

## 6. A family left entirely unresolved

Here is a direct limitation of the rules above, even with input-dependent choices. For large $N=3n$ take two lists $X_i,Y_i$ of independent uniform integers from $[0,\lfloor n^4/2\rfloor)$. Give each index two possible targets, the sum $X_i+Y_i$ or an independent sum of two fresh integers from the same range. Encode them as in [Section 2.3](README.md#23-integer-moduli-chosen-from-the-input).

With probability $1-O(1/n)$, the lists are individually distinct, the $2n$ potential targets are distinct and the only possible exact solutions are the indicated planted pairs. For every accidental equality, some independent variable with coefficient $1$ or $-1$ is fixed by the others. A union bound over $O(n^3)$ equalities suffices. Thus choosing any subset of the planted targets makes precisely those disjoint triples positive. Both conventions agree.

By the uniform label estimate of [Section 2.3](README.md#23-integer-moduli-chosen-from-the-input), with high probability the same two source lists represent **every** residue modulo every $n^{1.1}\le Q\le n^{1.8}$ by $\Omega(n^2/Q)$ pairs. The fixed tag offsets only translate the label.

We also need a simultaneous upper estimate. Include both choices of every target in a list of $4n$ tagged values for this estimate. Uniformly over $n^{1.1}\le R\le n^{1.8}$ and every residue $w$, the number of ordered pairs with sum $w$ modulo $R$ is $O((n^2/R)\log n)$ with high probability. To prove it, group the four values at the same index. Different groups are independent. For pairs in one group, each of the 16 possible sums is a constant plus a nonzero linear combination of independent interval variables, some coefficient having absolute value one or two. The probability of a specified residue is $O(1/R)$, including even moduli. A binomial tail gives $O(\log n)$ hits per sum type uniformly.

For pairs from different groups, cover the ordered index pairs by $O(\log n)$ rectangles with disjoint sides using the two orientations of each bit on which the indices can differ. Fix a rectangle and one of the 16 choices of roles. For the first side, all projected multiplicities are $O(\log n)$ with high probability by the same atom bound. Condition on that side. Each second-side value contributes at most $O(\log n)$ hits, independently, with mean at most $O(n/R)$. The bounded-sum tail in [Section 2.2](README.md#22-why-a-local-batch-cannot-cover-many-more-pairs) gives $O(n^2/R+\log^3 n)$ hits per rectangle. The first term dominates. There are only polynomially many events, so choose constants permitting a union bound. Including both target choices makes this uniform over every planting pattern.

Fix lists satisfying the three events. Here $d=3n$ and all assigned moduli satisfy $d^{4/3}\le Q\le n^{4/3+o(1)}$, since each trial prime exceeds $A$. Checked lengths $Qp_j$ also fall in $[n^{1.1},n^{1.8}]$ for large $n$. Thus $g_Q\ge n^{2/3-o(1)}>A$ at every request. Moreover,
$$
 r\, n^{2/3-o(1)}
 \le \sum_{j=1}^r g_{Qp_j}
 \le O\left(\frac{r\log n}{A^2}\right)g_Q
 < c g_Q
$$
for sufficiently large $n$. The lower bound is from the first two lists alone. The upper bound uses $p_j>A^2$ and $r=4cA$. Hence $U_Q\ge g_Q$ while $g_Q-L_Q=\lfloor\sum_j g_{Qp_j}/r\rfloor>3$. Even after the strict correction, (2) contains zero and positive counts. No request is settled by the interval or short-list test, and the small-target pass overflows.

This obstruction concerns the specified decisions. The full counts and moment values may carry more information. A lower bound for every way of using them or for general attention would require another argument.

[The independent finite checks](filter.py) and [their transcript](filter.txt) cover the count bounds, strict corrections, colliding residues, integer convolution and grouped addressing. They test the discrete operations. They do not constitute a machine-checked compilation of the asymptotic model.
