# Optimal generated length with logarithmic second-layer keys

For strict Match3 on any polynomial modulus $M$, there is a two-layer causal algorithm with worst-case length
$$
 T=O(N/\log N)
$$
and one-sided error at most $1/3$. The first layer is deterministic, with a fixed number of fixed-dimensional heads. The second layer has a fixed number of scalar outputs and $O(\log N)$-dimensional keys and queries. Each scalar mean is floored to $O(\log N)$ bits. A generated symbol contains $O(\log N)$ bits. This gives a matching upper bound for the [comparison lower bound](README.md) at $M=N,N^2,N^4$.

Use either causal mask and no positional features. Allow length-dependent tables, arbitrary token-local maps, and public coins for second-layer tables and generation. All tables are fixed before the prompt is read. The algorithm uses earlier generated symbols for storage. Reading a stored symbol takes an actual attention query. The key dimensions and number of returned value coordinates are separate parameters. The [fixed-dimensional alternative](upper.md#4-a-short-token-algorithm-at-larger-moduli) has an extra $\log\log N$ factor at the larger moduli.

The main problem is how to remember many sets of occupied bins. We repeatedly double the resolution of one hash. At the same time we group more of the old bins together. A short list of survivors in a group fits in a symbol. A polynomial that vanishes on the list implements a selective attention query, with polynomially bounded coefficients. Empty groups and markers have a geometrically decreasing total cost.

## 1. A nested hash

Use a [public anchor](upper.md#1-reading-a-short-histogram) as the first generated symbol. Write $t=x_N$, $\sigma(y)=(-t-y)\bmod M$. The two sides of the test both consist of the same $N-1$ positions before the target, with their actual multiplicities. Every query sees the whole prompt. We decode counts and histograms including the target, then subtract its one known contribution before testing occupancy. With $c'_y$ the raw count minus $\mathbf 1[y=t]$, verification of a proposed label $y$ requires
$$
 c'_y>0,\qquad c'_{\sigma(y)}>\mathbf 1[y=\sigma(y)] .
$$
This is exactly the strict-index convention. A YES answer from a verification is therefore correct. On a NO input there are at most two ordered pairs of positions among the first $N-1$, **allowing index reuse**, summing to $-t\bmod M$. Each such pair must use a single position twice. Its label is a fixed point of $\sigma$, and any such label occurs at most once on a NO input. There are at most two fixed points.

Take the following powers of two, for sufficiently large $N$,
$$
 B=2^{\lfloor\log_2\log_2 N\rfloor},\quad J=2^{\lceil\log_2 N\rceil},
 \quad L=\log_2 B,\quad R_\ell=J2^\ell,\quad 0\le\ell\le L .
$$
Use a prime $P>\max(4M,4JN)$ of polynomial size. Draw $a,b$ independently uniformly in $\mathbb Z_P$. At level $\ell$ give a prompt label $y$ the bin
$$
 h_\ell(y)=\left\lfloor R_\ell\, ((ay+b)\bmod P)/P\right\rfloor .
$$
Each bin has two children. Run the algorithm for each of the two ordinary sums $s=(-t\bmod M)$ and $s=(-t\bmod M)+M$. For a source bin $i$ its two allowed partner bins are
$$
 d_\ell-i,\quad d_\ell-i-1\pmod {R_\ell},\qquad
 d_\ell=\left\lfloor R_\ell\, ((as+2b)\bmod P)/P\right\rfloor .
$$

If $y+z=s$, this test always passes by the two possible carries. If $y+z\ne s$, passing requires the circular distance of $a(y+z-s)/P$ from an integer to be at most $2/R_\ell$. Since the difference is nonzero modulo $P$, its probability is at most $4/R_\ell+2/P$, also for $y=z$. Write $F_\ell$ for the total number of ordered pairs of positions among the first $N-1$ passing this test at level $\ell$, counting all bins, whether processed or not. On every NO input
$$
 \mathbb E F_\ell\le 2+N^2(4/R_\ell+2/P)=O(N2^{-\ell}+1).            \tag{1}
$$
Only unconditional expectations are used. There is no independence assumption across levels.

## 2. Groups and short lists

Split level $\ell$ into aligned groups of $D_\ell=B4^\ell$ consecutive bins. There are $J/(B2^\ell)$ groups, an integer for large $N$. Each group at the next level covers the children of two adjacent groups. Set
$$
 c_\ell=\max(1,\lfloor B/(1+\ell)^2\rfloor).
$$
One list consists of at most $c_\ell$ distinct local bin numbers in one group. The bit cost of this set is at most
$$
 \log_2\sum_{j=0}^{c_\ell}\binom{D_\ell}j
 \le \log_2(c_\ell+1)+c_\ell\log_2(eD_\ell/c_\ell)=O(B).
$$
Indeed $\log_2(D_\ell/c_\ell)=O(1+\ell)$ and $(1+L)^2=o(B)$. Use an ordinary index in the family of subsets. Counters, group numbers and a constant number of lists still use $O(\log N)$ bits. The two partners of every source in a list together lie in a cyclic interval of $D_\ell+1$ bins, meeting at most two aligned groups. Split their union by group and then into lists of at most $c_\ell$ bins. There are only constantly many lists per source list. The same is true when merging children, since $c_\ell/c_{\ell+1}=O(1)$.

At level zero process all bins in every group. In any later level process exactly the children of surviving source bins. A processed source bin survives when it is occupied and at least one of its two partner bins is occupied. Partner queries always use every prompt row, with the same subtraction of the target. If a pair meets the ordinary sum, its source bin survives every level. At level $L$ enumerate all labels of each surviving source bin and verify each by raw counts, using [interval enumeration](upper.md#3-deterministic-enumeration-for-arbitrary-polynomial-moduli) with class label $h_L$. The public anchor distinguishes emptiness. This last enumeration can include the last position, adding at most one label to verify. If no verification succeeds in either run, answer NO.

## 3. Selecting an arbitrary list by a dot product

For one level abbreviate $D=D_\ell$, $c=c_\ell$. Write the bin number of a label as $Dg+r$ with $0\le r<D$. For a requested group $g_*$ and nonempty set $S\subseteq[0,D)$ of $k\le c$ integers, form
$$
 P_S(X)=\prod_{u\in S}(X-u/D)^2 .
$$
Every coefficient has absolute value at most $4^k$. At $X=r/D$ it vanishes exactly on $S$. Off $S$ the sorted positive integer distances to the $k$ distinct offsets are at least $1,1,2,2,\ldots$, termwise. Thus
$$
 P_S(r/D)\ \ge\ \left(\frac{k!}{(2D)^k}\right)^2
 \ge \left(\frac{k}{2e D}\right)^{2k} \ge N^{-C_0} .                \tag{2}
$$
The last inequality follows from $k\ln(2eD/k)\le c\ln(2eD/c)=O(B)$ with an absolute constant. The score on prompt rows is
$$
 -A_0\big((g-g_*)^2+P_S(r/D)\big)+\xi_\ell(r).
$$
The anchor has score zero and the other rows have score $-A_0$. Here $0\le\xi_\ell\le\ln 2$ is specified below and $A_0$ is a sufficiently large polynomial in $N$. Suppression outside the requested set is then stronger than any required inverse polynomial. Masking by row type uses independent features that vanish on other types. A fixed key table supplies, for each level, the group coordinates $1,g,g^2$, the powers $(r/D)^j$ for $0\le j\le2c_\ell$, and one optional $\xi_\ell(r)$ feature. Only the query coefficients vary with the selected set and level. The total key dimension over **all** levels is
$$
 O\left(\sum_{\ell=0}^L(1+c_\ell)\right)=O(B).
$$
All entries have polynomial magnitude. Although the exact coefficients may have long representations, one can round every key and query entry to a sufficiently fine inverse-polynomial mesh. Since the number of coordinates is logarithmic and every factor is polynomially bounded, this gives uniform inverse-polynomial score error of any prescribed exponent. A perturbation by at most $\epsilon<1$ changes a weight by a multiplicative factor in $[e^{-\epsilon},e^\epsilon]$. This is sufficient for the next step. No exact cancellation on the selected bins is needed in the implemented tables.

## 4. Getting just the occupied bins

For a list read its total mass $h$ including any contribution from the target by taking $\xi_\ell=0$ and returning the anchor indicator. Its inverse mean minus one gives the count up to a negligible error. The denominator is $O(N)$, including all generated rows before truncation. Use the smallest dyadic $q\ge1+\log_2(1+h/B)$, capped at $B$. In increasing order of the offsets, partition this list into at most $q$ pieces of at most $B/q$ bins each. Every piece is again an admissible list. Read the histogram of each piece and retain just the bits saying which bins are occupied. In total these bits fit in the current symbol.

For this last query choose $\xi_\ell(r)=\ln(1+f_{\ell,r})$, with $f_{\ell,r}\in[0,1)$ selected once per length. The inverse anchor mean minus one gives $\sum_r n_r(1+f_{\ell,r})$ to inverse-polynomial accuracy, where $n_r$ are the full multiplicities in the piece. A single table suffices. Indeed there are polynomially many candidate lists by Section 2 and at most $N+1$ mass bounds. For $q=B$ a piece has at most one bin. Otherwise the number of possible histograms in a piece is at most
$$
 \binom{h+B/q}{B/q}\le 2^{4B}
$$
by the [short histogram estimate](upper.md#2-exactly-matching-the-token-bound-at-the-linear-modulus). Choose the coefficients on a mesh $1/N^{C_1}$ independently and uniformly. Condition on every coefficient except one where two candidate histograms differ. At most one mesh value brings the two sums within $1/(3N^{C_1})$. A union bound over all lists, bounds and pairs gives simultaneous separation for a sufficiently large constant $C_1$. Fix a successful choice deterministically. Flooring the anchor mean on a mesh $N^{-C_2}$ changes its reciprocal by $O(N^{2-C_2})$ since the mean is $\Omega(1/N)$. Choose the accuracy in Section 3 and $C_2$ sufficiently large relative to $C_1$. Thus all decodings are exact. The cost per list is $O(1+h/B)$ positions.

## 5. Scheduling and cost

Use a linked stack of generated symbols to store the nonempty lists and one delimiter per group, even for an empty group. A stored symbol contains a payload, a unique ID from the global step counter and a pointer to the previous symbol in its stack. The counter increases across both ordinary sums, across levels and across any interval searches. At the final level retain a separate pointer for any deferred search intervals. On the next level read this stack in reverse, two adjacent groups at a time, and write a new stack. Group traversal alternates direction at each level. A delimiter written after a group is read before it. A null pointer ends the last group. Retain the two current stack pointers and the partially filled list for the new group.

**Pack before querying.** Stream the children from both old groups into one buffer for the new group. Process the buffer as soon as it has $c_\ell$ entries. A boundary between two old lists, or even between the two old groups, never forces a short query. Flush a partially filled buffer only at the end of the new group. If $S$ is the number of source bins to process, this costs at most $S/c_\ell+J/(B2^\ell)$ source lists at this level. Save the nonempty subset surviving each query as a single record. When these records become inputs to the next level, pack their children anew. Orders of offsets within a list can be chosen locally. Each old list may be held while its children are streamed. No old list has to be read a second time.

A new state sees an earlier stored symbol by an equality head on its ID in the deterministic first layer. The integer payload, including the link, has polynomial range. A logit penalty of a sufficiently large multiple of $\lceil\log_2 N\rceil$ times the squared ID difference, plus a type penalty, recovers the integer to error less than $1/8$. A mesh of $1/4$ and nearest-integer decoding suffice. All IDs belong to the generated vocabulary. A read points strictly backwards, with an extra control token if necessary. The first layer retains the current symbol. The second layer performs the selected query or a raw lookup. Each elementary operation on these lists takes a constant number of positions plus the stated query costs.

The score and value maps for the first layer require no random table. No free random access, positional encoding or unbounded controller is used. In fact the stack reads can themselves use the second layer, with one extra generated control symbol before a query that depends on the retrieved payload. The first layer may simply retain its input. Thus if a single randomized layer is allowed, it suffices by itself.

Let $U_\ell$ be the number of positions before the target in surviving source bins. Each such occurrence has a partner, so $U_\ell\le F_\ell$. The number of surviving source bins is also at most $F_\ell$. The total partner multiplicity before the target, counted once per surviving source bin allowing that partner, is at most $F_\ell$ by the same argument. Thus at round $\ell+1$ the total source mass before the target is at most $F_\ell$. For the partners of those children, use
$$
 d_{\ell+1}\in\{2d_\ell,2d_\ell+1\}.
$$
For a child of $i$ each of its allowed partner bins has a parent among $d_\ell-i$ and $d_\ell-i-1$ modulo $R_\ell$. Summing over the two children costs at most twice the corresponding parent partner mass. At level zero the total mass costs at most $3N$, since a partner bin is allowed by at most two source bins. Including the target in mass bounds adds at most three per level, one as a source and at most two as a partner.

Set $F_{-1}=N$. Including list reads, writes, delimiters and the final enumeration, the total length for one sum is bounded by a constant times
$$
 1+F_L+\sum_{\ell=0}^L\left(\frac{J}{B2^\ell}
          +\frac{F_{\ell-1}}{c_\ell}+\frac{F_{\ell-1}}B\right).
$$
Each queried list causes at most one stored data record and each stored record costs one later read. The packing step before the queries is essential for this estimate. Keeping every original list separate in all later rounds could repeat the entire level-zero list overhead $L+1$ times. On a NO input the expectation is $O(N/B)$ by (1), since $\sum_{\ell\ge0}(1+\ell)^2 2^{-\ell}<\infty$ and $2^L=B$. Cap the two runs together at a sufficiently large constant times $N/B$ and answer YES on truncation. Markov's inequality bounds the false-positive probability by $1/3$. A true pair is verified or the algorithm accepts at the cap. Deterministic tables and state codes need only cover this bounded execution.

## Checks

[NestedHash.lean](NestedHash.lean) verifies the discrete part of this argument. It proves the subtraction of the target copy, strict pair verification, carry and parent relations, the two partner groups, the bounds on processed mass and the false-collision estimate underlying (1). The [recorded run](../../verification/nested-hash.txt) audits 41 declarations. Run `(cd work && lake env python3 -B ../tools/lean_replay.py nested-hash)` in the [prepared environment](../../docs/reproduce.md). The polynomial selector, decoding and packed schedule are mathematical arguments outside that formalization.

[The test program](check_nested.py) compares both carry choices and the linked-list traversal with an independent strict-index oracle. It checks the mass inequalities at each level even for degenerate hashes. A separate high-precision calculation forms the mask coefficients, uses rounded keys and queries, floors the normalized anchor probability and decodes by exhaustive enumeration of the candidate histogram list. The traversal uses exact histogram queries. The numerical part checks the implementation of individual reads. See the [recorded results](nested.txt).
