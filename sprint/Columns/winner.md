# A single priority winner with an unrestricted ordering

## 1. What the bound covers

Consider position-free, deterministic two-layer Boolean Match3 at modulus \(N^4\), with repeated symbols allowed and either rule for index reuse. Suppose the first layer on the families below can be read from **exact** linear statistics of symbol counts. Each possible data or filler symbol has one list of \(d\) integer statistics with coefficients of magnitude at most \(B\). This list is fixed across queried addresses. Each possible target has a fresh such list of its own. We allow arbitrary nonlinear local maps, address-dependent offsets, the original symbol and the multiplicity. Put \(B\ge1\), \(d\ge1\).

At the second layer let the target receive one winner. Each possible worker submits an arbitrary priority and a bit computed from its own list and the target list, both symbol identities and the address. This includes an arbitrary decoder of their two records. The highest priority wins. Break ties by a fixed worker order. There is no limit on priority levels, vote changes in the order, or how close scores are. A sender occurring several times need only enter once, and a missing sender can be suppressed. One worker may represent the target itself. A worker with a list of proposals can reduce them to its best proposal locally.

**Theorem.** Under these assumptions, putting \(b=(d+1)\lceil\log_2(8NB+8)\rceil\), every solver satisfies
\[
              b\ \ge\ \Omega\!\left(
               N^{1/14}/(\log(2N))^{8/7}\right).                    \tag{1}
\]
The same exponent holds with all public convolution targets present simultaneously. A related simultaneous matrix-product family gives exponent \(1/28\). If \(B=N^{O(1)}\), this is \(d\ge N^{1/14-o(1)}\). In particular a fixed collection of bounded integer sums cannot solve this problem with an arbitrary single priority winner and polylogarithmic width.

An exact mean layer with unnormalized weights and weighted values on a common integer grid per receiver and read, of polynomial scaled height, meets the hypothesis. Use the denominator and numerator before any rounding. Neither a gap nor bounded postprocessing complexity is required in this case. Section 6 gives a second application using a first-layer margin. This result does **not** identify an arbitrary softmax average with its largest summand. The simultaneous sketch with a small exceptional probability in [sketch.md](sketch.md) alone does not imply the exact hypothesis.

## 2. Flipping an answer while keeping a winner

For the moment suppose there are two pools, Alice's and Bob's. In each pool one special position has a sign, encoded by choosing one of two labels. At every other allowed position there are copies of both labels. Use one integer variable there, the change from a baseline in the count of the positive label, subtracting the same amount from the count of the negative label. The desired answer is equality of the two special signs. There are \(m\) workers. The baseline for each nonspecial allowed label is at least \(m+1\).

Assign each worker to one of the pools. Require the following property **within each pool**. For every two assigned workers \(z,w\), possibly identical, there is a vector \(v_{zw}\) with entries in \(\{-1,0,1\}\) on that pool's nonspecial allowed positions. Switching its special sign from minus to plus and adding \(v_{zw}\) preserves the target list and both worker lists. Include each worker's own multiplicity in its list. A change to a worker's availability is then impossible during a move protecting it. Set \(v_{zw}=v_{wz}\), using the same solution.

**Claim.** No exact priority rule can satisfy this condition.

For a pool whose special sign is minus, store a choice \(r_z\) of an assigned worker for every worker \(z\) assigned to the pool. The actual count change from the baseline is
\[
                            -\sum_z v_{z,r_z}.
\]
For a plus sign, omit one slot \(z\) from this sum, marking its name. Start at minus on both sides, taking \(r_z=z\). Use only the following moves, always in the pool assigned to the current winner.

* At minus, if the winner is \(z\), omit its slot and switch to plus. This adds \(v_{z,r_z}\), preserving \(z\)'s proposal.
* At plus, with omitted slot \(z\) and current winner \(w\), restore the slot with \(r_z=w\) and switch to minus. This subtracts \(v_{zw}\), preserving \(w\)'s proposal.

The other pool and its bookkeeping are unchanged. An empty pool starts at minus and needs no moves. Each update stays inside the prescribed count bounds. Every move reverses the truth bit. The old winner's priority, tie key and vote stay unchanged. For the next decision to be correct, some proposal must beat it strictly in the tie-broken order. Iteration gives an infinite strictly increasing sequence from a finite set, a contradiction. No probability distribution on the successive moves is used.

The omitted slot is important. A single fixed compensator per worker can accumulate an unbounded error when two different workers alternate. Here a single stored vector gets replaced on a return move, regardless of the order in which the two pools are used.

## 3. The incidence system and capacity

There are \(n\) possible positions on each side. Take a simple bipartite graph of degree \(g\) on both sides, with \(ng\) edges. Assign each edge \((i,j)\) a target \(t\) so each target's edges form a matching. Use at most \(c n\) targets and \(m\le c n\) workers, for an absolute \(c\). The worker and target lists are separate vertices, even if a target also acts as a sender. In the single-target family allow a single self worker whose information is already in the target list. All variable coefficients of ordinary worker lists are address-independent. A target list can have completely different coefficients for each \(t\).

Choose a uniform edge \((i,j)\) with target \(t\). Allow both \(i,j\). On each other edge of the matching of \(t\), independently choose Alice only with probability \(\lambda\), Bob only with probability \(\lambda\), and neither otherwise. At each unpaired position independently allow it with probability \(\lambda\). Take
\(\lambda=1/(80\ln(2n))\).
Thus the only doubly allowed pair at \(t\) is \((i,j)\). Each side's marginal is a product Bernoulli mask conditioned on its designated position being allowed. Call the unconditioned one-side law \(P_*\).

Fix a mask on one side. Each list has a column at each allowed index, the difference between the coefficients of its two labels. For a set \(U\) of lists, **mark** an allowed index if its stacked column cannot be expressed as a signed sum of the other allowed columns with coefficients in \(\{-1,0,1\}\). All expressions and masks in this definition are on this one side. Marks are monotone under adding lists. The marked columns have distinct subset sums, since a collision would express a marked column by the others. Consequently
\[
                     \#\text{marks}(U)\le b|U| .                     \tag{2}
\]
Indeed the subset sums have at most \((4nB+1)^{(d+1)|U|}\) possible values, including one extra count statistic. An unmarked special index gives exactly the compensator of Section 2 by negating the representing coefficients. These coefficients work at any baseline and for either sign at the other side.

## 4. Finding compatible assignments

Here are the details for the two correlated masks. All constants in the counting estimates can depend on \(c\). We write \(\ell=\ln(2n)\). Choose a large absolute constant \(C\), then set
\[
          L=\lceil(Cb/\lambda)^3\rceil,\qquad
          U_0=CbL/\lambda .
\]
The following suffices to obtain the assignment of Section 2 for at least one edge and two masks:
\[
                      b^7 \ell^8 \le c_0 g,\qquad
                      L\le c_0 g ,                                  \tag{3}
\]
where \(c_0>0\) is small enough after choosing \(C\).

**One-side packing.** For each allowed \(i\), form hyperedges consisting of a target \(t\) and zero, one or two worker vertices, whenever those lists mark \(i\). Take a maximal disjoint collection of these hyperedges, with fixed tie choices. If there are at least \(L\) disjoint edges declare \(i\) bad. The number of bad indices is \(O(bn L^{-1/3})\), deterministically for every mask. Indeed sample every vertex with probability \(L^{-1/3}\). For each bad index, with probability at least \(1-e^{-1}\) some whole edge survives. Apply (2) to the sampled vertices and average. For every other index let \(C_i\) be the worker vertices and \(D_i\) the target vertices of the chosen collection. They have sizes at most \(2L,L\). Every marking edge meets their union. On absent or bad indices use empty sets. Call this construction Alice's.

Her probability of a bad special index in the coupled experiment is \(O(b L^{-1/3}/\lambda)\) by marginal conditioning. Her probability of a good index with \(t\in D_i\) is at most \(L/g\), as the \(g\) targets adjacent to \(i\) are distinct, and her conditional law does not depend on the neighbor.

**Frequently selected workers.** Define
\[
 p_{iz}=P_*(z\in C_i),\qquad
 H=\{z:\textstyle\sum_i p_{iz}>U_0\}.
\]
This is one deterministic set fixed before drawing masks. It has size at most \(2nL/U_0\). Bob now does the same packing, but gives himself every list in \(H\) for free. His hyperedges consist of \(t\) and **zero**, one or two workers outside \(H\) when their union with \(H\) marks \(j\). The proof using (2) on the sampled vertices **together with \(H\)** bounds his number of bad indices by
\(O(b(n L^{-1/3}+|H|))\).
Call his covers \(C'_j,D'_j\). His failure probability is
\[
      O\big(b(L^{-1/3}+|H|/n)/\lambda\big)+ L/g.
\]
His worker covers contain only vertices outside \(H\).

**The two covers rarely intersect.** Put \(q_{jz}=P_*(z\in C'_j)\). Conditional on a designated edge, for events on the two sides one has
\[
               \Pr(E,F)\le (\Pr(E)\Pr(F))^\alpha,\quad
                                    \alpha=1-8\lambda.                \tag{4}
\]
For completeness, normalize nonnegative functions on the two indicators of a single disjoint mask pair to have marginal means one. Write \(x=\lambda f(1)-\lambda\), \(y=\lambda h(1)-\lambda\). Their product mean is \(1-xy/(1-\lambda)^2\). For \(q=1/\alpha\), Jensen under the probability tilted by \(f\) gives
\(\ln\|f\|_q\ge(1-\alpha)D(\lambda+x\Vert\lambda)\)
with \(D\) binary relative entropy, and likewise for \(h\). For \(x\ge0\ge y\), the two divergences sum to at least \(x|y|/(4\lambda)\). Indeed the second derivative of binary divergence in its first argument is \(1/(p(1-p))\). If \(x\le\lambda\), the sum is at least \((x^2+y^2)/(4\lambda)\). Otherwise the first divergence is at least \(x^2/(2(\lambda+x))\ge x/4\), and \(|y|\le\lambda\). Swap the sides for opposite orientations. Equal signs need only Jensen. Thus the product mean is bounded by \(\|f\|_q\|h\|_q\). Applying this inequality successively to the independent pairs gives (4), exactly as in [the paired-cell inequality](../paired_cells.md). Forced and unpaired positions cause no change.

For each designated edge the two marginal probabilities of membership are at most \(p_{iz}/\lambda,q_{jz}/\lambda\). Summing (4), then using concavity, gives
\[
 \Pr(C_i\cap C'_j\ne\varnothing)
 \le \lambda^{-2\alpha} m^{1-\alpha}
       \left(\frac1{ng}\sum_{(i,j)\ \mathrm{edge}}\sum_{z\notin H}p_{iz}q_{jz}\right)^\alpha
 \le \lambda^{-2\alpha} m^{1-\alpha}
       \left(\frac{2L U_0}{g}\right)^\alpha.                         \tag{5}
\]
For the last inequality sum over \(i\) adjacent to \(j\), then use \(\sum_z q_{jz}\le 2L\). In particular \(m^{1-\alpha}=O(1)\).

**Parameter check.** For the complete bipartite graph \(g=n\), the last bound is \(O_C(\lambda^{-2}(b^7\lambda^{-7}/n)^\alpha)\). For a smaller degree graph the same argument uses \(g\) in the denominator. The conditioning factor here can be improved by keeping the allowed-index probabilities. In fact \(\sum_z q_{jz}\le 2\lambda L\), since the cover is empty unless \(j\) is allowed. This replaces \(2L U_0\) by \(2\lambda L U_0\) in (5). Thus the bound is \(O((b^7\ell^8/g)^\alpha)\). The two earlier bad-index bounds are \(O(1/C)\) and the adjacent-target costs are at most \(2L/g\).

Thus (3) suffices. Section 5 gives both families. With positive probability neither side fails and \(C_i\cap C'_j=\varnothing\). Assign all workers in \(C_i\) to Bob, and all others to Alice. An Alice pair misses her entire cover and her target is outside \(D_i\). Thus \(i\) is unmarked for it together with the target. For a Bob pair, after removing \(H\), the remaining zero, one or two workers miss \(C'_j\) and the target misses \(D'_j\). Even including all of \(H\), his index is unmarked. Monotonicity proves the required claim for both sides.

## 5. Realizing the masks as Match3 inputs

**Convolution.** Take \(n=\lfloor\sqrt{N/64}\rfloor\), use zero-based indices, and give edge \((i,j)\) the target \(t=i+j\). Set \(h=4n\), \(K=10h\). Use the labels
\[
 A_{i,e}=K+i+eh,\qquad B_{j,f}=3K+j-fh,\qquad
 T_t=-4K-t,\qquad P=13K,
\]
for \(e,f\in\{0,1\}\), interpreted modulo \(N^4\). The queried target is present once. Either include all \(2n-1\) public targets once each, or just include the queried one. Use \(P\) as pad. At the target, the only possible zero sum uses an \(A\) and a \(B\), since the sum of offsets from the tags has magnitude less than \(K\). All signed sums have magnitude below the modulus for large \(N\). The equation reduces to \(i+j-t+(e-f)h=0\), exactly the designated matching and equality of the two label choices.

Under the chosen masks use no labels at disallowed positions. Use one symbol at each special position, with \(e=1\) or \(f=1\) denoting plus. At every other allowed position start with \(m+1\) copies of each sign and apply the changes of Section 2, where \(m\le 6n+2\) counts all possible distinct workers including the pad and the public targets. This uses at most \(4n(m+1)+2n\le N\) positions for large \(N\). All count changes keep the total fixed. The padding count is constant throughout any run of the game. Other addresses can have many matches, but the tested target has exactly the truth bit of Section 2. All witnesses there require three different symbols, so the rule for index reuse makes no difference. Conditions (3) hold if \(b\) is below a sufficiently small constant times \(n^{1/7}/\ell^{8/7}\). This proves (1).

**Simultaneous matrix queries.** Take \(u=\lfloor (N/64)^{1/4}\rfloor\), \(n=u^2\), and left positions \((a,i)\), right positions \((b,j)\) with all four indices in \([0,u)\). Match when \(i=j\), giving the edge the address \((a,b)\). There are \(n\) targets, degree \(g=u\) and \(u\) pairs at each target. Use \(h=10u^3\), \(K=10h\), and
\[
 A_{a,i,e}=K+2ua+i+eh,\qquad B_{b,j,f}=3K+2u^2 b-j-fh,
 \qquad T_{ab}=-4K-2ua-2u^2 b,\qquad P=13K.
\]
Address and sign are separated by the tags. Reduction modulo \(2u\) forces \(i=j\), then the outer coordinates are unique. Use all public targets and the same multiplicity convention. The bound now reads \(b=\Omega(N^{1/28}/\ell^{8/7})\). This is a repeated-symbol construction with equality of signs on active pairs. It does not establish the distinct-token statement in [the winner investigation](../AB/Winner/REPORT.md).

## 6. Exactness and margins

Suppose the first-layer reads are exact means followed by monotone rounding, with nonnegative real pair weights \(w\) and values \(v\). In addition to the exact rational grid case of Section 1 the following condition suffices. For each possible receiver and read there is a fixed rescaling of all weights, independent of the queried address for an ordinary worker, such that \(|w|,|wv|,|v|\le N^a\), every needed denominator is at least \(N^{-a}\), and every attainable mean used in the family is at distance at least \(N^{-a}\) from all of its rounding boundaries, for fixed \(a\ge 1\). Rounding each coefficient of the two linear sums to the nearest multiple of \(N^{-4a-4}\) changes each total by at most \(N^{-4a-3}\). For large \(N\) the quotient changes by at most
\(2N^a(1+N^a)N^{-4a-3}<N^{-a}\).
Thus two polynomial-height integer lists per scalar read preserve all records. The final priorities themselves still need no gap. The same conclusion holds whenever a deterministic simultaneous sketch with that height exists.

A priority winner can also be realized as the decision of a softmax read in a restricted regime. For example, if every sender votes \(\pm1\), a single symbol wins strictly and its total exponential mass exceeds the sum of all others, the sign of the mean equals its vote. This is a sufficient condition for applying the theorem to a sign decision, provided ranking and availability are computed from the two records. General sums and arbitrary final projections can violate it.

The proof as given requires a deterministic exact solver. A small exceptional probability for the first sketches is not automatically adequate. The game can visit many count assignments chosen in response to the computation. Ordinary logarithmic rounding of an exact real mean does not imply the stated margin, and the sender-by-sender floors of [FullHead.head](../../work/FullHead.lean) generally make the required coefficient list depend on the input denominator.
