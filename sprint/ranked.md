# Match3 with ranked attention and a dense final layer

Consider Boolean Match3 on exactly \(N\) rows modulo \(M=N^4\). A solver must get the whole output right with probability at least \(2/3\) on every input. In fact it suffices to have this guarantee for each output separately. The hard examples can be taken all distinct, and the result holds with or without index reuse.

In a **ranked layer**, each head at a row orders the sources using arbitrary priorities computed from the previous states of the receiving row and the candidate source. Public positions, parameters and coins are allowed. Break ties by a fixed rule giving a strict order, for instance by appending the index. The update can use the receiver's old state and the ordered lists of the first \(k\) sources per head, with their states, indices and scores. A public dummy can represent an empty slot. It cannot otherwise inspect losing sources. In particular the model includes top-\(k\) attention normalized on the selected list. It does not include normalization over all \(N\) sources followed by taking a few probabilities.

Put \(b_a=\sum_h k_{ah}\), the total number of places on the lists at layer \(a\). Use
\[
 T=\lceil6\log_2(2N)\rceil,\qquad A_0=1,\qquad
 A_l=128^l T^{l-1}\prod_{a=1}^l(1+b_a)\quad(l\ge1).
\]
To keep constants explicit take \(1\le D\le\log_2 N\). The lower bounds are already trivial beyond that range with these growing factors.

**Ranked layers only.** With arbitrary precision, arbitrary local maps and even position-dependent rules,
\[
                       A_{D-1}^{\,2}+A_D=\Omega(N).
                       \tag{1}
\]
The refinement (4) below gives \(\Omega(\sqrt{N})\) selected places in the larger of two layers. For depth \(D\ge2\) fixed, \(H\) heads and a constant number of places per head, the exponent of \(mpHD\) is at least \(1/(2D-2)\) up to logarithms. One ranked layer requires \(\Omega(N)\) places. With a constant number of places in total at each layer, depth is at least \(\Omega(\log N/\log\log N)\).

**A dense last layer.** Keep the first \(D-1\) ranked layers. Let the final layer read every source by ordinary softmax. Let \(C\) be the cost of a two-party comparison protocol for one receiving row when its query is public and the sources are divided between the parties. Then
\[
                        A_{D-1}^{\,2}(C+1)=\Omega(N).
                        \tag{2}
\]
Here [one real comparison per threshold bit](gt-product.md) gives \(C=O(Hmp)\) for a monotone \(p\)-bit output per head coordinate with exact internal softmax. It is \(O(H(m+1)(p+\log(2N)))\) for internal floors with the bounded summands in [the communication argument](direct-product.md). The earlier ranked layers still have unbounded word size and arbitrary local computation in the proof. With constant places per earlier head, the bound on \(mpHD\) for fixed \(D\) has exponent \(1/(2D-1)\) up to logarithms. For a ranked first layer with constant places per head followed by an unrestricted softmax layer, (2) gives a cube root with no logarithmic loss for exact normalized means with monotone output rounding. The internal-grid result holds up to logarithms.

Both claims concern the indicated selection rules. An ordinary softmax head need not have any exact ranked representation using a short list.

## How often does a record depend on two random changes?

Fix the coins of the solver. A record contains the row's old record, every selected source's old record and index in order for every head, and the actual updated state. At level zero it contains the input symbol and index. The enrichment is for analysis. The solver still uses its original state. The history ensures that a change to a selected source remains visible even when the local map discards it.

At every position independently generate two uniform possible symbols. Choose one of each pair by an independent fair bit. For a fixed row and level \(l\), take either one random coordinate of this Boolean cube or two different random coordinates. Freeze all other coordinates at the sampled bits. Then
\[
 \Pr[\text{the record changes on a single flip}]=O(A_l/N),
 \qquad
 \Pr[\text{the record depends on both free bits}]=O(A_l^2/N^2).
 \tag{3}
\]
These are averages over the random choice of positions. The row whose record is tested is fixed before those choices. The same bounds hold if we exclude the row itself from the choices, up to a constant. If the row itself is one marked coordinate, we will only apply the first bound to a different random coordinate.

Here are details of the restriction argument. We use the decision-list form of [the switching lemma](https://arxiv.org/pdf/2012.05132), and include the encoding needed for lists with arbitrary output labels. A width-\(w\) decision list returns the label of the first satisfied conjunction of at most \(w\) literals, with a default at the end. Under an independent restriction keeping each variable free with probability \(p=1/(128w)\) and otherwise fixing it to a fair bit, the canonical decision tree has
\[
              \Pr[\text{depth}\ge s]\le2\cdot 8^{-s}\quad(s\ge1).
\]
Use \(w\ge1\). At a partial assignment, take the first term not falsified. If already true, stop. Otherwise query **all** its remaining variables in a fixed order before proceeding. On a long path choose the first sequence of full query blocks reaching \(a\ge s\) queried variables. Pick a canonical such path. Encode by fixing those \(a\) stars in the restriction to satisfy the corresponding blocks, recording their division into blocks, the positions within the terms and the actual path bits. At most \((4w)^a\) auxiliary strings suffice. To decode, the first selected term is now the first satisfied term. All its predecessors were already contradicted. Locate its new fixed bits using the recorded positions and restore their actual path values. This identifies the next selected term by the same rule, until every block is decoded. Return the identified positions to stars. The ratio of the original restriction probability to that of the encoded restriction is \((2p/(1-p))^a\). Summing the geometric bound over \(a\ge s\) proves the estimate. In particular the first two moments of depth are bounded by absolute constants.

If all preceding records have decision trees of depth at most \(u\) on the current cube, each new record is a decision list of width at most \((1+b_a)u\). Enumerate a receiver path and a tuple of ordered source lists, with an old-tree path for each selected source. Require distinct indices within a head and the indicated priorities to be in order. Each viable conjunction fixes every selected priority and all information in the proposed record. Sort the conjunctions by the lexicographic order of the concatenated priority lists, highest first. The highest feasible tuple is exactly the actual winners in each head. This enumeration may be huge. Size has no role in the restriction bound.

Apply independent successive restrictions, using \(u=1\) on the first layer and \(u=T\) thereafter. Union-bound over preceding rows and levels to ensure depth at most \(T\) before the last step. The failure probability is at most \(2ND8^{-T}\). Even on failure decision trees need at most \(N\) queries. On the last step for the one record being tested, use the bounded second moment directly. Thus its restricted tree has \(E[\mathrm{depth}^2]=O(1)\). Each variable survives the whole sequence independently with probability \(p_*=1/A_l\). One may draw a full fair assignment first, then use it whenever fixing variables.

Count single coordinate changes among live variables on the path at that full assignment. Every changing coordinate must be read. For an ordered live pair whose two-dimensional restriction depends on both variables, some path on that face must read both. At least a quarter of the four equally likely vertices therefore read both. Taking expectations bounds the expected number of such ordered pairs by four times the expected squared depth. Independently, the expected number equals \(p_*^2 N(N-1)\) times the second probability in (3), because the property on the face is independent of the live mask. The analogous first moment proves the single-bit assertion. At \(l=0\) both assertions are immediate.

### Accounting for many heads together

We can sharpen (3) by using a separate priority list for each head, while encoding the **combined** query path of the row. This is a version of [Ding's top-\(k\) switching lemma, Lemma 5.1](https://arxiv.org/pdf/2611.39147#page=16). That paper studies Andreev's function. Here we use the restriction to control random changes of two input symbols in Match3. The simultaneous accounting below avoids paying a separate logarithmic overhead for each head.

With prior depth \(u\), give a source one term per pair of receiver and source paths, of width at most \(2u\). Discard incompatible paths. Order by the resulting priority, with the stated tie convention. Exactly one pair of paths per source is realized. Thus the first \(k\) true terms specify the actual list. Prepend a separate list of quota one for the old receiver path itself. Across this row there are \(B=1+b_a\) requested hits in total. Pad lists with true dummy terms at the end when necessary.

On the current restriction scan the lists in a fixed order. In each list skip falsified terms, accept already satisfied terms without a query, and on a nonfalsified unresolved term query **all** its free coordinates in one block. When the list's quota of hits is met, proceed to the next list. For a path stopping just after reaching at least \(s\) queries as above, suppose it has \(a\) queried bits divided into \(v\) blocks. In addition to the previous encoding give the numbers of zero-query hits preceding each successive block. These are nonnegative and sum to at most \(B\). There are at most \(\binom{B+v}v\le2^{B+a}\) choices. The decoder follows the quotas, skipping those recorded counts of satisfied terms across lists. The next satisfied term then specifies the current query block. Restore its true path values, count the hit only if those values satisfy the term, and continue. This works because every skipped satisfied or falsified term was already determined at the original step. Nothing about later artificially fixed stars changes that status.

Take \(p=1/(256u)\). With width \(w=2u\), the resulting tail is bounded by
\[
 2^B\sum_{a\ge s}(16pw/(1-p))^a\le 2^{B+1}4^{-s}.
\]
This gives second moment \(O(B^2)\), and depth at most \(B+T\) except with probability at most \(2^{-2T}\). Applying the argument of (3) with these depths shows that throughout (1), (2) and (3) we may **also** use
\[
         A'_0=1,\qquad
         A'_l=256^l(1+b_l)\prod_{a<l}(1+b_a+T) .
         \tag{4}
\]
The sum over preceding levels remains geometric. In particular two ranked layers satisfy
\[
               (1+b_1)^2+(1+b_1+T)(1+b_2)=\Omega(N).
\]
For any fixed \(D\ge2\) the maximum \(b=\max_a b_a\) obeys \(b=\Omega_D(N^{1/(2D-2)})\) without a logarithmic loss. Indeed \(b<T\) cannot satisfy the bound for large \(N\), and for \(b\ge T\) use (4). In (2), when each earlier head selects at most a constant number of rows, use \(A'_{D-1}\le C_D(1+H+\log N)^{D-1}\). The word-cost logarithms there are separate.

### Tightness for the number of selected places with public positions

In the powerful ranked model **only**, the exponent of \(b\) is tight. This example uses public positions, large states and an arbitrary final pair predicate. Set \(g=\lfloor\sqrt N\rfloor\), \(s=\lceil N/g\rceil\) and \(v=\lceil s^{1/(D-1)}\rceil\). Divide the input positions into \(g\) public blocks of size at most \(s\). In the first \(D-2\) layers merge lists in a \(v\)-ary tree within each block. Designate an existing position to represent every nonempty subblock, reusing child positions after each merge. At level \(D-1\) use \(g^2\le N\) workers, one per ordered block pair. Each requests at most \(2v\) representatives and obtains both entire blocks. When \(D=2\) it requests the raw rows of the two blocks. Every target retains its original symbol and position.

In the last layer each target ranks first any worker containing a valid pair for it. A single selected worker then suffices to decide the answer and supply a witness. With the indices included the strict variant is immediate. This is deterministic on every input. Thus for fixed \(D\ge2\) the optimum number of selected places per layer is \(\Theta_D(N^{1/(2D-2)})\) in this model. The listed workers may store \(\Theta(\sqrt N)\) symbols and the final priority may inspect an entire stored list. Charging their word width and realizing this priority by a dot product is a separate problem. This construction gives no small-\(mpHD\) upper bound for standard softmax.


## From the faces to the full input

Consider any number of marked positions, each switched from a base value to an alternative. The base vertex and all vertices with one or two switches on form the collection of faces used here. Suppose each record through some ranked level, on every two-switch face based at the base vertex, depends on at most one of the two switches.

For a fixed record the dependencies on these faces are consistent. If a switch changes its value alone, no other switch can do so, by looking at their joint face. An interaction visible only at the vertex with two switches on would require dependence on both. Thus on this collection each record depends on one identified switch or none.

In fact this holds on the whole cube. Prove it inductively. For a desired input with set \(U\) of switches on, take the receiver's baseline for this step to be \(S=U\) intersected with the record's one possible dependency, so \(|S|\le1\). For any candidate source \(j\), add to \(S\) the one dependency of \(j\)'s preceding record if that switch belongs to \(U\). This gives a face vertex with at most two switches on. There the receiver's entire new record equals the one at \(S\). Its old state and the old record of \(j\) equal those on the desired full input by induction. For candidates on the baseline winning lists, this proves their records and priorities remain the same on the full input. Every other candidate loses to the same lists in the face vertex built for that candidate. All priority comparisons therefore persist on the full input. This proves the induction. The argument works from an arbitrary base assignment, by calling a flip away from it an on switch.

## Planting exactly one triple

Choose three distinct positions uniformly in order, with the first one the target. The base values are independent uniform residues. The three alternative values are independent of the base, uniform subject to summing to zero. Every two alternatives are independent uniform. In particular any face with only two alternatives available has precisely the independent replacement law in (3). All other positions are unchanged.

A union bound over the three faces, the \(N\) rows and the preceding levels costs \(O(A_{D-1}^2/N)\), using the geometric growth of \(A_l\). For the target's final record it suffices that flipping either partner does not change it at any edge among the proper vertices, meaning those other than the all-on vertex. Each such edge has the ordinary single-replacement distribution for a uniform position other than the target. Indeed at most one other planted value is already installed on such an edge. This costs \(O(A_D/N)\). The proper vertices with a given setting of the target bit are connected by those partner flips. The target's final record there depends on its own switch alone. The preceding proof applies to this one row at the final level.

Consequently the final answer at the target agrees between the all-on input and the input installing only the target, apart from probability \(O((A_{D-1}^2+A_D)/N)\). The former input has a hit, and the latter is iid with no hit except with probability \(O(1/N)\). Both are distinct with probability \(1-O(1/N)\). The same holds for uniqueness of the planted triple among unordered matches by the elementary count in [the three-list argument](one_hit.md). For each input pair run the solver with the same random tape. Marginal correctness forces disagreement with probability at least \(1/3-O(1/N)\), proving (1).

The same bound holds for the single global existence bit requested at a fixed row. Exclude that row from the three marks and test all edges among proper vertices in the last layer. Every such edge has the same single-change law. On success the fixed row is constant on those vertices, which again suffices for the priority comparison. For (2) below one may similarly use a fixed global output row, since on disjoint inputs there is no hit anywhere except with probability \(O(1/N)\).


## Keeping many hidden tests for a dense final layer

The challenge for (2) is that a general final head can inspect all the earlier records. We will reveal a few of the input control bits to ensure each remaining source depends on at most one private bit. The reveal procedure is an actual two-party protocol. In particular the choice of hard cases for a randomized solver does not depend on its tape.

### A deterministic rule for choosing what to reveal

Take a public input cube of binary switches on separate rows, with some switches already fixed. We can evaluate the entire ranked prefix at every point of this cube for free **in the communication proof**. If some record depends on at least two free bits, choose such a record at the earliest possible level, breaking ties publicly. Every preceding record is now a function of one free bit or a constant. There is a publicly selectable bit \(u\) such that flipping \(u\) always changes the chosen record, whatever the other free bits are.

* If the receiver's old record depends on a bit, use it. The new record contains the old one.
* Otherwise the receiver is constant. At least one head has a nonconstant ordered list of selected records. In this head take the highest attainable priority among sources with nonconstant old records. At its maximizing setting this source must be selected. Otherwise at least the whole quota of constant sources ranks above every possible nonconstant source, contradicting variability of the list. The selected source depends on a bit \(u\). Flipping it changes either the list of indices or this selected record. The argument permits several sources to depend on the same bit.

Take any actual assignment of the free bits. The chosen record varies with another bit when \(u\) is set to one of its two values. At that setting some **single** flip of another bit \(v\) from the actual remaining assignment must change it. If all those flips left the record unchanged, all baseline winners would stay unchanged and every candidate would still lose or win as before for every setting of the other bits, since the receiver is fixed and each candidate has at most one other dependency. This is the same priority comparison as above. Thus on the \((u,v)\) face at the actual assignment the chosen record depends on both variables. This conclusion holds also when the other bit is in the same pair of controls as \(u\).

Reveal \(u\) and repeat, stopping when all records are constant or functions of one remaining bit. For any actual assignment, the number of reveals is at most the number of unordered pairs of original switches on whose face at that assignment **some** prefix record depends on both. Indeed charge the step to \(\{u,v\}\) just found. Previously fixed bits have their actual values, so this really is an original face. No later charge can use \(u\). Only the publicly determined \(u\) is requested. The proof never requires the parties to know the charging bit \(v\).

### The hard input cube

Write \(A=A_{D-1}\). Choose \(r\) a multiple of four, of order \(cN/A^2\), with a small absolute constant \(c\). If this quantity is below a fixed large constant then (2) already holds after reducing its implicit constant. Choose a uniform target position, and \(r\) ordered pairs of positions without replacement among the others. All data for the following encoding except for the control bits are public. The target is a uniform residue \(z\). In pair \(d\) give the left position options \(X_d^0,X_d^1\) and the right position options \(Y_d^0,Y_d^1\), with
\[
                 Y_d^1=-z-X_d^1\pmod M .
\]
All other choices, including leftover symbols, are independent uniform. Alice selects left options by her \(r\) private bits and Bob selects right options by his. Under \(\mu_0\) from [the comparison proof](gt-product.md) the two strings have weight \(r/4\) and are disjoint. Under \(\mu_1\) they have the same weights and exactly one common one. For every disjoint control assignment the observed input is iid uniform. For every one-intersection assignment there is a target hit. The probability of duplicates is \(O(1/N^2)\) under either law, and accidental hits have probability \(O(1/N)\).

Fix any disjoint control assignment and any solver tape. For a given pair of switches there are at most two involved pairs of positions. Form a separate cube on **all positions of those pairs and the target**, at most five positions. Use an independent uniform dummy at the target in the base vertex, switching to \(z\). Use the original zero and one options at the involved pairs. Keep every other pair at its observed setting. Those other observations are independent uniform even conditionally on \(z\), because none uses two one-options. The alternatives in the small cube are pairwise independent uniform, and the base symbols are independent of them. Its two-switch faces at the all-zero vertex therefore have exactly the law needed for (3), including the random positions.

Except with probability \(O(A^2/N)\) every prefix record depends on at most one variable on every such face, by the same union bound as before. By the whole-cube conclusion, the chosen two switches cannot then be charged, even at the actual assignment with the target installed and possibly other one-options in the two pairs. This step handles a mate that is already on. Ignoring it would incorrectly treat the alternative value as independent of the target and its observed mate.

Summing over fewer than \(2r^2\) potential charges bounds the expected number of reveals under \(\mu_0\) by \(O(r^2 A^2/N)=O(cr)\). This estimate holds for each tape separately. It uses no promise about what happens on intersecting strings.

### Completing the protocol

First reduce the solver's error on the target to at most \(1/100\) by a constant number of independent runs and majority. For each run perform the reveal procedure. Truncate at \(\varepsilon r\) requested bits in total, answering **yes** at truncation. Public functions and private bits already disclosed can be reused. On \(\mu_0\) the probability of truncation is at most \(1/100\) by Markov after fixing \(\varepsilon>0\) and choosing \(c\) sufficiently small. Truncation is always correct under \(\mu_1\).

After successful simplification each prefix source can be computed by Alice alone or Bob alone, according to the owner of its bit. Constant sources may be assigned publicly. If needed disclose the target's one remaining bit so its entire query is public. Use \(O(C+1)\) comparisons to obtain all the required final outputs at this target. The cost across the constant number of runs is at most \(\varepsilon r+O(C+1)\), with a public rule for rounding the cap down.

The event of answering no has probability at least \(0.95\) under \(\mu_0\) and at most \(0.05\) under \(\mu_1\), including the random embedding and public coins for large \(r,N\). Yet [the signed comparison bound](gt-product.md) shows for any such event \(E\) at cost \(h\) that
\[
           \mu_0(E)\le4\mu_1(E)+100^h(r+1)^3 2^{-\gamma r/8}.
\]
This holds separately on each public tape and hence on average. Choose \(\varepsilon\) sufficiently small in terms of \(\gamma\). The inequality forces \(C+1=\Omega(r)\), proving (2).

### Why deletion fails

Deleting a row unselected by an output's current computation can still change an unselected competitor and make it win. For example let a candidate in layer one prefer a blocker if present and otherwise set a flag. A layer-two target prefers that candidate only when flagged, choosing itself otherwise. In the original computation neither candidate nor blocker appears on its selected paths. Removing the blocker changes the output. The argument here keeps the positions fixed, records selected identities even when the update ignores them, and compares every potential competitor on a two-switch face.


## A consequence for full softmax at a specified numerical tolerance

This consequence has **no** cap on the largest attention weight or the number of positive keys. It requires stability of the output under errors in the weighted means. Fix \(0<\eta\le1\). For each head coordinate bound the magnitudes of its values by \(V\ge1\), allowing different bounds per input and coordinate. Suppose that changing each computed head coordinate simultaneously by at most \(\eta V\), before its final output rounding, preserves the actual next state. It suffices that the final answers stay unchanged under a sequence of such perturbations at the visited states. This is a normalized absolute tolerance, not a relative tolerance with respect to a possibly tiny mean. The requirement on the last layer can be dropped when using (2).

For each stable head generate
\[
                  L=\left\lceil8\eta^{-2}\ln(200NDHm)\right\rceil
\]
independent ranked choices per receiving row. With unnormalized masses \(e_j\), draw independent rate-one exponential variables \(Z_j\) and choose the smallest \(Z_j/e_j\) over positive masses. Each priority uses only the two old states and fresh public coins. A dummy loses to every positive key and handles a zero total by returning zero. For positive total \(Z=\sum_j e_j\), integrating \(e_j\exp(-Zt)\) from zero to infinity gives selection probability \(e_j/Z\). Return the sample mean of the selected values. Hoeffding gives error at most \(\eta V/2\) except with probability at most \(2\exp(-L\eta^2/8)\). Conditional on previous samples this bound is unchanged. A union bound over all coordinates and all layers costs at most \(1/100\) in overall success.

For the internal grid of step \(1/S\), use the floored exponential masses themselves. The difference between the ideal average for those masses and the internal-grid answer is at most \(N(V+1)/S\), from rounding the probabilities and products. If \(S\ge4N/\eta\), this fits the remaining half of the tolerance. Zero total also works because the grid semantics return zero there. The simulation is solely for a lower bound. It grants arbitrary real priorities and local work, and needs no finite-precision implementation of the random clocks.

Apply (1) with \(b_a\le HL\), or (2) with that cap only on the preceding layers. The change from \(2/3\) to \(2/3-1/100\) leaves both proofs valid. For two layers with \(W=mpHD\le N\), the first result with (4) implies
\[
                W=\Omega\!\left(\frac{\eta^2\sqrt N}{\log(2N)}\right).
\]
For fixed \(D\ge2\), \(W\) polynomially bounded and \(\eta^{-1}\) polylogarithmic, the exponents \(1/(2D-2)\) and \(1/(2D-1)\) follow up to logarithms. In particular, a two-layer network with product \(N^{1/2-\varepsilon}\) would need to be sensitive to perturbations of size \(O(N^{-\varepsilon/2}\log^{1/2}(2N))\) or smaller at some input and tape. On the grid this last inference uses a fine enough \(S\) for the proposed tolerance.

The limitation is substantial. A uniform head can count an integer by scaling a mean by \(N\), and a change of order \(1/N\) can then matter. The existence of a logarithmic-bit representation gives no inverse-polylogarithmic stability guarantee. The theorem leaves the exponent for arbitrary softmax open.
