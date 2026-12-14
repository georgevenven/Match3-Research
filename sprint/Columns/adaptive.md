# A fixed number of adaptive priority queries

This proof allows the next priority order to depend arbitrarily on the records of the earlier winners. The target may have its own learned first-layer record. We use the count statistics and the priority semantics of [winner.md](winner.md), and require **exact** correctness. The argument is independent of how many distinct real priorities a query can use.

## 1. Statement

Fix a positive integer \(k\). For each possible sender and each target, give the second layer the corresponding \(d\) integer linear statistics of the input counts, of coefficient magnitude at most \(B\). For an ordinary worker these statistics have fixed coefficients over all the tested addresses. Include identity and own count for free. After the target is given its own statistics it gets \(k\) successive queries. In each query every worker's priority is any function of that worker's statistics, the target's statistics, the address and the entire previous transcript. The highest priority, with fixed tie breaking, returns the winner's identity and statistics. The final Boolean function is arbitrary. Suppressing workers, choosing a specified sender, or returning a default from a dummy worker are allowed. Nonadaptive queries are a special case.

For position-free Match3 at length \(N\) and modulus \(N^4\), under either index convention, with repetitions allowed, put
\(b=(d+1)\lceil\log_2(8NB+8)\rceil\).
Then
\[
 \boxed{\quad b\ \ge\
      \Omega_k\!\left( N^{1/((k+1)(4k+3))}/\log^2(2N)\right) .\quad}       \tag{1}
\]
For the simultaneous matrix-query family in Section 5 the power is \(1/(2(k+1)(4k+3))\). Thus for polynomial \(B\), the exponent in (1) is strictly above \(0.01\) even at \(k=4\). At \(k=1\) the single-winner proof in [winner.md](winner.md) saves logarithmic factors. The asymptotic constants may depend on \(k\).

Using a pair of integer sums for each first-layer read gives the attention applications and limitations in [winner.md, Section 6](winner.md). In particular, this takes arbitrary learned integer tables of unnormalized weights and weighted values of polynomial height, with arbitrary rounding of the resulting ratio. A margin on the first-layer reads suffices under the rescaling there. An ordinary exact softmax average in layer two need not be decided by any constant number of winners. The theorem leaves such averages open.

## 2. A reservoir of adjustable positions

Use the incidence system of [winner.md, Section 3](winner.md). There are \(n\) positions on each side, \(ng\) edges, and at most \(cn\) targets and \(cn\) potential workers. Each target indexes a matching and each vertex of the bipartite graph has degree \(g\). Write \(\ell=\ln(2n)\), \(\lambda=1/(80\ell)\), \(q=2k+1\). We first prove that the construction works when
\[
                   (b\ell^2)^{2q+1}\le c_k g                          \tag{2}
\]
with \(c_k>0\) sufficiently small depending also on \(c\).

For a specified address \(t\), draw reservoirs \(R_A,R_B\) with **no** double membership along its matching. On each matched pair use Alice only, Bob only or neither with probabilities \(\lambda,\lambda,1-2\lambda\), independently across pairs. Unpaired positions independently enter their own reservoir with probability \(\lambda\). Each marginal is the same Bernoulli product law for every \(t\). No index is forced. We select special edges *after* this draw. Neither endpoint of a special edge will be in its reservoir.

Fix one side and write \(R\) for its reservoir. For every collection \(U\) of worker and query lists, mark a position if the difference column for its two labels, in the stacked lists \(U\), is outside the signed span of the difference columns indexed by \(R\). Here signed span means sums with coefficients in \(\{0,1,-1\}\). Marks are monotone in \(U\). With probability at least \(1-n^{-5}\), simultaneously
\[
               \#\{\text{marks for }U\}\le a|U|,
            \qquad a=C_0 b\ell/\lambda                                  \tag{3}
\]
for an absolute \(C_0\) large enough. Indeed a maximal collection of reservoir columns with distinct subset sums has size at most \(b|U|\) by the same counting as in [winner.md](winner.md). Its signed span contains the entire reservoir. For a fixed \(U\) and a proposed collection of size at most \(b|U|\), if more than \(a|U|\) positions are outside its signed span, the chance the reservoir misses all of these is at most \(\exp(-\lambda a|U|)\). There are at most \((2cn)^{|U|}(n+1)^{b|U|}\) choices of \(U\) and collection at each nonzero size. This proves (3) by a union bound, also when the choice of dictionary depends on the reservoir. With no lists, no position is marked. On failure use empty covers in all ensuing probability estimates and later discard the whole realization.

## 3. Covers in which no worker is used too often

The following construction is performed separately on each side. It can depend on the entire one-side mask but does not know which target's matching was used to couple the sides. For position \(i\), consider all pairs \((t,S)\) with \(t\) a target and \(S\) a set of at most \(2k\) workers for which the lists \(\{t\}\cup S\) mark \(i\). An empty \(S\) is possible. Choose a large \(C_k\) depending only on \(k,c\), and put
\[
              L=\lceil (C_k a)^q\rceil,\qquad U_0=C_k a L.
\]
We will discard at most \(O_{k,c}(n/C_k)\) positions and assign to each remaining \(i\) a worker set \(C_i\) and a target set \(D_i\) with
\[
 |C_i|,\ |D_i|\le q^2 L,\qquad
 \#\{i:z\in C_i\}\le q U_0,\qquad
  (t,S)\text{ marks }i\ \Longrightarrow\
           t\in D_i\text{ or } S\cap C_i\ne\varnothing.               \tag{4}
\]
Discarded indices have empty sets.

Here are the details of the degree control. Initially the free set of workers \(H\) is empty and each index has its full family of pairs. Work in \(q\) rounds. A pending pair \((t,S)\) remains a witness of marking with \(H\) added, and \(S\) is disjoint from \(H\). All its vertices, including \(t\), form an edge of size at most \(q\). Take a maximal disjoint collection separately for each \(i\). Discard indices with at least \(L\) edges in this collection. Their number in a round is
\[
                      O_c\big(a(nL^{-1/q}+|H|)\big).
\]
To see this, sample all vertices outside \(H\) independently with probability \(L^{-1/q}\). For a discarded index the chance of containing some whole edge is at least \(1-e^{-1}\). Apply (3) to the sampled vertices with \(H\) added. The argument is deterministic on the mask satisfying (3), as the sampling is just a counting device.

The selected edges for any remaining index use at most \(qL\) vertices. Keep all their target vertices permanently in \(D_i\). Among their worker vertices, put workers occurring for more than \(U_0\) different indices in a new free set \(J\); there are at most \(n q L/U_0\) such workers. Keep every other selected worker permanently in \(C_i\). Remove all pairs already covered by the permanent choices. Any remaining pair intersects \(J\), by maximality of the disjoint collection. Delete \(J\) from its worker set and add \(J\) to \(H\). The pair still witnesses a mark with the free set, and has strictly fewer workers. Pending pairs always arise from the original pairs just by deleting free workers. Previously kept vertices need never be removed, even if they later become free for counting purposes.

After \(q\) rounds there are no pending pairs, because there were at most \(q-1\) workers initially. The free set never exceeds \(q^2 n L/U_0\). The total number discarded is \(O_{k,c}(n/C_k)\), and the union of the permanent choices satisfies (4). Use fixed tie rules throughout. This procedure gives covers \(C_i,D_i\) on Alice's side and \(C'_j,D'_j\) on Bob's side.

**Selecting a matching and \(k+1\) edges.** Draw a uniform edge and couple the reservoirs according to the address on that edge. The probability of a mask failure or discarded endpoint is \(O_{k,c}(n^{-5}+1/C_k)\). The probability that the address belongs to either endpoint's target cover is at most \(2q^2 L/g\). The chance of either endpoint lying in a reservoir is at most \(2\lambda\).

Let \(p_{iz},p'_{jz}\) be the one-side probabilities that worker \(z\) lies in \(C_i,C'_j\), respectively. The correlated-mask inequality (4) in [winner.md](winner.md) applies with no conditioning cost. With \(\alpha=1-8\lambda\), the probability of intersecting worker covers is bounded by
\[
       (cn)^{1-\alpha}
       \left(\frac{1}{ng}\sum_{(i,j)\ {\rm edge},z}p_{iz}p'_{jz}\right)^\alpha
       \ \le\ (cn)^{1-\alpha}\left(\frac{q^3 U_0 L}{g}\right)^\alpha .  \tag{5}
\]
Here we used (4), summed first over \(i\) and then over \(z,j\). The leading factor is bounded. With \(C_k\) large, then \(c_k\) small in (2), the total failure probability is less than \(1/4\) for sufficiently large \(n\). In particular the sum over targets of the expected number of good edges in each matching is at least \(3ng/4\), since the coupling depends on the edge only through its address. Thus some single \(t\) and one realization have at least \(3g/(4c)\) good edges.

Among these edges we can retain \(k+1\) whose worker covers \(C_i\cup C'_j\) are mutually disjoint. A greedy choice excludes at most \(1+4q^3 L U_0\) edges including itself, because the edges are in a matching and each worker belongs to at most \(qU_0\) covers per side. Condition (2) with a sufficiently small constant ensures room for all the choices. In particular an individual worker occurs in the cover of **at most one** selected edge, and the two covers at that edge are disjoint.

## 4. Preserving the complete prefix of winners

Use each selected edge as a separate potential match. It has two signs. No other edge at \(t\) has both endpoints present. For each of the \(k+1\) edges and each of its two endpoints, create a separate copy of the following finite state space. For the Alice endpoint \(i\) let
\[
     \mathcal U_i=\{S:\ |S|\le k,\ S\cap C_i=\varnothing\}.
\]
For the Bob endpoint \(j\) use \(C'_j\) instead. Include the empty set. For any \(S,S'\in\mathcal U_i\), the union has at most \(2k\) elements, avoids \(C_i\), and \(t\notin D_i\). By (4) and the definition of marking, the sign switch at \(i\) can be compensated on Alice's reservoir with coefficients \(0,\pm1\) while keeping the lists in \(S\cup S'\) and the target list fixed. Fix one such vector for each pair. The identical assertion holds for every Bob endpoint. None of the vectors changes a special position.

Use the omitted-slot state space from [winner.md, Section 2](winner.md) with the members of \(\mathcal U_i\) as the slot names. At any state and for any \(S\in\mathcal U_i\), there is a move reversing the sign at \(i\) and preserving the target and every worker in \(S\). At minus omit slot \(S\); at plus restore the previously omitted slot with partner \(S\). The actual reservoir changes are the **sum** of the changes in all these separate state spaces. All protections hold by linearity even though the spaces use the same physical positions. With
\[
     P=\sum_{j=0}^k\binom{m}{j},
\]
a baseline of \(1+(k+1)P\) copies of each sign per reservoir position suffices. Keep all other positions absent except for one sign token at each special endpoint. These moves preserve the total number of tokens.

Start with any joint state. First fix a value of the target statistics that occurs. Consider the nonempty set of all joint states with this value. Inductively maintain a nonempty set with a fixed transcript of the first \(l\) queries. Retire the edges whose worker covers contain a previously selected winner, and fix their two component states to values making them nonmatches. At most \(l\) are retired. The remaining edges are live. The maintained set is cut out just by the target value, the fixed list values at the selected workers and the retired component states. Throughout it the previous winners stay correct as a transcript, by the maximality argument below.

For query \(l+1\), take a state and an available worker \(z\) attaining the highest tie-broken priority over this set and all workers. A default can be represented by an extra fixed worker. Fix this worker's statistics at their attained values. It must now win throughout the smaller set, since the earlier transcript is fixed and no greater proposal could occur anywhere in the former set. If this worker meets a live edge's cover, there is only one such edge. All earlier winners avoid both of its covers. At least one endpoint's cover also avoids \(z\), by disjointness. On that endpoint we can, if needed, switch its sign while preserving the target, all earlier winners and \(z\). This makes the edge a nonmatch. Fix its component states as just attained and retire it. This construction preserves nonemptiness and the induction conditions.

After \(k\) queries a live edge remains. On every live edge both endpoints can still be toggled separately while preserving the whole transcript. First set every live edge to be a nonmatch, then turn one into a match. The two states have the same final transcript and opposite correct answers. This is impossible for an arbitrary deterministic decoder. If a procedure stops early, pad it with fixed queries.

## 5. Size and arithmetic

Use the labels of [winner.md, Section 5](winner.md). They support many edges of the tested matching simultaneously. In convolution, include every public target once or just the queried one. In the matrix family include every public target once. All remaining rows are pad tokens. The true answer at the chosen target is the OR of the \(k+1\) equal-sign events, since no other pair has both endpoints present and every witness uses three different symbols. The labels have size polynomially below \(N^4\), so taking residues introduces no unintended witnesses.

There are at most \(cn\) workers, for a fixed \(c\). For fixed \(k\) the count used by all reservoirs, special endpoints and targets is at most \(C'_k n^{k+1}\). Choose \(n=\lfloor(N/C'_k)^{1/(k+1)}\rfloor\) for convolution, using the same labels with the new \(n\). For simultaneous matrix queries take the largest perfect square below this bound. Then \(g=n\) for convolution and \(g=\sqrt n\) for the matrix family. Substitution in (2) proves (1) and the matrix bound.

These count assignments can depend on the candidate network. No distributional transfer from the small error event of [sketch.md](sketch.md) is assumed. The proof does not bound the number of priority queries needed to simulate general normalized sums with signed cancellation.

