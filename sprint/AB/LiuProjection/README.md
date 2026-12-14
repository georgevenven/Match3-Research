# What sparse modular listing can do for Match3

**Result.** Liu's short-integer listing statements imply a deterministic all-output RAM algorithm for quartic Match3. Their transfer to attention needs a further idea. Even when each worker can perform unlimited local computation on its inputs, batching the pairs left by one linear projection can require square-root width up to logarithmic factors. This is a lower bound for an explicit method of checking candidates. It leaves implicit tests and general attention open.

[The deterministic filter](filter.md) uses $N^{1/3+o(1)}$ width with short words. It returns certified decisions or an explicit unresolved status. [The small-target algorithm](small.md) settles up to $\lceil N^{1/3}\rceil$ remaining target values in constant depth. Neither result assumes the listing lemmas of the preprint.

## 1. The useful part of the preprint

The source is Yilin Liu, [*Deterministic Algorithms for 3SUM and Min-Plus Convolution over the Reals*, v1](https://hexagonmath.org/2612.02029v1), 14 December 2026. [Theorem 1.1](https://hexagonmath.org/pdf/2612.02029v1#page=1) returns one 3SUM witness. For our inputs, [Lemmas 2.2 and 3.1](https://hexagonmath.org/pdf/2612.02029v1#page=2) are more useful. This section uses those statements as hypotheses. We have not independently checked the external dependencies [4–6] or the numerical certificate for capped listing. The four-site construction in Section 6 lies outside the lower bound proved below.

In the equal-list, short-integer case, take the batch parameter $a=0$, no markers and $X=n$. [Appendix F, column 1](https://hexagonmath.org/pdf/2612.02029v1#page=30) gives $q=0.33985514$. The value $0.337313$ is used in a different range. Keep four quantities separate.

| Quantity | Exponent in $n$ at $a=0$ |
| --- | ---: |
| Projection volume, excluding the arbitrarily small slack allowed in the paper | $1+q=1.33985514$ |
| Listing cap per target | $1-q=0.66014486$ |
| Total size of $n$ lists at the cap | $2-q=1.66014486$ |
| Capped listing work bound | $\sigma=1.83399743$ |

The projection is a linear map on digits with carry patterns handled separately. Its image volume is distinct from the modulus inside a chart. Even one full image array distributed across $n$ rows costs $n^q$ scalars per row, a fixed power above $n^{1/3}$. This observation is specific to directly storing that array.

**All-output corollary, conditional on those lemmas.** At $M=N^4$, all $N$ answers, with either index convention, take deterministic $O_\varepsilon(N^{\sigma+\varepsilon})$ RAM work for each fixed $\varepsilon>0$ under the short-integer provisions of [Appendix A](https://hexagonmath.org/pdf/2612.02029v1#page=13).

*Proof.* Sort into distinct residues $U$ with their multiplicities. Take $n=N$ as a size bound. For each $s=0,M,2M$, request the targets $s-t$ in $[0,2M-2]$ for $t\in U$ against the two source lists $U,U$. Each list has distinct entries, all with $O(\log N)$ bits. A fixed $s$ has no duplicate requests. These three ordinary equations account for every modular solution. Lemma 3.1, using the capped calls of Lemma 2.2, either lists a target's solutions or certifies at least $T$ genuine solutions up to rounding, with $T$ growing as $n^{1-q}$. Projection and direct scans have lower rate than $\sigma$. The carry expansion and finite number of passes fit the rate slack specified there.

For strict indices, a listed pair is feasible precisely when the demand of each symbol in $(t,u,v)$ is no larger than its multiplicity. For a fixed integer target, at most three ordered solutions can fail. At most one has $u=t$, at most one has $v=t$, and at most one has $u=v$. Thus a certificate of four or more **distinct ordered source pairs** already suffices. Use the cap only at sufficiently large $n$ and brute force the remaining finite sizes. A certificate for projected collisions alone would not suffice. Combine the three passes and copy each answer to all rows with that symbol. The bound on the total number of true solutions in Proposition 3.3 is unnecessary when a heavy target may be settled this way. ∎

The attention cost $mpHD$ does not charge RAM steps. It also does not provide indexed shared memory. The following test of a proposed transfer charges only which source records meet.

## 2. A bound for testing the surviving pairs locally

Take $N=3n$ distinct tokens in three roles of size $n$. A public encoding below makes solving the target rows a subproblem of ordinary Match3. The role labels can be given away. Let $P$ be a prime, $B=\lfloor P/4\rfloor$, $D=\lfloor B/2\rfloor$, and use $d$ digits. Test a surjective linear projection $L:\mathbb F_P^d\to\mathbb F_P^r$ on the untagged digits. Write
$$
 K=P^r,\qquad \mu=D^{-r},\qquad \Lambda=K\mu,\qquad p=n\mu .
$$
Fix $\varepsilon>0$ and assume $n^{1+\varepsilon}\Lambda^2\le K\le n^{2-\varepsilon}$, $D^d\ge n^{3+\varepsilon}$ and $B^d\le n^4$. Fix the digit system and $(P,d,r)$ before choosing the input. The dimensions and the prime may vary with $n$. Let $\ell=\ln(2n)$. The assumptions serve asymptotic estimates. Some of these parameter choices require very large $n$.

**Theorem.** For every sufficiently large admissible $n$ there is a single all-NO, distinct-token input with the following property simultaneously for **every** $L$. Keep only singleton projected labels within each list, thus granting a free solution to records in colliding classes. Take any subset of at least $n/3$ of the remaining targets. If every surviving candidate pair for these targets must meet in some local computation, then $O(n)$ workers used in $R$ rounds with at most $m$ distinct source records at a worker in a round satisfy
$$
 \frac{n^3}{K}\ \le\ O\!\left(nR(m\ell^3+m^2p\ell)\right),
 \qquad
 m\ \ge\ \Omega\!\left(
 \min\left\{\frac{n^2}{KR\ell^3},\sqrt{\frac{n}{\Lambda R\ell}}\right\}\right).
 \tag{1}
$$
A worker may receive the entire target set for free, place source records adaptively, and check all pairs from its two local subsets in one step. All other communication is free. The hypothesis is that the two actual source records for each candidate are jointly available in some such step. A representation that tests a group of pairs without making the input records co-resident is outside the theorem.

For example take $\varepsilon=0.1$. For fixed sufficiently large $P$, the loss exponent in $\Lambda=(P/D)^r$ can be made arbitrarily small by increasing $P$ first. For any prescribed $q\in(0.30,0.40)$, one can also take $r=12$, $d=32$ and primes near $n^{(1+q)/12}$, within a factor of two. Then $\Lambda=O(1)$, and (1) gives $\widetilde\Omega(\sqrt n)$ at polylogarithmic depth. The growing-prime example concerns the placement theorem only. It makes no assertion about the running time of Liu's seed search with a growing alphabet.

### 2.1 A common hard input for every projection

Draw independent vectors $A_i,B_j$ uniformly from $\{0,\ldots,D-1\}^d$. Each target $C_k$ is a sum of two **fresh** such vectors, independently of the source lists and other targets. Digits add without carries in base $B$. The largest atom of any unprojected record is at most $D^{-d}$. A union bound over at most $n^3$ equations and $3n^2$ within-list coincidences shows that with probability $1-o(1)$ all lists are distinct and there are no solutions.

Let $[x]$ be the base-$B$ value of a vector and put $H=5B^d$, $M=(3n)^4$. Use $H+[A_i]$, $3H+[B_j]$ and $M-4H-[C_k]$. For large $n$ the tag classes are disjoint. Taking the last class as negative, each sum has absolute value below $M$. The digit contribution has absolute value below $3B^d<H$, and three tags chosen with replacement from $1,3,-4$ sum to zero only by using one of each. A modular zero therefore gives exactly $A_i+B_j=C_k$ and conversely. This works with or without index reuse.

Fix $L$ temporarily, write $a_i,b_j,c_k$ for the projected records, and let $f$ denote the common source law. Fixing all but $r$ independent pivot columns leaves at most one choice of the pivot digits at each image value. Thus $\max f\le \mu$. The target law $g=f*f$ also satisfies $\max g\le\mu$. There are at most $P^{rd}=\exp(O(\log^2 n))$ maps. All following failure bounds allow a union over these maps, even when the chosen map depends on the whole input.

A target with $g(c)<1/(100K)$ has probability at most $1/100$. Except with exponentially small probability fewer than $n/20$ targets have this defect. The following estimates use elementary binomial or bounded independent-sum tails. For $s$ independent draws from a law with atoms bounded by $u$, the repeat count is dominated by a binomial with parameters $s,su$ when $su\le1$. Indeed, expose the records sequentially and condition on the past. The number of records in nonsingleton classes is at most twice the repeat count. Since $p\Lambda\le n^{-\varepsilon}$, except with probability $\exp(-n^{\Omega(1)})$, each list loses at most $n/(400\Lambda)$ records to nonsingletons.

Fix a label $c$ with $g(c)\ge1/(100K)$. The random variables $f(c-a_i)$ lie in $[0,\mu]$ and have mean $g(c)$. Their sum is at least $n/(200K)$ except with probability $\exp(-\Omega(n/\Lambda))$. Discarding nonsingletons costs at most $n\mu/(400\Lambda)=n/(400K)$. The set $S_c$ of values $c-a_i$ from the remaining records has $f$-mass $s_c\ge n/(400K)$.

Conditional on the first list, the number $J$ of $b_j$ in $S_c$ lies between $ns_c/2$ and $2ns_c$ except with probability $\exp(-\Omega(n^2/K))$. Conditional also on the hit indices, their labels are independent with maximum atom $\mu/s_c$ or smaller. They cannot collide with a non-hit. Since $J\mu/s_c\le 2n\mu=o(1)$, the same repeat estimate leaves at least $J/2$ singleton hits with failure probability $\exp(-\Omega(n^2/K))$. Each such hit supplies a different projected pair. Union-bound over $c$ and $L$. After the free deletions, any $n/3$ surviving targets include a constant fraction of $n$ with $\Omega(n^2/K)$ pairs each. Distinct targets count distinct pairs.

This count even tolerates deletion of an additional $O(n^{1-\gamma})$ source records per list for any fixed $\gamma>0$ with $\Lambda=o(n^\gamma)$. For a fixed label $a$, condition on all second-source labels. At most $n$ different target labels complete a pair with $a$. With high probability at most $O(n^2\mu+\log^3 n)$ targets land there, simultaneously for every $a,L$. After singleton deletion each such target uses at most one second-source record. The same reasoning applies on the other side. The additional loss is $o(n^3/K)$. The condition holds for every fixed $\gamma>0$ when $\Lambda$ is bounded.

### 2.2 Why a local batch cannot cover many more pairs

Use the following simple tail estimate. For a sum $X$ of independent variables in $[0,1]$ of total mean at most $b$, convexity of the exponential and Markov give
$$
 \Pr[X\ge (e-1)b+t]\le e^{-t}.
$$
For each of the three projected lists, any two sets $U,V$ of at most $s$ group elements, and either sign, the number of records in $U\pm V$ is
$$
 O(p s^2+s\ell+\ell^2).
 \tag{2}
$$
Indeed the mean is at most $n\mu s^2$. There are at most $(K+1)^{2s}$ choices, so a large enough constant in the tail covers all $s\ge1$, lists and maps. We only need $s\le3n$.

Take subsets of singleton labels of the three lists with at most $m$ vertices each. Draw a three-partite hyperedge at each projected equality. No pair of vertices is in two edges. We claim this hypergraph has at most
$$
 H_m=C(m^2p + m\ell^2)
 \tag{3}
$$
edges for an absolute constant $C$ chosen large enough. If it has $h>0$ edges, prune vertices of degree below $\delta=h/(6m)$. Fewer than $h$ edges can be lost. In the remaining graph on $v\le3m$ vertices, every vertex has at least $\delta$ disjoint pairs of neighbors completing an edge. If $\delta\le 4$ then (3) is immediate. Otherwise sample the remaining vertices independently with probability $\theta=\sqrt{2/\delta}$. For any one vertex, the probability that the sample misses all its completing pairs is at most $(1-\theta^2)^\delta\le e^{-2}$. By Markov the probability of missing more than half the vertices is at most $2e^{-2}$, and the probability the sample size exceeds $3v\theta$ is at most $1/3$. Choose a sample avoiding both events.

Each covered vertex lies in a sum or difference of the other two sampled parts. Applying (2) with the actual sample size gives
$$
 v/2\le C_0(p v^2/\delta+v\ell/\sqrt\delta+\ell^2).
$$
If the last term is at least $v/6$, use $\delta\le v$ to get $\delta=O(\ell^2)$. Otherwise one of the first two terms is at least $v/6$ and $\delta=O(p m+\ell^2)$. This proves (3). The argument is uniform over all placements, including those selected after seeing the projected lists.

Now give a worker all target labels. For $m<\ell$ use the trivial $m^2$ bound, and for $m>n$ the claimed width floor is immediate. Take $\ell\le m\le n$. For local source subsets $U,V$ of at most $m$ records each, let $r_z$ be the number of their pairs summing to $z$. Set $J_m=2H_m/m$. There are fewer than $m$ surviving target labels with $r_z>J_m$, since otherwise any $m$ of them violate (3). Those heavy labels contribute at most $H_m$ pairs. To treat the rest, fix any two sets of at most $m$ group elements. The independent random variables $\min(r_{c_k},J_m)/J_m$ have total mean at most $p m^2/J_m$, because $\sum_z r_z\le m^2$. Apply the same tail estimate and union bound over all sets, $m$ and maps. Thus even the light labels together contribute at most $O(pm^2+J_m(m\ell+\ell^2))=O(pm^2+J_m m\ell)$ pairs. This estimate on all target draws remains valid on every subset of singleton targets.

In total a worker covers $O(m^2p\ell+m\ell^3)$ pairs. Summing over workers and rounds and using Section 2.1 gives (1). The high-probability events, including absence of exact solutions, hold simultaneously and prove existence. ∎

### 2.3 Integer moduli chosen from the input

**Corollary.** A second hard instance works simultaneously for every integer modulus $Q$ in $[n^{1+\varepsilon},n^{2-\varepsilon}]$, with $K=Q$, $\mu=2/Q$ and $\Lambda=2$ in (1). The algorithm may even assign each target its own modulus from a menu of $J$ different moduli chosen after seeing the input. For any fixed $0<\varepsilon<1/2$, if the menu lies in $[n^{1+\varepsilon},Q_{\max}]$ with $Q_{\max}\le n^{2-\varepsilon}$ and $J=n^{o(1)}$, the bound becomes
$$
 m\ge\Omega\!\left(\min\left\{
 \frac{n^2}{Q_{\max}J R\ell^3},\sqrt{\frac{n}{J R\ell}}\right\}\right).
 \tag{4}
$$
In particular, one test per candidate after such a projection cannot use $n^{1/3+o(1)}$ width at $Q_{\max}=n^{4/3+o(1)}$, $R=n^{o(1)}$. As before, this means a meeting of the two original source records, even if all the relevant target labels are freely available.

*Proof.* Replace the digit vectors by independent uniform integers in $[0,D_0)$ with $D_0=\lfloor n^4/2\rfloor$. Draw each target as the sum of two fresh independent integers from that range. Use $H=5n^4$ and the tags from Section 2.1. The absolute values of all signed triple sums are below $63n^4<(3n)^4$, and there are no solutions or within-list coincidences with probability $1-O(1/n)$. For each modulus, project the untagged integers modulo $Q$, equivalently translate each tagged residue by its known role offset. Every source atom is between $1/(2Q)$ and $2/Q$ for large $n$, and the same holds after convolution. Hence **every** label passes the lower-mass cutoff of Section 2.1. Its proof gives $\Omega(n^2/Q)$ different surviving singleton pairs per label, uniformly over all moduli and labels. Here $p\Lambda\le4n^{-\varepsilon}$, which suffices in all the tail estimates. There are only polynomially many moduli. All events in Sections 2.1 and 2.2 hold simultaneously with positive probability.

For each modulus one may discard all within-list nonsingletons for free. Even the union of the discarded target sets over the menu is $o(n)$. Indeed, the repeat count at any modulus has mean at most $2n^{1-\varepsilon}$ and is bounded by $n^{1-\varepsilon/2}$ with exponentially small failure probability by the sequential domination argument. Apply the same deletion to sources if desired. The uniform bound on extra deletions at the end of Section 2.1 applies with $\gamma=\varepsilon/3$. Among at least $n/3$ retained targets, some $n/(3J)$ have the same modulus. Even after all extra source deletions the total loss $O(n^{1-\varepsilon/3}(n^2/Q+\ell^3))$ is $o(n^3/(JQ))$. These targets still require $\Omega(n^3/(JQ))$ different pair meetings. Apply the per-worker bound for that modulus, then relax $Q$ to $Q_{\max}$ in the linear branch. ∎

The two constructions use different source laws. The digit proof chooses the prime first. The integer proof handles composite moduli and repeated prime factors, including the products used in [the filter](filter.md). It does not give a single input simultaneous over both families.

## 3. What would evade this test?

Liu's [Section 6](https://hexagonmath.org/pdf/2612.02029v1#page=9) combines buckets and isolates records using moments. A circuit that checks the **original** equality using aggregate quantities could evade (1), as could a method that changes the candidate relation before verification. The argument covers only the stated raw-record test after one projection. It does not bound polynomial combinations of lists, multiple independent filters intersected with joint identities, or unrestricted softmax. It also does not turn a RAM operation count into an attention width bound.

[The finite checks](check.py) and [their output](check.txt) exercise the small combinatorial steps and exact parameter arithmetic. The concentration estimates and the asymptotic conclusions rely on the proofs above.
