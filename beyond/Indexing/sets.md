# One-pass pair-sum indexing on distinct symbols

The hard databases here have **no repetitions anywhere**, including across the two lists. At modulus $N^2$ or $N^4$, a late query still needs $\Omega(N)$ bits or real comparisons after one small rounded pass, even on two genuine sets of prescribed sizes. The hard instances place all private bits at fixed addresses. Public randomness changes the labels of additional rows without ever copying a label.

[Switching estimate](switches.md) · [Two-sample calculation in Lean](Switching.lean) · [Low-rank positional factors](rank-bias.md) · [Removing value separation](sets-values.md) · [Smaller alphabets](alphabet.md) · [Exact checks](check_sets.py)

## Statement

Let $M=N^2$ or $N^4$. Use the [indexing model](README.md#1-model-and-conclusions) with the value range and spacing assumptions, and allow [arbitrary fixed sender biases](positions.md#1-the-result). The first mask is full for indexing, causal for the last-symbol task. Thus a head uses
$$
    q_h(x_i)\cdot k_h(x_j)+b_h(x_i,i)+\ln\psi_h(j),\qquad \psi_h(j)>0
$$
and symbol-only sender values. Grids may depend on receiver position and symbol and on the public tape. The other tables and the multipliers are deterministic. Set
$$
 u=a+4,\qquad A=10^6 u^2,\qquad g_*=\log_2(256A),\qquad
 Hm\le \frac{\log_2 N}{3g_*}.                                      \tag{1}
$$
Here $m$ bounds the key and value dimensions per head and $a\ge1$ is fixed.

**Theorem.** Suppose correctness with probability at least $2/3$ is required only when all input symbols are distinct.

1. For a late pair-sum query after one bidirectional pass with arbitrary $s$-bit global advice,
   $$
                       (s+1)(C+1)=\Omega(N).
   $$
   This applies both to one set and to two sets of prescribed sizes $\lfloor N/2\rfloor,\lceil N/2\rceil$ with list tags. It allows either convention on reusing an index in the one-set case.
2. At a designated last symbol, bidirectional Match3 and causal strict Match3 both require $C=\Omega(N)$ without advice. For the causal task in the [two-layer generated-token model](../Inference/README.md#generated-tokens-and-frozen-records) with the [sender-bias extension](positions.md#1-the-result), $(T+1)w=\Omega(N)$, where $w$ bounds the total number of quantized bits read at the last prompt position and at each new position. Both inclusive and exclusive causal masks are allowed. Distinctness concerns only the input.

As in the original model, fix a public split of addresses into two halves. After preprocessing, each party has the records on its side, and both see the optional advice. The cost $C$ counts each transmitted bit and each exact comparison of two locally computed reals. The comparison returns one public answer including the specified tie convention. The parties can adapt to prior answers, use public randomness and perform unrestricted local computation. Error is at most $1/3$ for each input and query, with no requirement of simultaneous correctness. In the causal case $C$ includes the last prompt receiver and all subsequent computation. For adaptive fixed-address probes of $w$ bits it is enough to charge $w$ per read. We impose no restriction on the computation of the extra advice. A general index that replaces all records by unrestricted functions of the two sets is outside the theorem.

For example, with fixed head count and fixed dimensions, [the extension without spacing](sets-values.md) gives the same conclusions for arbitrarily close real values. The [positional version](rank-bias.md) includes bidirectional distance biases $-\alpha_h|i-j|$ and masks that exclude the receiving row.

### Why distinctness matters

The [first proof](README.md) repeats a few sender symbols, so an ambiguous grid test can be studied along an integer line. Here **every** choice changes between two fresh labels. We use disjoint groups of sender features to find many such changes, then apply a [two-sample estimate](switches.md) that permits unrelated real increments. One exceptional cut is handled by a second family of groups. The order of the argument is important. The database distribution is fixed first. The choices of useful pairs *within* the groups can depend on the receiver in the probability analysis.

## 1. Uniform near and far families

Write $\Delta=8A\ln N$, $L=\lfloor M/100\rfloor$, $m_0=\lceil N^{1/32}\rceil$ and $r=\sum_h m_h$. Use the two alphabets $4L+[0,L)$ and $12L+[0,L)$, and consider one sender-to-receiver direction and head at a time. The weights in this section are symbol weights $W_y=\exp(q_h(x)\cdot k_h(y))$ at receiver $x$. We can ignore the receiver-only shift.

By the [finite selection lemmas](../../sprint/Columns/logarithmic.md#2-two-finite-consequences-of-yaoyao), in dimension $d=d_h$ we can select a dominating sender, losing factors at most $2^{2d}$ in receivers and $2^d$ in senders. We can also obtain disjoint upper and lower sender sets, with every upper weight at least every lower weight at all retained receivers. The proof of domination gives both sets before choosing just one upper label. The ordered pair of regions at the center of the partition can be fixed at a cost of $2^{2d}$ in receivers. Each region meets the balls of at least a $2^{-d}$ fraction of the sender labels. These two sets can overlap at ties. By taking disjoint portions of size half the smaller size, rounded down, we can retain at least a $2^{-d-2}$ fraction in each for large $N$.

Use the following steps in sequence, keeping the lower set each time. Every restriction is hereditary for the earlier conditions.

* Select a single dominating label $p$ as a **pin**, removing it from possible later senders. Budget an extra factor two for this removal.
* Select an upper family $U_0$ and a lower family. For each scalar coordinate in which one value occurs strictly more than half the time in $U_0$, name this majority value. Restrict the lower family to the largest common pattern of equalities to those named values. The cost is a factor at most $2^{m_h}$.
* Select a second upper family $U_1$ from these restricted senders, keeping the new lower family.
* In the latter family select a dominating $z$, then make the one-threshold selection at $\ln W_z-\Delta$. On the surviving rectangle either all private senders satisfy $N^{-8A}W_z\le W_y\le W_z$ (near) or all satisfy $W_y\le N^{-8A}W_z$ (far). We have
  $$
            W_p\ge W_{U_0}\ge W_{U_1}\ge W_z\ge W_y ,
  $$
  where each inequality holds for all indicated labels.

Apply this to each head in both directions. The total loss exponent in the size of **each** alphabet is at most
$$
 P=\sum_h(14d_h+6+m_h)\le 21 Hm .
$$
Indeed, adding the receiver and sender exponents of one direction gives $(3d+1)+(3d+2)+m_h+(3d+2)+(5d+1)$. In the reverse direction the receiver and sender roles are interchanged. Under (1), $2^{2P}\le N^{14/g_*}$ with $14/g_*<1/2$. In particular all selections have ample size, and the final product of sizes divided by $L$ is at least $N^{3/2}$ for sufficiently large $N$, also after removing $o(N)$ labels.

### Reserving the far choices

For each far scalar coordinate choose $m_0$ or $2m_0$ high labels as follows, all fresh. Pair each such high label with its own low label taken from the final surviving senders. A fair bit will choose which member appears, at a single position. No label is used twice.

* If the coordinate had no majority in $U_0$, choose $m_0$ disjoint pairs of high labels with different values in $U_0$, and use both members of each pair, each with its own low alternative. This is possible greedily since no class initially exceeds half the family and only $o(|U_0|)$ labels are needed.
* If there was a majority value $v_*$, reserve $m_0$ labels with that value in $U_0$. If the equality pattern was false at this coordinate, also take $m_0$ labels in $U_1$, all with values different from $v_*$.

In the first case and in the false-pattern case, for each grid cut $k$ at least $m_0$ high labels have distance at least $N^{-a}/2$ from $k$ in the receiver's mesh units, by spacing. In the remaining case all selected high, low and private senders in this coordinate have exactly the same value. We will use these facts only for the far analysis.

Call the pins and the two alternatives of every far choice fixed references for purposes of avoiding false sums. The reference count is $O(r m_0+H)\le N^{1/28}$ for large $N$. Reserve these references before selecting the target sums. Any unused $z$ can be excluded as well. It need not appear in the input.

## 2. Candidate pairs and disjoint groups

For one query take a large matching at one common sum after removing the references and avoiding all opposite-reference sums, as in [the single-query construction](README.md#2-a-family-of-inputs). Indeed at most $O(N^{1/14})$ forbidden sums each remove at most the smaller surviving alphabet size in pairs. This is a vanishing fraction of all pairs, so averaging over fewer than $2L$ sums gives $\Omega(N^{3/2})$ disjoint pairs. For $t$ late queries use the [simultaneous packing argument](README.md#packing-many-sums-at-quadratic-modulus) with $\kappa=1/2$, obtaining $2t$ bins, each with $\Omega(N^{4/3}/t)$ matched pairs at its own sum. We can assume $2t\le N$ as in the advice argument. To check the larger number of references, take $Q=\lceil 2tN^{1/6}\rceil$. Reference pairs delete at most $O(N^{1/14})$ bins. Loops delete $O(N^{1/28})$ more and the graph degree is $O(N^{1/28})$. Since the progression-free set has size $Q^{1-o(1)}$, an independent set of at least $2t$ still exists. Retain all matched pairs in those bins. The cross-bin and reference exclusions hold for all these pairs.

These candidate pairs have distinct endpoints. At any target sum a candidate endpoint can meet only its own partner and only at its own sum. Whenever a public group takes an endpoint, **delete its entire matched pair** from the candidate pool. This ensures a public endpoint can never acquire a partner, even in a later public group.

### A basis that witnesses variation

For a near direction take as $Y$ all sender endpoints in the current pool. For every retained receiver the weights on $Y$ have ratio at most $N^{8A}$. Write $W_*=\max_Y W_y$ and choose a maximizing $y_*$. For any cut $k$ put $F_y=W_y(v_y-k)$ in grid units. We need a set $P_0\subset Y$ of at most $N^{0.8}$ labels such that
$$
 \operatorname{diam}_{P_0} f\ \ge\
       \frac{\operatorname{diam}_Y f}{4N^{0.8}},
 \qquad f_y=W_y\ \text{or}\ F_y .                                  \tag{2}
$$
Here diameter is the maximum absolute difference. The same set works for every such receiver and cut.

Use [the relative feature space](README.md#3-uniform-approximation-at-occupied-labels), with $A$ as here and **without** appending an external reference. To see why this works, use $y_*$ as the base in the proof of Lemma 3. Taylor expansion in $\ln W_y-\ln W_*$ uses the same space of monomials in the unshifted key coordinates with multipliers $1,v_y$, since translation preserves the degree bound. The logarithm lemma uses only the range on $Y$ and the span of the constant and key coordinates. Neither depends on the maximizing label. It follows that for $F$ the difference $F_y-F_{y_*}$ is approximated to $\xi=N^{-4A}$ times its own sup norm. For $W$ apply the same argument with the auxiliary constant value one and cut zero, or use the relative Taylor bound for $e^z-1$. Include constants. The dimension bound is the same as in Lemma 3 since (1) is stricter.

Choose a maximum-volume column basis $P_0$ of this feature matrix, of size $K\le N^{0.8}$. Its interpolation coefficients have absolute values at most one and sum to one. For either $f$, interpolation of the actual function has error at most $(K+1)\xi\operatorname{diam}_Y f$ per column. Subtract the value at one pivot before interpolating. Comparing any two reconstructed values gives
$$
 \operatorname{diam}_Y f\le
     2K\operatorname{diam}_{P_0} f+2(K+1)\xi\operatorname{diam}_Y f ,
$$
which proves (2). This argument is valid also on a constant function.

### Sampling the groups

For each near coordinate form **two** batches of $m_0$ groups each. For every group take $P_0$ as just constructed on the then current pool and delete the corresponding matched pairs before continuing. Thus (2) supplies a lower bound with the diameter on the **final** private pool on the right, since that pool is a subset of every earlier one. At most $O(rm_0N^{0.8})=o(N^{0.85})$ pairs are deleted in total. With multiple queries, fewer than $t$ bins can lose even half their initial pairs, since that would cost $\Omega(N^{4/3})$ deletions. Keep any $t$ sufficiently populated bins. Public endpoints already selected in discarded bins remain safe.

For each group independently make a uniform random permutation of its labels and put the first $\lfloor |P_0|/2\rfloor$ of them in prescribed distinct positions. Leave the remaining labels out of the database. Group sizes do not depend on the permutations. For a specified pair in a group of size at least two, the probability that exactly one is used is at least $1/2$. Conditional on the positions of the pair as an unordered pair in the permutation, and the placement of all other labels, this leaves a fair choice of a label at **one fixed address** whenever the pair is split. This conditioning will be used only in the analysis.

## 3. Addresses and completion of the database

For each sending side assign a region of size $N/2+O(1)$, the two lists if tags are present. For designated or causal targets use the first region for Alice, the second for Bob, reserving position $N$ for $-z\bmod M$ where $z$ is the target sum. This last symbol belongs to neither alphabet and cannot be part of a solution. For the causal proof it suffices to use the same family of inputs and simulate only Alice-to-Bob transfers.

In each region mark the $\lfloor N/(16H)\rfloor$ largest positional factors for each head, breaking ties publicly. Assign **all** positions for that head's pin and public groups, including the far choices, from its marked set. They fit greedily even if the marked sets coincide since their total size is $o(N^{0.85})$. Within a head give the largest factor among its assigned positions to its pin. Choose private bit addresses outside the union of the marks. There is room for $n=tq=\Theta(N)$ bits per side for the small constant used in [the direct product](README.md#simultaneous-queries-with-free-global-advice), or $n=\Theta(N)$ for a single target.

Use $3q$ fresh pairs per retained bin for the one and zero alternatives exactly as in the [proof with repetitions](README.md#2-a-family-of-inputs). In every remaining position use a fresh endpoint from a fresh unused matched pair, on its own side. Never use that endpoint's partner. A spare endpoint can even come from a discarded bin, since the progression-free exclusion held for all $2t$ original bins. Discarding some targets creates no new collision. There are enough pairs because the retained total is $\gg N$. In particular these extra positions, including unused marked positions, have fixed labels that belong to the final pool. They can all be treated computationally as ordinary receivers. Every label used in the input is distinct. The only possible solutions are pairs encoding two one-bits in the same coordinate of the relevant block. All probabilities defining the database are independent of the model's tapes.

## 4. Communicating the private summaries

Fix a head and direction. Scale the positional factors everywhere by their maximum on the **private bit addresses** in the sending region, dividing by that maximum. In these units the private factors are at most one and the public group factors for this head are at least one. The pin factor $\psi_p$ dominates all the latter. Write $P=\psi_p W_p$ for the pin's full weight at a given ordinary receiver. For every possible assignment, the denominator of the receiver's test is at least $P$. The underlying alphabet restrictions apply to ordinary receivers, including the fresh unused endpoints. In the causal direction all such Bob receivers see the whole Alice region.

Only the bit labels of the opposite side are unknown. All the group assignments, pins and extra endpoints are public. The set of possible alternatives at private addresses is public as well. Only the selected alternatives depend on the two strings. Let $Y$ consist of all **possible** private sender labels, fixed before the input bits are chosen. Rebuild the feature space and its maximum-volume basis of Section 2 on this precise $Y$ for the communication step. The larger pools used when sampling public groups are needed only to witness variation. Every such pool contains $Y$. For a near coordinate define
$$
 B_W=\operatorname{diam}_{Y} W,\qquad B_F(k)=\operatorname{diam}_{Y} F.
$$
The two tests in [the summary argument](README.md#4-transmitting-the-approximations) using the maximizing $y_*$ within this $Y$ give the following necessary condition for ambiguity in original symbol-weight units, with values in mesh units:
$$
  |F_{\rm total}(k)|\le 2\varepsilon
        \min\{UB_W,B_F(k)\},\qquad
  B_W B_F(k)>0,\qquad
  \varepsilon=N^{-4A+4}.                                            \tag{3}
$$
Here $U=\lceil N^a\rceil+2$. Indeed, interpolate $F_y-F_{y_*}$ and $(W_y-W_*)(v_y-k)$ with the common space of Section 2. The latter has the relative Taylor approximation and sup norm at most $UB_W$. Transmit rounded coefficients for the private column sum weighted by positional factors. The error calculation with factors at most one is unchanged. The weighted sum of raw values needed by the second test is one scalar common to all receivers. The known total private positional mass times $v_{y_*}$ can be subtracted locally at each receiver, even though $y_*$ may depend on that receiver. Binary searches for this one scalar thus still use only $O_a(\log N)$ comparisons. For explicit error bounds put $K=|P_0|$ and round the $K$ coefficients of the weighted sum to absolute error $\xi$. Each has magnitude at most $N$. For a centered function of sup norm $D$ the total error is at most $(N(K+1)+K)\xi D\le\varepsilon D$. This uses $D=B_F(k)$ or $D=UB_W$ respectively. The receiver can compute these bounds locally by evaluating the possible columns, including for receiver-dependent grids. The coefficient messages cost $O_a(rN^{0.8}\log N)=o(N)$ bits. A zero radius resolves a cut exactly, including an equality.

In a far coordinate the unobserved bit contribution has magnitude at most $N^{1-8A}W_z U$. Drop it with this radius. In the common-value case replace $U$ in this bound by $|v_*-k|$. An unresolved cut must have strictly positive radius and true absolute signed sum at most twice that radius.

## 5. Applying independent switches

Fix the private strings, the model tape, an ordinary receiver at a fixed address and one coordinate. The receiver symbol is independent of the random public groups. Normalize the whole signed sum by $P$. For a choice between sender labels $x,y$ at a position with factor $\psi$, the denominator and numerator increments are
$$
        d_i=\psi(W_x-W_y)/P,\qquad
        e_i=\psi(W_xv_x-W_yv_y)/P .
$$
Orient a choice so $d_i\ge0$. Translate the grid by an integer number of ticks so that the cuts are in $[0,U]$ and the values have absolute value at most $U$. Use the floor of the minimum value in grid units as origin and restrict to cuts between the extreme values. Thus $|v_y-k|\le U$ as well. Every relevant public label has symbol weight at most $W_p$, hence $|e_i|\le 2U$ and $d_i\le1$. The [switch estimate](switches.md) therefore applies with $M_0=N^u$ whenever we have at least $N^{1/40}$ positive denominator increments with a common lower bound $\mu$. Its tolerance $\mu M_0^{-40(\lceil2000u\rceil+2)}$ exceeds $\mu N^{-81000u^2}$ for all large $N$.

**Near.** If $B_W=0$, (3) excludes ambiguity altogether. Otherwise in each group of the first batch take two labels attaining the diameter of $W$ on that group. By (2), conditioning on split pairs as in Section 2 yields active increments
$$
                    d_i\ge\mu=\frac{B_W}{4N^{0.8}P}.
$$
The probability that fewer than $m_0/4$ pairs split is $\exp(-\Omega(m_0))$ by independence and the binomial tail bound. Otherwise we have at least $N^{1/40}$ fair choices. The first radius in (3), divided by $P$, is smaller than the switch tolerance since $8\varepsilon U N^{0.8}<N^{-81000u^2}$. Apply (1) of the switch estimate. Its possible exceptional cut depends on the first batch's revealed information but **does not depend on any choices in the second batch**. This follows from the independence of the exceptional set from the constant numerator and denominator terms.

At that one cut, if $B_F(k)>0$, use instead the pairs attaining the diameter of $F$ in each group of the second batch. With the same high probability at least $m_0/4$ active fair choices now have absolute signed slopes at least $B_F(k)/(4N^{0.8}P)$. The second bound in (3) and the one-cut antichain estimate give probability $O(m_0^{-1/2})$ of ambiguity at this cut. For the first estimate we may fix the entire second batch, and for the second estimate we may fix the entire first batch. There is no conditioning on the event that the first estimate failed.

**Far.** Use the fair high-versus-low choices of Section 1. All have
$$
                         d_i\ge W_z/(2P).
$$
The normalized ambiguity tolerance $2N^{1-8A}W_z U/P$ fits the switch estimate. Its exceptional cut is fixed before any of these fair choices are sampled. For that cut at least $m_0$ of the choices have absolute signed slope at least $W_z N^{-a}/(4P)$, by the high-label distance bound and $W_{\rm low}\le N^{-8A}W_z$. In the common-value case all slopes at this cut have magnitude at least $W_z|v_*-k|/(2P)$, and the tighter radius in Section 4 applies. If $k=v_*$ the test is already exact. In all cases the one-cut estimate bounds the additional probability by $O(m_0^{-1/2})$.

## 6. Total cost and scope

Thus in either direction the probability of needing a repair at an ordinary receiver and coordinate is at most $N^{-1/2000+o(1)}$. At most one cut can be unresolved, since the normalized denominator is at least one and the ambiguity tolerance is less than $1/2$. The $o(N^{0.85})$ public positions used for pins, sampled groups and far choices, together with the designated last receiver in the bidirectional case, can be handled directly by binary searches in $O_a(r\log N)$ comparisons per row, with no assumption on their receiver symbols. In a causal prompt Alice's entire first pass is local. The direct computation of the target is charged to the controller in that case.

For each repair send the address, receiver symbol, head, coordinate and cut in $O_a(\log N)$ bits. Both parties now know the weights to use on their local inputs, including grid units and positional factors. Compare one signed subtotal with the negative of the other, assigning every public term once. One comparison resolves a tie exactly. The expected total is at most $N^{1-1/2000+o(1)}$, so capping this cost at $\lceil N^{1-1/4000}\rceil$ loses probability $o(1)$. This is a sublinear simulation of the first-pass records needed on both sides. In particular, conditioned on the public drawing of the database and the comparison transcript, each party can recover its own records from its own private string. This is why arbitrary local postprocessing after the floors is allowed. Apply [the single-query and advice reductions](README.md#6-finishing-the-simulation-with-and-without-advice), or the [causal simulation from the last token onward](../Inference/README.md#exact-repairs-and-the-communication-lower-bound), as appropriate. For the advice case the number of retained bins is $t=\lceil c_1(s+1)\rceil$ below the trivial range $s=\Omega(N)$. The constants can be chosen so $2t\le N$. As in the referenced reduction, guess the advice once per tape for all $t$ queries and cap every execution including wrong guesses. The first-pass abort bound holds for each fixed tuple of private strings before guessing. The comparison direct product gives $o(N)+O(t(C+1))=\Omega(N)$. This proves the theorem. $\square$

This proof requires large enough alphabets for a surplus of distinct candidate labels. The one-set full-alphabet case $M=N$ with every label distinct contains the whole group and plainly has no analogous late-query lower bound. No extension to arbitrary joint positional features, input-dependent rearrangement, uncharged global memory or unrestricted second-pass preprocessing follows.
