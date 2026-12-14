# Cube-root width from two small sets of symbols

**Scope.** This is a deterministic upper bound for a promise, with a separate randomized consequence. It leaves the unrestricted worst case at $M=N^4$ open. The argument below permits overlapping roles, arbitrary residues and either index convention. [The research draft](REPORT.md) proposed an interval-based construction with 26 layers. The version below uses 24, or 19 with more parallel heads. The results here are mathematical arguments with finite checks. They have no Lean certificate.

## The promise

Let $U$ be the support of the input multiset, $d=|U|$, $B=\lceil N^{1/3}\rceil$ and $N\ge2$. Fix two rules before seeing the input. Each rule tests a symbol and its multiplicity. The selected sets $A,B'$ must each have at most $B^2$ distinct elements on the promised input. They may overlap or be equal. Put $C=U$.

Call a triple **covered** when its three occurrences can be ordered as $a\in A$, $b\in B'$, $c\in C$. Under the strict convention, each symbol must have at least the number of physical occurrences used in the triple. Under reuse a single occurrence suffices. The algorithm reports every row participating in a covered zero-sum triple. Thus it solves all outputs whenever **each positive row has some covered witness**. There is no requirement on its other witnesses.

Examples include the original three intervals and the following classes with no public partition of the residues.

- If $d\le B^2$, choose both rules to keep every symbol.
- Choose both rules to keep symbols of multiplicity at least $B$. At most $N/B\le B^2$ qualify. It suffices that every positive row belongs to a witness with two heavy occurrences, possibly of the same symbol.
- Two public lists can be intersected with the observed support. Their union may be much smaller than $U$, which can have $N$ distinct symbols.

**Theorem.** One fixed position-free model per size and pair of rules reports exactly the covered rows whenever the size caps hold. If a cap fails it returns all zeros. It uses three heads, 24 blocks, $m=O(B+\log N)=O(B)$, $p=O(\log N)$ and $W=O(N^{1/3}\log N)$. The same parameters work for both [internal rounding](../../../work/FullHead.lean) and [output rounding](../../../work/PosFree.lean). Seven heads suffice for the 19-block variant. The model permits arbitrary row-local functions. The statement concerns model cost, without a running-time bound on those functions.

## Why there are enough workers

Split each sorted list into consecutive blocks of length $b=8B$, allowing a shorter last block. If a selected list is empty return zero. Write $q_A,q_B,q_C$ for the numbers of blocks. Then $q_A,q_B\le B$ and $q_C\le B^2$.

Keep a block triple if the interval from the sum of its three minima to the sum of its three maxima contains one of $0,M,2M$. Keep it only once even if several multiples qualify. For any fixed multiple two retained triples cannot increase strictly in **all three** coordinates. Indeed, each later minimum would exceed the corresponding earlier maximum. Partition the index box into chains of step $(1,1,1)$, starting at the points with at least one coordinate zero. There are
$$
L=q_Aq_Bq_C-(q_A-1)(q_B-1)(q_C-1)
 =1+x+y+z+xy+xz+yz
$$
chains, with $x=q_A-1$, $y=q_B-1$, $z=q_C-1$. The number $T$ of retained tasks obeys $T\le3L$. If $d\le b$ there is at most one task. Otherwise $x<|A|/b$, $y<|B'|/b$ and $z<d/b$, so
$$
T < 3 + \frac{9d}{b}+\frac{9dB^2}{b^2} \le d .
$$
The last inequality uses $d>b\ge16$ and $b=8B$. Assign task $r$ to the symbol of global distinct rank $r$, starting at zero. Every copy of that symbol performs the same task. No step assigns different jobs to equal rows.

## Exact read operations

Use $L_0=\lceil\log_2(2N)\rceil$, $R=2^{L_0}$, $S=R^{192}$ and $G=192L_0+4$. All operative scores are nonpositive integers and $\exp(-G)<1/(16S)$. The first head copies the local integer state using score $-G(x_i-x_j)^2$. Equal symbols have identical states. The other heads have disjoint value coordinates, so head summation in `PosFree.raw` does not mix their reads.

A uniform head gives an integer sum by multiplying its mean by $N$ and rounding to the nearest integer. For equality lookups, first find a bit of the symbol with both bit values present and record the two population counts. For each bit class $a$, use a head with score
$$
-G[\text{class}(j)=a]\,(q_i-k_j)^2 .
$$
Every sender of the other class is an anchor. It contributes 1 in a guard coordinate and zero data. Senders in class $a$ supply integer data and zero guard. Use a dummy key outside the valid query range for inactive senders. If the number of anchors is $c$, recover the matching sum in this class as the nearest integer to $c$ times the data read divided by the guard read. Add the two classes. The procedure works even on a miss.

Here is the error calculation. All transmitted data are nonnegative integers at most $V=N^5$ (one may increase this constant for the finitely many small sizes). Let $h\ge c$ be the total number of zero scores and $P$ the desired data sum. With internal flooring only zero scores have nonzero mass. All get the same positive tick weight, and multiplication by integers introduces no further loss. The ratio is exact. With output flooring, write $Z=h+\eta$, $0\le\eta<N/(16S)$ for the denominator. The data read differs from $P/Z$ by at most $(1+NV/16)/S$, and the guard differs from $c/Z$ by at most $1/S$. The rounded guard is at least $c/(2N)$. Therefore the decoded real number differs from $P$ by at most
$$
\frac{2N}{S}\left(1+NV/16+NV/c\right)<1/4 .
$$
For self-copy the unrounded mean differs from the desired integer by at most $NV/(16S)$, and for internal flooring the error is at most $NV/S$. Uniform sums have error at most $N^2V/S$. These estimates include the empty-match case through the anchors.

Keys, their squares, class indicators and class-gated products are functions of the sender or receiver alone. The preceding local map prepares the three coordinates for the quadratic score, plus payload and copy slots. All are polynomially bounded integers. Copy only the underlying state and regenerate projected features. The model needs no residual connection. A symbol of multiplicity $m_x$ can contribute a prescribed integer $t$ **once per distinct value** by transmitting $\lfloor 4Nt/m_x\rfloor$ on each of its copies. Dividing the recovered sum by $4N$ and rounding recovers the desired sum since at most $N$ errors below one tick accumulate. This avoids prime-field inverses.

## The 24 blocks

| Blocks | Information a row obtains |
| --- | --- |
| 1 | Copy the symbol and uniformly count every binary digit. Select the first nonconstant bit using the counts. On identical inputs, compute the covered answer directly and carry it through the same number of blocks. |
| 2 | Query the symbol with unit payload to recover its multiplicity. Compute both membership rules. |
| 3–14 | Compute distinct ranks in $A,B',C$ in parallel using 12 base-$B$ digits, most significant first. A row asks for the histogram of the next digit among senders with its previous prefix. Use the distinct-value encoding with $t=1$ on the relevant list. Accumulate counts of smaller digits. At the first digit the prefix is empty, so a uniform head also gives the three list sizes. $B^{12}\ge N^4$. |
| 15 | Broadcast minima and maxima of all blocks of $A,B'$ using a uniform vector of sums and occurrence counts. Each endpoint is recognized from its rank and list size. |
| 16 | Each first symbol of a $C$ block looks up its last symbol by block index. It now knows its two endpoints and can enumerate the retained pairs of $A,B'$ blocks for this block. Denote their count by $t_a$. |
| 17 | Group $C$ blocks in order, $B$ per group. Each block representative sends its distinct-value contribution $t_a$ in its group's coordinate. One uniform vector gives every group total. A task worker uses its global rank to find its group and its offset. |
| 18 | Fetch its group's at most $B$ endpoint pairs, with counts to cancel duplicates. Recompute the retained triples from those and the endpoints of $A,B'$. Use a common lexicographic order with $C$ block first to select the task. Ranks beyond the total remain idle. |
| 19–21 | Fetch one block per layer. Each block offset carries the symbol, multiplicity and a presence count. Divide sums by counts. Locally check every triple in the fetched blocks, enforcing the index convention. Store three bit vectors marking every participating offset. |
| 22–24 | For each list in turn, query the task workers by block number and sum their return flags. A row tests its own offset for positive sum and ORs the three results across roles it belongs to. |

Only $O(B)$ slots are needed in any row. Endpoints for missing blocks and absent slots have an explicit presence flag. Every term in a true covered witness lies in some retained task. Conversely, a returned positive bit comes from a locally verified witness, and lifting a distinct symbol to any clone preserves feasibility. When a cap fails, the first histogram stage signals the same failure to every row. Terminal branches use ordinary copies, with unused heads set to zero. All temporary vectors can be padded to their public maxima with deterministic defaults. Thus the local maps can be defined on every input with polynomially bounded states. All stored scalars are drawn from a polynomially bounded interval on the $1/S$ grid, giving a common polynomial-size [word alphabet](../../../work/TraceWords.lean). Exact real exponentials are part of the output-grid primitive.

With seven heads combine blocks 15 and 16, perform the three fetches simultaneously and perform the three return operations simultaneously. The first combination uses one copy head, one uniform head and two anchored heads. The two subsequent combinations use a copy head plus three pairs of anchored heads. This saves five blocks.

## Randomized consequence

Independently mark each possible symbol with probability $1/(2B)$ and use the same mark for both small sets. Reject the trial on overflow. For a fixed input the expected size is at most $B^2/2$, so overflow has probability at most $1/2$. If a particular positive target has at least $8B^2$ pairwise disjoint unordered witness pairs of distinct partner values, the probability none has both partners marked is at most $e^{-2}$. Hence this row is recovered with probability at least $1/2-e^{-2}$ in one trial, without any false positive. If every positive row meets the promise, $O(\log N)$ independent trials and a union bound suffice for all outputs with high probability. The random marks describe a model drawn **before** the input. This is an input-by-input success guarantee. The sparse single-witness case remains outside it.

## Corrections to the search report

**Two-round pushes.** [The draft](REPORT.md) chooses a shift after fixing random coins, so the proposed input law can depend on those coins. The following repair uses the same input distribution for every tape. It applies to value-local routing into tasks of load at most $m$ with total traffic at most $T_1$, followed by at most $m$ nonempty pushes to one target. The target is available to the first tasks after routing. Routing of a data symbol cannot depend on that target. All capacities hold on every input and tape.

For $N\ge16$ set $n=\lfloor N/3\rfloor$, $M=N^4$ and $s_\Delta=\lfloor 15M/64\rfloor+5n+\Delta$. Route the low value $u+2n(1-x_u)$ and the high value $s_\Delta-u-4n(1-y_u)$ for each $1\le u\le n$. Use $M-s_\Delta$ as the target and $4n$ for every filler. The target needs a pair of sum $s_\Delta$ modulo $M$. Only a low and a high can supply it. The high needs a low in $[1,n]$ or $[4n+1,5n]$, so no filler or disabled low can complete it. The surviving triples are exactly the intersecting coordinates. Choose the shift uniformly from $1,\ldots,n$, draw each bit pair uniformly from $00,10,01$, and couple this NO input to a YES input by forcing a uniform coordinate to $11$.

Fix the tape. Over all shifts, a task can receive at most $4m$ different high values, by covering the two high intervals with four all-zero or all-one high inputs at the two endpoint shifts. The total low incidences are at most $2T_1$, using two inputs. At most $8mT_1$ distinct low-high pairs can therefore meet. A low symbol fixes the coordinate and a high symbol fixes at most one shift for that coordinate. The probability that some task can see both bits of the forced coordinate is at most $8mT_1/n^2$.

At a fixed shift, a task's observable coordinate set has size at most $m$. Each potential sender position can be routed to it by choosing one of its bit values, and these choices are simultaneously possible on valid inputs. If only one forced bit can reach the task, its other observations are independent of that bit. Writing $q_0,q_1$ for push probabilities conditional on this bit, changing it to one can change the message with probability at most $2(q_0+q_1)/3\le 2p_j$, where $p_j=(2q_0+q_1)/3$ is its NO push probability. This remains true if other coordinates have both bits visible. Sum over the at most $m$ observable coordinates per task and use $\sum_j p_j\le m$. Averaging over tapes gives
$$
1-2\delta\le 8mT_1/n^2+2m^2/n.
$$
Thus $T_1\le mN$ implies $m=\Omega(\sqrt{(1-2\delta)N})$. Dense normalized attention lacks this push-capacity assumption.

**Rectangular rank.** The minimization of $U(\alpha,\alpha,c)+2-2\alpha-c$ in the draft is an algebraic identity. A lower bound from it requires a genuine independent rectangular multiplication tensor and the stated charge for all repeated moments. Block Fourier values on actual inputs may be dependent. A proof that one must materialize that tensor, or that many contractions must pay additive rank, is absent. The same caution applies to the Taylor expansion. An identity for a moment is insufficient to rule out nonlinear decoding.

## Checks and limitations

[The original tests](verify_cuberoot.py) with [their transcript](tests.txt) check the candidate design and some heads on small instances. That program compares decoded values. It simulates local state retention in Python, uses finite decimal arithmetic, and omits the literal self-copy matrix. It is not a proof of exact equality of raw head outputs. [The independent checks](cover.py) test the revised counting and scheduling argument, both index conventions, and rigorous integer bounds for the possible outputs of the equality heads. See [the check output](cover.txt). The finite checks leave the asymptotic proof above to the reader.
