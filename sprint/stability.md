# Dense attention with separated states

This note refines the perturbation bound at the end of [the ranked proof](ranked.md). It allows every head to read all \(N\) rows. The hypothesis here concerns changes of state between **reachable inputs**. A head can use arbitrarily small positive weights. There is no bound on the number of different scores.

## Hypothesis and conclusions

Use Boolean Match3 modulo \(N^4\), with marginal success at least \(2/3\) on every input, at \(1\le D\le\log_2 N\). The input domain in the separation hypothesis includes repetitions. It suffices to require correctness on distinct inputs. Public positions, public randomness independent of the input, arbitrary local work and retention of the row's own state are allowed. This includes both index policies. The same bounds apply to one global existence bit at a fixed row.

For layer \(l\), fix the coins and the old state of a receiving row. Each of \(H_l\ge1\) heads forms nonnegative masses using that state and one old source state at a time. The ideal head averages the values using these masses, returning zero at total zero. The magnitudes in each coordinate are bounded by \(V\ge1\), possibly different per receiver, head and coordinate, fixed across the compared runs. The word length and number of coordinates can be arbitrarily large.

Assume that if two inputs give this same old receiver state but different updated states then some ideal mean differs by more than \(\eta_l V/2\), with \(0<\eta_l\le1\). We call this **separation**. For instance, stability of the next state to arbitrary simultaneous changes of size \(\eta_l V\) per coordinate before output rounding suffices. For internal floors on a grid of step \(1/S\), take the already floored exponential masses for the ideal means. Rounding probabilities and products changes any coordinate by at most \(N(V+1)/S\), so the same stability suffices for \(S\ge8N/\eta_l\). No accuracy is required of the computation on unreachable vectors of old states.

Write \(T=\lceil6\log_2(2N)\rceil\) and
\[
 B_0=1,\qquad B_l=4096^l T^{l-1}\prod_{j=1}^l(H_j/\eta_j).
\]
The following bounds use absolute implicit constants.

* If all layers satisfy separation, then
\[
                         B_{D-1}^2+B_D=\Omega(N).                \tag{1}
\]
For two layers one can sharpen this to
\[
 (H_1/\eta_1)^2+(H_1/\eta_1+T)H_2/\eta_2=\Omega(N).             \tag{2}
\]
In particular \(\max H_l/\eta_l=\Omega(\sqrt N)\) at depth two, regardless of precision or width.
* If just the first \(D-1\) layers satisfy separation and the last has the one-row public-query comparison protocol of cost \(C\) in [the ranked proof](ranked.md), set \(L=D-1,\ H=\max(1,\max_{j\le L}H_j)\) and \(J=100(D+2)^2\ln(2NDH)\). Then
\[
                       (J^2B_L)^2(C+1)=\Omega(N).                \tag{3}
\]
For \(L=0,1\) the loss \(J^2\) is unnecessary. The final layer may have arbitrarily close rounding thresholds. It can read every earlier state and use a nonlinear decoder.

In (1) the dependence on each inverse tolerance in the product is linear. At fixed depth \(D\ge2\) and common tolerance \(\eta\), the bound on \(H/\eta\) is \(\widetilde\Omega_D(N^{1/(2D-2)})\). In (3) take \(C=O(Hmp)\) for exact softmax with monotone per-head output rounding or \(O(H(m+1)(p+\log(2N)))\) for tick-bounded internal floors. Taking a common cap \(H\) on all layers gives \(mpHD=\widetilde\Omega_D((N\eta^{2D-2})^{1/(2D-1)})\). The bounds do not imply a polynomial lower bound for ordinary logarithmic-bit softmax. A uniform mean can encode a count in steps of \(1/N\), and a much smaller change can straddle a rounding boundary.

## A restriction lemma using randomized tests

A labeled decision list returns the label on the first satisfied conjunction of literals, with a default. Suppose a function \(f\) on a Boolean cube has a distribution \(\mathcal L\) of lists of width \(w\ge1\) such that
\[
                 f(x)\ne f(y)\ \Longrightarrow\
                 \Pr_{P\sim\mathcal L}[P(x)\ne P(y)]\ge\delta .
\]
The list label need not predict \(f\). On leaving each variable free independently with probability \(p=\delta/(128w)\) and otherwise fixing it to a fair bit, the **minimum** decision-tree depth of the restriction of \(f\) satisfies
\[
                      \Pr[\mathrm{depth}\ge s]\le 2\cdot8^{-s}.
                      \tag{4}
\]
We give the encoding since a list is not itself an evaluator of the function.

At a node where \(f\) is constant, stop. Otherwise take a fresh list conditional on its first nonfalsified term being unresolved. This has probability at least \(\delta\) before conditioning, by any pair of points witnessing nonconstancy. Query all remaining variables of that term as a block, in fixed order, and recurse separately on the branches. Every resulting tree computes \(f\). On a restriction of minimum depth at least \(s\), every resulting tree has at least one path to a first block boundary at \(a\ge s\) queries. Bound the probability by the expected number of these prefixes. For a specified sequence of \(v\) sampled lists and specified path, the probability weight is at most \(\delta^{-v}\) times the independent product weight of the lists. This bound uses resampling at each node, before any future branches are chosen.

Given the list sequence, encode the restriction and path as in [the ordinary switching bound](ranked.md). Fix the \(a\) examined stars to satisfy their respective terms. Record the composition of \(a\), the newly fixed positions in each term and the actual path values, at most \((4w)^a\) strings. Decode the first satisfied term of each successive list, restoring the recorded path values before continuing. Earlier terms are already contradicted. Finally turn the identified bits back into stars. The cost ratio for restrictions is \((2p/(1-p))^a\). The composition determines \(v\), so for each string the list sequences sum to product weight one. Using \(v\le a\) gives a geometric sum with ratio at most \(8wp/((1-p)\delta)\le1/8\). This proves (4). All lists can be treated as a finite distribution by identifying identical lists on the finite cube.

## From a mean to a separating test

Use the true record consisting of the initial symbol and the successive actual states of this row. It always contains the old record. One test picks a head uniformly, draws independent unit exponential clocks \(Z_j\), chooses the positive-mass source minimizing \(Z_j/e_j\) for mass \(e_j\), and returns its index and old record together with the old receiver record. A dummy represents zero total. As in [the sampling proof](ranked.md), the selected source has exactly the normalized mass law. Use the same clocks on both compared inputs.

For different old receiver records the test always separates. Otherwise any differing new record forces one head to have two means separated by more than \(\eta_l V/2\). The total variation distance between the two laws of the returned source labels for this head exceeds \(\eta_l/4\), since the values are functions of those labels and the fixed receiver. Every coupling has disagreement probability at least that distance. Thus \(\delta=\eta_l/(4H_l)\) works. With old records given by trees of depth \(u\), the test is a list of width \(2u\), by enumeration of the receiver and candidate paths in priority order. Add default terms for the old receiver paths. This is a proof device using arbitrary real clocks.

An auxiliary observation of a row at level \(l\) consists of its old true record and \(q\) independent clock selections **per head**, with the identities and old true records of all selected sources. It does not include the actual update. It is an ordinary ranked step of \(qH_l\) places on the true preceding records. Take \(q_l=\lceil12/\eta_l\rceil\). If two new true records differ, this observation disagrees with probability at least \(1-e^{-3}\).

## Small random faces

Give each input position two iid uniform residues and use one fair switch per position. For a fixed row at level \(l\), the probability of change along a uniform random edge is \(O(B_l/N)\). The probability of dependence on both switches on a uniform two-dimensional face is \(O(B_l^2/N^2)\). These estimates hold for the true record and for the auxiliary observation with \(q_l\) samples. With \(q\ge q_l\) samples at the tested layer, multiply \(B_l\) by \(q/q_l\) for that observation only.

Indeed on each preceding level apply (4) using \(u=1\) initially and \(u=T\) thereafter. All preceding records have tree depth at most \(T\) except with probability at most \(2ND8^{-T}\). At the tested level apply (4) to the true record, or the usual single-list switching lemma with width \((1+qH_l)u\) to the observation. The survival probability is at least \(1/B_l\) for \(q=q_l\), and the second moment of final restricted tree depth is bounded even charging \(N^2\) on earlier failure. The counting argument in [equation (3) of the ranked proof](ranked.md) applies. In brief, a changing live variable is read at the sampled point, and a live face depending on both variables forces both queries on some path of the four vertices. Each pair survives with probability the square of the survival probability, independently of the full assignment.

Now mark \(k\le5\) positions as in the ranked proof, with independent uniform base symbols and **pairwise** independent uniform alternatives independent of the base. Off the marks the symbols are iid uniform and independent of the marks and their values. On the entire \(k\)-cube, except with probability \(O(B_l^2/N)\), all true records through level \(l\) are functions of at most one switch each.

To see this, if there is a counterexample choose the earliest level and one offending row by a fixed rule, before drawing any observations. There are two edges witnessing dependence of this record on two different switches. Its observation with \(q_j\) samples per head detects both differences with probability at least \(1-2e^{-3}\). Every preceding record is univariate on the entire marked cube. Hence the local priority argument in [the whole-cube proof](ranked.md) implies that this observation must depend on two switches on some face based at the all-zero vertex. This uses only the ranked observation at that step. Each such face has the ordinary replacement law. Union bound over pairs, rows and levels and divide by the detection probability. The sum over levels is geometric. The same proof controls the union of these true-record failures and any multivariate observation on the cube, using the larger \(B_l\) factor for oversampling if needed.

## Planting and the first-layer refinement

Plant exactly one target and two partners as in [the ranked proof](ranked.md). All preceding true records are univariate on that cube except with probability \(O(B_{D-1}^2/N)\). If the target's actual final record differs between the all-on input and the input with only the target installed, a fresh observation detects this with probability at least \(1-e^{-3}\). With univariate predecessors a differing observation must change on a partner edge among the proper vertices, by the same priority argument. Each such edge has an iid replacement law at a random position different from the target, so this costs \(O(B_D/N)\). The answers must disagree with probability at least \(1/3-O(1/N)\). This gives (1), including the fixed global output variant on excluding the output position from the marks.

There is an exact shortcut at layer one. Keep the old receiver and the first \(k=\lceil 16/\eta_1\rceil\) positive masses in each head in decreasing order, recording the symbols and identities and padding with dummies. For fixed lists, the inputs giving them form a product of independent constraints on the other positions. Change one such position at a time. In each head its normalized share is at most \(1/k\) before and after a change, or it has zero mass if the list is short. The common remainder has identical relative weights. The ideal means differ by at most \(2V/k\), so the next state is constant throughout this product by separation. This gives an exact ranked representation on all raw inputs. Position-dependent tie rules are fine. The argument does not assume that later states can be varied independently.

For depth two use the quota estimate [equation (4) in the ranked proof](ranked.md) on this ranked representation and on the final observation. The first level costs \(O(H_1/\eta_1)\) in the face bound and its restricted depth before the final observation costs \(O(H_1/\eta_1+T)\). This proves (2). With an unrestricted dense second layer use the ranked-prefix theorem directly, giving \((H_1/\eta_1)^2(C+1)=\Omega(N)\).

## A separated prefix followed by an arbitrary dense layer

We prove (3). Use the disjointness cube, the comparison bound and the convention of answering yes on truncation in [the dense-final-layer proof](ranked.md). An individual observation is not a decoder for the true state. The issue is to construct public functions of at most one remaining switch which are **simultaneously correct at the private input**. The parties may evaluate the entire network at any hypothetical public assignment, without knowing the private one. This is a communication simulation with unlimited computation.

### Public simplification

Fix a solver tape. Let \(r\) be the number of disjointness coordinates, so there are \(2r\le N\) switches. Use one independent bank of clocks for each row in each prefix layer \(j\), with
\[
       \theta_j=\min(\eta_j/128,1/(128J)),\qquad
       Q_j=\lceil J/\theta_j\rceil
\]
samples per head. In particular \(Q_j/q_j=O(J^2)\), and this oversampling cost will be paid once. The public cube at each point is the set of settings consistent with the bits already disclosed. It always contains the private setting \(x\). For analysis allow the procedure to run without a cap.

At level zero the actual records are public functions of at most one switch each. At the start of stage \(j\), suppose we have such functions, called proxies, for level \(j-1\) on the current cube. They need not be correct everywhere. Use the following procedure.

1. Before drawing the new bank, group the preceding proxy records according to the one free switch on which each depends. Constant records are in a separate group. Keep this grouping for stage \(j\). A switch is **captured** at a vertex for a row and head if either its group has at most \(\theta_j\) of the head's mass or a clock in this bank selects a member of that group. At zero total every group is captured. For this definition compute the masses and selections on the preceding proxies. If a hypothetical tuple of proxies is outside a local function's domain, extend the function arbitrarily there, with nonnegative masses.
2. On the proxy inputs form the ranked observations with \(Q_j\) clocks. Use the public reveal rule of [the ranked proof](ranked.md) until every such observation is constant or depends on just one free switch on the remaining cube. This step uses **only the observations**. In particular it does not try to identify the bit of a multivariate true update. Write \(u_{ij}\) for the possible dependency of the observation at receiving row \(i\), or a null symbol for a constant.
3. Let \(R_{j,a}=2+2(j-a)\). A center \(z\) in this remaining cube is good through \(j\) if, for every \(a\le j\), every vertex within Hamming distance \(R_{j,a}\) of \(z\) **in the cube at the start of stage \(a\)** has all its groups captured at stage \(a\), for every row and head. Equivalently, test each such ball in its original cube, with the proxy tables of that stage. For each row \(i\) define its level-\(j\) proxy at each setting of \(u_{ij}\) by taking the true record at any good center with that setting. Use a fixed default if none exists. This table is public and can be made by enumeration.

All choices can be made deterministically given the public information. We will show that every good center receives its true record. In particular the existence of good alternative settings at a given row is never presumed.

For any fixed private input, at entry to a stage its Hamming ball of radius \(2D\) in that cube is independent of the fresh bank, conditionally on all earlier public choices. For any fixed vertex a group of share greater than \(\theta_j\) is missed with probability at most \(e^{-J}\). There are at most \((2N)^{2D+1}\) vertices to check per stage and at most \(N^2H\) tests per vertex. Thus with probability at least \(1-1/1000\) the private vertex is good through every stage and all surviving vertices within distance two of it are good at the ends of all stages. For the latter statement, use balls of radius \(2D+2\) in the same union bound. This argument works for both disjoint and intersecting strings. The ball at the **start** of the stage avoids conditioning on that stage's reveals.

### Why the proxies are correct

Induct over stages. Assume the claim for earlier stages. Fix stage \(j\) and two good centers \(x,y\) in its remaining cube. We will prove that for each row \(i\) with the same \(u_{ij}\) setting at \(x,y\), its true record is the same there. This is enough to justify step 3.

Use a path from \(x\) to \(y\) that flips the differing switches at independent uniform times in \((0,1)\), with no ties. A **forced path** overrides some fixed switches throughout, giving them arbitrary prescribed bit values. We allow overrides only among switches still free at the end of stage \(j\). For \(a=1,\dots,j\), consider each layer-\(a\) row and head, and every path with at most \(j-a+1\) overrides on which the row's observation dependency \(u_{ia}\) is fixed. A fixed switch here may simply have the same value at both endpoints, be already disclosed, or have been overridden. All paths stay within the cubes on which the proxy tables were constructed.

Compute the layer-\(a\) masses using the preceding proxies. The receiver's preceding proxy is fixed on the path since the observation includes it. Each source's preceding proxy depends on at most one bit. For each moving switch \(v\), collect the sources whose preceding proxy depends on \(v\). At either path endpoint \(z\), and at its neighbor \(z^v\), **no such source is selected**. Otherwise changing \(v\) would change the ordered observation, which includes both identities and old proxy records, whereas \(u_{ia}\) stays fixed. The grouping made at the start of stage \(a\) agrees for every switch still free, since a nonconstant function of one such switch remains nonconstant after the others are fixed.

Both these vertices are covered by the capture condition. Their distances from the corresponding original center are at most \(j-a+2\). This is at most \(R_{j,a}\). Moreover when \(a<j\), the overridden endpoint is itself a good center through stage \(a\), because for each \(d\le a\)
\[
            (j-a+1)+R_{a,d}\ \le\ R_{j,d}.
\]
Thus the induction over stages gives correctness of the old proxy tables there. The radii are needed because a comparison at one layer may force a different switch at each previous layer.

Let \(Z_z\) be the total proxy mass at \(z\). The moving group has mass at most \(\theta_a Z_z\). Its mass in the opposite setting is at most \(\theta_a Z_z/(1-\theta_a)\), since the complement is unchanged and the group is also light at \(z^v\). If \(Z_z=0\), all these groups remain zero and the entire path has zero mass. Otherwise both possible masses of any moving group are at most \(2\theta_a Z_z\).

We can choose the underlying random path so that on **all** the specified forced paths the total is at least \(Z_z/4\) on the half next to endpoint \(z\), for both endpoints. Indeed on the first half count just the constant mass and the starting masses of the moving groups whose flips occur after time \(1/2\). Each moving group is retained independently with probability \(1/2\). The expectation is at least half the starting total, and the sum of the squares of the moving starting masses is at most \(\theta_a Z_z^2\). Hoeffding gives failure at most \(\exp(-1/(8\theta_a))\). The other half uses the ending masses of groups flipped before \(1/2\). A union bound over at most \(2DNH(2N+1)^{D+1}\) constraints proves existence. No independence between different paths is needed.

For that choice of path, induct upwards over \(a<j\). The true level-\(a\) records agree with their proxies everywhere along paths with at most \(j-a\) overrides. The assertion at level zero is exact. To prove the assertion at a vertex for a row, additionally force \(u_{ia}\) to its setting at the vertex. The preceding records on this path agree with their proxies by the induction hypothesis, and the receiver's prior record is now constant. Adjacent vertices change just one moving group. In the corresponding half of the path it has share at most \(8\theta_a\) in both settings. The midpoint vertex belongs to both halves. The ideal means thus differ by at most \(16\theta_a V<\eta_a V/2\), since off that group the relative weights agree. The same holds with zero totals. Separation forces the true updated state, and hence the true record, to be constant along this forced path. Its starting value equals its proxy by the earlier-stage correctness at the overridden endpoint. The proxy depends only on \(u_{ia}\), which proves the assertion at the specified vertex.

Finally apply this reasoning at \(a=j\) without an extra override to the row with equal dependency settings at \(x,y\). All preceding records agree with the proxies on the path, so its two true records agree. This argument never invokes stability on an unreachable input. It uses agreement of the preceding actual states along the path before applying separation.

### Charging the communication

Use \(A=J^2 B_L\). Take \(r\) a multiple of four of order \(cN/A^2\), with \(c\) sufficiently small. As in the ranked proof the claimed inequality is automatic when this quantity is too small. Under the disjoint law fix the private strings. Except for the \(1/1000\) failure event above, every surviving face on two free switches at the private vertex has correct previous proxies at the start of each stage. The ranked reveal rule charges each disclosure to an original pair of switches on whose face at that vertex a **proxy observation** depends on both. No such pair is used again, even across stages, because one of its two switches is permanently fixed. On the good event this observation is identical on the face to the one formed from the **true** preceding records with the same clocks.

For each fixed potential charge use the five-position cube of [the ranked proof](ranked.md). It contains both members of every involved disjointness coordinate and the target, with a fresh independent dummy at the target. The alternatives are pairwise independent uniform. The two-switch face at the private vertex is a subcube, even when a mate is already on. By the small-face bound above, the probability of any multivariate true-record observation on this cube is \(O(A^2/N)\). This probability is computed without conditioning on the success of the public simplification. All banks can be drawn before the procedure since their sizes and laws are independent of the disclosures, with each stage using fresh clocks. The observation tested in this last probability always uses the original true preceding records. Thus the expected number of disclosures **times the good-event indicator** is \(O(r^2A^2/N)=O(cr)\).

Amplify the original solver by a fixed number of independent runs to make its marginal error below \(1/100\). Choose the preceding numerical failure budget per run small enough for their union, for example \(10^{-6}\), already covered by the specified \(J\). Truncate at \(\varepsilon r\) total disclosures, answering yes on truncation. The disjoint-law truncation probability is small by the last expectation and Markov's inequality, plus the failure budget. Truncation on an intersecting string always gives the right answer for the encoded target. If the procedure finishes, each final prefix row is computable by one party and agrees with the true row at the private input on the good event. Reveal at most one bit per run to make the target query public. Use the final head protocol at cost \(O(C+1)\). For a protocol statement made only on valid final states, truncate this simulation at its specified comparison budget on all transcripts, with arbitrary output on malformed branches.

The same signed comparison inequality as in [the proof of (2) for ranked layers](ranked.md) forces \(C+1=\Omega(r)\). This proves (3). The oversampling in \(A\) applies only at the level of the observation being charged. The switch restrictions below that level are for the true records, with no oversampling penalty. The communication proof uses unbounded local computation, including enumeration of subcubes, and imposes no algorithmic implementation requirement on the public clocks.

