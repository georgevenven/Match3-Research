# Two layers with deterministic query features and arbitrary score spread

On a suitable non-disjointness instance, Alice can compute her first-layer states while Bob computes his. The difficulty is the influence of the other side. We choose the alphabet of possible private symbols **after** fixing the first-layer query features. In each direction, a few public senders dominate almost all of the opposite side's possible contributions. The key maps can be randomized. The largest and smallest attention weights can have arbitrarily large ratio.

## Result and scope

Use exactly \(N\) position-free rows, modulus \(M=N^4\), arbitrary repetitions and either index convention. Require probability at least \(2/3\) of correctness at a designated row of every input. In the first layer there are \(H\ge1\) heads of score dimension \(d\ge1\) and altogether \(r\ge H\) scalar value coordinates. On any fixed tape equal symbols behave identically. The first-layer scores are
\[
                   s_h(x,y)=q_h(x)\cdot k_h(y)
\]
with **deterministic** real queries. The real keys may be arbitrary functions of the symbol and network tape. There is no bound on their magnitudes, spacing, or bit complexity. A receiver-only shift is harmless. Each scalar read returns the external affine-grid floor of an exact softmax mean, with mesh \(\epsilon>0\); the mesh and offset may depend on the receiver, read and tape. As in [curvature.md](curvature.md), let the sender values in each read have range at most \(N^a\epsilon\), with distinct values separated by at least \(N^{-a}\epsilon\), for fixed \(a\ge1\). These bounds apply to the alphabet, and they involve neither the distance of a value to a threshold nor the distance of an average to a threshold. The sender values, all local maps and the last layer may be randomized. Let \(C\ge1\) be the cost of the one-target last-layer protocol of [interactive_depth.md](interactive_depth.md), when each source state is known on its assigned side and the target state is public. It allows unrestricted last-layer geometry.

For fixed \(H,d\), put \(e=Hd\) and \(W_*=C+r\). Then
\[
                W_*\ \ge\ N^{\min(1/2,\ 4/(1+2e))-o(1)}.          \tag{1}
\]
In particular, **one head of score dimension two or three has a square-root lower bound up to subpolynomial factors**, even allowing arbitrarily many value coordinates. The same conclusion holds when the sum of score dimensions across heads is at most three. If \(r=N^{o(1)}\) and \(H,d\) are fixed, the stronger conclusion is **\(C\ge N^{1-o(1)}\)**. Thus arbitrary values and arbitrary local maps with the stated grid assumptions cannot turn even a very sharp low-dimensional first layer into a cheap two-layer solver. Under the usual logarithmic-precision external rounding at the last layer, \(C=O(1+H_2m_2p_2\log^2(2N))\). The same proof permits different fixed dimensions at the two layers. A sender-only bias may also be randomized, with no dimension loss, as explained in Section 5.

This is a Boolean lower bound with an arbitrary final decision. The proof does not allow a separate floor on every normalized weight in the first layer. Section 5 gives a variant with no minimum spacing between values. The word-cardinality hypothesis alone does not imply the upper range bound. The exponent in (1) deteriorates with the number of heads and score coordinates. In particular this is not a polynomial lower bound on the unrestricted growing-width model.

Throughout the proof all logarithms in asymptotic estimates may be replaced by \(\ell=\log(2N)\). Constants can depend on \(d,H,a\) and the fixed communication error budget. A small constant \(\delta>0\) will be chosen in the final communication argument.

## 1. Simultaneous restrictions in the two directions

Take two alphabets \(X,Y\), of the same size \(L\le M\). Put \(T=\lceil K_\delta r\rceil\) with a sufficiently large constant, and \(\Delta=\lceil(10a+50)\log N\rceil\). At \(x\in X\), for \(y,s\in Y\) and head \(h\), use the two ternary comparisons of
\[
                    s_h(x,s)-s_h(x,y)
\]
with zero and with \(\Delta\). Use the reverse comparisons on \(Y\) in the same way. Write \(e=Hd\). We will take \(J=\lceil(K_{e,\delta}r\ell)^e\rceil\) and assume \(L/J\to\infty\).

**Partition lemma.** For \(L\) labelled points in \(\mathbb R^e\) and any family of affine functions, there are \(J\) disjoint groups of \(k=\lfloor L/(2J)\rfloor\) labels each. For every one of the functions its sign varies on a fraction at most \(O_e(\ell J^{-1/e})\) of the groups. Multiplicities of points and equality at a cut are allowed.

This is the finite-test form of [Matoušek's simplicial partition method](https://link.springer.com/content/pdf/10.1007/BF02293051.pdf#page=6). Here is a proof with a logarithmic loss. First reduce to one test for each ternary pattern on the labels. There are \(O_e((2L+1)^{e+1})\) patterns. To see this, use the \(L\) homogeneous evaluation planes in the \(e+1\) parameters of an affine function. For each pattern choose \(j\) linearly independent zero constraints spanning all zeros, in at most \(\binom Lj\) ways. On their common subspace the remaining nonzero evaluations belong to one of at most \(\sum_{i=0}^{e+1-j}\binom Li\) open sign regions, ignoring the evaluations identically zero there. This last bound follows by inserting one plane at a time, since the new regions are bounded in number by the regions on that plane cut out by its predecessors. Sum over \(j\). This reduction works for infinite families of tests and involves no sample from the network tape. Ignore constant functions, including those constant on all the labels. Replace each remaining test by two parallel tests with thresholds infinitesimally to either side of zero. Concretely take displacements less than half the smallest nonzero absolute evaluation. Two strict signs now encode the original ternary sign. Perturb each of the new planes slightly and independently, preserving these strict signs at every label. Include a fixed enclosing box with the points strictly inside. We may arrange that whenever any boundary planes meet in the box, their normals are independent. Indeed each new plane can be made transverse to every positive-dimensional flat of the previous planes and avoid their zero-dimensional intersections, as these are finitely many proper conditions. The opposite parallel facets of the box do not intersect. Denote the resulting test family by \(\mathcal H\), and suppose it is nonempty, the other case being immediate.

Given any positive weights on \(\mathcal H\), we can extract \(k\) of any remaining \(\ge L/2\) labels so that the tests changing strict sign among these \(k\) have total weight at most
\[
                  \alpha\,\sum_{H'\in\mathcal H}w_{H'},
       \qquad     \alpha=K_e\ell J^{-1/e}.
\]
The assertion is trivial for \(\alpha\ge1\). Otherwise sample \(m=\lfloor c_e J^{1/e}\rfloor\) planes with replacement, proportional to weight. Here \(c_e\) is sufficiently small and \(K_e\) sufficiently large. Consider all closed simplices whose vertices are intersections of \(e\) planes among \(\mathcal H\) and the box facets. There are at most \((|\mathcal H|+2e)^{e(e+1)}\) full-dimensional possibilities. For each simplex the set of planes taking both strict signs on it is fixed. If these have weight fraction more than \(\alpha\), the probability of missing all of them is at most \(\exp(-m\alpha)\). Thus some sample meets every such heavy set by a union bound.

The sampled planes cut the box into closed full-dimensional polytopes, allowing intersections along faces. All the vertices are simple. Cover each polytope by simplices on its vertices by choosing a vertex, coning over all facets not containing it, and proceeding recursively within each such facet. The covering follows by extending a ray from the chosen vertex until it meets a facet not containing it, with boundary cases also following by closedness. Each simplex can be charged to a distinct flag of faces of dimensions \(0,1,\ldots,e\) in that polytope. Indeed append the whole polytope to the flag for its chosen facet. At a vertex of a given polytope there are at most \(e!\) such flags beginning there, by ordering the release of the \(e\) active constraints, and each vertex belongs to at most \(2^e\) full-dimensional polytopes. There are at most \(\binom{m+2e}{e}\) vertices. Thus the total number of simplices is at most \(2^e e!\binom{m+2e}{e}\le J\) for the chosen constants and large \(J\). Each simplex has small crossing weight since none of the sampled planes takes both strict signs there. Some simplex contains at least \(k\) remaining labels. Select any \(k\).

Starting with unit weights, extract and remove a group \(J\) times, doubling the weight of each test that changes strict sign in that group. There are always enough unused labels. The total weight is at most \(|\mathcal H|(1+\alpha)^J\), so each test changes sign in at most \(\log_2|\mathcal H|+2\alpha J\) groups. Take the union for each pair of perturbed tests. This proves the lemma.

**Choice of two groups.** Apply the lemma independently on each alphabet, using the concatenated query vector of all heads and **all affine tests**. Thus the groups are fixed independently of the realized key maps. Choose one group \(X_0\) and one group \(Y_0\) uniformly and independently. Conditional on \(Y_0\), for any \(y,s\in Y_0\) and any fixed tape the probability that *any* comparison varies over \(X_0\) is \(O_{e,H}(\ell J^{-1/e})\). The same bound holds in the opposite direction conditional on \(X_0\). Average over the ordered pairs within the selected groups and over the independent network tape, and add the two fractions. There exist simultaneous choices such that in each direction the expected fraction of bad pairs is at most \(\delta^2/(100T)\), for \(K_{e,\delta}\) sufficiently large. This use of an individual bound for every test lets the reference rows belong to the same groups as the private receivers.

**Public symbols.** There is a list of \(T\) symbols from \(Y_0\) and a subset \(Y'\subset Y_0\) of size at least \(|Y_0|/2\) with the following properties. Fix a representative \(x_*\in X_0\). On each tape and in each scalar read, name two references by sorting the list at \(x_*\) by decreasing score, breaking ties by list order. Take the first member and the first whose value differs from the first member's value, omitting the latter if absent. These choices are independent of the private symbols and counts. For each \(y\in Y'\), except on a set of tapes of probability at most \(\delta\), simultaneously for every scalar read,

1. the two comparisons for \(y\) against every listed symbol are constant over \(X_0\),
2. among the **at most two named references** scoring at least as high as \(y\) at every \(x\in X_0\), either some has \(v_s=v_y\), or two have distinct values in this read.

Indeed take the list and one extra \(y\) independently uniformly from \(Y_0\). Failure of the first property costs at most \(\delta^2/100\) by the bad-pair bound. At \(x_*\), for fixed tape and read, when the extra draw is inserted in score order with arbitrary independent continuous tie priorities on all draws, it is the first or first different with probability at most \(2/(T+1)\) by exchangeability. Outside that event the property holds at \(x_*\). Tie priorities can also be fixed for the reference list by averaging, or one can observe that if a preceding draw of the same value exists, the first occurrence of that value or two distinct preceding values suffice, and the weak-score conclusion is unaffected by reordering ties. The first property transfers the comparison with the named references to the whole group. Union over \(r\) reads, take \(K_\delta\) large, and average over the tapes. Fix a list with mean bad probability at most \(\delta/2\) over \(y\), and discard those \(y\) with probability above \(\delta\). Do the same for the other direction on the same **original** two groups. The lists may include symbols discarded from the private sets. They are still receivers in their respective groups.

For every real cut \(\theta\), the second property implies
\[
       |v_y-\theta|\ \le\ 4N^{2a}
             \max_{s\text{ named},\ s_h(x,s)\ge s_h(x,y)}
                                      |v_s-\theta|.                \tag{2}
\]
Indeed equal values suffice, and with two distinct values at least one has distance at least \(N^{-a}\epsilon/2\) from \(\theta\). Add the value range to that distance. This argument does not require any separation between the values and the grid cuts.

## 2. A hard instance with two lists of public senders

Take \(L=\lfloor M/100\rfloor\). The two alphabets are \(L_*=4L\) plus an offset in \([0,L)\), and \(3L_*\) plus an offset in \([0,L)\). A target will have symbol \(-4L_* - t\bmod M\) for \(0\le t<2L\). For all large \(N\), the only way to match the target is to use one symbol from each alphabet whose offsets sum to \(t\). Indeed tag sums at the target, allowing repeated indices and copies of the target, vanish only for \(1+3-4=0\). The remaining absolute offset is less than \(4L\) for one target; with two or three targets the signed sum is strictly negative with magnitude less than \(M\). The positive case with two tag-3 symbols has magnitude less than \(M\) as well.

Apply Section 1 to these two alphabets. Let \(A,B\) be the sets retained for private options after also deleting every reference symbol, and henceforth identify their members with offsets. Assume
\[
                          J^2 n + JT^2=o(N^4).                       \tag{3}
\]
Then each has size at least \(L/(6J)\) for large \(N\). Ignore the at most \(T^2\) sums formed by two opposite reference symbols. This removes at most \(T^2\min(|A|,|B|)=o(|A||B|)\) pairs. Averaging the other pairs over fewer than \(2L\) sums gives a \(t\) with at least \(3n\) pairs. They form a matching by the offset equation. Use \(n\) of these pairs as the two one-bit options for non-disjointness, the first endpoints of the next \(n\) as Alice's zero-bit options and the second endpoints of the last \(n\) as Bob's zero-bit options. No reference can match a private symbol at the target, since the latter's unique possible partner is private. There are no reference-reference matches by the choice of \(t\).

There are \(S=2n+2T+1\) slots including both lists and one public target. As in [curvature.md](curvature.md), for each slot take \(1+c_i\) copies with independent public \(c_i\) uniform on \(\{0,\ldots,b\}\), \(b=\lfloor N/S\rfloor-1\); fill the rest with the target. We will have \(S=o(N)\). Put one copy of the target at the designated row. This is an exact length-\(N\) encoding of non-disjointness, including when several slots carry the same reference symbol. The private alternatives, reference symbols and target are fixed **before** the network tape and the two strings are drawn.

After sampling the network tape, reveal the bit of any private slot where either alternative fails a reference property. The choices of these slots are public and independent of the strings and counts. Expected communication is at most \(4\delta n\). The revealed symbols are henceforth known to both sides. Treat all their copies exactly. No other slots need disclosing in advance.

## 3. What an assigned receiver can compute

Assign all receivers with symbols from the first alphabet, including its reference rows, to Alice, and those from the second alphabet to Bob. Consider Alice's candidate receivers. Bob knows his own selected senders, their counts and the public reference symbols. The protocol in the other direction is identical. Local computation is free. We describe it for exact real attention including ties.

**Small spread.** The parties first make the following test public for every candidate receiver and head. Relative to a target key, name on each side a maximum-volume basis of its occupied key differences, including the public slots on Alice's side, and exchange the labels. Retain the small-spread case when all the named score differences have magnitude at most \(1/(2d)\). Then all occupied differences from the anchor are at most \(1/2\) by basis exchange, so the spread is at most one. On a failed test the spread exceeds \(1/(2d)\), hence \(1-\min_i w_i\ge 1-e^{-1/(2d)}\) when the largest weight is normalized to one.

For the first case use the bounded-spread protocol of [curvature.md, (3)–(7)](curvature.md) with \(B=1\). It applies using the target as anchor, with the bounds only needed on the actual senders. Public forms are evaluated for those private strings consistent with the messages, and one may include any other strings in the rank lists for comparison. This costs \(r\ell^{O_{d,a}(1)}\) bits before repairs. It handles the limiting case of arbitrarily close or identical scores. We count repairs for both cases below.

**Remaining receivers.** For a fixed coordinate and receiver, let \(W_i=e^{s_h(x,i)}\) without normalization. Define
\[
                      R_\theta=\max_{s\text{ named on Bob's list}}
                                            W_s|v_s-\theta|.
\]
This is public. For each unrevealed possible sender \(y\) on Bob's side, the stable comparisons put it in one of two cases, uniformly across all of Alice's receivers, including her reference rows. If there is a named \(s\) with \(0\le s_h(x,s)-s_h(x,y)\le\Delta\), use the first such named reference and group these senders by it. Otherwise all the dominating references in (2) have score more than \(\Delta\) above \(y\). Drop this contribution. By (2) the dropped magnitude per copy is at most \(4N^{2a}e^{-\Delta}R_\theta\). The same reasoning without the exponential gain bounds **any** unrevealed single contribution by \(4N^{2a}R_\theta\).

We detail how Bob communicates the groups without sending real numbers. In the group of \(s\), approximate \(e^z\) on \([-\Delta,0]\) by its degree \(l=O_a(\ell)\) Taylor polynomial \(P_l(z)\) to relative error at most \(\xi=N^{-8a-35}\). Such a degree follows from the ordinary remainder \(\Delta^{l+1}/(l+1)!\), using \(e^z\ge e^{-\Delta}\). Take the feature vector \(u_y\) of all monomials of degree at most \(l\) in \(k_h(y)-k_h(s)\), followed by the same monomials multiplied by \(v_y\). The dimension \(t_0=2\binom{d+l}{d}\) is polylogarithmic for fixed \(d\). For every \(x,\theta\) a public linear form on \(u_y\) gives
\[
                   W_s P_l(s_h(x,y)-s_h(x,s))(v_y-\theta).
\]
The absolute value of this form on **each actual basis vector** is at most \(8N^{2a}R_\theta\). Thus cancellation, large key entries, or an exactly zero contribution pose no precision problem for the following transmission.

From the actual occupied private senders of the group Bob names a maximum-volume basis of the \(u_y\) in their span. If the group is empty send that flag. Each vector has expansion coefficients of magnitude at most one. In the coordinates of this basis, the sum with multiplicities has coefficients of magnitude at most \(N\). Send these coefficients rounded with absolute error at most \(\xi\), at \(O_a(\ell)\) bits per coefficient. The receiver combines the known forms on these named columns. Over all groups, rounding costs at most \(16t_0 N^{2a}\xi R_\theta\) in absolute error, and the Taylor error is at most \(4N^{2a+1}\xi R_\theta\). Include the earlier dropped terms. For \(r\le N\) and sufficiently large \(N\), the total error on the full signed numerator at the cut is at most
\[
                               N^{-4a-14}R_\theta .               \tag{4}
\]
The local side adds its own, public, and already disclosed contributions exactly, counting each slot once. The communication for all groups, directions and coordinates is \(O_{d,H,a,\delta}(r\ell^{O_d(1)})\). In particular a private receiver never has to send its own unknown contribution as an offset to a public point-location algorithm.

The only additional receiver is the target. Compute its state publicly by comparing the two exact signed subtotals with binary search on the grid for each scalar read. For fixed public data each subtotal has at most \(2^n\) possible values. The rank comparison protocol of [interactive_depth.md](interactive_depth.md) charges only polylogarithmically many bits per test. A sender value range of at most \(N^a\epsilon\) allows a public list of at most \(N^a+2\) grid thresholds on the relevant interval, regardless of offset. This costs \(r\ell^{O_a(1)}\) bits. A reference row's input is public, but only its assigned party needs its first-layer state for the last-layer simulation.

## 4. Exact repairs and the final estimate

Alice can decide the sign at an assigned receiver unless the interval of radius (4) about her estimate straddles zero, with a zero-radius interval settled exactly. For the floor convention a nonnegative lower endpoint settles a weak comparison. On uncertainty let \(w_i=W_i/\max W\), \(Z=\sum_i m_iw_i\), \(f=\sum_i m_i w_i v_i/Z\), with the target fill included in its multiplicity. Choose a maximum weight sender \(0\) by a fixed rule and set \(G=\max_i w_i|v_i-v_0|\). Then
\[
     |f-v_0|\le NG,\qquad
     R_\theta/\max W\le G+|v_0-\theta|
                         \le (N+1)G+|f-\theta|.
\]
Using \(Z\ge1\), uncertainty in (4) implies \(|f-\theta|\le 2N^{-4a-14}((N+1)G+|f-\theta|)\). If \(G=0\), all values are equal, and the resulting equality \(\theta=f\) gives \(R_\theta=0\), so no repair is needed. Otherwise
\[
                           |f-\theta|\le G N^{-2a-6}.             \tag{5}
\]
There is at most one such grid cut per candidate and coordinate since \(G\le N^a\epsilon\).

Apply [curvature.md, “Curvature without a minimum weight”](curvature.md) with \(\rho=1-\min_i w_i\ge1-e^{-1/(2d)}\). To recall why the estimate is independent of the minimum weight, use a maximum-volume basis of the planar differences \((w_i-w_j,w_iv_i-w_jv_j)\) and a weight-extremal pair. Among five fixed count-preserving directions of \(\ell_1\) norm at most four, one has weight slope at least \(\rho/2\) and signed slope at least \(G/8\) at each point, in absolute value. Along such a line the fractional-linear mean has first and second divided differences of absolute value at least \(G/(8N^2)\) and \(G\rho/(16N^3)\), respectively. Snapping to a grid point within (5) preserves distinctness and noncollinearity. The determinant and divisor argument there gives \(N^{o(1)}\) such points per line and a fraction at most \(N^{o(1)}/(b+1)\) over the count cube. These statements hold with independent counts even for repeated reference labels, as the slots are formal and the filler is constant along the chosen directions. For small spread the first part of [curvature.md](curvature.md) yields the same fraction. All estimates apply with the two strings and tape fixed. They do not condition on the transmitted moments or the approximation errors.

The parties name the unresolved cuts at assigned candidates and compute their exact signs by a comparison of partial sums. There are at most \(4n+2T\) such candidates, with \(T=O(n)\). The expected repair cost is therefore \(N^{o(1)}rnS/N\), counting labels, grid indices and comparisons. After the repairs both parties know the first states on their own active symbols and the target state. The final simulation costs \(C\), and the target answers non-disjointness.

More explicitly, for any fixed \(\eta>0\) an infinite sequence with
\[
       r(C+r)\le N^{1-\eta},\qquad
       (C+r)r^{2e}\le N^{4-\eta}                              \tag{6}
\]
is impossible. Choose \(n=\lceil c_0(C+r\ell^{c_1})\rceil\) with \(c_1\) sufficiently large for the preceding deterministic polylogarithmic costs, and \(c_0\) large compared with the reciprocal of the communication lower-bound constant. The second inequality gives (3) since \(e+2\le 2e+1\), while the first gives \(S=o(N)\) and expected repairs \(o(n)\). Choose \(\delta\) sufficiently small for the initial disclosure cost. Cap both random costs so that together they use less than a fixed small fraction of the linear disjointness budget and the probability of a cap failure is less than \(1/100\), by Markov's inequality. Take the point-location and comparison failure probability together below \(1/100\), using the same capped simulation and fresh comparisons as in [interactive_depth.md](interactive_depth.md). Including the last-layer simulation error of at most \(1/100\), the answer remains correct with probability greater than \(3/5\) on every pair of strings. This contradicts the randomized communication lower bound for non-disjointness. The constants can be selected in the order of the disjointness budget, \(\delta\), the geometric and approximation constants, and finally \(c_1,c_0\).

Since \(r\le W_*\), the two left sides of (6) are at most \(W_*^2\) and \(W_*^{1+2e}\). This proves (1), and (6) itself gives the stated near-linear consequence for subpolynomial \(r\).

## 5. Removing the lower bound on spacing of sender values

Keep the upper bound on the value range in grid units. Now allow distinct values to be arbitrarily close. Then
\[
                    W_*\ge N^{\min(1/2,\ 4/(1+4e))-o(1)}.          \tag{7}
\]
In particular \(C\ge N^{1-o(1)}\) still holds for subpolynomial \(r\) at fixed \(e\). In this variant one shifts scores by logarithms of *value differences* as a step in the simulation only. The shifts may have arbitrarily large magnitude or depend on the tape. No logarithm of zero is used.

In the partition lemma allow all affine offsets in the score-difference comparisons. For a fixed normal, at most \(2L+1\) distinct ternary patterns are possible on the labelled point set. Include one representative for each pattern, so the logarithm of the family size is still \(O_e(\ell)\). Choose \(J=\lceil(K_{e,\delta}r^2\ell)^e\rceil\). In one direction, sample a list of \(T_0=O_{H,\delta}(1)\) primary references and an independent list of \(T\) secondary references, with replacement from the sender group. Take one more independent sender \(y\). For a scalar read write \(s_x(j)\) for the score at \(x\), \(v_j\) for its sender value, and use the following tests.

* Compare each primary reference \(z\) with \(y\) and each secondary reference \(s\) by ordinary scores at cuts zero and \(\Delta\).
* For each primary reference \(z\) and each read compare the two shifted scores
\[
       u_{x,z}(s)=s_x(s)+\log |v_s-v_z|,\qquad
       u_{x,z}(y)=s_x(y)+\log |v_y-v_z|
\]
at difference cuts zero and \(\Delta\), whenever both differences of values are nonzero.

Conditional on the sender group, the sampled symbols and the tape, each test varies on a random opposite receiver group with probability \(O_e(\ell J^{-1/e})\). These tests are specified before using the receiver group. This holds even though choosing a representative **afterwards** can depend on that group. There are \(O_{H,\delta}(r^2)\) tests. Summing the probabilities and averaging over both directions, there exist two fixed groups for which the probability of any instability over lists, extra sender and tapes is at most \(\delta^2/100\) in each direction.

Choose the representative \(x_*\) in the receiver group. For each head choose \(z\) maximizing the ordinary score there among the primary references. Except with probability at most \(H/(T_0+1)\), the extra sender in each head has score at most that of \(z\). For each read call a symbol eligible if its score there is at most that of \(z\) and its value differs from \(v_z\). Choose \(s\) maximizing the shifted score at \(x_*\) among eligible secondary references, when any exist. Conditional on the primary list and tape, the probability that \(y\) is eligible and has no such weakly dominating \(s\) is at most \(1/(T+1)\) by exchangeability, including the empty eligible list case. Take the union over the \(r\) reads. The two maxima are chosen from public symbols. As before, choose constants, fix lists by averaging, and retain at least half the sender group with per-symbol failure probability at most \(\delta\). For retained unrevealed symbols all needed comparisons hold on the whole receiver group, regardless of whether the chosen maxima are maximal elsewhere. Use both lists as actual public slots and make the same choices of private pairs as in Section 2, replacing \(T\) there by \(T+T_0\).

For a fixed read split the signed contribution into
\[
     W_y(v_y-\theta)=W_y(v_z-\theta)+W_y(v_y-v_z).
\]
Now \(R_\theta\) is the maximum of \(W_z|v_z-\theta|\) and \(W_s|v_s-\theta|\), omitting the latter if \(s\) is absent. The first summand is bounded in magnitude by \(R_\theta\). The second is either zero or has magnitude at most \(W_s|v_s-v_z|\le 2R_\theta\), since the secondary reference is eligible. For the first summand use the ordinary score difference relative to \(z\), and for the nonzero second summand use the shifted difference relative to \(s\). Drop a summand if its difference is less than \(-\Delta\), paying at most \(2e^{-\Delta}R_\theta\). Otherwise apply the same Taylor and basis protocol to a difference in \([-\Delta,0]\). For the shifted case this is explicitly the approximation
\[
      \operatorname{sgn}(v_y-v_z) W_s|v_s-v_z|\,
        P_l\!\left(q_h(x)\cdot(k_h(y)-k_h(s))
                       +\log\frac{|v_y-v_z|}{|v_s-v_z|}\right).
\]
Use the monomials through degree \(l\) in the \(d+1\) sender parameters inside the parentheses, multiplied by the indicated sign. The logarithm is computed locally from named labels and public data. Its magnitude has no effect on the basis coefficients or the evaluation bound. Both groups cost polylogarithmically many bits per read. This proves (4) with the new \(R_\theta\). The small-spread branch and the repairs do not use separation of distinct values. For (3) it suffices to replace \(2e\) in (6) by \(4e\). This proves (7).

A sender-only, possibly randomized, additive bias in the original scores is free in both versions. The tests are still affine in the original query vector, and the Taylor polynomials merely use one more sender parameter. For the small-spread test append a constant query coordinate and use \(1/(2(d+1))\) in place of \(1/(2d)\), including in the lower bound for \(\rho\). For different head dimensions the same proof uses \(e=\sum_h d_h\). More generally a deterministic common query representation \(u(x)\in\mathbb R^e\) in which all the heads' scores are affine suffices for the partition. In that case use the common representation also for the Taylor and small-spread bases, appending a constant coordinate as needed. The group count uses this \(e\), even if there are more score coordinates in the implementation.
