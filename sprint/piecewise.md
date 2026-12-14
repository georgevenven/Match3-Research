# Growing dimension and arbitrary scores from a scalar input

## Result and scope

Consider Boolean Match3 on exactly \(N\) symbols from \([0,M)\cap\mathbb Z\), \(M=N^4\). Repetitions are allowed. Either index convention works. A randomized two-layer position-free network must be right with probability at least \(2/3\) on every input at a designated target. This requirement also follows from simultaneous all-row success. We count \(r\ge1\) first-layer scalar reads before mixing heads. A read for receiver \(x\), with sender multiplicities \(m_y\), takes the **exact** mean
\[
 f=\frac{\sum_y m_y W_y v_y}{\sum_y m_yW_y},\qquad W_y=e^{s_x(y)},
\]
then applies an affine-grid floor, with offset and mesh \(\epsilon>0\) allowed to depend on the tape, receiver and read. The sender value function for a read is shared across its receivers. Its range has length at most \(N^a\epsilon\) for fixed \(a\ge1\). There is no spacing condition on distinct values. The local maps after these reads are arbitrary. Let \(C\ge1\) be the bit cost of a capped two-party simulation of the final layer at a publicly known target state with error at most \(1/100\), as in [interactive_depth.md](interactive_depth.md). For externally rounded monotone \(p\)-bit head coordinates one may take \(C=O(1+H_2m_2p\log^2(2N))\), with no score restriction in layer two.

**Sender hypothesis.** For every first-layer receiver, tape and scalar read, the score and value as functions of the sender's integer label \(y\) agree with real rational functions on at most \(P\) common intervals partitioning the alphabet. Each numerator and denominator has degree at most \(k\), with \(P,k\ge1\). Denominators do not vanish at the labels where used. The functions, partition points and coefficients are unrestricted apart from these hypotheses. In particular there is no bound on score magnitude, score spread, coefficient height, or distance from a rounding threshold. The query and key dimensions and number of heads can grow.

**Theorem.** Put \(F=C+r+k\). For every fixed \(\eta>0\), the following two inequalities are incompatible for sufficiently large \(N\).
\[
                 rF\le N^{1-\eta},\qquad
                 rPkF\le N^{4-\eta}.                                      \tag{1}
\]
For two layers with \(W=mpHD\), take \(r\le mH\) and the above final-layer bound. If \(k=O(W)\) and \(Pk=O(W^6)\), then \(W\ge N^{1/2-o(1)}\). This covers arbitrary-width first-layer score products obtained by applying linear query and key maps to a polynomial embedding of degree \(O(W)\). It also covers a scalar input embedding with \(L_0\) fixed layers of coordinatewise ReLUs or leaky ReLUs of widths \(O(W)\), with arbitrary weights and a final linear map. Each layer subdivides each affine interval into at most its width plus one intervals. In that case
\[
             W\ \ge\ N^{\min(1/2,\,4/(L_0+2))-o(1)}.                       \tag{2}
\]
The square-root exponent holds through six such layers, including at query-key dimension \(\Theta(\log N)\). The input is the scalar label or an affine rescaling. An arbitrary embedding table or a binary expansion supplied as input need not satisfy this complexity bound. Intermediate floors inside the attention calculation are outside the theorem. In the matrix implementation this is `PosFree.outputGrid R` with \(\epsilon=R^{-192}\). The embedding regularity, value range and final coordinate outcome bounds are additional hypotheses. An unrestricted table of word symbols does not imply them.

## 1. Finding intervals that work for both parties

Assume (1). Put \(\ell=\ln(2N)\), \(L=\lfloor M/100\rfloor\), and take
\[
 n=\lceil c_0(C+(r+k)\ell^{20})\rceil,\quad
 T=\lceil r\ell^8\rceil,\quad
 J=\lceil (rPk+r^2)\ell^{20}\rceil,\quad
 \Delta=\lceil(10a+50)\ell\rceil .
\]
Here \(c_0\) is a sufficiently large fixed constant. Then \(rn=o(N)\) even with a factor \(N^{o(1)}\), \(Jn=o(N^4)\) and \(T^2=o(J)\). Split each alphabet \(4L+[0,L)\) and \(12L+[0,L)\) into \(J\) successive groups of \(b_0=\lfloor L/J\rfloor\) consecutive integer labels, dropping the last incomplete part. Thus \(b_0/n\to\infty\). Give each group a fixed representative, for example the first label. Independently in each alphabet draw a prospective private group \(G\) and \(T\) reference groups uniformly with replacement. Use their \(T\) representatives as public slots in that alphabet.

Fix an opposite receiver, a tape and a scalar read. Of the public slots on the sender side choose \(z\) maximizing \(W_z\), then \(s\) maximizing \(D_s\), where
\[
                         D_y=W_y |v_y-v_z|.
\]
Break ties using independent continuous priorities attached to the reference draws. Except with probability \(2/(T+1)\) or less, the representative \(u\) of \(G\) has \(W_u\le W_z\) and \(D_u\le D_s\). In fact, add the private representative with an independent priority to the list. Deleting it preserves both selected slots unless it was one of the two. Exchangeability applies even to repeated labels.

With the references fixed independently of \(G\), declare the following additional exceptions.

* \(G\) straddles pieces, or a complex root of a denominator of the score or value on its piece is within \(4b_0\) of its midpoint. Impose the same exclusion on roots of the numerator of \(v_y-v_z\), unless that numerator vanishes identically.
* A ternary comparison of \(W_y\) with either \(W_z,e^{-\Delta}W_z\), or of \(D_y\) with either \(D_s,e^{-\Delta}D_s\), or of \(v_y\) with \(v_z\), varies on \(G\).

Only \(O(Pk)\) groups are excluded by these tests. Each endpoint and root excludes constantly many consecutive groups. On each piece the derivative of the score is rational of degree \(O(k)\). Away from poles and zeros the derivative of \(\log D_y\) is
\[
                         s_x'(y)+v_y'/(v_y-v_z),
\]
again rational of degree \(O(k)\). Cutting at their zeros, poles and the zeros of \(v_y-v_z\) leaves \(O(k)\) monotone or constant portions per piece, including the case \(D\equiv0\). Constant portions and equality at an endpoint are handled by ternary signs. The bound follows. The total failure probability for this receiver and read is \(O(\ell^{-8}/r)\). On a nonexceptional group the two domination inequalities hold throughout, and both comparisons with the smaller thresholds are uniform.

The two private offset intervals together have a sum interval of length less than \(2b_0\). With probability \(1-O(T^2/J)\), no opposite public pair sums into it. Indeed, condition on both private groups and one public representative. At most three choices of the other reference group land in the forbidden interval. This observation uses the consecutive integer order.

For each candidate receiver \(x\) on either side let \(e_x\) be its expected number of exceptional reads over the network tape after fixing the groups, slots and priorities. Independence of alphabets shows that the sum of the two private group averages and the two public-slot averages of \(e_x\) has expectation \(O(\ell^{-8})\). Condition on avoiding public sums, which has probability \(1-o(1)\), and fix choices with this same bound. Keep at least half of each private group with \(e_x=O(\ell^{-8})\) by Markov's inequality, then remove every public label. Since \(T=o(b_0)\), each side retains \(\Omega(b_0)\) labels.

Averaging over the fewer than \(2b_0\) offset sums gives a sum \(t\) with at least \(3n\) disjoint complementary pairs. Use the first \(n\) as the two one-bit alternatives for non-disjointness, the left endpoints of the next \(n\) as zero-bit alternatives for Alice and the right endpoints of the final \(n\) as zero-bit alternatives for Bob. Every used private label's possible complement is private. No public pair matches. The target is \(-16L-t\bmod M\). By the tag calculation in [opposite.md, Section 2](opposite.md), its answer is exactly non-disjointness, with or without index reuse.

Use \(S=2n+2T+1\) formal slots, including the reference lists and one target. Give each \(1+c_i\) copies with independent public \(c_i\) uniform on \(\{0,\ldots,b\}\), \(b=\lfloor N/S\rfloor-1\). Fill the remaining rows with the target and designate one target copy. All labels, alternatives and references were fixed before the strings, actual tape and counts. The parties need only their own first-layer states, including their own reference receivers. They compute the target state publicly. Both candidate alternatives for each private receiver can be treated throughout.

## 2. A single message for all the reads

Take \(\xi=N^{-40a-240}\). Use the affine coordinate \(u=(y-c)/b_0\) about the group's midpoint \(c\). The following polynomial approximations on a nonexceptional group are local to a receiver. Their coefficients need never be sent.

1. Any rational function of degree at most \(k\) in numerator and denominator, with the denominator roots excluded as above, admits relative error \(\xi^2\) with degree \(O_a(k+\ell)\). This includes arbitrary constant shifts of the score and value and is exact at their zeros. Indeed, for denominator \(Q\) the reciprocal \(Q(c)/Q(c+b_0u)\) is a product of at most \(k\) factors \((1-u/\alpha)^{-1}\), \(|\alpha|>4\). Its absolute value is at most \(2^k\) on \(|u|\le2\) and at least \((4/5)^k\) on \(|u|\le1\). The Taylor tail bound from Cauchy's formula gives the claimed relative accuracy. Multiply by the exact shifted numerator divided by \(Q(c)\).
2. Unless \(v-v_z\) vanishes identically, \(\log|v_y-v_z|-\log|v_{y_*}-v_z|\) for any fixed group label \(y_*\) has magnitude \(O(k)\) and an additive \(\xi^2\) approximation of degree \(O_a(k+\ell)\). Use the real parts of the power series for \(\log(1-u/\alpha)\) at the numerator and denominator roots, with the same subtraction at \(y_*\). Arbitrarily small nonzero differences are allowed.

Let \(D_0=\lceil c_a(k+\ell)\ell\rceil\) with \(c_a\) sufficiently large. On each side name a maximum-volume column basis of the occupied **private** vectors \((1,u,\ldots,u^{D_0})\) by their labels. Use their actual span, choosing any maximal independent row subset first. Every occupied column has all coefficients of magnitude at most one in this basis by the determinant exchange identity. Send the coordinates of the multiplicity-weighted sum in this basis rounded to absolute error \(\xi\). Each coordinate has magnitude at most \(N\). This costs \(O_a((k+\ell)\ell^2)\) bits per party, **once for the entire layer**, even if all the scores, values and rational representations differ.

For any polynomial \(P_0\) of degree at most \(D_0\), the linear evaluation of this message approximates \(\sum_{\rm private}m_y P_0(y)\) with error at most \((D_0+1)\xi B_{P_0}\), where \(B_{P_0}\) is the largest absolute evaluation on the named basis. Moreover the largest evaluation on the occupied labels is at most \((D_0+1)B_{P_0}\). Consequently if \(|P_0(y)-U_y|\le\xi|U_y|\) on the group, the estimate of the true sum of \(U_y\) has the computable error radius
\[
                   4N(D_0+1)\xi B_{P_0}.                                  \tag{3}
\]
Here an error radius is an upper bound on the absolute error. In particular a zero radius is valid. Only the selected columns and the message are needed to compute (3).

## 3. Resolving a cut

Consider Alice's receiver and Bob's private contribution, for a nonexceptional read. The opposite direction is identical. We want the sign, including equality, of \(A_\theta=\sum m_y W_y(v_y-\theta)\). All public and own-side terms are evaluated exactly. Write
\[
 \rho=1-\min_{\rm occupied}W_y/\max_{\rm occupied}W_y,\qquad
 R_\theta^*=\max_{\rm occupied}W_y|v_y-\theta|.
\]
These are for analysis, and include public senders. We construct an interval of radius \(E_\theta\) around an estimate of \(A_\theta\), with
\[
                    E_\theta\le N^{-4a-14}\rho R_\theta^*.                \tag{4}
\]

**Nearby scores.** Suppose \(W_y\ge e^{-\Delta} W_z\) throughout the private group. Write \(U=s_x(y)-s_x(z)\in[-\Delta,0]\). Divide by \(W_z\) and split each term as
\[
             (v_y-\theta)+(e^U-1)(v_y-\theta).
\]
The first part sums to \(V_B-n_B\theta\), where \(n_B\) is the public number of private copies on Bob's side and \(V_B=\sum_{\rm private}m_y v_y\) is one scalar per read, shared across all Alice receivers. Section 4 explains how to use this exact scalar.

For the second part approximate \(U\) and \(v_y-\theta\) by the relative approximations of Section 2. Multiply them by a polynomial for \(h(U)=(e^U-1)/U\), \(h(0)=1\), evaluated at the approximation of \(U\). Indeed \(h(u)=\int_0^1e^{tu}\,dt\) is bounded below by \(c/(1+\Delta)\) and has bounded derivative on \([-\Delta-1,1]\). Integrating a degree-\(O_a(\ell)\) Taylor polynomial gives absolute error \(\xi^2\) there, by the exponential remainder bound. Thus the result has relative error at most \(\xi\) for all sufficiently large \(N\), including exact zeros, and degree at most \(D_0\). Apply (3) and restore the factor \(W_z\). For each occupied private label,
\[
              W_z|e^U-1|\le 2 e^\Delta \rho W_y .
\]
For \(\rho<1/2\) use \(W_z-W_y\le \rho\max W\le2\rho W_y\). Otherwise use \(W_z\le e^\Delta W_y\). The named columns are occupied, \(D_0=O_a(N\ell^2)\) by (1), and our choice of \(\xi\) absorbs these factors, giving (4).

**Distant scores.** Otherwise \(W_y<e^{-\Delta}W_z\) throughout, so \(\rho\ge1/2\) for large \(N\). Put \(R_\theta=\max(W_z|v_z-\theta|,W_s|v_s-\theta|)\le R_\theta^*\). Since \(W_s\le W_z\), we have \(D_s\le2R_\theta\). Drop \(W_y(v_z-\theta)\) at cost at most \(e^{-\Delta}R_\theta\) per copy. Drop \(W_y(v_y-v_z)\) as well if \(D_s=0\) or \(D_y<e^{-\Delta}D_s\) throughout, at cost at most \(2e^{-\Delta}R_\theta\) per copy.

In the remaining case \(D_s>0\), the sign of \(v_y-v_z\) is fixed and \(g_y=\log(D_y/D_s)\in[-\Delta,0]\). Use the identity
\[
 g_y=g_{y_*}+s_x(y)-s_x(y_*)+
             \log|v_y-v_z|-\log|v_{y_*}-v_z|.
\]
The constant is known exactly and the log difference is \(O(k)\), so the score difference is \(O(k+\Delta)\) at all labels of the group. By Section 2, \(g_y\) has a degree-\(O_a(k+\ell)\) approximation of absolute error \(O((k+\Delta+1)\xi^2)\). Exponentiate by Taylor degree \(O_a(\ell)\) on \([-\Delta-1,1]\) to absolute error \(\xi^2\). Multiplying by the known signed scale \(\pm D_s\) approximates \(W_y(v_y-v_z)\) to relative error at most \(\xi\), since \(e^{g_y}\ge e^{-\Delta}\). Apply (3). The resulting radius plus \(3Ne^{-\Delta}R_\theta\) satisfies (4), even at \(R_\theta=0\).

## 4. Local offsets and exact comparisons

The candidate receiver set consists of the public reference slots on Alice's side and both alternatives at each of her private slots. The score tests determining exceptions and which branch to use are public. For each receiver the possible cuts on the sender value range number at most \(N^a+2\). One may include the endpoints of the grid cells meeting that range. Publicly known candidate labels and the entire value table suffice to generate the list. Equality is retained, including both grid and interval boundaries.

In the nearby case Alice has the lower and upper endpoints of her estimated interval after division by \(W_z\), except for the summand \(V_B\). For a single read combine the negatives of those endpoints over the entire nearby list, and sort them privately with multiplicities. Two binary searches find the two ranks delimiting all equalities with \(V_B\). This takes \(O_a(\ell)\) comparisons per read in total. At a forced search path and a fixed transcript each side of a comparison is a real-valued function of its owner's \(n\) bits, with fixed public parameters. Define a default on an inconsistent string. Both parties can enumerate the union of both ranges and use ordered ranks with \(n+2\) bits. This step is communication complexity, with no bound on local computation. The selected private threshold need not be named to Bob. Take the same deterministic midpoint for each search step given its path. Use fresh public fingerprints for equality of binary prefixes and binary search for the first different bit. This gives exact order including ties except with probability \(N^{-c}\) at \(O_c(\ell^2)\) bits per comparison for any fixed \(c\). Apply this also to a single cut on the unapproximated signed sum, which splits additively by party. In particular the target state and each exceptional read can be computed by binary search at \(O_a(\ell^3)\) bits per scalar output. Take \(c\) large enough for a union bound over all requested comparisons.

The sorted searches give Alice all required signs for the endpoints. In the distant case she knows them directly. If the endpoints give the same ternary sign, use it. If not, resolve that cut by an individual exact comparison as above, naming the receiver, read and cut index at \(O_a(\ell)\) bits. When \(E_\theta=0\) these endpoints always agree, including at ties.

## 5. Why the repairs are inexpensive

Normalize the occupied weights by their maximum, writing \(w_i\le1\). Choose a maximizing slot 0 and put \(G=\max_i w_i|v_i-v_0|\). All slots here have positive multiplicity and can be specified without the variable counts. Then \(|f-v_0|\le NG\). If unresolved, (4) and normalized total weight at least one imply
\[
 |f-\theta|\le 2N^{-4a-14}\rho((N+1)G+|f-\theta|).
\]
If \(\rho=0\) there is no error radius, and if \(G=0\) the inequality requires \(f=\theta=v_0\), again with zero radius. Otherwise
\[
                       |f-\theta|\le \rho G N^{-2a-6}.                    \tag{5}
\]
There is at most one such cut because \(G\le N^a\epsilon\).

For clarity, the small factor \(\rho\) in (5) is essential. With the strings and tape fixed, use the five count-preserving directions at the end of [curvature.md](curvature.md). A basis of the planar differences \((w_i-w_j,w_iv_i-w_jv_j)\) chosen by maximum volume has at most two members. Of the direction between weight extremes and its sums and differences with the two basis directions, one has absolute weight slope at least \(\rho/2\) and absolute signed slope at the current mean at least \(G/8\). Each direction meets the count cube in at most \(4(b+1)^{S-1}\) progressions. On any such line with a qualifying point the first and second divided differences of the fractional-linear mean have absolute values at least \(G/(8N^2)\) and \(\rho G/(16N^3)\). Thus snapping qualifying points to the grid within (5) preserves distinctness and noncollinearity. After subtracting a grid origin their integer ordinates have range \(O(N^a)\). The integer determinant and divisor argument of [curvature.md, equations (6)–(7) and the five-direction argument](curvature.md) bounds the number per line by \(N^{o(1)}\). It applies to arbitrarily small positive \(\rho\) and \(G\), since the determinant perturbation involves their upper bounds only. The filler target contributes a constant along each progression, and the variable slot for the target is included among the directions.

The resulting exceptional fraction is \(N^{o(1)}/(b+1)\), unconditioned on any moment message. Across \(O(n+T)\) candidate receivers, repairs have expected bit cost at most \(N^{o(1)}rnS/N=o(n)\). The exceptional pairs from Section 1 cost \(O_a((n+T)\ell^{-5})=o(n)\) in expectation. The remaining first-layer cost is \(O_a((r+k)\ell^3)\). On the event of no protocol errors these bounds apply to the intended paths. Cap the variable costs at a small constant times \(n\), aborting on excess. By Markov's inequality the resulting additional failure is \(o(1)\) on each pair of strings. For a fixed transcript and coins, each party's first-layer states are functions only of that party's private string. The target state is public. Hence the ranked final comparisons still have at most \(2^n\) possible partial sums per side. The final simulation costs \(C\). Choosing \(c_0\) sufficiently large, the public-coin protocol succeeds with probability above \(3/5\) on every input and costs less than the linear randomized communication lower bound for non-disjointness, a contradiction. This proves (1).

The proof uses external grid flooring only after the full real-valued mean. In particular, it does not replace internally rounded normalized weights by exact weights. Finite tests can check the identities and edge cases but do not certify the asymptotic result.

## Boundary check on the tagged reduction

The designated target in these inputs is the largest symbol. Three layers and constant width can solve **this designated bit** on this promise with external grid rounding. First copy each row by a sharply peaked equality head and broadcast the maximum on another head. The embedding \((1,y,y^2)\) suffices for the two scores, with independent output lanes obtained by padding with zeros. For example, use \(-A(x-y)^2\) and \(Ay\) with \(A=100\ln(2N)\). The weighted mean of \(y\) differs from the selected integer by at most \(NM e^{-A}\), before flooring, so the local map can recover both labels by nearest-integer rounding with inverse-polynomial mesh at most \((2N)^{-20}\).

Each row can then form \(u=-x-\mathrm{target}\bmod M\). In the second layer read \(y,y^2\) at scores \(-A(y-u)^2\). The locally computed second moment about \(u\) has error at most \((2M+1)(2N)^{-20}\) from rounding. Before rounding it is at most \(NM^2e^{-A}\) if \(u\) is present, and at least one if absent. Use a cut at \(1/2\). A final uniform read of the resulting flags tests whether any are set. The tags ensure that a matching triple uses three distinct labels. The [finite test](piecewise.py) includes a missing key with equidistant neighbors, where using the first moment alone gives a false positive. This argument concerns only the tagged designated row.

