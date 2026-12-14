# Two layers with logarithmically many learned features and arbitrary score spread

[Many heads on a shared table](shared.md) gives another regime, including a polynomial lower bound on head count at fixed embedding dimension. The present argument also permits a separate key table for each head.

## 1. Result and scope

Consider Boolean Match3. There are exactly \(N\) rows, no positions, arbitrary repetitions, and modulus \(M=N^4\). Either convention about index reuse works. A designated input symbol must be answered at its row with probability at least \(2/3\) on every input. We choose the designated symbol as part of the input. All-output correctness is sufficient.

For first-layer head \(h\), write
\[
 s_h(x,y)=b_h(x)+q_h(x)\cdot k_h(y),\qquad k_h(y)\in\mathbb R^{d_h}.
\]
The queries, keys and \(m_h\) scalar values \(v_{ho}(y)\) are **fixed arbitrary lookup tables**. A sender bias costs one extra dimension. The logits can be arbitrarily large or close. Value coordinates are shared across all receivers. Put \(H=\#\{h\}\), \(r=\sum_h m_h\), with \(d_h,m_h\ge1\). Layer one takes the exact softmax mean in each coordinate and then floors on an affine grid. Grid offsets and positive meshes \(\epsilon\) may depend on the receiver, head, coordinate and public coins. For a fixed \(a\ge1\) require
\[
 \max v-\min v\le N^a\epsilon,\qquad
 v_y\ne v_z\quad\Longrightarrow\quad |v_y-v_z|\ge N^{-a}\epsilon .
\]
The extrema are over sender symbols in that coordinate. Standard fixed-point values and mesh of polynomial height suffice. No separation of a mean or value from a grid cut is required. A variant in Section 7 drops the second inequality.

Allow arbitrary subsequent local maps, head mixing after quantization, and an unrestricted final layer of one-target public-coin two-party simulation cost \(C\ge1\) with error at most \(1/100\). Exact positive normalized reads with monotone \(p_2\)-bit quantization and arbitrary final decoding cost \(C=O(1+H_2m_2p_2\log^2(2N))\). For internally rounded layer two with \(p_2\)-bit exponential and product ticks one may instead take \(O(1+H_2(m_2+1)(p_2+\log(2N)))\). Randomness after the fixed first-layer tables is allowed. See Section 6 for a variant with randomized tables.

For head \(h\) let \(b'_h\le m_h\) be any bound on the base-two logarithm of the number of patterns
\(\big([v_{ho}(y)=v_{ho}(z)]\big)_{o=1}^{m_h}\)
as \(y\) varies, for each fixed \(z\). Define
\[
 \begin{split}
 P&=\sum_h(8d_h+1+b'_h),\\
 \Delta&=(6a+24)\ln(2N),\quad D=\lceil4\Delta\rceil,\qquad
 R_h=\binom{d_h+D}{d_h},\\
 F&=C+r(H+1)+\sum_h m_h R_h .
 \end{split}
\]

**Theorem.** For every fixed \(\eta>0\), the two inequalities
\[
                       rF\le N^{1-\eta},\qquad
                       2^{2P}F\le N^{4-\eta}                         \tag{1}
\]
are incompatible for all sufficiently large \(N\). All constants are uniform in the dimensions and number of heads. In particular, if \(d_h,m_h\le m\) then
\[
 \boxed{\quad Hm\le\frac{\log_2 N}{2\log_2(256(a+4))}
                  \quad\Longrightarrow\quad C\ge N^{1-o(1)}.\quad}     \tag{2}
\]
Indeed, put \(g=\log_2(256(a+4))>10\). Then \(P\le10Hm\le(5/g)\log_2 N\), \(D\le32(a+4)\log_2 N\) for large \(N\), and
\[
 \log_2 R_h
 \le d_h\log_2(e(1+D/d_h))
 \le \frac{\log_2 N}{2g}\log_2(256(a+4)g)
 <0.67\log_2 N .
\]
Here the middle expression increases with \(d_h\). If \(C\le N^{1-\delta}\) for fixed \(\delta>0\), both tests in (1) hold for small enough fixed \(\eta\), a contradiction.

For a fixed number of heads this reaches a positive constant times \(\log N\) in dimension with arbitrary learned embeddings, unbounded spread and completely unrestricted layer-two decisions. It also permits a much larger second layer than the first. With a single common width \(m\) across the two layers, (2) rules out a range of logarithmic widths. It **does not imply** \(mH\ge N^{0.01}\) for arbitrary widths. It makes no assertion for a first layer that floors individual normalized probabilities.

The geometric point is to select private alphabets in sequence, keeping earlier certificates intact under restriction. For a given head two public labels suffice for **all** of its value coordinates. This avoids a factor of \(\log\log N\) in the dimension budget that would arise from using a polynomial-in-dimension partition base.

## 2. Two finite consequences of Yao–Yao

Let \(Y\) be a finite multiset of labelled points of \(\mathbb R^d\) and \(X\) a finite list of affine functionals \(l_x\). Keep coincident points as separate labels. Write \(g_d=2^d\).

* **Domination.** There are \(X'\subseteq X,\ Y'\subseteq Y\) and a label \(z\in Y\) such that
\[
       |X'|\ge |X|/g_d^2,\quad |Y'|\ge |Y|/g_d,\quad
       l_x(y)\le l_x(z)\quad(x\in X',\,y\in Y').
\]
* **One threshold.** Given a threshold \(c_x\) for each \(x\), there are \(X',Y'\) with \(|X'|\ge |X|/(2g_d)\), \(|Y'|\ge |Y|/g_d\) such that either \(l_x(y)\le c_x\) throughout the rectangle or \(l_x(y)\ge c_x\) throughout it. Equality is harmless in both uses below.

**Proof.** Give each labelled point mass \(1/|Y|\) with a smooth density supported inside a closed ball of sufficiently small radius. Choose the radius so strict pair orders and strict separations from the indicated thresholds survive for the entire balls. This is possible because the lists are finite, even with ties. By [Lehec, Theorem 3 and Proposition 4](https://arxiv.org/pdf/1011.2123#page=2), there are \(g_d\) equal-mass regions with a common center \(p\) such that each closed halfspace containing \(p\) contains a region. One may mix the smoothed probability measure with a Gaussian of mass \(\nu<1/(g_d|Y|)\), scaling the original measure by \(1-\nu\), to have positive density everywhere. A region meeting balls from \(k\) labels has mass at most \(k/|Y|+\nu\). Thus \(k>|Y|/g_d-1/g_d\), and integrality gives at least \(|Y|/g_d\) labels. For each \(x\) choose a region on each weak side of \(l_x(p)\). Pigeonhole the ordered pair of regions. On the selected rows, every label meeting the lower region scores at most every label meeting the upper one, since a strict reverse order would persist on the balls. Choose any upper label. For the second assertion choose the side of \(c_x\) containing \(p\) and pigeonhole the side and region. A constant functional causes no difficulty. This proves both claims without any assumption of general position. \(\square\)

## 3. Two references for all coordinates of a head

Start with the two offset alphabets \(4L+[0,L)\) and \(12L+[0,L)\) where \(L=\lfloor N^4/100\rfloor\), restricted to integers. Apply the following operation to current receivers \(X\) in one alphabet and current senders \(Y\) in the other. All sets are fixed before the private bits and multiplicities.

1. Apply domination with \(l_x(y)=s_h(x,y)\) to obtain a public reference \(z_0\) above every remaining sender.
2. Restrict the remaining senders to a most frequent equality pattern relative to \(z_0\). This costs a factor at most \(2^{b'_h}\). Apply domination again on that rectangle to obtain \(z_1\) from this pattern. Then for every remaining pair,
\[
               s_h(x,z_0)\ge s_h(x,z_1)\ge s_h(x,y).
\]
For every value coordinate either \(v_y=v_{z_1}=v_{z_0}\) for all private \(y\), or \(v_{z_1}\ne v_{z_0}\). This is why choosing the second reference **after** the pattern restriction matters.
3. Apply the one-threshold lemma with \(c_x=s_h(x,z_1)-\Delta\). On the retained rectangle all scores lie in the window \([s_h(x,z_1)-\Delta,s_h(x,z_1)]\), or all lie at or below its lower endpoint. Call these the near and far cases.

The loss in receiver cardinality is at most \(2^{5d_h+1}\), and in sender cardinality at most \(2^{3d_h+b'_h}\). Perform this for every head in **both** directions, one operation at a time, always keeping the references in a separate public list. Every established property is hereditary on the remaining private sets. No property is required for references as receivers. Each side retains at least \(L2^{-P}\) labels before removing the at most \(2H\) public labels on it.

For a receiver \(x\) write \(W_y=\exp s_h(x,y)\). For any real cut \(\theta\) put
\(A_\theta=\max_{j=0,1}W_{z_j}|v_{z_j}-\theta|\).
In every coordinate the two references give
\[
              W_{z_1}|v_y-\theta|\le 4N^{2a} A_\theta.              \tag{3}
\]
Indeed either all three values coincide, or one reference has distance at least \(N^{-a}\epsilon/2\) from the cut. The value range and \(W_{z_0}\ge W_{z_1}\) give (3). This is a comparison at the **actual cut**, valid even when \(A_\theta=0\).

## 4. The input and the protocol

Suppose (1) holds and choose \(n=\lceil F\log^8(2N)\rceil\). Then \(rn/N=o(1)\) with a fixed power saving. Also \(2^{2P}n=o(N^4)\). In particular \(H=O(\log N)\). Remove the public labels from the private sets. Among their offset sums exclude all sums of two opposite public references, at most \(4H^2\) sums. This removes a negligible fraction of pairs, since each excluded sum removes at most the smaller side and each side has size \(\Omega(L2^{-P})\gg H^2\). Averaging over fewer than \(2L\) sums gives a sum \(t\) attained by at least \(3n\) private pairs.

These pairs form a matching. Use the first \(n\) as the one-bit alternatives, the left endpoints of the next \(n\) and the right endpoints of the last \(n\) as the respective zero-bit alternatives. Use the target \(-16L-t\) modulo \(N^4\). The tag sums show that a hit at this target needs one symbol from each alphabet with offset sum \(t\). A private endpoint's unique possible partner is private, and a public-public hit was excluded. A target used twice cannot match, nor can three targets. Thus the answer is precisely non-disjointness of the parties' \(n\)-bit strings, for both index rules.

Make one slot for each actual private symbol, each public reference and the target. Repeated references can use separate slots. With \(S=2n+4H+1\), take independent public counts uniform on \(\{1,\ldots,\lfloor N/S\rfloor\}\) at these slots and fill with copies of the target. Include a variable slot for the target even though it is also the filler. There are \(N\) rows, and at most \(4n\) candidate private receivers including absent alternatives.

For each public receiver, including each reference and the target, compute all first-layer results publicly by comparisons of signed subtotals. With a grid index range \(O(1+N^a)\) this costs \(O_a(r(H+1)\log^3(2N))\) bits. A comparison of arbitrary finite real subtotals is performed by ranking both lists together and binary searching the first different bit with fresh prefix fingerprints. The lists have at most \(2^n\) entries apiece. Logarithmically many prefix tests with logarithmic fingerprints suffice, including for equality. Use inverse polynomial error small enough for all comparisons combined.

For the private receivers, Alice needs answers only at her candidate rows and Bob only at his. We describe what Bob sends to Alice for one head coordinate. His private count \(n_B\), including multiplicities, is public. All reference contributions are evaluated exactly and counted once per formal slot.

**Far case.** Drop Bob's private terms in the signed numerator \(\sum m_y W_y(v_y-\theta)\), using radius \(4N^{2a+1}e^{-\Delta}A_\theta\) by (3).

**Near case.** Divide by the positive \(W_{z_1}\) and put \(u_y=s_h(x,y)-s_h(x,z_1)\). Split the unknown part as
\[
     V_B-n_B\theta+\sum_{y\ {\rm private}}m_y(e^{u_y}-1)(v_y-\theta),
     \qquad V_B=\sum_{y\ {\rm private}}m_yv_y.
\]
Approximate \(e^u-1\) by \(P_D(u)=\sum_{j=1}^D u^j/j!\). On \([-\Delta,0]\) the relative error is at most \(\xi=N^{-6a-24}\) for large \(N\), with exactness at zero. Indeed for \(x=-u>0\) the error is at most \(x^{D+1}/(D+1)!\) and \(1-e^{-x}\ge x/(1+x)\), so the relative error is at most \((1+\Delta)(e\Delta/(D+1))^D\).

Use the \(2R_h\) features consisting of monomials through degree \(D\) of \(k_h(y)-k_h(z_1)\), with multipliers \(1,v_y\). Name a maximum-volume basis of occupied private feature columns, on an independent row minor. Send the coordinates of the count-weighted column sum in this basis to absolute error \(\xi\). Every original column has coefficients at most one in magnitude by determinant exchange, so the sum coefficients have magnitude at most \(N\). The cost per value coordinate is \(O_a(R_h\log(2N))\) bits, as a label takes only \(O(\log N)\) bits. The basis is the same for all receivers and cuts. A zero-dimensional span needs no message.

Let \(B_\theta\) be the maximum of \(|P_D(u_y)(v_y-\theta)|\) on the named columns and \(b\le 2R_h\) the actual basis size. Use radius \(4Nb\xi B_\theta\) in divided units. The maximum polynomial evaluation on any occupied column is at most \(bB_\theta\). Relative approximation hence bounds the sum of Taylor errors by \(2Nb\xi B_\theta\), and coefficient rounding costs at most \(b\xi B_\theta\).

The only exact unknown remaining is the *same* \(V_B\) for the entire coordinate. Alice sorts all her polynomially many private endpoints for it, one lower and upper endpoint per candidate and grid cut, including her own and public terms. Use every one of the \(2n\) candidate private receivers on this side, and pad to a public list length. Find the first endpoint at least \(V_B\) and the first strictly greater than \(V_B\) by two binary searches using the same ranked comparisons. This treats equal endpoints and repeated cuts exactly. Bob's list of possible values and Alice's list of possible endpoints at any fixed transcript each have size at most \(2^n\), by assigning defaults on impossible paths. This takes \(O_a(\log^3(2N))\) bits. It avoids any precision assumption on the real subtotals.

## 5. Exact boundary cases and conclusion

Use these quantities for analysis at a fixed candidate and coordinate:
\[
 W_*=\max_{\rm occupied}W_y,\qquad \rho=1-\min_{\rm occupied} W_y/W_*,
 \qquad R_\theta^*=\max_{\rm occupied} W_y|v_y-\theta|.
\]
In either case our computable radius in original units satisfies
\[
                      E_\theta\le N^{-4a-14}\rho R_\theta^*.        \tag{4}
\]
In the far case \(\rho\ge1-e^{-\Delta}\) and \(A_\theta\le R_\theta^*\). In the near case
\(1-e^{u_y}\le2\rho\) for occupied senders. For \(\rho\ge1/2\) this is immediate, and otherwise \(W_{z_1}\ge W_*/2\). Thus \(W_{z_1}B_\theta\le16\rho N^{2a} A_\theta\) by (3). Since the actual basis has \(b\le N\), the claimed estimate follows. If \(\rho=0\) or \(R_\theta^*=0\) the radius vanishes.

Resolve any cut whose interval decides its comparison, including equality in the floor convention. At a remaining cut the true signed numerator has magnitude at most \(2E_\theta\). The count-cube argument in [piecewise.md, Sections 3–5](../piecewise.md) and [curvature.md, final section](../curvature.md) now applies verbatim. Here are the details of the reduction. With \(w_i=W_i/W_*\), pick an occupied maximum-weight label \(0\), let \(G=\max_i w_i|v_i-v_0|\) and write \(f\) for the actual mean. Then
\(R_\theta^*/W_*\le G+|v_0-\theta|\le(N+1)G+|f-\theta|\).
The normalized denominator is at least one, so (4) implies
\[
                      |f-\theta|\le \rho G N^{-2a-6}.
\]
If \(G=0\), all values coincide, and uncertainty forces \(R_\theta^*=0\), already settled. Otherwise there is at most one such grid cut per candidate and coordinate.

For fixed strings, first-layer tables and coins, the occupied slots are fixed before drawing counts. The five count-preserving directions in [curvature.md](../curvature.md) give, on a line containing a qualifying point, first and second divided differences of the mean of magnitude at least \(G/(8N^2)\) and \(\rho G/(16N^3)\). Thus snapping to the grid within the displayed tolerance preserves distinctness and noncollinearity. The four-row determinant and integer divisor count there bound the number of hits per line by \(N^{o(1)}\), uniformly. The fraction of unresolved counts is at most \(N^{o(1)}S/N\). Public labels may be repeated and the target filler is constant along those lines. No bound is conditioned on any transmitted message.

Name unresolved candidates and cuts and compare exact subtotals to repair them. The expected communication is at most \(N^{o(1)}rnS/N=o(n)\). The moment transmissions, exact searches and public receivers cost \(O_a(F\log^3(2N))=o(n)\). Cap the total on every path below a sufficiently small fixed fraction of the linear randomized communication lower bound for non-disjointness. Union-bound the ranked comparison errors along the capped path, which has at most \(O(n)\) tests. Apply Markov's inequality to the size of the ideal unresolved set on the path with correct comparisons. Together these give failure probability less than \(1/25\) for large \(N\). On the successful path both parties have all their own active first-layer records and the public records. Spend \(C\) bits for the target in layer two, also \(o(n)\). This contradicts the linear communication lower bound with success above \(3/5\) on every input. The same protocol covers a fixed deterministic solver.

## 6. Finite random choices of tables

Suppose a fixed list of possible first-layer table systems has probability at least \(9/10\), before the input. Perform Section 3 for each member in both directions, retaining every reference, and let \(P\) be the **sum** of their losses. Count all reference heads in the public-list term \(r(H+1)\) in \(F\) and in \(S\), taking other per-run costs at their maxima. For polynomially many coordinates the same proof works when (1) holds. Conditioning the network tape on list membership gives error at most \(10/27\) per input. The simulation error can be made less than \(1/50\) including the last step, leaving success above \(3/5\). The argument requires a hard input independent of the subsequently sampled tape.

## 7. Removing the lower bound on value spacing

This alternative has a different dimensional cost. Keep the upper range bound and fixed tables. Apply the first domination step for \(z_0\) and the one-threshold test on the weights relative to \(z_0\). For a coordinate let \(g_y=v_y-v_{z_0}\). Restrict the current sender set to the larger of \(g_y=0\) and \(g_y\ne0\). In the latter case apply domination and one threshold to
\[
                s_h(x,y)+\log|g_y|
\]
in dimension \(d_h+1\), with public reference \(z_{1,o}\) from this nonzero group. Do this in sequence for all coordinates. The two parts of the signed private sum are now
\[
     (v_{z_0}-\theta)\sum m_y W_y
                  +\sum m_y W_y g_y .
\]
The first part uses the ordinary weight reference and the second the lifted reference. The second part is identically zero on a zero group. The lifted reference satisfies
\(W_{z_{1,o}}|g_{z_{1,o}}|\le 2R_\theta^*\)
since \(W_{z_{1,o}}\le W_{z_0}\). Both normalized scales are thus controlled. One must also preserve the factor \(\rho\) in (4) when score differences almost vanish. The following details do that without ever Taylor expanding a log-value difference as though it were a logit.

If the ordinary score group is near \(z_0\), use Section 4 with \(z_0\) in place of \(z_1\). On actual named basis columns use \(W_{z_0}|v_y-\theta|\le e^\Delta R_\theta^*\) in place of (3). Increase the Taylor degree and decrease the rounding step as below. If the ordinary group is far then \(\rho\ge1-e^{-\Delta}\). Drop the first part with radius \(Ne^{-\Delta}W_{z_0}|v_{z_0}-\theta|\). Drop a far second part with radius \(Ne^{-\Delta}W_{z_{1,o}}|g_{z_{1,o}}|\). For a near lifted group apply the ordinary Taylor polynomial for \(e^u\) on \([-\Delta,0]\), multiplying by \(\operatorname{sign}g_y\) and the known \(W_{z_{1,o}}|g_{z_{1,o}}|\). Use the same maximum-volume transmission with the lifted keys and sign multipliers. The Taylor error plus the coefficient rounding error is at most \(4N^2\xi' W_{z_{1,o}}|g_{z_{1,o}}|\) for \(\xi'=N^{-12a-50}\). Thus (4) follows, including ordinary near groups with their extra \(e^\Delta\) factor, on taking \(D'=\lceil8\Delta\rceil\) throughout and using \(\xi'\). For the ordinary near bound a computable radius is still based on the named columns, so \(R_\theta^*\) need not be known.

In (1) replace the head's loss \(8d_h+1+b'_h\) by
\[
              5d_h+1+m_h(5(d_h+1)+2)
\]
and use \(R_h=\binom{d_h+1+D'}{d_h+1}\). Indeed each domination plus threshold costs \(5d+1\) in the combined receiver and sender exponents, and a zero/nonzero split costs at most one. At most \(1+m_h\) references per head per direction are needed, so replace \(r(H+1)\) by \(r(H+r+1)\). Here use \(S=2n+2(H+r)+1\) formal slots, padding unused references with the target, and exclude at most \((H+r)^2\) opposite-reference sums. This is useful for a bounded number of value coordinates per head even in logarithmic dimension.


## 8. Verification and two optional sharpenings

[TwoReferences.lean](TwoReferences.lean) proves the finite selection once a family of ordered regions is given. The declarations “reciprocal”, “log_cost” and “all_heads” combine the two directions, count value patterns and iterate the losses. Here the types of labels can be the two original finite alphabets, so the witnesses stay in those alphabets. The analytic partition theorem, rounding protocol and communication lower bound are mathematical arguments. [Finite checks](logarithmic.py) include tiny-spread and exact-cut cases.

The [independent review](../AB/LogReview/REPORT.md) gives two small savings. One can pigeonhole just the region in the threshold step, letting each receiver keep its own publicly determined choice of side. Send the already budgeted near-case description even for mixed groups. This permits \(8d_h+b'_h\) in \(P\). Also \(P\ge8H\) and (1) force \(H\le\frac14\log_2 N\), while \(R_h\ge D+1>H+1\). Thus the public-record cost is absorbed by \(\sum m_h R_h\) up to a factor of two. The main statement and Lean counting lemma above use the more conservative bounds.
