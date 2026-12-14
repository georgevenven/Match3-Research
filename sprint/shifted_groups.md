# Arbitrarily close values in a shared embedding

The lower bound in [sender_groups.md](sender_groups.md) assumes a minimum spacing between unequal values. Without that assumption a high-weight reference whose value is extremely close to the cut can be useless for controlling dropped terms. Here we use a second reference chosen by the size of a signed contribution. A rank argument makes the necessary approximations reusable across all receivers.

## Statement

Use the same two-layer setting, errors, \(a,r,C\), and \(M=N^4\) as [sender_groups.md](sender_groups.md). Only an upper bound of \(N^a\) on the value range in grid units is needed. There is **no lower bound on any nonzero difference** of keys, queries, values, scores, means or thresholds. Suppose a fixed sender embedding \(u(y)\in\mathbb R^d\), \(d\ge1\) fixed, is used for scores and values. For each first-layer read
\[
         s_x(y)=c_x+q_x\cdot u(y),\qquad v_y=b+w\cdot u(y).
\]
Queries, value projections and biases may be tape-dependent. The number of heads can grow. Define \(\kappa=\max(1,2d-2)\). Then (1)–(2) of [sender_groups.md](sender_groups.md) hold with \(d\) replaced by \(\kappa\). In particular,
\[
              C+r\ \ge\ N^{\min(1/2,\,4/(2\kappa+1))-o(1)}.       \tag{1}
\]
This gives a square-root bound at \(d=2\), exponent \(4/9\) at \(d=3\) (improved to \(1/2\) by [vertical.md](vertical.md)), and nearly linear \(C\) for subpolynomial \(r\) in every fixed dimension. If scores and values use different fixed feature vectors, concatenate them and count their combined dimension. At the last layer we retain exactly the general communication assumption of the cited argument.

## 1. Grouping for the additional tests

For the labelled points \(u(y)\) we need a partition as in [opposite.md, Section 1](opposite.md) with crossing fraction \(O_d(\ell J^{-1/\kappa})\), \(\ell=\log(2N)\). In addition to affine tests, allow tests of the form
\[
             \exp(q\cdot u)\,|b+w\cdot u|-a_0
\]
with arbitrary real parameters and ternary sign.

Here is the precise external geometric input. By [Wilkie's theorem on the real exponential field](https://math.berkeley.edu/~scanlon/papers/ominaoscanlon.pdf#page=11) this is a fixed definable family in an o-minimal expansion of an ordered group. Use the two predicates for each strict sign. Use [Anderson, Theorem 3.1](https://arxiv.org/pdf/2104.07769#page=8) with the two-parameter decomposition of the line and the planar exponent two of Chernikov, Galvin and Starchenko. Here the structure expands a real closed field. As detailed in [the proof of Anderson's Theorem 4.1](https://arxiv.org/pdf/2104.07769#page=10), this gives an actual distal cell decomposition of exponent \(\kappa\). This step uses the construction in the proof because the theorem statement bounds an infimum. In particular, any \(m\) parameter tuples give a cover by \(O_d(m^\kappa)\) sets on each of which every sampled predicate is constant. Each set has one of finitely many definitions using a bounded number of the sampled parameters. The proof gives the actual exponent \(2d-2\) for \(d\ge2\), and the dimension-one decomposition has exponent one.

For completeness, to apply this to a finite labelled multiset, apply the same result with point and test variables interchanged. It bounds the number of different patterns on \(L\) points by \(L^{O_d(1)}\) up to a constant. Keep one test parameter per pattern. The bounded number of parameters per cell means there are also at most \(N^{O_d(1)}\) possible cells using these representatives. For any positive weights on the tests, sample \(m=\lfloor c_d J^{1/\kappa}\rfloor\) tests proportionally to their weights. Take \(c_d\) small so the sampled cover has at most \(J\) cells. An individual cell crossed by a fraction more than \(K_d\ell/m\) in weight is missed by the sample with probability at most \(\exp(-K_d\ell)\). Here crossing means that a predicate has both truth values on that cell. A union bound over all possible cells and a sufficiently large \(K_d\) give a cover with small crossing weight on every cell, since sampled predicates are constant there. From any remaining half of the labels take \(\lfloor L/(2J)\rfloor\) in one cell. As in [opposite.md](opposite.md) double the weights of the tests varying on the extracted group and repeat \(J\) times. The logarithmic bound on each final weight proves the desired crossing fraction, including exact equality cases. This uses no general-position assumption on the labels.

## 2. A primary and a weighted reference

Use \(T=\lceil r\ell^8\rceil\), \(J=\lceil(r\ell^{10})^\kappa\rceil\). From each group fix just **one arbitrary representative**. Sample the prospective private group \(G\) and \(T\) reference groups as in [sender_groups.md](sender_groups.md). At a fixed opposite receiver \(x\), tape and read let \(W_y=\exp(s_x(y))\). From the reference representatives choose \(z\) maximizing \(W_z\) and \(s\) maximizing \(W_s|v_s-v_z|\), allowing \(s=z\) if all differences vanish. Put \(D_y=W_y|v_y-v_z|\).

The representative \(y_*\) of \(G\) has \(W_{y_*}\le W_z\) and \(D_{y_*}\le D_s\) except with probability at most \(2/(T+1)\). To see this use independent continuous tie priorities for the \(T+1\) group draws and compute both records on all draws. Deleting any draw other than the two selected indices leaves both records unchanged, including the choice of \(v_z\). Priorities can be included among the random choices of the public lists and then fixed by averaging. They are independent of the network tape.

Require also that each of the following tests is constant on \(G\):
\[
 \begin{gathered}
    W_y\ \text{compared with }W_z,\ e^{-\Delta}W_z,\qquad
    D_y\ \text{compared with }D_s,\ e^{-\Delta}D_s,\\
                         v_y\ \text{compared with }v_z ,
                 \qquad \Delta=\lceil(10a+50)\ell\rceil .
 \end{gathered}
\]
The reference representatives and their priorities, \(x\) and the tape fix these tests independently of \(G\). The first two weight tests reduce to affine tests and all the others are covered by Section 1. Thus failure of either requirement has probability \(O_d(1/(r\ell^8))\). Mark such receiver-read pairs exceptional. On the others every private symbol satisfies both dominance bounds. The two parts
\[
       W_y(v_y-\theta)=W_y(v_z-\theta)+W_y(v_y-v_z)              \tag{2}
\]
have magnitude at most \(R_\theta\) and \(2R_\theta\) respectively, where
\[
             R_\theta=\max(W_z|v_z-\theta|,W_s|v_s-\theta|).
\]
Indeed \(D_s\le 2R_\theta\) since \(W_s\le W_z\). Each part can separately be dropped for the whole group when its weight or shifted weight is below the indicated small threshold. A zero \(D_s\) forces the entire second part to be zero. Otherwise, when that part is retained and nonzero,
\[
       0< e^{-\Delta}D_s\le D_y\le D_s\quad\text{for every }y\in G. \tag{3}
\]
In particular \(v_z\) is strictly on one side of all values in the group.

## 3. Simultaneous approximation with a moving center

Fix one read, one tape, the group \(G\), and all the possible opposite receiver labels, including the public receivers. These data and both alternatives for each input bit are public. Consider the receivers satisfying (3) with \(v_z<\min_{y\in G}v_y\). Put
\[
         v_*=\min_{y\in G}v_y,\quad
         r_y=v_y-v_*,\quad \delta_x=v_*-v_z>0,\qquad
         A_y=\log r_y,\quad B_x=\log\delta_x .
\]
The symbol \(r_y\) is local to this section. Treat \(r_y=0\) separately, so \(A_y\) is only defined for positive \(r_y\). Take \(y_0\) attaining \(v_*\). Because the logarithms of \(D_y\) differ across \(G\) by at most \(\Delta\),
\[
   \left|q_x\cdot(u(y)-u(y_0))+
                 \log(1+\exp(A_y-B_x))\right|\le\Delta .
\]
Hence the matrix \((A_y-B_x)_+\), where \((a)_+=\max(0,a)\), is uniformly approximated within \(E=\Delta+\log 2\) by a matrix of rank at most \(d\). This is an absolute error independent of the scales of the values.

**Lemma.** Suppose the matrix \((A_i-B_j)_+\) admits such an approximation. With \(K=8(d+1)E\), the \(A_i\)'s partition into at most \(6d+5\) sets so that for each \(B_j\) and each set either every \(A_i\le B_j+K\) or every \(A_i\ge B_j-K\).

**Proof.** Order the two kinds of numbers together. Start with the least element, then repeatedly choose the first element of the other kind at least \(K\) to the right. If necessary skip the first element to start an alternating subsequence with a \(B\). There cannot be \(d+1\) disjoint consecutive strings
\[
                       b_1<a_1<b_2<a_2<b_3
\]
in this subsequence with successive gaps at least \(K\). For each such string form the combination of hinge columns
\[
   F(t)=\frac{b_3-b_2}{b_3-b_1}(t-b_1)_+
       +\frac{b_2-b_1}{b_3-b_1}(t-b_3)_+ -(t-b_2)_+ .
\]
It vanishes outside \([b_1,b_3]\). If \(b_3-b_2\ge b_2-b_1\), it is at least \(K/2\) at \(a_1\). Otherwise it is at least \(K/2\) at \(a_2\). The selected rows and combined columns therefore give a diagonal matrix with diagonal entries at least \(K/2\). The same operations on the approximating matrix give entrywise error at most \(2E\), so a \((d+1)\)-by-\((d+1)\) submatrix would be strictly diagonally dominant, contradicting rank at most \(d\). Taking five consecutive starting elements and skipping the next element for each string gives at most \(6d+5\) elements in the greedy sequence, counting a possible initial skip. Partition the ordered list into blocks starting with each chosen element and ending just before the next. In an \(A\)-started block all \(B\)'s therein are within \(K\) of the start. In a \(B\)-started block all \(A\)'s therein are within \(K\) of the start. A \(B\) outside the block is on one side of all its elements. This proves the lemma. \(\square\)

For each of the resulting sets of senders there are only two types of scores needed by **all** the receivers:
\[
                  s_x(y),\qquad s_x(y)+\log r_y .
\]
Indeed if \(A_y\le B_x+K\) throughout the set, \(\log(r_y+\delta_x)\) differs from \(B_x\) by between zero and \(K+\log 2\). By (3) the ordinary scores have range at most \(\Delta+K+\log 2\). If \(A_y\ge B_x-K\) throughout the set, use the same argument subtracting \(A_y\) instead of \(B_x\). The scores \(s_x(y)+\log r_y\) have that same range bound. The set with \(r_y=0\) uses the ordinary score, of range at most \(\Delta\). For \(v_z>\max_G v_y\) repeat using \(v_*=\max_G v_y\), \(r_y=v_*-v_y\), and \(\delta_x=v_z-v_*\). This gives two public partitions, each of bounded size. There is no partition for each receiver separately.

## 4. Communication and the bound

For the first part of (2), if retained, the ordinary score over all \(G\) is within \(\Delta\) of the reference score. Use the uncentered monomial basis of [sender_groups.md, Section 3](sender_groups.md). For the retained second part, for every block of either partition the sender transmits statistics for both score types, omitting the logarithmic one at \(r_y=0\). For the ordinary score these are monomials in \(u(y)\) and their products with \(v_y\). For the shifted score use monomials in \((u(y),\log r_y)\) multiplied respectively by \(1/r_y\) and \(v_y/r_y\). All features here depend on the read and the tape but not on the receiver's selected reference. Serve all receivers by the same communicated statistics.

For precision, center the chosen score type, say \(a_x(y)\), at its largest value \(a_*\) over the public block. Approximate the exponential of \(a_x(y)-a_*\) with relative error \(\xi=N^{-8a-35}\) by a Taylor polynomial \(P_l\) of degree \(O_{a,d}(\ell)\). This works since the difference lies between \(-(\Delta+K+\log 2)\) and zero. In the shifted case the public form on the named basis columns is
\[
                    e^{a_*}P_l(a_x(y)-a_*) (v_y-v_z)/r_y .
\]
It approximates the second part of (2) to relative error \(\xi\), and has absolute magnitude at most \(4R_\theta\). The ordinary formula omits \(1/r_y\) and has the same bound. Thus neither a huge reciprocal nor catastrophic cancellation in a basis entry costs bits. The protocol communicates **labels** of a maximum-volume basis of the actual features and rounded coordinates of the total in that basis. As in [opposite.md, Section 3](opposite.md), these coordinates have magnitude at most \(N\), and an error of at most \(\xi\) per coordinate gives total error at most \(N^{-4a-14}R_\theta\), including the dropped terms and first part of (2). This bound uses only a constant number of blocks and polylogarithmically many coefficients per block. No transcendental quantity is transmitted.

The argument fixing both group draws and the public lists, the matching, the small-spread branch, the exact repairs, and the non-disjointness contradiction now follow [sender_groups.md, Sections 2–3](sender_groups.md) with \(\kappa\) replacing \(d\) in the group count. The exceptional probabilities have precisely the same bound, and only one label per reference group is used. The proof never conditions the count-cube bound on which grid boundaries were unresolved. This proves (1).
