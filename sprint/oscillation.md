# Few shared thresholds at arbitrary depth

Here is a sharper result for scalar scores when a coordinate has few distinct cuts across its receivers. It uses a zero-count estimate under random multiplicities. It does not use a precision margin or any of the determinant bounds from [scalar_depth.md](scalar_depth.md).

## Statement

Use the same position-free network conventions, arbitrary receiver and sender maps, arbitrary local retention, and a worst-input marginal success requirement of \(2/3\) for Boolean Match3 mod \(N^4\). Each layer has at most \(r\) scalar reads. A read has scores \(q k_j + b_j\), up to a receiver-only shift. Write \(w_j=\exp b_j>0\). The returned symbol is determined by comparisons of the exact mean with at most \(K\) shared real cuts. The rule may vary per receiver, and equality may be handled separately. It suffices that the union of needed cuts at all actual receivers of a read has size at most \(K\), and that any such cut can be named from a receiver label and a local list of length at most \(N^a\), increasing the fixed exponent if needed. The bounds below apply on every valid input and tape. Assume \(r,K\ge1\) and fix a constant \(a\ge1\).

* The positive magnitudes of the query scalars occupy at most \(L\) public dyadic intervals \([Q,2Q]\), allowing either sign and a separate zero case. We may take half-open intervals or assign shared endpoints to the first interval. No separation of nearby queries is needed.
* Distinct sender keys have minimum gap at least \(N^{-a}\) times the full range on the actual senders. This is vacuous when all keys coincide.
* For each cut \(\theta\), the nonzero magnitudes \(|w_j(v_j-\theta)|\) have ratio of largest to smallest at most \(N^a\). There is no bound on \(e^{q k_j}\).

In particular common fixed-point operands of polynomial magnitude and inverse-polynomial spacing, and sender biases of logarithmic spread, work with \(L=O(\log N)\). The conclusion for fixed depth \(D\) is
\[
                    \big(rK(L+1)\log^2(2N)\big)^D
                           \ \ge\ \Omega_{a,D}(N).                 \tag{1}
\]
For a bounded number of cuts and logarithmically many dyadic intervals this gives \(r=\widetilde\Omega_{a,D}(N^{1/D})\). With separate per-layer resources, the analogous product replaces the power. One can also handle \(J\) public directions as in [scalar_depth.md](scalar_depth.md) by replacing \(r\) by \(rJ\). For a full polynomial-size output grid the dependence on \(K\) can be too expensive. The other proof deals with that situation.

## A root test with a triangular system

Fix the actual symbols and a candidate table of preceding states. Let the ordinary symbols have independent uniform multiplicities \(m_i\) in \(\{1,2\}\). There can be one more filler symbol of positive multiplicity chosen to make the total length \(N\). We will expose the ordinary counts before using the length constraint to bound the possible filler counts.

Fix a cut \(\theta\), one sign of query and one interval \([Q,2Q]\) with \(Q>0\). Reflect all keys for negative queries. To compare the mean with the cut one needs the sign of
\[
                      \sum_i m_i w_i(v_i-\theta)e^{t k_i},
                       \qquad t=|q| .
\]
Drop zero individual coefficients and scale all remaining coefficients by the largest magnitude, writing \(a_i\) for the result. Then \(N^{-a}\le |a_i|\le1\) at every retained symbol. If the key range \(R\) is positive, translate the keys by their minimum and divide by \(R\), multiplying the endpoints and the variable \(t\) by \(R\). This preserves the signs. We continue to denote the positive lower endpoint by \(Q\). The distinct retained key levels \(x_1>\dots>x_u\) now lie in \([0,1]\) with gaps at least \(N^{-a}\). The case of zero range is a constant sign. Put \(A_j=\sum_{i:\,k_i\ {\rm at\ level}\ j}m_i a_i\), retaining levels even when this sum cancels. Write
\[
   F_j(t)=\sum_{l\ge j} A_l
             \left(\prod_{p<j}(x_l-x_p)\right)e^{(x_l-x_j)t}.
\]
In particular \(F_1\) has the desired sign and \(F_{j+1}(t)=e^{(x_j-x_{j+1})t} F'_j(t)\). Thus by Rolle's theorem \(z\) distinct zeros of \(F_1\) in the interval give at least \(z-j+1\) zeros of \(F_j\). This remains true for an identically zero function, in the sense of choosing any desired finite number of nodes. A nonzero sum with \(u\) levels has at most \(u-1\) distinct zeros, by the same induction ending at its last nonzero level.

Take an integer \(h\ge1\) and let \(z=\lceil (a+6) h\log_2(2N)\rceil\). If \(u<h\), a nonzero function already satisfies the required count. When \(u\ge h\) and there are at least \(z\) zeros, each \(1\le j\le h\) must satisfy
\[
              |F_j(3Q/2)|\le N\,2^{-(z-j+1)}.                     \tag{2}
\]
Indeed for \(d=z-j+1\), the \(d\)-th derivative has absolute value at most \(N d! Q^{-d}\) on the interval. The coefficient products have magnitude at most one, the counts sum to \(N\), and \(u_0^d e^{-u_0}\le d!\) for \(u_0\ge0\). Interpolating at \(d\) distinct zeros gives (2) because each distance to the midpoint is at most \(Q/2\). Equivalently, subtract a multiple of the nodal polynomial chosen to vanish at the midpoint as well and apply Rolle \(d\) times. If the midpoint is already a zero, the estimate is immediate.

Pick one ordinary symbol of nonzero coefficient at each of the first \(h\) levels, skipping a level only if it contains the filler alone among retained symbols. This gives at least \(h-1\) distinct symbols. Fix all unselected ordinary counts. The sum of the selected counts has at most \(h+1\) possible values. Thus the filler has at most \(h+1\) possible counts. Take each proposed filler count in turn. Process the selected levels in descending index order. In (2) for \(j\), all terms at \(l>j\) have already been fixed, and terms at \(l<j\) are absent. The selected count has coefficient of magnitude at least \(N^{-aj}\). The permitted interval has length \(2N\,2^{-(z-j+1)}<N^{-aj}\), so at most one integer works. This gives
\[
    \Pr[\text{a nonzero sign function has at least } z
                \text{ distinct zeros on this interval}]
                             \le (h+1)\,2^{-(h-1)} .                 \tag{3}
\]
The bound takes a union over possible filler counts while the selected counts are still independent. An identically zero function is easy to describe, irrespective of its probability.

## From roots to the table of states

Use the one-bit labels \(A_i,B_i,T_i,F\) in Section 3 of [scalar_depth.md](scalar_depth.md), now taking \(n=\lfloor N/8\rfloor\). For large \(N\) all ordinary multiplicities in \(\{1,2\}\) leave at least one filler. The tags and offsets still work since the largest lower-order terms are of order \(n^2\) and the tag scale is \(4N^2\).

As before, suppose the candidate family of earlier tables has size at most \(2^s\), each table assigning states to every candidate label, with arbitrary defaults for unused labels. Hold \(X\) and the network tape fixed. For each such table separately the actual labels and all the numerical lists are fixed, so (3) can be used on the original product of counts. Ignore impossible tables and take the union over \(2^s\) tables, \(r\) reads, at most \(K\) actual cuts, two signs and \(L\) intervals. Assuming \(rK(L+1)\le N\) and taking \(h=\lceil s+10\log_2(2N)\rceil\) bounds failure by \(N^{-3}\) for large \(N\). If \(s>N\), a direct description of all bits and counts already suffices within the next budget, or the claimed bound already holds. If \(h>u\) no estimate is needed for that list of levels.

For each read send the list of actual cut identities via representative receiver labels and indices, without encoding the set of actual symbols. For every cut and query sign, sort the possible receiver labels by their candidate query magnitude in each interval. A continuous real function with fewer than \(z\) distinct zeros has at most \(2z+1\) runs of ternary signs on such a list. Roots at query values count as their own runs, allowing ties. One run suffices for an identically zero function, and uniform queries need only one sign. To cover inactive labels one may simply extend each run over the intervening inactive slots. Run endpoints and signs therefore cost \(O(z\log(2N))\) bits per interval. The table of preceding states and these descriptions determine all new states at the actual labels. Reserve a fixed budget, including flag bits and default states.

With \(\ell=\log_2(2N)\), the new description length satisfies
\[
           s_{d+1}\le C_a r K(L+1)\ell^2(s_d+\ell),\quad s_0=0.
\]
In particular the displayed recurrence gives \(s_D\le \ell(C'_a rK(L+1)\ell^2)^D\). We can absorb the leading \(\ell\) by bounding the total description length in expectation at the first layer.

For that layer there is just one input table. For each list, the expected number of runs is \(O_a(\ell)\), uniformly in \(X\) and the tape. Indeed, sum (3) for \(h=1,2,\ldots\) using \(\sum_h(h+1)2^{-(h-1)}<\infty\) and increments of \(O_a(\ell)\) in the permitted zero count. Identically zero functions have one run. Thus the expected number of bits used by a length-prefixed list of runs over all the reads, signs, intervals and cuts is \(O_a(rK(L+1)\ell^2)\). Pad to a fixed bound of 100 times an upper estimate for this expectation, allowing failure on overflow. Markov's inequality makes this extra failure probability at most \(1/100\). Hence \(s_1=O_a(rK(L+1)\ell^2)\), and in later steps we can use budgets satisfying \(s_d\ge\ell\) for \(d\ge1\). The recurrence then gives \(s_D\le(C''_a rK(L+1)\ell^2)^D\).

The final step is the same Hamming-ball argument as in [scalar_depth.md](scalar_depth.md). A description for the final table predicts all \(n\) public target answers. With marginal error at most \(1/3\) it must produce at most \(5n/12\) errors with probability at least \(1/5\). Each description covers at most a fraction \(e^{-n/72}\) of possible bit strings at that distance, and the total failure probability for the counts is at most \(1/100+D N^{-3}\). Hence \(s_D=\Omega(n)\).
