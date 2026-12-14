# Interactive simulation of dense, externally rounded attention

A short summary of all the answers of a layer is useful, but guessing such a summary can lose a factor in a lower bound. Here the parties can **compute** the answers interactively. The key is to use the rank of the exact comparison matrix only on the demands left unresolved by a common polynomial approximation.

## Statement

Use the models of [vector_depth.md](vector_depth.md) and [rational_depth.md](rational_depth.md) for the first \(D-1\) layers. Require the nonzero value-cut gap for every rational cut of the permitted height, including those of hypothetical receivers. This holds for rational values of polynomial height, after adjusting the gap exponent. We allow separate fixed constants for the height, magnitude and separation bounds. The last layer may be arbitrary provided the one-target simulation after a partition of its source states costs at most \(C\ge1\) bits at error at most \(1/100\), given a public target state. For monotone per-coordinate external rounding into \(p\) bits with \(H\) heads and \(m\) value coordinates, \(C=O(1+Hmp\log^2(2N))\) suffices even with exact internal reals, by [the comparison simulation](repeated.md). The two sides have a fixed public universe of at most \(2^{O(N)}\) private strings each. Bounded-tick internal rounding in the **last** layer can also be handled by sending partial sums as in [direct-product.md](direct-product.md).

With correctness probability at least \(2/3\) at a designated row on every input, put \(\ell=\log(2N)\). At fixed depth \(D\ge2\), each of the following is necessary under its respective assumptions.

1. For a fixed dot-product dimension \(d\) and first \(D-1\) layers of score spread at most \(B\),
\[
               C+[r(1+B)\ell]^{O_{a,d,D}(1)}\ \ge\ \Omega(N).
\]
At \(D=2\) the sharper bound is
\[
                 C+r[(1+B)\ell]^{O_{a,d}(1)}\ \ge\ \Omega(N).     \tag{1}
\]
2. For scalar scores with the rational operand bounds of [rational_depth.md](rational_depth.md) and **no further spread restriction**,
\[
                  C+r^{\,2^{D-1}-1}\ell^{O_{a,D}(1)}
                              \ \ge\ \Omega(N).                   \tag{2}
\]
In particular at \(D=2\) both results give a near-linear lower bound for \(mpHD\) when the prefix spread is polylogarithmic in case 1 or arbitrary in case 2, even with a general multidimensional last layer. The cost of that layer refers to the last row computation alone. No simultaneous correctness or direct product theorem is needed.

These bounds use position-free attention, \(N\) rows, modulus \(N^4\), arbitrary repeated symbols and either index convention. They allow input-independent randomness preserving the equality of identical rows. The vector result needs control of the spread even for two score coordinates. For example the scores \(2qk-k^2\) concentrate on an exact key if one exists, and scaled integer gaps make this a lookup on the tagged inputs below. The scalar result uses the extra structure of scores with just one product.

## 1. The private strings and linear signs

Use the one-target construction in [curvature.md](curvature.md) on \(n=\lfloor N/8\rfloor\) bits on each side, for \(N\ge16\). This lower cutoff matters for the tags. At \(N=8\) the pair of tag-10 symbols together with the target can wrap around the modulus. With \(K=4N^2\), each Alice slot \(i\in[0,n)\) is \(K+i\) or \(7K+i\), according as \(X_i=1\) or zero. Each Bob slot \(j\) is \(3K+n-1-j\) or \(10K+n-1-j\) according as \(Y_j=1\) or zero. There is a public target \(-4K-n+1\), and the filler has symbol \(16K\), all modulo \(N^4\). The only zero tags at the target are \(1,3,-4\) and the remaining offset is \(i-j\), so the answer is non-disjointness. Each of the \(2n+1\) ordinary slots has an independent uniform public count of one or two, and the remaining rows are copies of the filler. Put a target copy at the designated row. Duplicate labels give identical states, so each side needs one state per possible symbol. The ordinary counts and the filler count are known to both parties.

At a prefix layer suppose both parties know the previous table on all candidate labels, with defaults allowed at inactive alternatives. They know the maps and the tape, and each knows its own active symbols. For any prescribed list of \(Q\) linear signs in \(t\) statistics which split additively between the parties, including a public constant if needed, they can learn **all** the ternary signs with bounded error in \(t\,\ell^{O(1)}\) bits if \(t,Q\le N^{O(1)}\). This is the randomized point-location result of [Hopkins, Kane, Lovett and Mahajan, Theorem 1.5](https://arxiv.org/pdf/2004.11380#page=4), combined with randomized greater-than on the ranks of the possible partial sums, as in [curvature.md](curvature.md). At any node each subtotal has at most \(2^n\) possible values for fixed public data. This bound continues to hold if the current known data arose by communication, since strings inconsistent with earlier messages can be ignored or assigned defaults. Use fresh public coins at each call, repeat and take majority of complete answers to reduce the probability of error to an arbitrarily small inverse polynomial, and use the same accuracy for every simulated comparison.

We use a consequence that does not require public knowledge of the active columns. Suppose a public list of demands specifies a real matrix with a column for every candidate sender. Entry evaluation is free and involves only public data. Each side knows which of its columns are active. If the matrix of **active columns** has rank at most \(t\), each party can send a basis of its active columns by sending their indices, charging \(O(t\ell)\) bits. Include public columns on one side. Both parties now know a common spanning list of length at most \(2t\). Multiplicity-weighted sums of columns have coordinates in that span, additive between the two parties, by any fixed rule of linear decomposition. Thus the signs of the exact sums for all demands cost \(t\,\ell^{O(1)}\) bits. The same argument works for unbounded real matrix entries. Impose the stated cap even on invalid transcripts and abort on overflow.

## 2. A fixed-dimensional vector prefix

The geometric argument in [vector_depth.md](vector_depth.md) gives a useful stronger intermediate assertion. On the good count event of that proof, the **exact** matrix of (3) there, with columns indexed by active symbols and rows indexed by the flagged demands, has rank at most \(\operatorname{poly}(h,1+B,\ell)\). Indeed the terminal pieces of the descent include at most polynomially many components having fewer than \(h\) groups. On each such component, the columns for a group are linear combinations of the two vectors \(e^{g_j(x)}\) and \(\theta e^{g_j(x)}\), up to constant factors. Terms dropped at constant cuts have zero entries throughout the component. The point leaves use one row each. Partition the flagged rows among the pieces containing them and add the rank bounds. No knowledge of the decomposition is needed to apply the basis protocol.

We explain how to get a **public** demand list with the required rank, despite inactive receiver alternatives. Assign the public target and filler to Alice for all occupied-column operations, including the following basis selection. Exchange the index of a sender maximizing the positive factor on each nonempty side, then divide all factors by the larger of the two maxima. This costs \(O(\ell)\) bits per read, leaves the mean unchanged and ensures \(N^{-a}\le w_i\le1\) on the active senders before approximating sums or testing thresholds. Name an active anchor key \(k_*\), for instance the key of the target. On each side select a basis of its occupied differences \(k_i-k_*\) maximizing volume in their span, and send the indices. A dimension-zero span needs no indices. In that basis every occupied difference on that side has coordinates of magnitude at most one by exchanging a basis column. Retain only candidate queries \(q\) satisfying
\[
                        |q\cdot(k_j-k_*)|\le B
\]
on every transmitted difference and the operand height assumptions. All actual queries pass. Every retained query has \(|q\cdot(k_i-k_*)|\le d B\) on every active sender. Include all permitted candidate cuts at these queries, dropping only locally invalid alternatives. The strong value-gap assumption applies to these cuts too.

With \(dB\) in place of the centered bound, use the common Taylor polynomial and tolerance of [vector_depth.md, Section 4](vector_depth.md). Its coefficients are additive between the sides. The signs of \(G\) and its two shifts at all retained demands therefore cost \(\operatorname{poly}(h,1+B,\ell)\) bits by point location. These signs identify the flagged demands publicly. The proof of the rank assertion applies to the enlarged list. Indeed (5) there can be union bounded over **all** rational points of the prescribed heights satisfying the centered bound on the fixed active senders. The coverage argument is unchanged. Thus the parties can compute the exact signs on the flagged rows by the basis protocol for the same polynomial cost. They have now solved the layer on all active symbols.

Only polynomially many bits per read are needed to specify the resulting table independently of the counts, for purposes of the next union bound. One can use the length of the public communication transcript, as explained in Section 4. The component descriptions themselves do not have to be constructed by either party.


## 3. Scalar scores with very large spread

There is a difficulty with the rank shortcut here. A single constant threshold may have many queries extremely close to it simply because an initial set of exponential terms cancels. We move the anchor and prove an estimate for *near* zeros with this new normalization, including zeros at nodes that are very close together.

For each read use the preliminary approximation of [rational_depth.md, Section 4](rational_depth.md), at cost \(h^2\ell^{O_a(1)}\) bits by point location. Assign public senders as in Section 2. The positive and negative extrema are public after exchanging one index per nonempty side per sign. Normalize the sender factors by exchanging the indices of their largest values, exactly as there. The approximation uses additive moments. For an interval the number of distinct flagged queries **not on one of the horizontal factors** in that proof is at most \(h^2\ell^{O_a(1)}\) on the good event. There are only \(\ell^{O_a(1)}\) such horizontal cuts. As in the vector case the proof works on all locally admissible candidate receivers, since the active sender table gives the required bounds there too. In particular the flags are public and there is at most one flagged cut per distinct query.

The parties need not determine the covering polynomial. In each interval, call a cut frequent if its number of distinct flagged queries exceeds a common upper bound on the number of nonhorizontal exceptions. Each frequent cut is horizontal. All infrequent cuts together contribute at most \(h^2\ell^{O_a(1)}\) distinct flagged pairs, whose exact signs can be obtained individually by comparing real subtotals. There remain only \(\ell^{O_a(1)}\) frequent cuts to handle.

### A change of anchor for one cut

Use normalized \(t\in[1,2]\) on the current interval and exponents \(x_i=Qk_i\), with reflection for negative queries. Fix a possible cut \(\theta\). Drop all individual senders with \(v_i=\theta\). Group the others at distinct decreasing levels \(x_1>\cdots>x_L\). They have magnitudes at most \(N^{O_a(1)}\) and gaps at least \(N^{-O_a(1)}\). Write
\[
                  A_j=\sum_{i:\,x_i\text{ at level }j}
                               m_i w_i(v_i-\theta).
\]
Here the level enumeration is for the proof. If \(L<h\), communicating the level names and applying point location on the aggregated coefficients solves all demands at this cut. Otherwise each party sends representative indices for its \(h\) highest distinct retained levels, or all if fewer. The parties can find the \(h\)-th largest combined level \(x_h\) from these messages. Consider the sign-equivalent sum
\[
                      S(t)=\sum_{j=1}^L A_j e^{(x_j-x_h)t}.
\]
Keep the first \(h-1\) levels exactly as unknown additive statistics. Approximate the remaining decaying terms by common moments as in Section 4 of [rational_depth.md](rational_depth.md). For
\[
                    z=\lceil C_a h\ell\rceil,\qquad
                    \tau=\exp(-C'_a z\ell)
\]
an error below \(\tau/8\) uses \(O_a(h\ell^2)\) moments. The sum and its shifts by \(\pm\tau/2\) specify all signs except at a public list of nodes satisfying \(|S(t)|\le\tau\).

**Claim.** For a fixed candidate table, tape, active symbols, interval and admissible cut, the probability that \(|S(t)|\le\tau\) at \(z\) or more distinct permitted rational nodes is at most \((h+1)2^{-(h-1)}\).

Suppose there are \(z\) such nodes. Interpolate their values of \(S\) by an ordinary polynomial \(E\) of degree less than \(z\). The rational node spacing is at least \(N^{-O_a(1)}\), so the sum of absolute coefficients of \(E\) is at most \(\tau\exp(O_a(z\ell))\) by the Lagrange formula. Here \(z\le N^{O_a(1)}\). Write \(\lambda_j=x_j-x_h\), \(D_t=d/dt\), and
\[
 \begin{split}
   F_j(t)&=\sum_{l\ge j} A_l\prod_{p<j}(x_l-x_p)e^{(x_l-x_j)t},\\
   E_j(t)&=e^{-\lambda_j t}\prod_{p<j}(D_t-\lambda_p)E(t).
 \end{split}                                                       \tag{3}
\]
Starting with the \(z\) zeros of \(S-E=F_1e^{\lambda_1 t}-E\), Rolle gives at least \(z-j+1\) distinct zeros of \(F_j-E_j\) for \(1\le j\le h\). Indeed after multiplication by \(e^{-\lambda_1 t}\) one starts at \(F_1-E_1\), and each next function is a positive exponential times the derivative of the preceding one. Importantly \(\lambda_j\ge0\) up to level \(h\). Thus for every \(l\le z\) and \(1\le j\le h\),
\[
              \sup_{1\le t\le2}|E_j^{(l)}(t)|
                      \le \tau\exp(O_a(z\ell)).                  \tag{4}
\]
To see this directly, differentiate a polynomial of degree below \(z\) at cost at most \(z\) in coefficient norm at each step, or multiply it by \(\lambda_p\) at polynomial cost in \(N\). Evaluation on the interval costs at most \(2^z\), and the differentiated outer exponential is bounded by \((1+|\lambda_j|)^z\). This is why even polynomially large logits cause no uncontrolled error. No spacing is assumed for the zeros after the first differentiation.

For \(l=z-j+1\) we have
\[
                     \sup|F_j^{(l)}|\le N^{O_a(h)} l!
\]
since the coefficient products are bounded by \(N^{O_a(h)}\), and \(u^l e^{-u}\le l!\) for the nonnegative differences \(u=x_j-x_p\) with \(p\ge j\). Interpolate \(F_j-E_j\) at its \(l\) zeros. Their distances to \(3/2\) are at most \(1/2\), so
\[
                |F_j(3/2)|\le N^{O_a(h)}2^{-z+j-1}
                                     +\tau\exp(O_a(z\ell)).
\]
Each level \(j\le h\) with an ordinary retained symbol has a count coefficient of magnitude at least \(N^{-O_a(h)}\) in this expression for \(F_j\), by key spacing and the gap and factor bounds. Choose \(C_a\) and then \(C'_a\) large enough that the last upper bound is less than half this minimum. These inequalities now determine the counts in triangular order exactly as in [oscillation.md](oscillation.md). Select one ordinary symbol per level, missing at most the filler-only level. Fix the other ordinary counts and propose one of at most \(h+1\) filler counts. Working from \(j=h\) down, the inequalities allow at most one assignment to the selected counts. This proves the claim, without charging for the interpolation nodes.

On the complement of this failure event, fewer than \(z\) nodes at the chosen cut remain for individual exact comparisons. This works simultaneously for every cut of the allowed rational height by a polynomial union bound. The frequent cuts could thus be selected adaptively after the preliminary signs. Including the preliminary approximation and the exact corrections, the total per read is \(h^2\ell^{O_a(1)}\) bits.

## 4. Cost, randomness and the last layer

We detail how to use the original count law at every step. At fixed previous table and fixed network tape the public lists are derived from candidate states and the communicated names and flags. Each successful sign computation can be recorded by the index of an attainable pattern of the corresponding linear forms. For \(t\) statistics and polynomially many comparisons these indices cost \(O((1+t)\ell)\) bits by the hyperplane arrangement bound, including ties. The **forms** are specified using only the preceding table, the tape, the public candidate labels, the approximation parameters and the communicated indices of anchors, bases or levels. The unknown statistics can depend on all counts. For the exact rank computation one records the chosen basis indices and the sign pattern on their span. Direct corrections are recorded by name and sign. Public labels are included in one party's list, and count-independent tie rules and defaults can always be used.

In particular there is a family of new tables of cardinality at most \(2^{s'}\) independent of the actual bits and counts, where \(s'\) includes the preceding description \(s\) and at most the bounds on communication just proved, up to polylogarithmic factors. The table does not need to record the bits of the point-location protocol or its coins. Public knowledge of the counts during the protocol does not turn them into additional free description bits. This argument also works when the previous table gave fictitious states to inactive alternatives. Discard locally invalid numerical lists and assign fixed arbitrary states to such alternatives. At the active entries the resulting numerical hypotheses must hold, or the prior table cannot be the actual table.

Use \(h=\lceil c(s+\ell^{c'})\rceil\) at the next step, choosing the constants as in the corresponding last section of the two table proofs. The union over \(2^s\) possible tables gives failure at most \(N^{-3}\) per layer for each fixed network tape and pair of private strings. This bound is on the original distribution of counts, without conditioning on any previous message. Costs are capped at the specified budgets on all transcripts. When the continuous-parameter bounds would exceed \(N\), the claimed lower bound is already true or one can send both input strings at cost \(2n\). All nontrivial budgets and list sizes are polynomially bounded, so the point-location calls and all the comparisons can be made jointly correct except with probability at most \(1/100\) at the stated polylogarithmic overhead.

For vector scores the communication through the prefix and the description length both obey the recurrence \(s'\le r\,\operatorname{poly}(s+1,1+B,\ell)\). At \(D=2\) there is just one such step from \(s=0\). For scalar scores they satisfy \(s'\le r(s+1)^2\ell^{O_a(1)}\). At the end both parties know their own source states and the common target state. Run the single-target last-layer protocol with communication at most \(C\). With all errors included the non-disjointness answer is correct with probability at least \(2/3-(D-1)N^{-3}-2/100>3/5\) on every pair of private inputs for large \(N\). The [randomized disjointness lower bound](https://doi.org/10.1016/0304-3975(92)90260-M) now gives (1), (2) and the stated vector prefix bound.
