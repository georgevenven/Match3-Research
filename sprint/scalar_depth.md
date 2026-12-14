# A polynomial lower bound at every fixed depth for scalar attention scores

We study bidirectional, position-free attention on exactly \(N\) input rows. The conclusion below allows an arbitrary fixed number of dense layers, arbitrary local maps, arbitrary input-independent network randomness, polynomially large logits, and inverse-polynomial cells with **no margin**. It concerns heads in which each score is a product of two scalars. The values can be vectors. This restriction on the score is important.

## Theorem

Fix \(a\ge 1\). In each layer, each scalar read is the result of comparing
\[
           f(q)=\frac{\sum_j v_j \exp(q k_j)}
                            {\sum_j\exp(q k_j)}
\]
with a publicly specified, strictly increasing list of cuts, with equality resolved by the given rule. The returned word is a function of the comparison outcomes. Each query and each cut list can depend on the receiver state. The keys and values are functions of the sender state, shared across receivers. Local row computation, including retained state, needs no size bound. Repeated rows evolve identically. After fixing the coins the maps are deterministic. Assume the following numerical conditions, using the same constant at every layer.

* Queries, keys, values and cuts have absolute value at most \(N^a\). Distinct query scalars of a head differ by at least \(N^{-a}\), as do distinct keys. Nonzero queries have magnitude at least \(N^{-a}\).
* All cuts of a scalar read, taken across receivers, are separated by at least \(N^{-a}\) when different. Each value is either equal to a cut or at distance at least \(N^{-a}\) from it.

For example, common polynomially bounded fixed-point grids with \(O(\log N)\) bits satisfy these conditions. The restrictions are on numbers that can occur together on a valid input, on every tape. They allow comparisons at exact ties. There is no bound on the dynamic range of the exponentials other than that coming from the polynomial scalar bounds. A per-receiver shift of the score is immaterial. The statement applies to exact normalized exponentials rounded per output coordinate, including `PosFree.outputGrid` with a polynomially bounded grid denominator and appropriately spaced operands. A finite codebook by itself does not guarantee these spacings. The internal floors in `FullHead` are outside this theorem.

Let \(r\ge1\) bound the number of scalar reads per layer before mixing heads, so \(r\le Hm\) in the usual width convention. For constant depth \(D\ge1\), computing Boolean Match3 modulo \(N^4\) on every input with success probability \(2/3\) requires
\[
              r \ \ge\ \widetilde\Omega_{a,D}
                    \bigl(N^{\,1/(2(2^D-1))}\bigr).              \tag{1}
\]
It suffices to require **marginal** accuracy at every row. Reuse or distinct indices give the same bound. We require correctness on inputs with repetitions. In particular the argument does not rely on reporting triples, a sparse readout, sign restrictions on the values, an intermediate stability hypothesis, or any limit on the number of distinct scores beyond those imposed by scalar products. At one layer the usual communication argument is stronger.

We prove (1) in four steps. First we quantify the conditioning of univariate exponentials using a ratio of minors. We then use this estimate to eliminate unknown signed values at different cuts. We show that randomizing multiplicities makes too many close decisions unlikely for each fixed table of states. Finally we count the tables that can arise through the layers, including the effect of changing those tables adaptively.

## 1. Relative cancellation of exponentials

Throughout this section \(u\le N\), and increasing node lists \(x_1,\dots,x_u\) and \(y_1,\dots,y_u\) have magnitudes \(\le N^A\) and gaps \(\ge N^{-A}\), for a fixed \(A\). Constants in exponents can depend on \(A\). Write \(E_{ij}=e^{x_i y_j}\). We claim that for every nonzero real vector \(c\), there is some \(j\) for which
\[
       \left|\sum_i c_i E_{ij}\right|
            \ \ge\ N^{-O_A(u)}\max_i |c_i| E_{ij}.                \tag{2}
\]
In particular, if all \(x_i,y_j\ge0\), the right side is at least \(N^{-O_A(u)}\|c\|_\infty\). This relative estimate will be used even when some entries are exponentially large.

### An integral for the minors

Every square minor in increasing order is positive. In fact, removing row \(i\), subtracting its exponent from all the others, differencing adjacent columns using the original columns and expanding on the resulting constant row gives
\[
 \det E =
   e^{x_i\sum_j y_j}\prod_{p\ne i}|x_p-x_i|
   \int_{\prod_{\ell<u}[y_\ell,y_{\ell+1}]}
            \det\!\left[e^{(x_p-x_i)z_\ell}\right]_{p\ne i,\ \ell<u}\,dz.  \tag{3}
\]
Take each later column minus the preceding one, keeping the first. The expansion sign cancels the sign of the \(i-1\) negative differences. Integrating the derivative in each differenced column yields (3). Starting with one row proves the positivity assertion, including when applied to sublists.

Write \(V(y)=\prod_{l<j}(y_j-y_l)\). For nonnegative increasing exponents \(b\) and nonnegative increasing nodes \(z\), \(\det[e^{b_i z_j}]/V(z)\) is nondecreasing under coordinatewise increases that preserve order. Here is an elementary justification. Truncate the exponential power series. The Cauchy–Binet expansion is a sum over strictly increasing integer exponent lists \(0\le d_1<\cdots<d_k\), with terms
\[
       \frac{\det[b_i^{d_j}]}{\prod d_j!}
       \frac{\det[z_i^{d_j}]}{V(z)}.
\]
The generalized Vandermonde quotient is a polynomial with nonnegative coefficients. To see this by induction, split off the last variable \(w=z_k\). The quotient equals
\[
 \sum_{d_i\le e_i<d_{i+1},\,1\le i<k}
   w^{\,\sum d_i-\sum e_i-(k-1)}
   \frac{\det[z_i^{e_j}]_{i,j<k}}{V(z_1,\ldots,z_{k-1})}.
\]
Indeed multiply by \(V(z)\), distribute the finite sums down the columns, and use
\((w-z)\sum_{e=d_j}^{d_{j+1}-1} z^e w^{d_{j+1}-1-e}
 =z^{d_j}w^{d_{j+1}-d_j}-z^{d_{j+1}}\).
The resulting determinant, times \(w^{d_1}\), is the original one by adjacent column operations and expansion at the last variable. The base case is a monomial and the exponents of \(w\) are nonnegative. This also proves the nonnegativity of the first determinant in the series expansion. Take the limit over truncations. Translation of all nodes multiplies the exponential determinant by a fixed positive constant, so the same monotonicity holds for arbitrary real ordered nodes when the exponents are nonnegative.

Fix any deleted column \(j\), and let \(y'\) be the ordered list with that column removed. In (3) restrict each interval to length \(\delta=N^{-(2A+6)}\), at the endpoint \(y'_\ell\). This lies in the prescribed interval because \(y'_\ell=y_\ell\) for \(\ell<j\), and \(y'_\ell=y_{\ell+1}\) otherwise. Put \(b_p=x_p-x_i\) for \(p\ne i\). Subtract \(\min b\) to make the exponents nonnegative. Compare \(z\) to \(y'-\delta\mathbf 1\) by the monotonicity just proved, then use the exact translation factor. Restoring \(\min b\) gives
\[
 \frac{\det[e^{b_p z_\ell}]}{\det[e^{b_p y'_\ell}]}
 \ \ge\ e^{-6uN^A\delta}\,
          (1-2N^A\delta)^{u(u-1)/2}\ \ge\ \tfrac12
\]
for large \(N\). The power on the right bounds the loss from \(V(z)/V(y')\). Inserting this box in (3) proves for all \(i,j\)
\[
 e^{x_i y_j}\,\big|\operatorname{cof}_{ij}(E)\big|
               \le 2(N^A/\delta)^{u-1}\det E .                    \tag{4}
\]
The case \(u=1\) follows directly.

### From the cofactor bound to the relative estimate

Let \(F=E^\top\), and set \(P=|F^{-1}| F\) with entrywise absolute values. All minors of \(|F^{-1}|\) are positive by the complementary minor identity for an inverse, since its checkerboard signs are removed by row and column signs. Thus the minors of \(P\) are positive by Cauchy–Binet. In particular among the products indexed by permutations of any principal submatrix, the diagonal product is largest. This follows by repeatedly uncrossing inversions using the two-by-two minors. By (4) every diagonal entry of \(P\) is at most \(L=2u(N^A/\delta)^{u-1}\).

If all the inequalities in (2) failed with factor \(\epsilon\), then \(|Fc|\le\epsilon F|c|\), so \(|c|\le\epsilon P|c|\). At each nonzero coordinate \(i\), choose a nonzero coordinate \(j\) with \(|c_i|\le u\epsilon P_{ij}|c_j|\). Following these choices gives a cycle of some length \(l\). Multiplying on the cycle and uncrossing gives \(1\le (u\epsilon L)^l\). Taking \(\epsilon=1/(2uL)\) proves (2).

## 2. A signed matrix on the largest keys

Fix a prior table of states, one scalar read and the symbols actually present. For now all queries are strictly positive. Negative queries are handled by negating both query and key. A zero query is uniform. The queries and keys can be ordered separately. Put \(h\ge2\), an integer with \(h^2\le N\). If at least \(h^2\) distinct key levels are present, let \(k_*\) be the \(h^2\)-th largest. We are interested in the comparison rows
\[
          A_{ij}=(v_j-\theta_i)e^{q_i(k_j-k_*)}.                  \tag{5}
\]
Here columns \(j\) denote actual sender symbols, including a filler symbol. For each receiver under consideration there is one cut \(\theta_i\). A positive scale change has no effect on the sign. Call a cut exceptional if among the largest \(h^2\) key levels fewer than \(h\) levels have some sender with \(v_j\ne\theta\). At most one cut is exceptional, since every level has a sender and \(2(h-1)<h^2\).

Consider a collection of more than \(4h^2\) rows with **distinct queries**, none at the exceptional cut. Some subset \(I\) of \(h\) rows satisfies
\[
           \|\lambda^\top A_I\|_\infty
                  \ge N^{-C_a h^2}\|\lambda\|_\infty
                    \quad\text{for all }\lambda\in\mathbb R^h .    \tag{6}
\]
Only the largest \(h^2\) key levels are needed in this inequality. If a single cut occurs on at least \(h\) rows, use those rows and pick \(h\) of the levels with a nonzero coefficient, one such sender at each. Apply (2) with \(y=k-k_*\ge0\) and use \(|v_j-\theta|\ge N^{-a}\).

Otherwise take a block of \(h\) query scalars spanning the shortest interval possible, of length \(w\). Remove all rows sharing a cut with that block. At most \(h(h-1)\) rows are removed. Choose another block of \(h\) by greedily taking the smallest remaining query and deleting the interval from it through distance \(w+N^{-a}/2\) to its right. Each such interval has at most \(h\) points, since \(h+1\) would contain \(h\) spanning less than \(w\). The two blocks have disjoint sets of cuts. Their \(h^2\) cross sums \(q_i+q_l\) are distinct and separated by at least \(N^{-a}/2\), by the spacing within the first block and between translates of it.

If neither block satisfies (6), take sup-norm-one coefficient vectors \(\lambda,\mu\) witnessing this, with error \(\eta=N^{-C_a h^2}\). At an actual key \(y=k_j-k_*\ge0\) the two small quantities are
\(\sum_i\lambda_i(v_j-\theta_i)e^{q_i y}\) and
\(\sum_l\mu_l(v_j-\theta_l)e^{q_l y}\).
Multiply each by the other block's exponential sum without values and subtract. The absolute value of
\[
             \sum_{i,l}\lambda_i\mu_l(\theta_l-\theta_i)
                         e^{(q_i+q_l)y}
\]
is at most \(h\eta(M_\lambda+M_\mu)\), where \(M_\lambda=\max_i|\lambda_i|e^{q_i y}\), and similarly for \(M_\mu\). Both maxima are at least one. The largest absolute summand in the last display is at least \(N^{-a}M_\lambda M_\mu\). Thus the relative error is at most \(2hN^a\eta\) at each of \(h^2\) distinct nodes. This contradicts (2) with \(u=h^2\) and \(A=a+2\) once \(C_a\) is sufficiently large. The assertion follows. In particular no bound on the absolute size of the two exponential sums is needed. The finite elimination argument, conditional on (2), is checked by `ExpEliminate.exp_two_block_dichotomy`.

For the exceptional cut take instead the \(h\) highest distinct levels having **some** nonzero coefficient, using their lowest key as the new \(k_*\). If there are that many, any \(h\) distinct queries at this cut satisfy (6) with that scale by the equal-cut argument. If there are fewer, the entire signed sum for this cut can be evaluated using fewer than \(h\) aggregates. The exceptional cut and the alternate level are determined once the actual sender symbols are known.

## 3. Integer counts and simultaneous signs

Use \(n=\lfloor\sqrt N/100\rfloor\) bits \(X_i\) and \(K=4N^2\). For \(0\le i<n\) use the following symbols, reduced modulo \(N^4\):
\[
 \begin{split}
   A_i&=(1\text{ if }X_i=1\text{ else }7)K+i,\\
   B_i&=3K+ni+n-1-i,\\
   T_i&=-4K-ni-n+1,\qquad F=16K .
 \end{split}
\]
All \(3n+1\) actual symbols are distinct. The only zero-summing tags are \(1+3-4\), and the remaining offsets for \(A_j,B_l,T_i\) sum to \(j-l+n(l-i)\). For large \(N\) the total absolute offset is below \(K\) and the absolute triple sum is below \(N^4\). Hence \(T_i\) must answer \(X_i\), irrespective of the positive multiplicities, for both index conventions.

There are \(3n\) ordinary symbols and one filler \(F\). Set \(b=\lfloor (N-1)/(3n)\rfloor\). Independently choose the multiplicity of each ordinary symbol uniformly in \(\{1,\ldots,b\}\) and fill all remaining positions with \(F\). Every actual symbol occurs, and the total is exactly \(N\). Choose \(X\) uniformly and independently. These choices do not depend on network coins. Fix a tape when analyzing the possible states.

A table assigns a state to each of the \(4n+1\) possible symbols, including inactive alternatives. Only agreement on actual symbols is required. Inactive entries can be supplied arbitrarily by the decoder of a table. At the start one such table suffices. Suppose there is a family of at most \(2^s\) possible tables just before a layer. We will bound the new number on all but a small fraction of the count vectors, for **each** fixed \(X\). For every candidate prior table we apply the analysis to all count vectors anew, without conditioning the count law on arrival at that table. If the required numerical assumptions fail for the fixed actual symbols in a candidate table, that table cannot be the actual one for this \(X\) and tape. Ignore it.

### The cost of many almost-zero sums

Let \(m_j\) denote the counts including the filler. Use (5) with its specified anchor, or the alternate anchor for the exceptional cut. For any \(h\) rows satisfying (6), the probability that all \(h\) satisfy
\[
               \left|\sum_j m_j A_{ij}\right|\le \tau ,
              \qquad \tau=N^{-(C_a+10)h^2},                     \tag{7}
\]
is at most \(b^{-(h-1)}\). To see this, take an \((h-1)\)-by-\(h\) matrix \(U\) of orthonormal rows killing the column of \(F\). When that column is zero take any \(h-1\) orthonormal rows. Write \(G=U A_I\) restricted to ordinary columns. Then for every row vector \(w\) of length \(h-1\),
\[
                   \|wG\|_\infty\ge N^{-C_a h^2}\|w\|_2/\sqrt h .
\]
This follows by applying (6) to \(wU\), which has the same Euclidean norm as \(w\). Take \(h-1\) columns forming a submatrix \(J\) of maximum absolute determinant. They exist and are independent. Every other column has coefficients of absolute value at most one in this basis by Cramer's rule. Thus \(\|wG\|_\infty\le(h-1)\|wJ\|_\infty\).

Fix all ordinary counts outside those columns. For two choices satisfying (7), their difference \(d\) on the chosen columns satisfies \(\|Jd\|_\infty\le 2\sqrt h\,\tau\). The previous inequalities imply every row of \(J^{-1}\) has Euclidean norm at most \(h^{3/2}N^{C_a h^2}\). Therefore \(\|d\|_\infty<1\). Integrality forces identical choices. The filler did not cost independence because it was annihilated.

### Low-dimensional descriptions of the bulk signs

We record two elementary ways of describing a sign table. For a list of \(Q\) fixed real linear forms on \(p\) unknown reals, all ternary sign vectors together number at most \((2Q+2)^{O(p+1)}\), including ties. One can choose a basis of the equalities, restrict to that subspace, and count full-dimensional regions there by the recurrence \(R(Q,p)\le R(Q-1,p)+R(Q-1,p-1)\) obtained by adding one hyperplane. Thus the index of an attainable sign vector costs \(O((p+1)\log(2Q+2))\) bits. We use only this counting bound and do not require an efficient search procedure.

First, if there are at most \(h^2\) occupied key levels, send the list of them using one representative label per level. The sums of counts and count-weighted values for each level are at most \(2h^2\) unknown reals. Every comparison is a linear form in those sums, and the signs for all candidate receivers cost \(O_a(h^2\log(2N))\) bits. The exceptional comparison with fewer than \(h\) nonzero levels is handled in the same manner using just its nonzero levels. Only actual senders matter. Descriptions use the finite public universe of possible labels, with the prior table and tape fixed, to name keys. No real numbers are being charged as short words.

Second, for a positive query and a known anchor \(k_*\), retain all levels strictly above the anchor exactly, grouping by key as just described. There are fewer than \(h^2\) of them for (5). For the exceptional cut only the nonzero levels above its alternate anchor have to be retained. On all lower levels including equality we approximate \(e^{-q(k_*-k)}\). Split the positive queries into \(O_a(\log(2N))\) intervals \([Q_0,2Q_0)\) by powers of two, including the interval beginning at \(2^{\lfloor 2a\log_2 N\rfloor}N^{-a}\). Use separate moments for an exceptional cut if its anchor or set of nonzero levels differs. For a desired absolute error \(0<\zeta<1/2\), discard terms with \(Q_0(k_*-k)>\log(1/\zeta)\). On the remaining interval the magnitude of the exponent is at most \(2\log(1/\zeta)\). Taylor degree \(O(\log(1/\zeta))\) suffices for error at most \(\zeta\), since for \(x\ge0\) the remainder for \(e^{-x}\) after degree \(d-1\) is at most \(x^d/d!\). Per interval the necessary statistics are the moments of \(k_*-k\), unweighted and value-weighted, on that fixed set of senders, using multiplicities in both sums. They are common to the receivers in the interval. All approximate comparison values are linear forms in these statistics and the exact high-level aggregates. For negative queries repeat this with reflected keys. Uniform queries use two sums.

Choose \(\zeta=\tau/(8N^{a+1})\). Then the error on each signed sum is at most \(\tau/4\). There are \(O_a(\log(2N))\) dyadic intervals and \(O_a(h^2\log(2N))\) moments per interval. In total we use \(O_a(h^2\log^2(2N))\) statistics. All fine signs therefore have a joint description in \(O_a(h^2\log^3(2N))\) bits. This argument still works if the top levels span enormous logit differences. The anchor lets us preserve those levels exactly and only approximate the remainder.

### Why a large cut list does not spoil the probability estimate

For a fixed \(X\) and candidate prior table, a preliminary, coarser version of the same moment approximation specifies at most **one** cut of interest per receiver. Use the maximum occupied key as anchor for positive queries (reflect for negative ones), and normalize the sum of weights by the weight at that anchor. Its denominator is at least one. Use absolute error \(N^{-4a-10}\) per weight. The resulting approximate mean differs from the true mean by less than \(N^{-a}/16\) because \(|v_j|\le N^a\), the number of copies is \(N\), and the denominator is at least one. Use the exact uniform average at zero. A cut within \(N^{-a}/4\) of that approximate mean is unique. Its identity is specified by the signs of the coarse sums at all cuts shifted by \(\pm N^{-a}/4\). Only \(O_a(\log^2(2N))\) statistics and \(O_a(\log^3(2N))\) description bits are needed. The maximum and minimum occupied keys are fixed for each \(X\) and candidate table, and can be named using label indices. If several receivers have the same query, all their coarse means are the same. The separation assumption across receivers guarantees that at most one cut in their union is close.

Any sign changed by the fine approximation has true signed sum within \(\tau\) of zero and therefore its cut belongs to this coarse list. In fact the denominator in the scale of (5) is at least one, since the anchor itself has a sender. The same is true for the alternate anchor, even though some higher levels vanish from its signed numerator.

We use the coarse list **only** to limit the number of choices in a union bound. For each possible coarse list, choose \(h\) receiver labels from the at most \(4n+1\) labels, each with its assigned cut, within one of the two query signs and either the main or exceptional case. For each choice satisfying (6) use the small probability established for (7). The list, cut and anchor are fixed when applying this estimate. The actual counts need not generate that list in the probability calculation. At a fixed \(X\), the probability of any failure over all prior tables and all reads is bounded by
\[
    4r\,2^{s+O_a(\log^3(2N))}(4n+1)^h b^{-(h-1)} .                \tag{8}
\]
For simplicity assume \(r\le N\), since otherwise (1) already holds. Since \((4n+1)/b<1/100\) for large \(N\), by taking
\[
                    h=\lceil c_a(s+\log^3(2N))\rceil
\]
with a sufficiently large constant, (8) is at most \(N^{-3}\). The choice \(h^2\le N\) is valid throughout the small-resource contradiction below.

Outside this failure event, at most \(4h^2\) distinct queries per sign can need a correction for nonexceptional cuts, by Section 2. Fewer than \(h\) per sign need a correction at the exceptional cut, unless it was handled exactly. Each correction is specified by a representative receiver label, a cut index in its list and the correct ternary sign. It applies to every receiver with that query and cut, since a scalar read has the same sender table for all of them. The total cost of these amendments is \(O_a(h^2\log(2N))\) bits. Thus even a large family of exact ties causes no extra cost.

For clarity about inactive labels, use the prior table to generate the comparison lists and linear forms at every possible receiver, assigning defaults to locally invalid scalar values or lists outside the size or magnitude limits. For combinations whose bounds are only promised on the actual receivers, the descriptions of the moment statistics define linear forms at the other labels as well. Their signs and the propagated states at those labels can be arbitrary. In particular we never pay for specifying which \(A_i\) alternative is active. A correction specifies the cut by its index at a representative label, so the decoder can identify equal scalar queries and equal cut values from the prior table. All available cuts per valid receiver lie in an interval of length \(2N^a\) with gaps at least \(N^{-a}\), hence the numbers of forms and possible representatives are polynomial in \(N\).

## 4. Iteration

Put \(\ell=\log_2(2N)\) and \(s_0=0\). For a suitable constant \(C'_a\), the descriptions through the next layer have length at most
\[
                 s_{d+1}=\left\lceil
              C'_a r\ell^3(s_d+\ell^3)^2\right\rceil .            \tag{9}
\]
This includes the earlier table, all key-level and anchor identifiers, the sign patterns (indexed in public finite sets), and the amendments. Encode case flags and list lengths and pad the description of each read to its fixed bound, increasing the absolute constant if needed. The local state updates add no bits since the maps are fixed. Categories such as the exceptional cut are named by representative labels and indices. Only combinations yielding valid signs on actual symbols matter. By (8) and a union bound, for every \(X\) and every tape a correct description of the actual states exists with probability at least \(1-DN^{-3}\) over the counts. This is an existence bound for a short description, with no algorithmic requirement on its encoder.

For fixed \(D\), (9) gives \(s_D\le C_{a,D}r^{2^D-1}\ell^{6\cdot 2^D-3}\). If the right side is smaller than a sufficiently small constant times \(n\), the size assumptions above all hold. Indeed \(s_d\le s_D\) and \(h^2\le s_{d+1}\) (in particular \(h-1\le3n\)) for each step by enlarging \(C'_a\). The final table determines the answers at all \(n\) public targets. For a fixed tape these answer strings lie, apart from the failure event, in a set of size at most \(2^{s_D}\) independent of \(X\).

The expected number of wrong target bits on uniform \(X\), random counts and network coins is at most \(n/3\). Hence with probability at least \(1/5\) there are at most \(5n/12\) errors. For any fixed tape, the probability of such agreement is at most
\[
      DN^{-3}+2^{s_D-n}\sum_{j\le 5n/12}\binom nj
        \le DN^{-3}+2^{s_D} e^{-n/72}
\]
by the binomial tail estimate. Averaging over tapes proves \(s_D=\Omega(n)\). Since \(n=\Theta(\sqrt N)\), we get (1).

The proof uses the order on the scalar key line twice. The exponential determinant has positive minors for separated scalar nodes, and a single list of highest keys serves every positive query. Neither fact has been shown here for multidimensional dot products. This is a polynomial lower bound for a restricted class at all fixed depths. It leaves the exponent for unrestricted Match3 open.

## 5. An unrestricted last layer, and multiple directions

There are two useful extensions. The first replaces (1) by a stronger conclusion when the outputs are correct jointly.

**Unrestricted last layer.** Suppose the first \(D-1\) layers satisfy the scalar hypotheses. For their prefix use (9) with \(s=s_{D-1}\). The last layer may now have multidimensional queries and keys. Let \(C\ge1\) be the one-target cost in [the direct product argument](direct-product.md), for instance \(O(1+H_Dm_Dp_D\log(2N))\) for the bit simulation of monotone per-coordinate rounding, with arbitrary real internals. Suppose the network succeeds on all rows simultaneously with probability at least \(2/3\) for every input. Then
\[
                          (s+1)C=\Omega(\sqrt N).                  \tag{10}
\]
In particular, for common parameters this gives
\(mpHD=\widetilde\Omega_{a,D}(N^{1/2^D})\), even with an unrestricted last layer in this sense. The two-layer version of (8) in [curvature.md](curvature.md) gives a better exponent for affine grids and few directions.

To prove (10), let \(n=\lfloor\sqrt N/100\rfloor\) as before. Use \(t\) blocks of \(l=\lfloor n/t\rfloor\) bits, \(P=tl\), with the labels from [direct-product.md](direct-product.md), but only one filler symbol \(16K\). This time both strings vary. There are \(2P+t\le 3n\) ordinary symbols and at most \(4P+t+1\le5n+1\) candidate symbols. Give each ordinary slot an independent public count in \([1,b]\) with the same \(b\) as above, and pad with the filler. The tags still give exactly the desired target outputs, with either reuse policy. Replacing \(4n+1\) by \(5n+1\) in (8) still yields the claimed small probability. Conditional on any input strings and tape, with probability at least \(1-DN^{-3}\) there exists an \(s\)-bit prefix description. This usage of (9) assumes \(s\) is at most a sufficiently small constant times \(n\), for otherwise (10) holds directly.

Guess this description uniformly with public coins. For a valid guess the two parties each have all their own prefix states, and the states of the \(t\) public targets. The last-layer simulation costs \(O(tC)\) with error at most \(1/10\) on valid guesses. Enforce that cap on every guess. Correctness of the original network on every multiplicity vector and the count-vector failure estimate give joint success at least \(2^{-s}/2\) on every pair of inputs for large \(N\). In [Klauck's strong direct product bound](https://arxiv.org/pdf/0908.2940#page=7), let \(\alpha,\beta\) be the success and communication constants. Choose \(t=\lceil(s+2)/\alpha\rceil\). If this choice makes \(l\) smaller than the fixed lower cutoff of that theorem, or makes \(t>n\), then \(s+1=\Omega(n)\). Otherwise the success exceeds \(2^{-\alpha t}\), forcing \(O(tC)>\beta tl=\Omega(n)\). This proves (10).

**Several directions.** A scalar read can use a public family of \(J\) possible key functions. Each receiver chooses a family index and a scalar multiplier from its own state. For example a vector query can point along any of \(J\) fixed one-dimensional subspaces, and the scalar keys are the corresponding projections. Apply the proof to each family separately, assigning each its own extrema and anchors, using the separation conditions within families. An unused family need not be encoded. With a fixed menu of directions one can extend the assigned receiver entries by defaults on unused families, or mark a family as used with one bit. Replacing \(r\) by \(rJ\) in (8) and (9) is sufficient, with the bound trivial when \(rJ>N\). In (1) the resulting left side is \(rJ\). In (10) this change affects only the prefix.

**Column factors.** One can add a sender-dependent bias spanning at most \(a\ln N\) to the score function within each family. Subtract its maximum to put its positive exponential factor in \([N^{-a},1]\). The lower bound in (6) loses at most a factor \(N^a\) because it uses actual columns and is uniform over signed row combinations. Count-weighted moments and exact level sums are reweighted by those known factors. The denominator when normalizing at an occupied anchor is at least \(N^{-a}\), so decrease the coarse and fine tolerances by \(N^{-2a}\). This changes only constants in the degrees and in (9).
