# Several hidden pairs at one target

## Statement and scope

Alice and Bob have \(k\) groups each of \(n\) independent uniform symbols from an alphabet of size \(M\). In a group let \(P\) be this product law. To get \(Q\), choose one uniform position on each side independently and replace the two symbols by a common uniform value. No position is revealed. A protocol can use both parties' full inputs, arbitrary adaptive messages, public randomness, unrestricted local computation and at most \(h\) communicated bits in total. Write \(\Pi\) for its transcript, including public coins. For each fixed \(k\ge1\),
\[
 \left\|\Pi_* (Q-P)^{\otimes k}\right\|_1
 \le C_k\left(\frac{h+\log(2Mn)}n\right)^k .
 \tag{1}
\]
Here the left side is the sum of absolute signed masses, with no factor \(1/2\). The signed input measure has \(2^k\) terms, one for each choice of groups to plant. With independent fair choices of those groups, the absolute correlation of any \([-1,1]\)-valued transcript statistic with their parity is at most the left side divided by \(2^k\). Even for constant \(k\), using a one-group bound inside every other group as a black box would lose the power \(k\). The proof below uses independence between the parties only after conditioning on a complete transcript under the unplanted law. There is no assumption of independence of the groups after that conditioning.

For Match3 take \(N\) rows, \(M=N^4\), a designated row of value \(a\) with \(3a\ne0\bmod M\), and \(n=\lfloor(N-1)/(2k)\rfloor\). Give Alice's rows their original values and Bob's rows values \(-a-y\bmod M\) from his symbols \(y\). Fill any remaining rows by independent public uniform values. This keeps exactly \(N\) positions. Any planted group ensures a hit with distinct indices. Under the product law, the designated row is positive with probability \(O(N^2/M)\), even allowing reuse. For example terms using the same partner twice have probability at most \(2/M\). There is no requirement on other target answers in this proof.

Suppose a real answer \(F\) approximates this target's Boolean answer within \(1/4\) **in expectation of the answer**, on every input, and
\[
      F=\sum_{j=1}^J f_j(\Pi_j),\qquad |f_j|\le B_j .
\]
Each branch uses at most \(h\) bits and can have its own protocol. The signs can be arbitrary and the terms can cancel. In applying (1) for \(k>1\), use error at most \(2^{-k-2}\), or the interpolation argument below. The alternating sum of the exact Boolean answers has magnitude \(1-O(N^2/M)\), since the answers on every nonempty choice of planted groups are one. Thus
\[
       h+\log(2Mn) \ \ge\ c_k\, n \left(\sum_j B_j\right)^{-1/k}.
       \tag{2}
\]
This includes signed sums of \(N\) bounded contributions, each using a constant number of first-layer states. The case \(k=2\) gives a square-root bound when the terms are bounded by a constant. The test uses only inputs with no designated hit or one or two intentionally planted pairs, up to accidental hits.

The direct consequences for bounded-error outputs, normalization and the limitation on arbitrary final decoding are given below. This is a communication proof for a restricted readout. In particular a threshold applied to the total sum need not preserve (2).

## A bound on one party's empirical averages

All constants below may depend on the fixed number \(k\) of groups. Integrals over symbols use uniform probability. Let \(P_i\) denote the empirical probability measure of the \(n\) symbols in group \(i\), and \(U_i\) their common population law. Tensor products of measures acting on different coordinates are denoted by products. Put \(d=p/n\) for \(2\le p\le n\). For \(s\le k\) and a bounded real function \(F\) of \(s\) symbols,
\[
 \left\|\prod_{i=1}^s(P_i-U_i)F\right\|_{L^p}
 \ \le\ (C\sqrt d)^s
 \left\|\left(\prod_{i=1}^sP_i F^2\right)^{1/2}\right\|_{L^p}.
 \tag{3}
\]
The outside norm is over all the lists. To prove this replace every \(U_i\) by an independent empirical copy inside conditional expectation, using Jensen. Exchange each original sample with its copy by an independent fair sign. Expand the product of differences into \(2^s\) terms. Each is a sum with one independent sign per sample in each of the \(s\) groups, divided by \(n^s\). Conditional on the sampled values, the scalar Rademacher moment estimate is \(C\sqrt p\) times the Euclidean norm of the coefficients, by the subgaussian tail. Apply it once per group, moving each Euclidean sum past the remaining \(L^p\) norm by the triangle inequality in \(L^{p/2}\). Taking the triangle inequality over the \(2^s\) terms proves (3).

Assume for every nonempty \(I\subseteq[s]\), including the full set, that
\[
          \sup_{x_I}\int F^2(x_I,x_{I^c})\,dx_{I^c}
                 \le C_0 d^{s-|I|}.
 \tag{4}
\]
Then, with constants also allowed to depend on \(C_0\),
\[
 R=\left\|\prod_i P_i F^2\right\|_{L^p}
       \le C_{s,C_0}\left(\|F\|_2^2+d^s\right).
 \tag{5}
\]
Indeed expand \(\prod_i P_i\) around \(\prod_i U_i\). The term for \(I\ne\varnothing\) applies \(\prod_{i\in I}(P_i-U_i)\) to \(G_I=\int F^2 dx_{I^c}\). By (3), \(G_I^2\le C_0 d^{s-|I|}G_I\) and conditional Jensen, its norm is at most \(C_{s,C_0}d^{s/2}\sqrt R\). Sum and absorb the square root. No independence among the \(n^s\) tuples was used.

Let \(L\) be a nonnegative density on lists with integral bounded by a fixed constant and supremum at most \(e^p\). It need not have mass one. For \(I\subseteq[s]\), write \(a_I\) for the density, relative to uniform, of the marked symbols in the groups of \(I\) under \(L\). The marks are independent uniform indices. The empty projection is the mass. Set
\[
 \beta_S^a(x_S)=\sum_{I\subseteq S}(-1)^{|S|-|I|}a_I(x_I).
\]
With \(S=[s]\) and (4), Hölder followed by (3) and (5) gives
\[
 \left|\int \beta_S^a F\right|
 =\left|E\left[L\prod_i(P_i-U_i)F\right]\right|
 \le C_{s,C_0}d^{s/2}(\|F\|_2+d^{s/2}).
 \tag{6}
\]
Indeed \(\|L\|_{p/(p-1)}\) is bounded by a constant. The same result applies after integrating out unused groups.

There is a useful closure under fixing marked values. For \(J\) disjoint from the groups left free, fix any \(x_J\), condition the **original uniform measure** on those marked symbols, and integrate \(L\) over those groups and any unused groups. On the remaining lists the resulting nonnegative function has supremum at most \(e^p\), mass \(a_J(x_J)\) and projections \(a_{J\cup I}(x_J,x_I)\). This operation does not divide by \(a_J\).

## Truncation and large projections

For \(S\ne\varnothing\), fixed \(B\ge1\), write
\[
 G_S(B)=\{x_S:a_I(x_I)\le B\text{ for all }I\subsetneq S\},
 \qquad \psi(t)=\min(t^2,|t|).
\]
For a density as above,
\[
             \int_{G_S(B)}\psi(\beta_S^a)\le C_{k,B}d^{|S|}.
             \tag{7}
\]
If the mass exceeds \(B\), the integral is zero. Prove (7) by induction using \(F=1_{G_S(B)}\operatorname{clip}_{[-1,1]}(\beta_S^a)\). For a nonempty proper set \(J\subset S\) of fixed coordinates, expand
\[
 \beta_S^a=\sum_{I\subseteq J}(-1)^{|J|-|I|}
       \sum_{U\subseteq S\setminus J}(-1)^{|S\setminus J|-|U|}a_{I\cup U}.
\]
Each inner sum is the centered projection of a section just described. On \(G_S(B)\) all of its proper projections are bounded by \(B\). The sum therefore obeys the needed slice bound (4) by induction, since \(\min(1,|\sum_i z_i|)^2\le r\sum_i\psi(z_i)\) for \(r\) terms. The full-set bound is \(|F|\le1\), also covering the base case. The integral in (7) is exactly \(\int\beta_S^a F\) and dominates \(\|F\|_2^2\). Apply (6) and absorb the square root.

From now on each full density has mass one. Set \(b=4\cdot 2^k\). Call \(U\) dominant at \(x_U\) if
\[
 E_a(U):\quad b^{-|U|} a_U\ge b^{-|R|}a_R
                 \quad\text{for all } R\subseteq U .
\]
The empty set always qualifies. On \(E_a(U)\), \(a_U\ge1\) and \(\beta_U^a\ge a_U/2\), because the sum of proper terms is at most \(2^k a_U/b\).

For every \(W\subseteq U\),
\[
 \int a_U 1_{E_a(U)}\,dx_{U\setminus W}
 \le C_k d^{|U\setminus W|}
       \sum_{R\subseteq W} a_R 1_{E_a(R)} .
 \tag{8}
\]
For \(W=U\) this is immediate. Otherwise use induction on \(|U\setminus W|\). At every point choose \(R\subseteq U\) maximizing \(b^{-|R|}a_R\) among sets with \(R\cup W\ne U\), breaking ties deterministically. In particular \(E_a(R)\) holds and \(a_R\ge1\). Write \(V=R\cup W\). Fix \(x_V\). Where this selection occurs, all \(a_{V\cup I}\) for \(I\subsetneq U\setminus V\) are bounded by \(b^k a_R\). Apply (7) to the section fixing \(x_V\), divided by \(a_R\), with \(B=b^k\). If the selected region is empty there is nothing to bound. Otherwise its mass is at most \(b^k\), and its supremum still at most \(e^p\). On the part also satisfying \(E_a(U)\), its centered expression in the free variables is at least \(a_U/(2a_R)\ge1/2\). Thus on that region the integral in \(x_{U\setminus V}\) of \(a_U\) is at most \(C_k d^{|U\setminus V|}a_R\). Integrate \(a_R1_{E_a(R)}\) over \(x_{R\setminus W}\) using induction with \(R\cap W\) fixed. The powers add to \(|U\setminus W|\). Summing over all choices of \(R\) proves (8).


## Combining the two parties

Fix public and private coins publicly. Under the product input distribution, at every positive-probability terminal transcript \(T\) the parties are independent, since a transcript fixes a rectangle. Both posterior densities on the lists are bounded by \(1/\Pr[T]\). Denote their projections by \(a_I,c_I\). The ratio at \(T\) when precisely the groups in \(I\) are planted is \(\int a_I c_I\). Indeed the input likelihood factor is \(M\) times the equality indicator per such group, averaged over the marks. Consequently the alternating difference for any nonempty \(S\), divided by the product-law probability of \(T\), is
\[
   g_S(T)=\int\beta_S^a\beta_S^c
        =\sum_{I\subseteq S}(-1)^{|S|-|I|}\int a_I c_I .
   \tag{9}
\]
For the identity, integrating \(a_I c_J\) leaves the two projections onto \(I\cap J\). In particular \(E_T g_S=0\).

Take \(p=2+h\ln 2+(2k+2)\ln(2Mn)\). If \(p>n\), (1) follows by increasing \(C_k\). Call a leaf good if \(\Pr[T]\ge e^{-p}\). There are at most \(2^h\) leaves. Since \(\int a_I c_I\le M^{|I|}\), the expectation of \(|g_S|\) over omitted leaves, with the indicator of omission, is \(O_k(n^{-k})\).

At a good leaf put
\[
 Z_{U,V}=\int a_U1_{E_a(U)} c_V1_{E_c(V)}\,dx_{U\cup V}.
\]
In particular \(Z_{\varnothing,\varnothing}=1\). If \(U\setminus V\ne\varnothing\), (8) with \(W=U\cap V\) gives
\[
      Z_{U,V}\le C_k d^{|U\setminus V|}\sum_{R\subseteq U\cap V}Z_{R,V}.
      \tag{10}
\]
The analogous inequality interchanges the sides. Thus whenever \(U\ne V\) one can reduce the union to a strictly smaller set, paying one power of \(d\) for each removed coordinate.

At each \(x_S\), choose \(U\) maximizing \(b^{-|U|}a_U\) among all subsets of \(S\), preferring \(S\) in ties. Similarly choose \(V\) for \(c\). When \(U=V=S\) the integrand of (9) is positive and its contribution at least \(Z_{S,S}/4\). For any other pair put \(J=U\cup V\). On this region, at fixed \(x_J\),
\[
 \int_{\text{region in }x_{S\setminus J}}
          |\beta_S^a\beta_S^c|\,dx_{S\setminus J}
          \le C_k d^{|S\setminus J|}a_U c_V .
 \tag{11}
\]
Indeed all \(a_I\) are at most \(b^k a_U\) there. Expand \(\beta_S^a/a_U\) over subsets of \(J\) as in (7). The sections fixing these subsets, divided by \(a_U\), have bounded masses and all projections on the region are bounded by \(b^k\). Their centered expressions are bounded there too. Therefore (7) bounds their squared integrals on this region by \(C_k d^{|S\setminus J|}\). Do the same on the other side and apply Cauchy–Schwarz. For \(S=J\) just use the pointwise bounds. The region may depend on all symbols. Enlarging it to apply (7) only integrates a nonnegative quantity.

Induct on \(|S|\). Assume \(E[1_{\rm good} Z_{I,I}]\le C_k d^{|I|}\) for proper subsets. By (10) the same bound with exponent \(|U\cup V|\) holds for all pairs in (11), even with \(J=S\), because in that case \(U\ne V\). By (11), their **total absolute** contribution averaged over good leaves is at most \(C_k d^{|S|}\). Since (9) has mean zero and the omitted leaves have negligible absolute contribution, the positive region \(U=V=S\) must also contribute at most \(C_k d^{|S|}\) on average. This simultaneously proves the induction bound for \(Z_{S,S}\) and \(E_T|g_S|\le C_k d^{|S|}\). Apply this with \(S=[k]\) and average over public coins. This proves (1).

## Consequences and qualifications

For a bounded sum with \(\sum_j B_j\le N^c\), taking any fixed \(k\) gives \(h+\log(2N)\ge\Omega_k(N^{1-c/k})\) whenever the required error is at most \(2^{-k-2}\). In particular exact answers, or errors decreasing to zero, force \(h\ge N^{1-o(1)}\) for any fixed \(c\). This is an assertion for each fixed desired exponent loss. The constants in the proof can grow rapidly with \(k\). No uniform linear bound is inferred.

Even constant error can be allowed in this last conclusion by changing the contrast. For integer \(r\ge1\) take \(r\) independent groups of size \(n=\lfloor(N-1)/(2r)\rfloor\), and let \(L(A)\) be the expected answer when planting the groups of \(A\subseteq[r]\). Its unique multilinear interpolation in these \(r\) Boolean indicators has coefficient at \(S\) exactly the alternating sum with the other groups absent. Equation (1) bounds this by \(C_{r} N^c ((h+\log(2N))/N)^{|S|}\) for nonempty \(S\), using the unused lists as independent public coins. If \(h\le N^{1-\epsilon}\), take an integer \(k>c/\epsilon\). For every fixed \(r>k\), all coefficients of degree at least \(k\) tend to zero. Thus the remaining polynomial of degree below \(k\) would approximate \(r\)-bit OR to within \(1/4+o(1)\). This is impossible for sufficiently large fixed \(r\). To see it, average over all subsets of the same size \(j\). The average of a monomial of degree \(t\) is \(\binom jt/\binom rt\). Rescale by \(z=j/r\). A polynomial of degree below \(k\) bounded by two at the grid points has uniformly bounded derivative for all sufficiently large \(r\), with a bound depending only on \(k\). Interpolate on \(k\) evenly separated grid points, whose pairwise distances are at least \(1/(2k)\). Its change from \(0\) to \(1/r\) tends to zero, contradicting a gap at least \(1/2-o(1)\). This works for any fixed error below \(1/2\).

For example a single term can be an arbitrary signed function of constantly many learned first-layer states, even with the states requested adaptively on the basis of earlier ones. On the internal grid the communication to retrieve one of these is \(O(H(m+1)(p_{\rm word}+\log(2N)))\) with the bounded ticks of [the split-sum argument](direct-product.md). The exact normalized, output-rounded convention uses a randomized simulation to any inverse-polynomial error with logarithmic overhead, as in [the witness argument](one_hit.md). The error probability can be chosen small enough to absorb a fixed polynomial sum of magnitude bounds by the triangle inequality. Thus a two-layer solution in which the target answer in expectation is such a signed sum has \(mp_{\rm word}HD\ge N^{1-o(1)}\). The result permits the first layer to attend to all rows, and does not require bounded effects of perturbing its means. If the sum is unbounded on erroneous random tapes, accuracy of a decoded sign is insufficient. The hypothesis is on the numerical expectation itself.

This also covers more general readouts approximable by a polynomially bounded sum of such terms with \(N^{o(1)}\) learned-state requests per term. For instance, a fixed-degree polynomial in sums of polynomially bounded row terms, with polynomially many monomials and polynomial weights, expands to this form. A softmax denominator can be included if a bounded-degree polynomial suffices to approximate its reciprocal to the required final accuracy. Positivity alone gives no such approximation. For a signed threshold on one normalized sum there is also a direct reduction by clearing the denominator in (14) below, with a cost depending on its range.

An exact count on the planted blocks can be linear in the number of activated groups. Its higher alternating differences then vanish. Thresholding that count solves the Boolean problem and lies outside the proof. With a public target, each data row can check for its complement in a first pass and a final threshold can test if any row succeeded. This is why a result for arbitrary final Boolean maps needs input-dependent targets or another additional idea.

### Magnitude check

For \(h\) large enough to send \(l\) fixed Alice symbols per group and receive a bit per group, test whether some sent symbol occurs on Bob's list, separately within each group. This costs \(k(l\lceil\log_2 M\rceil+1)\) bits. The event has probability at least \(l/n\) under \(Q\), and at most \(ln/M\) under \(P\) by the union bound. Multiplying the \(k\) bits gives contrast at least \((l/n-ln/M)^k\) in the quartic regime. This checks the dependence on \(h/n\) up to logarithmic factors for fixed \(k\).

## Dependence on the number of groups

The constants in (1) permit a growing number of groups. The quantitative bound is
\[
   \left\|\Pi_* (Q-P)^{\otimes k}\right\|_1
       \le \left(C k^2\,\frac{h+k\ln(2Mn)}n\right)^k              \tag{12}
\]
for an absolute \(C\). Keep \(p=2+h\ln2+(2k+2)\ln(2Mn)\) and \(d=p/n\). We may assume \(2p\le n\) since the left side is at most \(2^k\). Use \(b=4k\) throughout the dominance argument. The sum of the relative weights of all proper projections is at most \((1+1/b)^k-1<1/2\). This suffices for all the positivity estimates.

### A weighted form of (7)

For \(1\le s=|S|\le k\), suppose \(0\le L\le e^p b^{-s}\). Write
\[
      H_S=\{a_I\le b^{|I|-s}\text{ for all }I\subsetneq S\}.
\]
Then for an absolute \(A\),
\[
             \int_{H_S}\psi(\beta_S^a)\le (A d/b)^s.             \tag{13}
\]
The mass can be assumed at most \(b^{-s}\), since otherwise \(H_S\) is empty. Thus \(\|L\|_{p/(p-1)}\le e b^{-s}\). Use the same clipped test \(F\) as for (7), replacing \(G_S\) by \(H_S\). Induct on \(s\). Fix \(j\ge1\) coordinates \(J\) and expand in sections over \(I\subseteq J\). Rescale each section by \(b^{j-|I|}\). It satisfies the supremum hypothesis for \(s-j\) variables. Wherever \(H_S\) holds its proper projections satisfy the new bounds, since
\(b^{j-|I|}a_{I\cup U}\le b^{|U|-(s-j)}\) for \(U\subsetneq S\setminus J\).
Recovering the original expansion uses signed weights of magnitudes \(w_I=b^{|I|-j}\). Their sum \(W=(1+1/b)^j\) is between one and \(e^{1/4}\), since the term \(I=J\) has weight one. The elementary inequality
\[
       \min(1,|\textstyle\sum_I \pm w_I y_I|)^2
                 \le 2W\sum_I w_I\psi(y_I)
\]
follows by separating \(|y_I|\le1\) from larger terms and using Cauchy–Schwarz on the former. Consequently every such slice has \(\int F^2\le 4(A d/b)^{s-j}\), also valid at \(j=s\) by clipping.

Write \(T=\int\beta_S^a F\), \(R=\|\prod_i P_i F^2\|_p\), and take \(C_0\ge1\) from (3). As in (5)–(6), retaining the slice bounds,
\[
  T\le e b^{-s} C_0^s d^{s/2}\sqrt R,\qquad
  R\le T+ 2 d^{s/2}\sqrt R
           \sum_{j=1}^s\binom sj C_0^j(A/b)^{(s-j)/2}.
\]
For \(R>0\) divide the latter by \(\sqrt R\) and substitute in the former. The ratio \(T/(d/b)^s\) is at most
\(e^2 C_0^{2s}+2 e C_0^s(C_0+\sqrt A)^s\), bounded by \(A^s\) for \(A=(100C_0)^2\). This proves (13), including the base case. The proof also works at \(2p\) with \(d\) doubled.

### Removing coordinates and retaining their factorials

On good leaves the right side of (8) can be replaced by
\[
         C_1^j j!\, d^j\sum_{R\subseteq W} b^{|W|-|R|}
                                    a_R1_{E_a(R)},\qquad j=|U\setminus W|.
\]
If \(a_W<e^{-p}\), integrate \(a_U\) without its indicator and use \(e^{-p}\le d^j\) and the empty summand. Otherwise relax dominance of \(U\) by comparing only with sets containing \(W\). The integral with this relaxed condition is bounded by \(C_1^j j!\,d^j a_W\), as follows. For \(j=0\) it is equality. At a point satisfying the relaxed condition choose a maximizer \(R\) of \(b^{-|R|}a_R\) over \(W\subseteq R\subsetneq U\). Put \(t=|U\setminus R|\). This \(R\) obeys relaxed dominance relative to \(W\), and \(a_R\ge a_W\). Fix \(x_R\) and divide its section by \(b^t a_R\). Its supremum is at most \(e^{2p} b^{-t}\). On the selected region it satisfies all the proper projection bounds in (13). Its centered expression is at least \(a_U/(2b^t a_R)\ge1/2\). Since \(\psi(v)\ge v/2\) here, (13) bounds the integral of \(a_U\) on this region over the free symbols by \((C_2 d)^t a_R\). The factor \(b^t\) cancels. Induct on \(j\) for this \(R\) and sum over choices. The ratio to the claimed bound is at most \(\sum_{t=1}^j (C_2/C_1)^t/t!\le1\) for sufficiently large \(C_1\). Maximizing \(b^{-|R|}a_R\) on subsets of \(W\) now bounds \(a_W\) by the displayed sum.

For (11) write \(s=|S|,\ u=|U|,\ v=|V|,\ z=|S\setminus J|\). Its right side can be taken to be
\[
                    2e^{1/2}(A d)^z b^{2s-u-v-z}a_U c_V .
\]
Indeed for \(I\subseteq J\) divide the section fixing \(x_I\) by \(a_U b^{|I|+z-u}\), at least \(b^z\). On this region its projections have the bounds in (13) even for the full projection by maximality of \(U\). Its centered expression has magnitude at most \((1+1/b)^z<2\). Thus the squared integral on the region is at most \(2(A d/b)^z\). Restoring the section factors and using the triangle inequality costs \(a_U b^{s-u}(1+1/b)^{|J|}\) in the square-root estimate. Repeat for \(c\) and use Cauchy–Schwarz. For \(z=0\) use the direct pointwise estimate.

For the joint induction put \(w=|U\cap V|,\ j=|U\setminus V|,\ l=|V\setminus U|\). Maintain
\[
       E[1_{\rm good}Z_{U,V}]\le
              L^w w!\,F_0^{j+l} j!\,l!\,d^{w+j+l},
       \qquad L=C_3 b,
\]
where \(F_0\) then \(C_3\) are sufficiently large absolute constants. Induct on \(u+v\), starting at the empty pair. For unequal sets swap sides to have \(j\ge l\). Apply the improved (8) to \(U\) at \(W=U\cap V\). A term dropping \(a\) coordinates from \(W\) in the resulting sum has new common size \(w-a\) and new one-sided sizes \(0,l+a\). Dividing by the desired bound and summing gives at most
\[
   (C_1/F_0)^j\sum_{a=0}^w \binom{l+a}{a}(b F_0/L)^a
       \le (C_1/F_0)^j(1-b F_0/L)^{-l-1}\le1.
\]
Use \(F_0\ge4C_1,\ C_3\ge4 F_0\) and \(j\ge1\).

When bounding the equal pair \(S,S\), partition as in (11). For fixed sizes the number of ordered pairs of maximizing sets is \(s!/(w!j!l!z!)\). The factorials in the induction cancel exactly. Summing all terms except \(U=V=S\), the ratio of the total absolute contribution to \(L^s s! d^s\) is bounded by
\[
    2e^{1/2}\left[(1-F_0 b/L)^{-2}\exp(A b/L)-1\right]\le1/16
\]
on enlarging \(C_3\). The omitted-leaf contribution is at most \((2M)^k2^h e^{-p}\le n^{-k}\le L^s s!d^s/16\). As before the mean-zero identity and positivity on the remaining region close the induction and give \(E|g_S|\le L^s s!d^s\). Since \(b=4k\) and \(k!\le k^k\), this proves (12).

## One pool of hidden pairs and a signed margin

Here is a stronger use of (12). Let a real score be a sum of branches of communication cost at most \(h\) with \(\sum_j B_j\le B\), where \(B_j\) bounds the absolute contribution on every input and tape. Put \(B\ge2\), \(k=\lceil\log_2 B\rceil+6\). Suppose for every input the expected score belongs to \([1,C_*]\) on positive targets and \([-C_*,-1]\) on negative targets. Then
\[
               C_* k^4 (h+k\log(2N))=\Omega(N).                 \tag{14}
\]
In particular constant-error Boolean outputs qualify after a fixed affine rescaling. No individual branch need be sound, and the terms may cancel. For polynomial \(B\) this gives a nearly linear tradeoff between the communication per branch and the score range. Even an exact signed threshold is covered if the dynamic range after scaling its smallest margin to one is included. The factor \(C_*\) matters. For one public target with a pair of lists, each Alice row can send its symbol and Bob can report how many partners it has. For Boolean existence each can report just one bit. Twice their Boolean sum minus one has the required signs with range \(O(N)\).

**One pool.** Use the original target embedding, now with \(m_0=\lfloor(N-1)/2\rfloor\) entries in each of two lists and any remaining row an independent public symbol. For \(0\le j\le r=\lceil1000 C_* k^2\rceil\) plant \(j\) common symbols at uniform ordered distinct locations on each side, independently choosing the two location lists. Plant values independently uniformly, allowing coincident values. The other entries are independent uniform. Let \(q(j)\) be the expected score. Assume \(N\ge16r\) since otherwise (14) already holds. We have \(|q(j)|\le C_*\), \(q(1)\ge1\), and \(q(0)\le-1+O(C_*N^2/M)\) by the union bound on accidental hits.

Let \(\Delta q(j)=q(j+1)-q(j)\). For \(0\le j\le r-k\), fix the first \(j\) planted locations and symbols publicly. Partition the remaining locations on each side independently and uniformly into \(k\) named groups of size \(n_j=\lfloor(m_0-j)/k\rfloor\), plus leftovers. Give leftover symbols independent public values. For any subset of groups, planting one random pair in each of those groups gives, after averaging the partitions, exactly the additional uniform ordered locations of that many plants. This follows by permutation symmetry on each side. Therefore the averaged signed product in (12) is precisely the \(k\)-th forward difference of the input laws. Fixed group placements merely relabel inputs for the protocol. As \(n_j\ge N/(4k)\),
\[
      |\Delta^k q(j)|\le B\left(C_4 k^3
                       \frac{h+k\log(2N)}{N}\right)^k .
\]
Only order \(k\) is needed, even though there are \(r\) possible plants.

**Interpolation.** Put \(P(x)=\sum_{l<k}\binom{x}{l}\Delta^l q(0)\). Repeated summation of forward differences, or induction by Pascal's identity, gives
\[
 q(j)-P(j)=\sum_{u=0}^{j-k}\binom{j-1-u}{k-1}\Delta^k q(u).
\]
The sum is empty for \(j<k\). Consequently the uniform error at the grid points is at most \(\binom rk\max|\Delta^k q|\). If the left side of (14) were below a small absolute multiple of \(N\), the bound \(\binom rk\le(er/k)^k\) would make this error at most \(B2^{-k}\le1/64\). The polynomial then has magnitude at most \(2C_*\) on the integer grid and changes by more than one between 0 and 1 for large \(N\). On \([0,r]\) the maximum magnitude is at most \(2C_*+\|P'\|_\infty/2\), using the nearest integer. Markov's polynomial inequality gives
\(\|P'\|_\infty\le (2k^2/r)(2C_*+\|P'\|_\infty/2)\). Rearranging gives \(\|P'\|_\infty\le4/999<1\), a contradiction.

### Distinct symbols suffice

The proof of (14) can use only **all-distinct** Match3 inputs. Put \(R=\lfloor N^4/100\rfloor\) for large \(N\). Encode the \(m_0\) symbols on either side over the alphabet \([0,R)\) as
\[
  4R+x,\qquad 12R-y,\qquad q=-16R,\qquad
                 25R\text{ for the possible one pad}.
\]
Take residues modulo \(N^4\). All signed sums have absolute value below \(N^4\). Without the target all summands are positive. Two or three copies of the target give a negative sum. For exactly one target the other two must be one from each list, with \(x=y\). Distinctness thus requires only separate injectivity of each list, even with many plants. Each index policy gives the same answer.

Use the original independent sampling and planting on this alphabet. For each branch privately check injectivity of one's whole list on each side, exchange the two flags, and use score zero on failure of either check. The bound on the branch and the protocol cost apply on the full product space, with two extra bits. No state of a network outside its promise is needed. At every \(j\), within each side the \(m_0\) symbols remain independent uniform, so the rejection probability is at most \(2\binom{m_0}{2}/R\). In (14) this changes \(q(1)\ge1\) to \(q(1)\ge1-O(N^{-2})\), and \(q(0)\le-1+O(C_*/N^2)\) still holds. The argument uses \(C_*\le N\) in the nontrivial case. All forward differences refer to the same modified protocol. This avoids conditioning the underlying product law in (12).

### Combining many comparisons into one reliable transcript

On these finite inputs any adaptive sequence of \(L\) two-party real comparisons can be evaluated with full-transcript failure at most \(\delta\) by a public-coin protocol of worst-case cost
\[
                 O(L\log(2N)+\log(2/\delta))\text{ bits}.
\]
At each comparison, conditional on the previous public path, rank the two finite ranges together, preserving equality. Both parties use strings of the same length \(d=O(N\log(2N))\), since a party has at most \(N^{4N}\) possible lists. On invalid paths extend functions by defaults. No efficiency of local computation is needed.

Search for the longest common prefix length in \([0,d]\) by binary subdivision. At a singleton \(\ell<d\) send the next bit from each side, which must differ on a correct path. Record both bits, and at \(\ell=d\) record equality. Continue at the next comparison. Pad to a common depth \(d_0=O(L\log(2N))\) and append an infinite chain to each terminal node. The following tests recognize membership on the unique true path.

* Check all completed unequal next-bit claims locally, including the requirement that the two claimed bits differ. Each party sends a validity flag.
* Test equality of the concatenation of the claimed equal prefixes from all completed comparisons, also including the first \(l\) bits of the current pair if the current interval is \([l,r]\).
* For a current interval with \(r<d\), test inequality of the first \(r+1\) bits.

These conditions are necessary and sufficient by induction over completed comparisons. At a terminal chain there are only the completed checks. Test equality by twelve independent public parity fingerprints and one returned bit. Use fresh coins for every test. Move up if a check fails, staying at the root if needed. Otherwise take the next step down by one more prefix test, the exact next bits, or a deterministic move. Each step costs a constant and has conditional probability at most \(3/4096\) of any fingerprint mistake. Define progress as the depth of the last true-path ancestor minus the distance to that ancestor. Each good step adds one, and any step loses at most one. After \(u=2d_0+2\lceil\log_2(1/\delta)\rceil+2\) steps, fewer than \(u/4\) bad steps imply progress greater than \(d_0\) and hence the correct transcript. Failure has probability at most \(2^u(3/4096)^{u/4}<\delta\). Terminate with a default value if no terminal chain has been reached. This use of noisy search charges the high accuracy once for the entire branch.

### Consequence for an arbitrary first layer followed by sparse layers

Even when the **absence** of a sender matters and no one knows how many senders are active, a constant cap on their number at each of constantly many later layers forces cost \(\widetilde\Omega(N)\) with bounded error. The first layer can be unrestricted. This strengthens the square-root conclusion from the norm argument in this regime.

Apply [the signed expansion for unknown active counts](sparse_layers.md) with \(K=\prod_{a=2}^D(1+B_a)\). For the output sign the sum of branch bounds is at most \(B_0=(1+2N)^{K-1}\). Use failure \(\delta=1/(1000B_0)\) separately for each branch. The resulting total expected error is at most \(1/500\). With error at most \(1/3\) before simulation, multiplying the signed sum by four gives expected signed margin at least one and magnitude at most five. Use \(B=4B_0\), \(k=O(K\log(2N))\).

First exchange the at most \(K\) requested input symbols in \(O(K\log(2N))\) bits. For internal floors with bounded ticks the remaining cost is \(O(KJ)\), for \(J=H(m+1)(p_{\rm word}+\lceil\log_2(2N)\rceil)\). For exact means and per-head monotone output rounding, the remaining \(O(KHmp_{\rm word})\) comparisons cost \(O(KHmp_{\rm word}\log(2N)+\log(2/\delta))\) bits by the joint simulation. In either convention (14) gives
\[
       K^5(J+\log(2N))\log^5(2N)=\Omega(N).
 \tag{15}
\]
For the internal grid one can keep \(K^5\log^4(2N)(J+\log^2(2N))=\Omega(N)\). These implications include positional models and require no assumption on the representations of a later local map.

For the Boolean disjointness embedding one can improve (15) to \(K^3(J+\ell)\ell^3=\Omega(N)\), with \(\ell=\log_2(2N)\), using [the cancellation argument](checkerboard.md). It uses special correlated input laws, so it does not replace the large-alphabet estimate (12).

In particular **polylogarithmic** \(K\) still forces nearly linear resources up to logarithms. For larger \(K\) take the better of this and the square-root product bound in the other proof. This does not apply to a top-\(k\) policy whose active test compares a source against the entire list. It also does not apply to general dense softmax. The distinct-symbol modification above requires the sparse cap only on the distinct hard inputs for every tape.
