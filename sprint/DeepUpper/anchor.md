# A constant number of coordinates at deterministic \(O(N\log N)\) fractional bits

**Theorem.** For every \(N\ge3\), at \(M=N^4\) there is a deterministic position-free solver with
\[
       D=8,\qquad H,m=O(1),\qquad \log_2 S=O(N\log N),
       \qquad |\mathcal A|=N^{O(1)} .
\]
It solves all rows on every multiset, with a version for each index convention. It uses exactly \(N\) rows and the internally rounded [fixed primitive](../../work/PosFree.lean). All logits are nonpositive. The local maps and embedding may be nonuniform. The constants in this existence result are large.

This reduces the width and head count of the [six-layer construction](polynomial.md) to constants, at the cost of two layers. It costs \(O(\log N)\) under a charge only for indices in the common trace alphabet \(\mathcal A\). It costs \(O(N\log N)\) when the actual fractional bits are charged. The short-word square-root construction still costs less. The distinction arises because the arithmetic can operate on a long number even when very few different numbers are ever stored.

The new ingredient is a scalar head reading an arbitrary polynomial-size integer sum at one of \(N\) possible addresses per receiver. An input label of small multiplicity takes most of the normalized mass and supplies a reference. Every other sender has a common small baseline weight. Rounding the weighted values before summation reveals successive digits of the sum. If no such label exists, the support is small enough to use a deterministic list of modular tests separately.

## 1. Grid conventions

Write \(c_y\) for the multiplicity of a present label, \(d\) for the number of distinct labels, and \(p\) for a prime between \(4M\) and \(8M\). Put
\[
 b=\lceil N^{1/8}\rceil,\qquad D_0=2b^{80},\qquad
 G(c)=2^{40}c D_0^6 N^{12}p^8.
\]
Here \(D_0\) is a radix parameter, independent of the number of layers. A label \(y\) is light if \(8b c_y\le N-c_y\). If one exists, choose the least light label as the reference \(\star\). Put \(c=c_\star,\ a=N-c\). Thus \(c/a\le1/(8b)\). If there is no light label, \(d<8b+1\) by summing the strict reverse inequality.

Use a single grid \(S=T^2,\ T=2^{96L}\), with the least positive integer \(L\) such that \(T\ge G(N)^{80N}\) and the small-support grid bound of Section 4 also holds. All scores below use exact dot products of features on this grid. Query and key scalars truncated to multiples of \(1/T\) have products on the grid. Integers, including the coefficients in equality tests, have \(O(\log N)\) integer bits. All the value tick constants used below are positive or signed integers of absolute size less than \(S\), apart from the ordinary polynomial-size integer payloads. The equality heads in [polynomial.md, Section 1](polynomial.md) recover common integers exactly and count nonempty matches. The sum of integer payloads on a set of known physical size is recovered by multiplying its returned mean by that size and rounding to nearest integer. This follows from the bound \(N^2\max|v|/S<1/2\) for all these data.

## 2. One packed integer sum using a light reference

Assume the reference exists. An ordinary sender \(y\ne\star\) knows a tuple \(s_y\) of constantly many polynomial-range integers, including its multiplicity. Fix a public nonnegative integer table \(f(i,s_y)\le N^8\) with addresses \(0\le i<N\). For a receiver requesting \(i\), write
\[
                    s=\sum_{y\ne\star} c_y f(i,s_y).
\]
Then \(0\le s\le N^9<b^{80}\). Take \(G=G(c)\), \(X=1/G\). The ideal query feature and ordinary sender key are
\[
    q_i=X^{4N+i},\qquad k_y=\sum_{j=0}^{N-1} f(j,s_y)X^{N-j}.
\]
Use the two-dimensional score
\[
  -\widehat l-\widehat q_i\widehat k_y,\qquad
  l=\ln((D_0-a)/c)
\]
on each ordinary sender, with all three scalar truncations downward to \(1/T\). The reference has key and offset zero and consequently score zero. A constant query coordinate implements the offset. These are fixed matrices applied to features made by the preceding local map. The ideal zero-perturbation weights, per physical row, are \(1/D_0\) on ordinary senders and \((D_0-a)/(cD_0)\) on the reference. In particular the denominator is positive.

On this **one** head use 80 value slots. For \(j=1,\ldots,80\) set
\[
 \alpha_j=D_0/b^j,\qquad C_j=D_0\alpha_j G^{5N},\qquad h_j=\alpha_j/2,
 \qquad V_j=(C_j+h_j)/S.
\]
All senders store the same value features on this input since the reference multiplicity is known to all of them. The projection onto each slot is fixed. Write \(Y_j\) for the output in ticks.

### What the product floors reveal

Write \(w_y\) for the ideal baseline weights, \(u_y=q_i k_y\), with \(u_\star=0\), and \(\bar u=\sum c_y w_y u_y\). The linear part of the ideal normalized weight at this sender is \(w_y(1+\bar u-u_y)\). Consider the terms in \(C_j w_y(1+\bar u-u_y)\) with **strictly positive** powers of \(G\). These evaluate to integers \(I_y\) because \(cD_0\mid G\). Their weighted sum is \(C_j\), since the perturbation terms sum to zero as a polynomial. The terms with power zero, including the uniform-in-the-perturbation term \(h_j w_y\) from the shift, are
\[
   \begin{cases}
     (s+1/2)/b^j-\alpha_j f(i,s_y),&y\ne\star,\\
     (D_0-a)(s+1/2)/(c b^j),& y=\star.
   \end{cases}                                                     \tag{1}
\]
Only the first line needs to be separated from integer cuts.

For clarity, the actual argument of each product floor differs from \(I_y\) plus (1) by less than \(\varepsilon=1/(100D_0)\). The coefficient norm of a perturbation \(u_y\) is at most \(N^9\), and \(u_y\le u_*=N^9G^{-4N}\). The negative powers from the linear terms cost at most \(2D_0^2N^9/G\). The nonconstant part arising from the shift costs at most \(4D_0u_*\). The normalized weight as a function of complex \(z\) multiplying all the \(u_y\) is
\(w_y e^{-z u_y}/\sum_z' c_{z'} w_{z'} e^{-z u_{z'}}\), where the sum is over sender labels. On the circle of radius \(1/(2u_*)\) its absolute value is less than 5, because the baseline masses sum to one. Thus the tail after the linear terms, multiplied by \(C_j\), costs at most \(40D_0^2 G^{5N}u_*^2\). Rounding the offset and features, and taking the exponential and normalized-weight floors, changes each normalized weight by at most \(12N/T\). Indeed every unnormalized entry changes by at most \(3/T+1/S\), both denominators are at least one from the reference, and the final weight truncation costs less than \(1/S\). Its contribution is at most \(24ND_0^2 G^{5N}/T\). These four bounds sum to less than \(\varepsilon\) with the displayed \(G,T\).

Put \(r_j=\{(s+1/2)/b^j\}\), using fractional part in \([0,1)\). It lies at distance at least \(1/(2b^j)\ge 1/D_0\) from any integer. Thus the ordinary fractional pieces in (1) never cross a cut. The reference contributes at most \(c\) unknown fractional parts, regardless of ties. Using also that the ideal terms in (1) sum with multiplicities to \(h_j\), we obtain
\[
          \left|\frac{C_j+h_j-Y_j}{a}-r_j\right|
                        \le (c+N\varepsilon)/a < 1/(3b).             \tag{2}
\]
For example, summing the actual differences from the ideal floor arguments gives at most \(N\varepsilon\), and one can use the exact floors of (1) on the ordinary senders. If the lower \(j-1\) digits \(s_0=s\bmod b^{j-1}\) are known, the next digit is the nearest integer to
\[
 b\left(\frac{C_j+h_j-Y_j}{a}-\frac{s_0+1/2}{b^j}\right).
\]
This recovers the complete \(s\) in one local computation. Rounding in the opposite order would lose this information.

A separate uniform head can simultaneously broadcast any constant tuple associated with the reference. For each coordinate put its integer payload on the reference copies and zero elsewhere. Recover the exact physical sum and divide by \(c\). The receiver then adds \(c f(i,s_\star)\) if the reference is included in the required sum. For a distinct-label sum of a table \(f_0\), use \(f=\lfloor(N+1)f_0/c_y\rfloor\) and take the ceiling after division by \(N+1\), exactly as in [polynomial.md](polynomial.md). The tables used below have \(f_0\le p\) and hence \(f\le N^8\) for \(N\ge3\).

## 3. Addressing without logarithmically many prefix heads

Use the four base-\(N\) digits of a label, most significant first. At the first layer use the repeated-witness tests of [polynomial.md](polynomial.md), including the self-copy, and one equality head per proper prefix length \(0,1,2,3\). An integer prefix and its square are embedding features. At each such prefix obtain its population \(P\) by the factorial count code. Also recover the sum of labels in the prefix as an integer mean multiplied by the population just obtained. All rows at that prefix agree on \(P\).

For each digit, layer two restricts one packed bit head to the matching preceding prefix by adding the equality score \(-(1+\log_2 S)(\mathrm{prefix}_t-\mathrm{prefix}_y)^2\). Off that prefix, the exponential is exactly zero after flooring. On the prefix ask for the number of **physical** rows whose next digit is less than the receiver's next digit. Ask also, on a separate head, for the same count restricted to light senders. These are the bit tables of [polynomial.md, Section 2](polynomial.md) with \(N\) possible digit requests, depths \(4N+i,N-j,5N\) unchanged, but population \(P\) in the mean, multiplier \(P G^{5N}\), and the three shifts \(0,1,2\) taken modulo \(P\). Use \(G=G(P)\). Every matching sender knows \(P\) and stores the corresponding value features. The proof of the bit table uses only \(P\mid G\), at most \(N\) terms and a perturbation at most \(NG^{-4N}\). Its error remains below \(1/(4N)\). The zero-versus-\(P\) ambiguity resolves to zero, since the receiver itself does not pass either strict digit inequality. For \(P=1,2\) bypass the vote. In the second case the other label is the prefix sum minus the receiver's label. A different label there has multiplicity one, so its light status is known exactly from \(N\). No row needs an index.

Summing these four counts gives the number \(i_y\) of physical rows of smaller label, and the analogous light-row count. The \(i_y\)'s are distinct across different labels, with values in \([0,N)\). The reference is exactly the light label with light-row count zero. In layer three broadcast its multiplicity as the sum of the reference flag, obtaining zero if none exists. In a second slot broadcast \(\lfloor(N+1)/c_y\rfloor\) from each sender, recovering \(d\) by the ceiling formula.

In layer four, if there is a reference, each row asks for the number of **distinct** labels with \(i_z<i_y\). The table is \(f_0(i,s_z)=[i_z<i]\) in Section 2, and the address is \(i_y\). This yields the distinct rank used for polynomial interpolation.

## 4. No light label

A fallback is needed for support size \(d\le d_0=8b+1\), including arbitrary, uneven large multiplicities. We specify the fallback on **all** inputs. Its accuracy is only needed in the no-light case.

Use \(\eta=10^{-5}\) and a list of \(R=\lceil C d_0\log(2N)\rceil\) different primes at most \(P=O(R\log(2R))\), for a sufficiently large absolute \(C\). The prime supply is the elementary Chebyshev bound. Fix also \(s_0=O(\log N)\) three-colorings of the full alphabet such that for each ordered triple of distinct symbols at least \(s_0/54\) colorings put the target in \(T\) and the other two, in either order, in \(Y,Z\). These exist by the color estimate and union bound in [hashes.md, Section 1](hashes.md).

For every prime \(q\), coloring, \(w\in\{0,1,2\}\), \(j\in\{0,1,2\}\), make one symmetric test with the color condition and
\[
        h'(t)+h(y)+h(z)=4P,\qquad h(x)=x\bmod q,\qquad
        h'(t)=4P+h(t)-(wM\bmod q)-jq .
\]
All representatives are nonnegative and at most \(5P\). For each \(w\), the equation selects at most one \(j\), and it selects one precisely when \(q\mid t+y+z-wM\). In fact the difference of the three residues and \(wM\bmod q\) is greater than \(-q\) and less than \(3q\). A true triple has a unique exact \(w\). It therefore passes at least \(R s_0/54\) trials. All nonzero differences have magnitude below \(3M\), hence each has at most \(\log_2(3M)\) distinct prime factors. For each \(t,y\), over the entire support, nonzero differences contribute at most \(3d_0s_0\log_2(3M)\le\eta R s_0\) hits. This also bounds excess hits on the true partner. The hypotheses of [hashes.md, Section 2](hashes.md) hold with its parameter \(R\) replaced by \(Rs_0\).

Use the dyadic multiplicity weighting, packing and two-sign floor test of that note. The following choices avoid any dependence on its asymptotic sphere lemma.

* There are \(s=9Rs_0(1+\lceil\log_2 N\rceil)\) indices including the multiplicity thresholds. Choose \(s\) distinct tags in \([D_1,2D_1)\) with \(D_1=10(s+1)^3\) having no solution to \(a_i+a_j+a_k=3a_l\) other than equality of all indices. Choose greedily. A newly forbidden integer is fixed by a choice of at most three old tags and a nonempty proper subset of the four positions for the new integer. The coefficient of the new integer is nonzero for every such proper subset. For a fixed number \(m\) of old tags there are at most \(4m^3+6m^2+4m+m\) forbidden choices including repetitions, less than \(D_1\).
* Use tag spacing \(Q=64P\), \(A=100QD_1\), the same two features and a **single** selected depth \(4A+8P\). In place of the three-term multiplier in that note use \(J'=G'^{4A+8P}\). Every hash offset in a product is nonnegative, and their sum is at most \(2(5P)+4P=14P\). Thus any contribution at the selected depth has exactly zero net tag coefficient. The surviving equation is exactly the one above. All linear depths remain in \([1.9A,2.1A]\).
* With \(B=2^{\lceil\log_2 N\rceil}\), use \(G'=2^{60}N^{10}BRs_0(1+s^2B)^4\), and require also \(T\ge G'^{8A}\). The estimates of [hashes.md, Sections 3–4](hashes.md) continue to hold with the identical proof, using \(8P\le A/100\). The result is an exact distinct-symbol flag when the support is small. Its output alphabet is polynomial on **all** inputs, by the centered tick bound.

Here \(A=O(d_0^4\operatorname{polylog}N)=O(N^{1/2}\operatorname{polylog}N)\). Consequently \(8A\log G'=O(N\log N)\), as required. Constants in this fallback make the theorem asymptotic even when small cases admit much shorter grids.

## 5. Layer count and trace

The fallback uses the counts and repeated-symbol data from layer one. It can run at layer two in parallel with prefix queries. Retain its bit by self-copy at later layers. The third layer makes the branch decision. If there is no light label, return the OR of the fallback flag and the repeated-label answer after carrying those bits through the remaining layers. Set the inactive branch's long features to zero on that case.

Otherwise the first four layers give \(d\), the physical and distinct ranks, \(c_y,c\), the label, the repeated-witness data and the reference flag. Layers five and six implement the evaluations and interpolation of [polynomial.md, Section 3](polynomial.md), replacing every bit-sliced distinct sum by Section 2 here. Each reference tuple needed for the current sum is supplied in parallel. This includes the reference's evaluation \(P(r_{i_\star})\) in layer six. Layers seven and eight use the placement and partner tests in [polynomial.md, Sections 4–5](polynomial.md). These already require only constant width and heads. The last head reads its \(d\)-dependent value constants from explicit input coordinates. For \(d\le2\) the repeated-label flag alone suffices.

Every use of a previous row word includes a self-equality head in that layer. All its payloads are polynomial-size integers. Large fractional coordinates are generated by the preceding local map from a constant tuple of these short words. Each block uses disjoint output slots across heads. Fixed projections pick the precomputed features, and unused slots are padded with zeros. The sizes, including the 80 slots and four digits, are independent of \(N\).

For each packed head the values are the same on the nonzero-mass set for each receiver. If that common value is \(V/S\) with \(|V|<S\), the sum of the normalized ticks is between \(S-N\) and \(S\). The individual product floors therefore yield an integer within \(N+1\) of \(V\). There are polynomially many possible \(V\)'s since each is determined by the public parameters and at most a constant number of polynomial-size integers. This bound also holds for the small-support test when its answer is ignored. The count, copy and other integer heads have polynomially many possible outputs by the arithmetic argument in [polynomial.md](polynomial.md). This proves the common polynomial trace alphabet bound, including all features, head coordinates and row states.

The theorem is for [FullHead.head](../../work/FullHead.lean). The same network does not implement the algorithm if only the final real mean is rounded. In that convention the constant-on-support values cannot expose the per-sender fractional pieces in (2).
