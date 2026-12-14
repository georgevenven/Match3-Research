# A simultaneous integer sketch for the whole first layer

The point of this reduction is that the linear sums can be chosen **before the target is known**, on the data rows. It preserves exact rounding on a high-probability set, including ties. It applies when the second layer has an arbitrary decoder. It does not prove a lower bound for that decoder.

## 1. A finite statement

Let \(X_1,\ldots,X_s\) be independent. Each takes values in a finite alphabet with at most \(L\) letters, all having probability at least \(\lambda>0\). For a table \(w=(w_{j,c})\), put
\[
                     Z(w)=\sum_{j=1}^s w_{j,X_j}.
\]
Consider a list of \(Q\ge1\) tests, each comparing \(Z(w)\) to any specified real number. Either strict inequality or equality is allowed. After subtracting a known constant in each test we may fix one reference letter per index and set its coefficient to zero. Let \(d\) be the dimension of the span of the resulting coefficient vectors. Fix \(0<\epsilon<1\). All tests can be decoded simultaneously from at most
\[
 d(L+1)\left\lceil \lambda^{-1}
        \ln\left(8Q(1+sd)/\epsilon\right)\right\rceil              \tag{1}
\]
integer sums \(Z(a)\), each with coefficients in \(\{-1,0,1\}\), except on a set of probability at most \(\epsilon\). The sums lie in \([-s,s]\). The decoder and the coefficients of the sums can depend on the distribution, tables and tests. There is no bit or separation hypothesis on the real entries. In particular \(d=0\) permits an empty sketch.

**One test direction.** Put \(\alpha=\epsilon/(8Q(1+sd))\). Let \(\rho_w\) be the smallest radius of a closed interval with mass at least \(\alpha\) under \(Z(w)\). This minimum exists by finiteness. Greedily take a maximal list of entries from different indices with all subset sums separated from one another by strictly more than \(2\rho_w\). At each selected index the chosen letter and the reference letter contain a mixture component of mass \(2\lambda\) that picks the two equally. Expose the component indicators, all other indices and all residual draws. If \(l\) binary choices remain, every interval of radius \(\rho_w\) gets conditional mass at most \(2^{-l}\). Independence and averaging give
\[
                        \alpha \le (1-\lambda)^{\#\text{list}} .
\]
The case of a deterministic alphabet needs no selected letter. Otherwise the list length is at most the ceiling in (1). Maximality expresses each entry at an unselected index within \(2\rho_w\) of a signed sum of the chosen entries with coefficients \(0,\pm1\). Indeed adding the entry makes two subset sums too close, and the new entry must occur on just one side. At selected indices include every letter exactly, costing at most \(L\) further dictionary entries per selected index. Grouping the coefficients by dictionary entry gives the claimed integer sums and reconstructs \(Z(w)\) to error \(2s\rho_w\). The reconstruction is exact if \(\rho_w=0\).

**All directions together.** Select a basis among the directions of radius zero. In the quotient by their span choose a maximum-volume basis from the images of \(w/\rho_w\) for the remaining directions. Volume may be taken in any fixed Euclidean coordinates on the quotient span. By determinant replacement, the coefficients for every scaled direction have absolute value at most one. Lift to the chosen original directions, including the exact ones. The resulting error at \(w\) is at most \(2sd\rho_w\). There are at most \(d\) selected directions altogether. This proves (1).

For \(\rho_w>0\), failure is possible only within \(2sd\rho_w\) of the threshold. Cover this closed interval by at most \(4sd+2\) intervals of radius \(\rho_w/2\). Each has mass below \(\alpha\), even for an atomic distribution. The union bound over all \(Q\) tests finishes the proof. There is no approximation of a zero-radius tie.

**Counts.** If the contribution at index \(j\) is \(L_j w_{j,X_j}\), with all \(L_j\) independent uniform on \([T]\) and independent of the \(X_j\), take \(T\ge2\). Use the original vectors of coefficients without subtracting a reference letter. At a selected index expose the chosen-letter event and the consecutive count pair \((1,2),(3,4),\ldots\), with a singleton if needed. A fair increment of the chosen coefficient remains with probability at least \(2\lambda/3\). Replace \(\lambda\) in the ceiling by \(\lambda/3\), and \(s\) in the logarithm and range by \(sT\). The sketch sums are now \(\sum_j L_j a_{j,X_j}\), still with ternary coefficients. The reconstruction error before quotienting is at most \(2sT\rho_w\). A filler count determined by total length introduces no independent variable. Subtract the contribution of the filler from each variable coefficient and use a known offset.

## 2. Consequence for any second layer

Take independent fair bits, or alternatively either count model of Section 1 with constant \(L,\lambda^{-1}\). The data are the corresponding fixed alternatives of each symbol. Append one target from a public polynomial-size list \(\mathcal T\) of *possible* addresses. One address occurs on a particular input. Use \(sT\le N\), with a fixed pad symbol accounting for the remaining positions. Allow arbitrary learned tables, local computation and a fixed tape. At each first-layer receiver, each of \(b\) scalar coordinates is an exact mean with a positive denominator, followed by a monotone quantizer with at most \(N^a\) attainable outputs on each address. There can be arbitrary processing and mixing after this rounding. The receiver and the sender determine the coefficients before normalization, as in [the position-free primitive](../../work/PosFree.lean). An ordinary deterministic grid meets the monotonicity condition.

Fix a possible data symbol \(z\), whether present or absent. Its variable numerator and denominator have two real coefficient vectors \(u_z,v_z\) for a given coordinate. The target and the fixed part of the pad contribute offsets depending on the address. All cuts use the directions \(u_z-\theta v_z\) and lie in a two-dimensional space. On a finite range the quantizer can be specified by its adjacent changes, allowing tests at either endpoint. If counts are fixed and the receiver symbol itself depends on a bit, enumerate its possible values and include the bit. A position-free symbol with several copies requires one record and its count. Absent symbols can be suppressed by the decoder. Applying (1) with a union bound over symbols, coordinates, and addresses gives the following.

**Reduction.** Suppose \(s, b, |\mathcal T|,L,\lambda^{-1}\) are polynomially bounded in \(N\), with \(L,\lambda^{-1}=O(1)\) for the stated size estimate. For each data or filler symbol there is a list of
\[
                  O_{a,A}\big((b+1)\log(2N)\big)
\]
ternary linear sums, independent of the address, determining its simultaneous first-layer records for **all** addresses with overall failure probability at most \(N^{-A}\). The implicit constant also depends on the fixed alphabet and polynomial bounds. For the target receiver itself allow one such list **per address**. This includes the contributions of the target to its own reads. The single good event works for all these lists, including every possible target. The local decoder may use the address as well as the sums. Each sum needs \(O(\log(2N))\) bits. For a random tape use its own lists and average the failure probability over the tape.

On this good event the entire next layer can be run without alteration. For instance, at the target, before its local map and output quantization, each exact read is
\[
  \frac{F_{t,*}(A_t)+\sum_z F_{t,z}(A_t,S_z)}
       {D_{t,*}(A_t)+\sum_z D_{t,z}(A_t,S_z)} .                     \tag{2}
\]
Here \(S_z\) denotes the worker sums, \(A_t\) the fresh target sums, and \(F,D\) include multiplicities and vanish for absent workers. Both lists are linear in the independent contributions. The decoder can evaluate the same pairwise interactions and nonlinear activation functions. There is no bound on the dynamic range and no lower bound on distance from a cut. A second layer with internal floors first obtains its denominator, and then uses this extra scalar argument in each product. Such a layer is also exactly reproduced on the good event. In contrast, a first layer with a separate probability floor per sender can have a new coefficient vector for each denominator. The two-dimensional argument at that layer would then require an additional hypothesis on the span.

A distributional lower bound robust to the stated failure probability against the more general model (2) with fresh \(A_t\) and arbitrary final decoding would suffice on the corresponding input distribution. If a hard law is obtained by conditioning on an event of probability at least \(N^{-c}\), one may first choose \(A\) larger by \(c\). An exponentially rare restriction is not justified by the polynomial error guarantee.

## 3. An extension of the signed bound

In [smoothing.md](smoothing.md) the shared record comes from \(b\) read rules with fixed variable parts. Replace it by any number of polynomially many target-dependent read rules, counting all addresses together, provided that their variable **cut directions** have joint span at most \(2b\). Include the sender self term using this record. The lists in Section 1 give \(O_{a,A}(b\log N)\) sums for this entire record, exactly the input required by Sections 4–6 of that proof. This can also be used with no relation at all between the cuts at different targets. For instance, the query-specific weights and weighted values can vary with the query through an arbitrary basis of \(b\) linear statistics. The relevant dimension is the span of the variable coefficients after exponentiation, value multiplication and pad subtraction. It is not the dimension of the logits.

More generally, use arbitrary classes of addresses, charging the span bound \(2b\) separately within each class. In the notation and with the constants in that proof, at \(b\le N^\beta\) the joint dimension for the mixed correlations within one class is at most \(nN^{0.92+o(1)}\). The projection lower bound is \(\Omega_a(1/\log^2 N)\) **per address**. Summing disjoint classes and using \(n=N^{0.97+o(1)}\) shows that \(N^{0.05-o(1)}\) classes are necessary. In particular even \(N^{0.04}\) unrelated target subspaces are allowed in the lower bound. The constants are uniform when the total number of comparisons is bounded by one fixed polynomial. Polynomially small error as specified in [smoothing.md](smoothing.md) works by summing just the good addresses. An unrestricted fresh target rule exceeds this assumption on the two-index test family.

## 4. Why one cannot just charge the logits

Use \(g\) distinct query addresses and \(g\) variable labels. With scalar scores \(s_{ij}=i\log(j+1)\), \(0\le i,j<g\), the weights form an invertible Vandermonde matrix. Put the pad key and value at zero and give **every** data label value one. The comparison against \(1/2\) has coefficient \(((j+1)^i+1)/2\) per label after pad subtraction. The extra all-ones row is already the \(i=0\) row of the Vandermonde and doubles it. The resulting matrix still has rank \(g\). One may instead take rational logits \(s_{ij}=ij\), with nodes \(e^j\), so this obstruction does not require irrational model parameters. This is a statement about coefficient span. It need not imply that this many bits of information survive the quantizer.
