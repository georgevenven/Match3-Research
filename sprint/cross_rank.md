# What two layers require of the exponential weight matrix

A necessary condition on the first layer can be stated in terms of the matrix of **unnormalized** weights between two alphabets. Its approximation may ignore a sparse set of arbitrary entries, including the largest weights in every row. The argument works with ordinary dot products of growing dimension, arbitrary score spread and exact ties. This is a conditional rank criterion for networks, not a lower bound on all possible weight matrices.

## 1. Statement

Use the two-layer model, \(r,C,a,\epsilon\), numerical assumptions and success criterion of [piecewise.md](piecewise.md), **without** its rational sender hypothesis. Thus the input is position-free, repeated symbols are allowed, first-layer reads floor the real mean on an external affine grid, the range of each sender value is at most \(N^a\epsilon\), and each value table is shared across receivers for that read. No lower bound on value differences or on the distance to a cut is assumed. Write \(\ell=\ln(2N)\) and
\[
             \delta=N^{-40a-240}.
\]
Use alphabets \(A=4L+[0,L),\ B=12L+[0,L)\) for an integer \(L\) with \(100L\le N^4\). One can take \(L=\lfloor N^4/100\rfloor\).

For every tape and head, in each of \(A\times B\) and \(B\times A\), write \(S_{xy}\) for the score, \(W_{xy}=\exp(S_{xy})\). Suppose

* the exact score matrix has rank at most \(d\);
* there is a real matrix \(P\) of rank at most \(R\ge1\) with \(|P_{xy}-W_{xy}|\le\delta W_{xy}\) except on a set of entries \(E\). The matrix may have arbitrary signs and entries on those exceptions.

Let \(\omega\) be the expected total number of exceptional entries in the **union** over heads in both directions divided by \(L^2\). The tape may randomize every embedding and every matrix. Witnesses \(P,E\) are chosen from the tables before the input. Only the tape and the public model are needed to specify them. For a finite set of network tapes any choices work. More generally one may pick a measurable canonical choice for the finite matrix approximation problem, for example by semialgebraic choice on the weight entries, enforcing zero minors and closed relative intervals on a fixed complementary set and enumerating possible exceptional patterns.

Put \(F=C+r(1+d+R)\). For any fixed \(\eta>0\) the following are incompatible for sufficiently large \(N\).
\[
                 rF\le N^{1-\eta},\qquad
                 F\le L N^{-\eta},\qquad
                 \omega F\le N^{-\eta}.                          \tag{1}
\]
In particular for the full alphabets a necessary condition is
\[
             (r+N\omega)\,[C+r(1+d+R)]\ \ge\ N^{1-o(1)} .         \tag{2}
\]
When \(d,R=N^{o(1)}\) and \(\omega\le r/N\), this gives \(W_{\rm cost}\ge N^{1/2-o(1)}\) at \(C\le W_{\rm cost}\log^{O(1)}N\), \(r\le W_{\rm cost}\). A bound on the rank of the **scores** only does not suffice. In (1) a residual term of low rank in the scores may be exponentiated into a high-rank weight matrix.

## 2. Avoiding arbitrary sparse exceptional entries

Assume (1), and choose \(n=\lceil c_0 F\ell^8\rceil\). Thus \(n=o(L)\), \(\omega n=o(1)\) and \(rn/N\le N^{-\eta+o(1)}\). Match offsets from \([0,L)\) by an ordinary sum \(t\) chosen uniformly from the integers in \([3L/4,5L/4]\). For every such \(t\) there are at least \(L/2\) possible pairs for large \(L\). Sample an ordered list of \(3n\) of them uniformly without replacement.

A pair consisting of a specified left endpoint and a specified right endpoint of this list, even at the **same** list position, has maximum atom \(O(1/L^2)\). At the same position the two values specify \(t\), then a single pair. At different positions condition on \(t\) and use sampling without replacement, since each endpoint now identifies a full pair. Consequently the expected number of exceptional entries between all chosen endpoints over the choices of labels and tape is \(O(n^2\omega)=o(n)\). Fix labels and \(t\) attaining this bound in expectation over the tape, before either input string.

The first \(n\) pairs give the one-bit alternatives, the next \(n\) left endpoints and last \(n\) right endpoints the zero-bit alternatives, and the designated target is \(-16L-t\bmod N^4\). By [opposite.md, Section 2](opposite.md) this encodes non-disjointness for either reuse convention. Use \(S_0=2n+1\) positive slots with independent public counts \(1+c_i\), \(0\le c_i\le b=\lfloor N/S_0\rfloor-1\), uniform and independent of the tape. Fill with copies of the target, retaining the variable target slot.

For each tape identify every slot whose **sender** alternatives are incident to an exceptional entry at an opposite candidate receiver. Disclose its bit publicly. This costs \(o(n)\) bits in expectation, including entries at inactive alternatives. A disclosed sender is included exactly in all opposite computations, while its own state is still computed by its original owner. There is no requirement that the disclosed senders' states be public. Compute the target state publicly by individual comparisons as in [piecewise.md, Section 4](piecewise.md). All remaining weights on the two private cross blocks admit the announced relative approximation.

## 3. A single basis and the nearly constant case

Fix a read and Bob's undisclosed senders, with Alice as receiver owner. If there are none, Alice knows their contribution is zero. Otherwise Bob names an occupied one \(z\) and includes the following column features at each occupied \(y\), indexed over all Alice's candidate receivers \(x\):
\[
                 1,\quad v_y,\quad P_{xy},\quad P_{xy}v_y,\quad
                 U_{xy}=S_{xy}-S_{xz},\quad U_{xy}v_y.
\]
The column rank is at most \(b_1=2+2R+2(d+1)\). The subtraction by the named column does not depend on any missing feature. Name a basis of actual columns by their labels, chosen by maximum absolute determinant on a fixed maximal independent set of rows. Send the coordinates of the multiplicity-weighted sum in that basis to absolute error \(\delta\). All decomposition coefficients have magnitude at most one, so the cost is \(O_a(b_1\ell)\) bits. An arbitrary linear form on the features has maximum magnitude on actual columns at most \(b_1\) times the maximum on the named columns. Evaluation of its sum incurs error at most \(b_1\delta\) times the latter maximum. Apply the same procedure in the opposite direction.

Use the following notation for the analysis at a single receiver and cut \(\theta\):
\[
  \rho=1-\min_{\rm occupied}W_{xy}/\max_{\rm occupied}W_{xy},
  \qquad R_\theta^*=\max_{\rm occupied}W_{xy}|v_y-\theta|,
  \qquad \tau=N^{-10a-55}.
\]
Both extrema in this definition include all actual senders, even those outside Bob's undisclosed set. Alice knows the maximum \(U_0\) of \(|U_{xy}|\) over the **named** basis.

**If \(U_0>\tau\)**, then \(\rho\ge1-e^{-\tau}\ge\tau/2\). Use \(P_{xy}(v_y-\theta)\) and let \(B_1\) be its maximum absolute evaluation over the named columns. Since the relative error at all occupied unknown labels is at most \(\delta\), the weighted sum has an available error radius \(4Nb_1\delta B_1\), as in [piecewise.md, equation (3)](piecewise.md). With \(B_1\le2R_\theta^*\) and \(b_1=O(N)\) under (1), this is at most \(N^{-4a-14}\rho R_\theta^*\).

**If \(U_0\le\tau\)**, all occupied unknown labels have \(|U_{xy}|\le b_1 U_0=o(1)\). In units of \(W_{xz}\) write
\[
            e^{U_{xy}}(v_y-\theta)
              =(v_y-\theta)+U_{xy}(v_y-\theta)
                        +(e^{U_{xy}}-1-U_{xy})(v_y-\theta).
\]
Use the exact first sum, the rounded basis message for the middle sum, and drop the remainder. Write \(B_2\) for the maximum absolute evaluation of the middle form on the named columns. Since \(|e^u-1-u|\le 2|u|^2\) on \([-1,1]\), a computable error radius in original units is
\[
                        W_{xz}\big(b_1\delta+2N b_1^2 U_0\big)B_2 .
\]
For each named column \(W_{xz}|U_{xy}|\le 4\rho W_{xy}\). Indeed \(|u|\le2|1-e^{-u}|\) for small \(u\), and when \(\rho\le1/2\) any occupied weight is within a factor two of the maximum. For larger \(\rho\) the assertion follows from \(|u|\le\tau\). Thus this radius is also at most \(N^{-4a-14}\rho R_\theta^*\). If all scores coincide the radius is zero. In this branch only the exact low-dimensional **score** differences are needed.

The exact first sum is a shared unknown \(V_B=\sum_{\rm undisclosed}m_y v_y\) minus the known count times the cut. Divide by the known positive \(W_{xz}\) when comparing. Two private binary searches across polynomially many endpoints find every comparison with this scalar, including equalities, at \(O_a(\ell^3)\) bits per read. This is the ranked protocol of [piecewise.md, Section 4](piecewise.md). It applies because Bob's undisclosed set of slots is fixed publicly before the private strings are used.

## 4. Exact repairs

Both branches have exactly the error guarantee (4) of [piecewise.md](piecewise.md). Its five-direction argument bounds the probability of any unresolved cut at a fixed candidate receiver and read by \(N^{o(1)}/(b+1)\) over the independent counts. The case of identical values or equal weights costs no repairs. The selection of labels and the decision which bits to reveal involve no counts. All estimates for repair probabilities are made for fixed strings and tape on the original count cube.

Hence the expected repair cost is \(N^{o(1)}r n S_0/N=o(n)\). Disclosures also cost \(o(n)\) in expectation. The deterministic first-layer costs are \(O_a(r(1+d+R)\ell^3)\). Cap disclosures and repairs as in [piecewise.md, Section 5](piecewise.md), and finish the protocol at cost \(C\). For large enough \(c_0\) this contradicts the linear randomized communication lower bound for non-disjointness. This proves (1). In deriving (2), \(r\ge1\) and \(L=\Theta(N^4)\) make the middle inequality of (1) automatic under a fixed power saving in (2).

### Aligned variants

If \(E\) is empty there is no need to randomize the sum. One may use any two fixed disjoint tagged alphabets supplying \(3n\) disjoint complementary pairs at one target, with no other target pairs among them. The communication proof only uses the cross-block rank bounds on these alphabets. This version permits prescribed subcubes of the input bits. One may replace \(d\) by the rank of just the score **differences** from an occupied column throughout, adjusting the constant in \(b_1\).

