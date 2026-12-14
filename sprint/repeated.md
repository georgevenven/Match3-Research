# Repeated symbols and the precision of a first attention layer

Consider Boolean Match3 on exactly \(N\) rows modulo \(M=N^4\). The output at a specified row of value \(t\) is one iff two input rows sum to \(-t\). We allow reuse. The result also holds if the three indices must be distinct. Inputs may have repetitions. The target value varies with the input.

**Theorem.** The first layer is position-free and has \(r\ge1\) scalar head outputs in total. A scalar is a normalized exact mean with arbitrary positive weights \(w(q,y)\) and real values \(v(q,y)\), where \(q\) and \(y\) are the receiver and sender symbols. Each mean is rounded monotonically into at most \(K\) outcomes, with public intervals given the receiver and network coins. The interval endpoints may be open or closed. For `PosFree.outputGrid` these are head coordinates **before** summing the heads, so `TraceWords.Fits` suffices with \(r=Hm, K=2^p\). It suffices to bound the number of outcomes on all genuine length-\(N\) inputs at that receiver, since the domain is finite. Local maps are arbitrary and may retain the input symbol. Neither a score bound nor a separation from rounding thresholds is required.

Consider any public description of two local arrays, each indexed by at most N private bits on its own side. Suppose that, given the public first state of the target, the rest of the computation at that target can be simulated with \(C\ge1\) bits when Alice and Bob hold disjoint pieces of the first-state array and both know the ownership of every position. Allow worst-case error \(1/100\) in this simulation. For worst-input network success at least \(2/3\) on the specified row, even with public randomness, put \(\ell=\lceil\log_2(2N)\rceil\). Then
\[
                   K r^5 C\ell^{7/2}=\Omega(N).                  \tag{1}
\]
In the two-layer case the last layer may use positions, arbitrary local functions, and either of the following conventions.
* For exact softmax with public monotone per-coordinate output rounding into at most \(2^{p_2}\) outcomes, one can take \(C=O(1+H_2m_2 p_2\ell^2)\).
* For `FullHead.head` with internal floors and exponential and product ticks bounded in absolute value by \(2^{p_2}\), take \(C=O(1+H_2(m_2+1)(p_2+\ell))\). An alphabet bound on stored states alone does not bound the internal ticks.

Consequently for the usual positive common parameters, \(W=mpHD\) at depth two satisfies \(W=\widetilde\Omega((N/K)^{1/6})\). In particular first-layer output precision at most \(\alpha\log_2 N\) bits with fixed \(\alpha<1\) gives exponent at least \((1-\alpha)/6\) up to logarithms, with arbitrary first-layer logits. The proof gives no polynomial bound at \(K\ge N\). It uses repeated symbols in the hard input and external rounding in the first layer. It does not cover internal first-layer probability floors.

## The public construction

Reduce two-party non-disjointness on \(n\) bits. We may suppose \(K,r\le N\) and \(C\le N\), since otherwise (1) is immediate. Choose a large absolute constant \(A\), set \(L=\lceil Anr^2\rceil\), and assume \(2n+1+L\le N\). Write \(b=\lfloor(N-2n-1)/L\rfloor\). All samples in this section and the choices of multiplicities below are public and independent of the network tape and the two parties' private bits.

Sample a target \(t\), a list \(U_1,\ldots,U_L\) and, for each \(i\in[n]\), three symbols \(A_i^0,A_i^1,B_i^0\) independently and uniformly modulo \(M\). Define \(B_i^1=-t-A_i^1\). The two private slots of index \(i\) contain \(A_i^{x_i},B_i^{y_i}\), respectively. The target itself occupies one row. For each \(l\), a block of \(b\) public rows contains \(m_l\) copies of \(U_l\) and \(b-m_l\) copies of \(0\), where \(0\le m_l\le b\). Fill unused positions with \(0\).

For any fixed \(x,y\), an intersection always gives a valid match at \(t\). An accidental hit on a disjoint input has probability \(O(N^2/M)\). Indeed among all symbolic pairs of options, samples, zero and target, the only formal identities \(t+u+v=0\) are the intended opposite choices \(A_i^1,B_i^1\). A nonidentity fixes an independent uniform variable up to at most three possibilities, even for a composite modulus. There are \(O(N^2)\) pairs. This union bound also covers reuse and coincident symbols.

We simulate one first-layer computation for each of the following *candidate receivers*, distinguishing formal names before any accidental coincidences. There are the anchor \(0\), the samples \(U_l\), the target \(t\), and the \(4n\) private options. Reusing a candidate computation for every copy of a public symbol is where position-freeness matters. Public rows of zero multiplicity need never be used by the second layer.

## Isolate large individual effects

Fix the network tape. At a candidate \(q\) and coordinate \(c\), center the two numerator and denominator contributions at the anchor,
\[
 D_c(y)=(w(q,y)v(q,y),w(q,y))-(w(q,0)v(q,0),w(q,0))\in\mathbb R^2.
\]
Call a slot marked at \(q\) if either option \(z\) has, for any coordinate \(c\) and any direction \(u\),
\[
 |D_c(z)\cdot u|>2\max_{1\le l\le L}|D_c(U_l)\cdot u|.          \tag{2}
\]
In addition always mark the receiver's own slot for a private candidate. The mark test is public. It need not be efficient. Its cost estimate is independent of \(K\).

For \(j\) independent reference samples and one fresh sample, the chance of (2) for one coordinate against just these references is at most \(2/(j+1)\) if the receiver is independent of the samples. Among the \(j+1\) vectors choose a basis maximizing absolute volume in their actual span. Each vector has basis coefficients of absolute value at most one by replacement of a column. A violating vector must therefore be in every such basis. At most two of the exchangeable positions violate. This includes dimensions zero and one and all ties.

Reveal the private bits of **all** marked slots at \(t\). At each other candidate with at least two marked slots reveal all its marked bits. Combine the revelations, and use the same public bits wherever needed. We claim an expected cost
\[
 O(nr/L+n^2r^2/L).                                             \tag{3}
\]
At \(t\) every individual option is uniform independent of \(t\), giving the first term. For a public candidate other than \(t\), omit its own reference if it is a sample. For two different slots, each choice of one option from each has the joint law of two independent uniform symbols, independent of that receiver and the remaining samples. In particular \(A_i^1,B_i^1\) are independent **before** conditioning on \(t\). Split the remaining references into disjoint halves and test one option against each half. A union bound over the two options and \(r\) coordinates per slot gives joint marking probability \(O(r^2/L^2)\). For \(d\) marks charge \(d\mathbf1_{d\ge2}\le d(d-1)\). Sum over the public candidates. For a private candidate each option of any other slot is again marginally independent of that candidate, including its mate. The expected number of other marks is \(O(nr/L)\). With \(d'\) other marks the cost is at most \(2d'\). This contributes \(O(n^2r/L)\), included in (3).

After revelation, at most one marked bit remains unknown per candidate, and none at \(t\). Evaluate both hypothetical choices of that bit if necessary. For the active option of a private receiver this bit, if present, is its own. Inactive private options can be ignored when their own bit is public. A public receiver with a remaining unknown bit will be assigned to the party holding that bit. For the other public receivers either party can be used.


## Approximate the remaining signs

At a fixed receiver, coordinate and threshold \(\theta\) put
\[
 g(y)=w(q,y)(v(q,y)-\theta),\quad f(y)=g(y)-g(0)=D_c(y)\cdot(1,-\theta),
 \qquad d=(f(U_l))_{l\le L}.
\]
A sign test for the rounded mean is a sign test on \(\sum_j g(z_j)\), with the specified tie convention. At most \(K-1\) cuts suffice (including two opposite tie conventions at the same point if needed). If we only know an outcome count on genuine inputs, choose separating cuts on the finite set of attainable means for that particular receiver. This uses no samples other than the receiver and network tape.

At this candidate let the light slots be all the slots not marked **at that candidate**, even if their bits have been revealed for another reason. For a light slot \(a\) use the average of \(f(z_a^0)\) and \(f(z_a^1)\) as a prediction. Put
\[
 \mathcal R=\sum_{a\ {\rm light}}(f(z_a^0)-f(z_a^1))^2.
\]
For each hypothetical marked-bit choice, the public prediction is
\[
 P=Ng(0)+f(t)+\sum_l m_l d_l+
 \sum_{a\ {\rm marked}}f(z_a^{\rm chosen})
 +\tfrac12\sum_{a\ {\rm light}}(f(z_a^0)+f(z_a^1)).
\]
For every fixed private input, with probability \(1-O(N^{-8})\), all the sign sums for the actual marked choices are within \(20\sqrt{\ell\mathcal R}\) of their predictions. To see this, first fix the candidate, conditioning on \(t\), the references, the network tape and the candidate value. If it is private, set aside the whole index containing that candidate. On Alice's side separately, the remaining pairs of alternatives are independent pairs of uniform symbols. Conditional on their unordered pairs, orientation is fair and independent (ties cause zero error). The light flag depends symmetrically on that pair and the public references. Hoeffding's inequality bounds its side's total error by \(8\sqrt{\ell\mathcal R_A}\) except with probability at most \(2e^{-128\ell}\), using the sum of squares on that side. The same proof holds separately on Bob's side. No independence between the two sides is needed. The set-aside mate, if light, costs at most \(\sqrt{\mathcal R}/2\). A union bound over \(O(NrK)\) tests suffices. This estimate does **not** condition on other candidates' marks, the revelations or the transcript. Zero radius means exact prediction, including equality.

For each test, before drawing multiplicities,
\[
 \mathbb E\frac{\mathcal R}{\|d\|_2^2}=O(n/L),                  \tag{4}
\]
with \(0/0=0\). If \(d=0\) light effects vanish by (2). Otherwise for each option of a light slot,
\[
 \mathbf1_{\rm light}\frac{f(z)^2}{\|d\|_2^2}
 \le 5\frac{f(z)^2}{\|d\|_2^2+f(z)^2}.
\]
After dropping the own reference from the denominator on the right for \(q=U_l\), its expectation is at most \(5/L\) by exchangeability. This uses only marginal independence of an option and the candidate, and independence of the remaining samples from them. The receiver's own slot is always marked. Sum using \((a-b)^2\le2(a^2+b^2)\). For \(t\) the same calculation uses independence of each single option from \(t\).

## Random multiplicities and exact repairs

Take \(J=\lceil200\ell\rceil,\ B=\lfloor b/(2J)\rfloor\). Draw \(J\) independent uniform sign vectors \(\varepsilon^j\) of length \(L\), and independent uniform integers \(c_j\in[0,B]\). Set
\[
 m_l=JB+\sum_{j=1}^J\varepsilon_l^j c_j .
\]
These are legal integer multiplicities. They are drawn independently of all symbol choices and the network. Fix the symbols, tape, bits, candidate, hypothetical choice and cut, so every term of \(P\) except \(\sum m_l d_l\) is fixed. For nonzero \(d\), a sign projection has absolute value at least \(\|d\|_2/2\) with probability at least \(3/16\), by the second and fourth moments and Paley–Zygmund. Except with probability \(N^{-20}\) some projection works. Condition on the signs and all integers except the integer of the first working projection. Along this progression the distance between consecutive predictions is at least \(\|d\|_2/2\). Hence, for \(\mathcal R>0\),
\[
 \Pr[|P|\le20\sqrt{\ell\mathcal R}]
 \le N^{-20}+\frac{1+80\sqrt{\ell\mathcal R}/\|d\|_2}{B+1}.
\]
Averaging, (4) and Cauchy–Schwarz give \(O(\ell^{3/2}/b)+N^{-20}\). This bound is over public randomness for each fixed input. The same multiplicities are used for every receiver. Independence across receivers is unnecessary.

Use the predicted sign outside this window, and the true sign at zero radius. For every other test communicate its true sign using a real comparison. The two parties know the same list of tests, since they enumerate the possible unrevealed marked bit. For hypothetical choices they override the marked bit only at that candidate. The light contribution splits additively between Alice and Bob.

For clarity, a comparison of private reals with at most \(2^n\) possible inputs on each side costs \(O(\ell^2)\) public-coin bits at error \(N^{-12}\). Rank the union of both public lists of possible subtotals, coalescing ties. The ranks have at most \(n+2\) bits. Binary search for the first unequal bit, including the all-equal case, using fresh \(O(\ell)\) random parity checks per tested prefix. This argument also applies with common transcripts fixed, by arbitrary public default values on inputs inconsistent with a transcript. All the signs can be repaired to the stated accuracy by a union bound.

On the good event the public transcript gives each candidate's true rounded vector as a function of at most its one remaining local bit. Both parties know the target's first state and can compute the first states in their assigned rows, preserving position and multiplicity. This claim is for the **actual** private input. No simultaneous assertion on the entire private subcube is needed. The final simulation now applies. For a single exact last layer, compare partial sums after moving each proposed threshold times the partial denominator to the numerator side, and binary search the output alphabet. When \(H_2m_2p_2>N\), one party can instead send its entire private string and receive the computed bit. Otherwise a union bound over at most \(N\) comparisons suffices. For a fixed-grid last layer, first exchange the exponential tick subtotals, then the product tick subtotals using the shared denominator. If the good event fails, a publicly capped continuation can use arbitrary defaults. For the last-layer simulation one can define defaults on all invalid local inputs, in particular if tick bounds are violated.

## Communication accounting

The expected cost before the final simulation is
\[
 O\!\left(\frac{nr+n^2r^2}{L}+
         \frac{L^2 rK\ell^{7/2}}{N}\right)+o(1)                 \tag{5}
\]
when \(L\le N/4\) and \(n\le N/8\). There are \(O(LrK)\) tests, including the hypothetical choices, and \(1/b=O(L/N)\). The negligible term follows from the direct \(O(NrK)\) bound on the number of tests. Constants are absolute.

The public-coin communication cost of non-disjointness at error \(2/5\) is at least \(c n\) for all large \(n\), for an absolute \(c>0\). Take \(n=\lceil a C\rceil\) for a large enough absolute \(a\) to cover the small-size cutoff and make \(C\le cn/4\). Choose \(A\) sufficiently large for the first term of (5) to be at most \(cn/1000\), including its constant. If \(K r^5 C\ell^{7/2}\le c' N\) for sufficiently small absolute \(c'>0\), the size conditions hold and the second term of (5) is at most \(cn/1000\). Cap the pre-simulation at \(cn/2\) bits and abort on overflow. Markov's inequality, the accidental-hit and prediction errors, the comparison errors and the last-layer error together cost less than \(1/15\) for large \(N\). The network tape is independent of the constructed input, so its error adds at most \(1/3\). This contradicts the communication bound and proves (1).

The standard communication input is [Razborov, *On the distributional complexity of disjointness*](https://people.cs.uchicago.edu/~razborov/files/dis.pdf), with constant-error amplification. All other steps above use finite sampling and elementary estimates. The accompanying `repeated.py` tests individual components and finite executions. It does not formalize the asymptotic theorem.
