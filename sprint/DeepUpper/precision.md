# The number of stored symbols alone does not bound internal precision

This is a separation of numerical models. It does **not** give a logarithmic-precision algorithm. Its purpose is to make the two-layer target unambiguous.

**Theorem.** Fix \(N\ge3\), \(M\ge2\). Prescribe any permutation-equivariant Boolean sequence map on \(N\) tokens in \([M]=\{0,\ldots,M-1\}\). A single position-free block, with two heads of width five, realizes it under [the internal floor primitive](../../work/FullHead.lean) with a freely chosen common \(R=2^L\), using a stored alphabet of size \(O(M^2+N)\) in the sense of [TraceWords.Fits](../../work/TraceWords.lean). All entries of the matrices, embeddings, projections, scores, returned head coordinates and their sums can have magnitude at most one. They can all lie in \((1/S)\mathbb Z\), \(S=R^{192}\). The score rank needed is at most two. The embeddings and value projections may depend on \(L\). The integer \(V\) below is chosen before \(L\). The construction works for every sufficiently large \(L\) depending on the finite problem. The same is true with exactly two layers and a common scale.

At \(M=N^4\) the logarithm of that alphabet is \(O(\log N)\). The construction stores the answer in low-order digits that an ordinary \(O(\log N)\)-bit grid would discard. The constants in the embeddings, including a value constant \(V/S\), can require an enormous number of bits. Even the difference of two successive returned values can be \(1/S\). A correct small-word formulation should bound the scale itself or charge the actual bit representations. The result does not apply to an exact mean with only output rounding.

## 1. Separate all possible marked histograms by coprime factors

An input viewed from one receiver is a pair \(\lambda=(t,c)\) of its symbol and the histogram \(c\) on \([M]\), with \(c_t>0\) and \(\sum c_y=N\). Write \(f(t,c)\) for the desired bit. Define
\[
 g(y)=f(y,N e_y),\qquad b(c)=\mathbf 1[\text{all present }y\text{ have }g(y)=1].
\]
Call \(\lambda\) active when \(f(t,c)\ne b(c)\). No singleton histogram is active. A uniform head will compute \(b\).

Fix \(K=16M^2N^2\), \(B_y=K+y\) and the integer linear forms
\[
 D_\lambda(A)=\sum_y c_y B_y^t A_y .
\]
No two such forms are proportional over the rationals. Proportionality would require the same support. For a singleton only the one present token can be the receiver. For two different present \(y,z\), proportionality would give
\[
 (B_y/B_z)^{t-t'}=c'_y c_z/(c_y c'_z).
\]
The left side is in \((1-N^{-2},1+N^{-2})\), since its logarithm has magnitude at most \(M^2/K\). The right side either equals one or differs by at least \(N^{-2}\). Equality forces \(t=t'\), then the total \(N\) forces \(c=c'\).

For each active \(\lambda\), choose a new prime \(p_\lambda>256N\), also larger than the total number of marked histograms plus \(M\), avoiding every nonzero coefficient and every nonzero two-by-two minor of the whole finite family. In \(\mathbb F_{p_\lambda}^M\) restrict to the hyperplane \(D_\lambda=0\). Every other \(D_\mu=0\) and every coordinate zero set cuts a proper subspace there. For the coordinates this uses support at least two. Fewer than \(p_\lambda\) such subspaces cannot cover the hyperplane. Pick a vector outside all of them.

Use the Chinese remainder theorem independently in each coordinate and lift with \(2P\le A_y<3P\), \(P=\prod_\lambda p_\lambda\) over active pairs. The empty product causes no difficulty. Then the positive integers \(D_\lambda=D_\lambda(A)\) satisfy, for every active \(\lambda\),
\[
 p_\lambda\mid D_\lambda,\qquad p_\lambda\nmid D_\mu\quad(\mu\ne\lambda),\qquad
 p_\lambda\nmid A_y B_y^t\quad(c_y>0).
\]
The final assertion follows from the nonzero coefficient and coordinate requirements.

## 2. One integer controls the fractional remainders

Consider the exact weights per occurrence
\[
  w_{ty}=\frac{A_y}{4P}\left(\frac{B_y}{K}\right)^t,\qquad
  \pi_{\lambda y}=\frac{w_{ty}}{\sum_z c_z w_{tz}}
                  =\frac{A_y B_y^t}{D_\lambda}.
\]
We have \(1/2\le w_{ty}\le4/5\) and \(1/(2N)<\pi_{\lambda y}<2/N\).
Let \(L_0\) be the least common multiple of all \(D_\lambda\), and set
\[
 V=1+\sum_{\lambda\ {\rm active}} j_\lambda L_0/p_\lambda,\quad
 0\le j_\lambda<p_\lambda .
\]
At an inactive pair every summand times every present \(\pi_{\mu y}\) is an integer, so the sum of fractional parts over occurrences is one. On these inactive pairs every fractional part equals \(\pi_{\mu y}\in(1/(2N),2/N)\), a distance greater than \(1/(128N)\) from either endpoint since \(N\ge3\). At an active pair only its own \(j_\lambda\) can affect any fractional part. In fact as \(j_\lambda\) runs over its prime field,
\[
 \{V\pi_{\lambda y}\}=\left\{\pi_{\lambda y}
   + j_\lambda\,\frac{(L_0/D_\lambda) A_y B_y^t}{p_\lambda}\right\}
\]
visits an equally spaced translated grid of \(p_\lambda\) points. This uses \(p_\lambda\nmid L_0/D_\lambda\), even if its exponent in \(D_\lambda\) is greater than one.

Take \(\epsilon=1/(128N)\). The sum
\[
 d_\lambda=\sum_y c_y \{V\pi_{\lambda y}\}
\]
is an integer since \(\sum c_y\pi_{\lambda y}=1\). Under uniform \(j_\lambda\) its expectation is at least \(N(p_\lambda-1)/(2p_\lambda)\). The probability of any present fractional part being outside \([\epsilon,1-\epsilon]\) is bounded by \(N(2\epsilon+2/p_\lambda)<1/32\). There is a good \(j_\lambda\) with \(d_\lambda\ge2\), since otherwise the expectation would be at most \(1+N/32\), strictly smaller for \(N\ge3\). This argument never assumes independence between the senders. Choose the \(j_\lambda\) separately. We now have a single \(V\), a uniform distance \(\epsilon\) from integer cuts for every present occurrence, and
\[
 \sum_y c_y\lfloor V\pi_{\lambda y}\rfloor=V-d_\lambda,\qquad
 d_\lambda=1\ \Longleftrightarrow\ f(t,c)=b(c).
\]

## 3. Realize the test with the three actual floors

Take \(S=2^{192L}\), \(T=\sqrt S\). Use real scores
\[
 s(t,y)=\log(A_y/(4P))+(t/M)\,M\log(B_y/K).
\]
Queries \((1,t/M)\) and keys \((\log(A_y/(4P)),M\log(B_y/K))\) have magnitude at most one coordinatewise. Round these coordinates down to the \(1/T\) grid. The dot product is on the \(1/S\) grid. The error in the logit is at most \(4/T\), so for all sufficiently large \(T\) the rounded logits are in \([-1,0]\). The exponential is 1-Lipschitz there. After the exponential floor the weight differs from \(w_{ty}\) by at most \(5/T\). For \(T\ge 50\) the perturbed denominator is at least \(2N/5\). Subtracting fractions and then flooring the probability shows for the actual normalized number \(\widehat\pi\)
\[
 |\widehat\pi_{\lambda y}-\pi_{\lambda y}|\le 40/(NT)+1/S.
\]
Choose \(T\) large enough that \(V\le S\) and \(V(40/(NT)+1/S)<\epsilon\). Each sender has the same value coordinate \(V/S\). The product floor in ticks returns
\[
 \left\lfloor S\widehat\pi_{\lambda y}\frac VS\right\rfloor
   =\lfloor V\pi_{\lambda y}\rfloor .
\]
Nonnegativity is automatic since these are floors of nonnegative numbers. The head output is \((V-d_\lambda)/S\). The other head has all scores zero, sends \(g(y)\) to a different coordinate, and returns \(\lfloor S/N\rfloor\sum c_y g(y)/S\). It detects \(b(c)\) by equality to \(N\lfloor S/N\rfloor/S\). The shared local map takes the XOR of \(b(c)\) with the test \(d_\lambda\ne1\). This uses only the two returned coordinates.

For an explicit square-matrix implementation use embeddings with coordinates \(1\), the rounded \(t/M\), both rounded key coordinates, and \(g(t)\). Projections select coordinates, or multiply the constant coordinate by \(V/S\). Put the two nonzero value coordinates in disjoint output slots. At most \(M^2\) distinct logits, \(O(M)\) embedding or projection entries, \(O(N)\) head entries and only two final bits occur. No intermediate probability or exponential appears in the stored alphabet of that interface. An extra layer can implement the same theorem on alphabet \(\{0,1\}\) with desired bit equal to the receiver symbol. The first local map outputs its five-coordinate embedding of the bit. Choose \(S\) large enough for both blocks. All the conclusions continue to hold.

For an exact mean the constant value would return \(V/S\) on every input. In particular the argument uses the precise internal floors and cannot be transferred to [PosFree.outputGrid](../../work/PosFree.lean).


[scalar.md](scalar.md) reduces the universal construction to one rank-one head of width three. [windows.md](windows.md) reduces the required grid precision specifically for Boolean Match3.
