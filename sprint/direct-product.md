# Information needed outside one attention layer

Consider length \(N\), modulus \(N^4\), and all outputs required at once with probability at least \(2/3\) on every input. The output may be a Boolean, or a certified pair of partner values on each positive row and a negative indication elsewhere. We allow public randomness, nonuniform parameters, arbitrary local functions, and public positions. The hard instances have distinct values and each matching triple uses three distinct rows.

**Bound.** Pick any one layer. Suppose the rest of the computation can be replaced by local functions of each row and one common string of \(s\) bits, available both before and after the chosen layer. The string may depend arbitrarily on the entire input and random coins. It suffices for this representation to be correct jointly with constant probability. For example, it may work with probability \(2/3\). Put
\[
 C=\begin{cases}
 Hmp\log(2N)&\text{exact softmax with monotone rounding of each head coordinate},\\
 H(m+1)(p+\log(2N))&\text{fixed grid with bounded internal ticks}.
 \end{cases}
\]
Then \((s+1)C=\Omega(N)\). Take \(H,m,p\ge1\). Here \(m\) bounds output coordinates per head and \(H\) is the head count of the chosen layer. Each rounded coordinate has an alphabet of size at most \(2^p\) known given the public data. The grid version assumes absolute integer exponential and weighted-summand ticks at most \(2^p\), with the public scale and arithmetic of `FullHead.head`. Stored state size alone does not imply that internal hypothesis.

For exact normalized means the [direct comparison argument](gt-product.md) strengthens this to \(C=Hmp\). The proof below also gives the looser bit-simulation version for comparison.

**Interpretation.** A single unrestricted attention layer surrounded by a small common broadcast has limited power even if an omniscient party writes the broadcast for free. Every unrestricted network obeys this tradeoff for its minimum possible \(s\). Depth by itself gives no upper bound on \(s\). Reading an entire array of states can exceed the bound substantially.

## Why simultaneous correctness matters

Take \(t\) independent non-disjointness tasks on \(r\) bits each, \(P=tr\), \(2P+t\le N\), \(K=4N^2\), \(N\ge16\). Alice and Bob hold bits \(X_z,Y_z\) for \(0\le z<P\), with \(i=\lfloor z/r\rfloor\). Use the following signed representatives modulo \(N^4\).
\[
\begin{array}{ll}
 A_z=(1\text{ if }X_z\text{ else }7)K+z,&
 B_z=(3\text{ if }Y_z\text{ else }10)K+Pi+P-1-z,\\
 q_i=-4K-Pi-P+1,&
 \text{padding }16K+j,\quad 0\le j<N-2P-t .
\end{array}
\]
All rows are different. The absolute triple sum is below \(N^4\), and the lower terms together have absolute value below \(K\). Only tags \(1+3-4\) vanish. For \(A_z,B_{z'},q_i\), the remaining sum is \(z-z'+P(\lfloor z'/r\rfloor-i)\). Its vanishing forces \(z=z'\) and the indicated block. Thus the \(t\) public target answers give all \(t\) Boolean answers, including when reuse is allowed.

[Klauck, Theorem 3](https://arxiv.org/pdf/0908.2940#page=7) gives absolute constants \(\alpha,\beta>0\) such that a randomized two-party protocol communicating at most \(\beta tr\) bits has worst-input joint success at most \(2^{-\alpha t}\). Only this classical strong direct product theorem is needed. The argument uses a worst-input guarantee and makes no assertion about uniform random strings.

Sample the network coins publicly and guess a uniform \(s\)-bit string. Condition on hitting the correct string on a successful execution. Alice and Bob now compute their own rows immediately before the exceptional layer. Both know the public target states. They communicate only to evaluate its \(t\) target rows, then finish each target locally. Incorrect guesses are handled by fixed defaults and communication caps. All numerical protocols only have to be accurate on the valid path.

* On the grid, exchange each party's partial mass and, once the denominator is known, its partial tick sums for each output coordinate. Each signed sum needs \(p+\lceil\log_2 N\rceil+2\) bits. This costs \(O(tC)\).
* For an exact normalized mean \((A+B)/(a+b)\), a threshold test at \(\tau\) compares \(A-\tau a\) with \(\tau b-B\). Strict and weak tests handle ties. Monotone quantization needs at most \(p\) such tests by binary search. For fixed public choices, including the guess and the requested threshold, each party's expression has at most \(2^{tr}\) possible values. The union's sorted order thus takes \(tr+2\) bits per rank, regardless of real magnitudes. Arbitrary private computation is free in the communication model. Compare those ranks with \(O(\log N)\) bits and error at most \(1/(10tHmp)\) per test by the protocol below. We can assume \(Hmp\le N\), since otherwise the bound holds directly. The union bound applies conditionally on every correct prior answer, using fresh random bits. This also costs \(O(tC)\).

For completeness, longest common prefix of two \(b\)-bit strings is found with error at most \(\delta\) in \(O(\log(b+1)+\log(1/\delta))\) bits. Walk down a balanced binary tree of intervals for the prefix length \(0,\ldots,b\) and attach chains to singleton leaves. Check both endpoints for membership, move up on a failed check and otherwise follow the indicated child or chain. Each step needs at most three prefix equalities using fresh public binary fingerprints of 12 bits and one response bit each. A step with no error moves one edge toward the true leaf or deeper into its chain. A bad step loses at most one edge. After \(u\ge 2\lceil\log_2(b+1)\rceil+2\) steps with fewer than \(u/4\) bad ones, the walk is on the correct chain, counting the leaf. The exceptional probability is at most \(2^u(3/4096)^{u/4}\), by a union bound over step sets. Finally exchange the next bits for comparison when unequal.

The simulated protocol consequently succeeds on every input with probability at least \(2^{-s}/2\). Take \(t=\lceil(s+2)/\alpha\rceil\) and \(r=\lfloor(N-t)/(2t)\rfloor\). Fix a sufficiently large absolute lower cutoff \(r_0\ge2\) in the direct product theorem. If \(t>N/(2r_0+1)\), then \(s+1=\Omega(N)\) asymptotically. Otherwise \(r\ge r_0\), \(tr=\Omega(N)\), and the success exceeds Klauck's limit. Hence \(O(tC)>\beta tr\), as claimed.

## Consequences for actual networks

For a position-free network, after the first layer the histogram of its output states and the state at one row determine all later outputs at that row. This follows inductively by weighting each key and value by its multiplicity, with the primitive's rounding applied per copy. If at most \(d\) distinct first states of \(mp\) bits suffice, the histogram costs at most \(O(d(mp+\log N))\) bits. It follows that
\[
 d(mp+\log N) C=\Omega(N).
\]
This conclusion needs no smoothness. It constrains compression of the state array. It does not imply a polynomial lower bound on \(mpHD\) when the states stay diverse.

For a second application, let the other layers be exact normalized means. At every realized query, assume the weights satisfy \(N\sum_j w_j^2\le\Lambda\) and each projected value coordinate is bounded by \(V\). Assume that changing every unrounded coordinate of a row by at most \(\eta V\), \(0<\eta\le1\), still produces exactly the same next state after rounding and local processing. Bounds \(V\) may differ across coordinates. A zero bound requires no estimate. These requirements may be imposed only on a constant-success subset of runs. The exceptional layer is unrestricted subject to the communication model above.

One common sample of the preceding rows suffices per such layer. For any fixed head, row and coordinate, write the unrounded mean as \(\mu=\sum_j w_j v_j\). Uniform independent samples \(J\) give
\[
 E[N w_J]=1,\quad E[N w_J(v_J-\mu)]=0,\quad
 E[(N w_J)^2]\le\Lambda,\quad
 E[(N w_J(v_J-\mu))^2]\le4\Lambda V^2 .
\]
With \(256\Lambda/\eta^2\) draws rounded up, Chebyshev bounds the chance that the mean mass is below \(1/2\) or the centered mean exceeds \(\eta V/2\) in magnitude by \(20/256\). On the good event the ratio of sampled weighted sums approximates \(\mu\) within \(\eta V\). This ratio cancels the unknown full softmax denominator. Take coordinatewise medians of \(O(\log(2NDHm))\) such independent batches. By a binomial tail bound and a union bound, some common sample works at every row, head, layer and coordinate of the original run. An omniscient synopsis writes the sampled incoming states and their positions. Induction gives the original states exactly. No estimation of the exceptional layer is required.

For \(D\) layers of width \(m\) and \(p\) bits per state coordinate we may therefore take
\[
 s=O\bigl((D-1)(mp+\log N)\Lambda\eta^{-2}\log(2NDHm)\bigr).
\]
With \(W=mpHD\) polynomially bounded this gives \(W=\widetilde\Omega(\eta\sqrt{N/\Lambda})\), also for randomized solvers. For constant \(\eta,\Lambda\) this reaches the square-root exponent. The same statement follows if just a few rows per layer violate stability by storing their exact next states and addresses as additional advice, charging their full size. A construction using narrow equality routing can have \(\Lambda\) of order \(N\). An exact decoder can also use very small margins. Either possibility removes this square-root conclusion. The sampling argument does not cover internal flooring of normalized probabilities.

Finite checks in `check_lower.py` test the arithmetic embedding and the separate batch construction. The asymptotic steps here are mathematical arguments using the cited direct product theorem.

## Strengthening when the prefix is interactive

Suppose the prefix ending just before the chosen layer can be run by Alice and Bob with \(a\) bits, so each knows its own rows and both know the public target states. Let the remaining bypass cost \(s\) bits. The same proof charges \(a+O(tC)\), giving
\[
 a+(s+1)C=\Omega(N).
\]
A small constant simulation error is allowed if joint success remains bounded below. In particular the sampled-state representation above is interactive for a prefix. Draw the indices publicly in advance. At each step each party sends the current states of the requested rows that it owns. Evaluate the local approximations using the received states. The simultaneous concentration argument on the exact original run proves by induction that this works with probability at least \(0.99\) after increasing the number of batches. Public targets require no additional communication. For positional rules, the public sample indices determine positions.

Choosing the last layer leaves \(s=0\). If every preceding layer satisfies the stability and weight hypotheses, with \(W\) polynomially bounded, the stronger conclusion is \(W=\widetilde\Omega(N\eta^2/\Lambda)\). The last layer may be as concentrated or numerically fragile as desired, within the stated communication model. With one arbitrary layer earlier in the network, the suffix can instead be supplied as guessed advice and the square-root bound above still applies.

The tags also explain the limitation of this proof. On the encoded inputs alone, each active data row can infer the unique other symbol needed to complete its own block's triple. A first equality lookup and then an OR by block suffice. The public targets are present for every block. This gives a cheap two-layer algorithm on the promise. A second unrestricted mixing layer is a genuine escape from this particular reduction.
