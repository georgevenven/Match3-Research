# A necessary matrix rigidity condition for two-layer Match3

## Result

Work with the arbitrary-embedding, two-layer Boolean model of [actual.md](actual.md), on exactly \(N\) rows modulo \(N^4\), with either index convention. The layers are position-free. More precisely, equal input symbols must give identical first-layer records and identical downstream queries, keys and values for each fixed random tape. This holds for the unmasked [position-free model](../../work/PosFree.lean). Arbitrary local Boolean decoding, unrestricted real score magnitudes and zero rounding margin are allowed. At each output require success probability at least \(2/3\) on every input. Use a public tape independent of the input. The model must work on multisets.

Write \(h_i=H_i m_i,\ W_i=h_i p_i,\ \ell=\lceil\log_2(2N)\rceil,\ L=p_2+\lceil\log_2(2Nh_2)\rceil\). Parameters are at least one. The first layer can use exact positive normalized means with monotone rounding to at most \(2^{p_1}\) labels per coordinate, or the internally rounded model with \(p_1\)-bit exponential and product ticks as in [actual.md](actual.md). Initially let the second layer use exact means followed by monotone per-coordinate rounding to at most \(2^{p_2}\) labels. Values in that layer are sender-only. All size statements count arithmetic or output precision according to these hypotheses.

For a fixed input and tape let \(A^h\) be the \(N\)-by-\(N\) matrix of **exponentiated** second-layer scores in head \(h\), before normalization. One can instead use the normalized attention weights since nonzero row scalings preserve the property below. For a rank budget \(r_h\ge0\) per head, define
\[
 \mathcal E=\min_{\operatorname{rank} B^h\le r_h}
  \sum_{h=1}^{H_2}|\{(i,j):A^h_{ij}\ne B^h_{ij}\}| .
\]
The ranks and replacements are over the reals. Each fitted matrix, including the choice of entries to change, may depend arbitrarily on the whole input and tape. No local recognizability of any sparse mask is required.

**Theorem.** If \(\mathcal E\le kN\) on every input and tape, with \(k\ge0\) real, then
\[
 \boxed{\displaystyle
 (1+k)\Big(1+(m_2+1)\sum_h r_h\Big)W_1\,\ell L=\Omega(N).
 }                                                                     \tag{1}
\]
The implicit constant is absolute, including when ranks, head counts and \(k\) grow. It suffices that the structural condition hold with probability at least \(9/10\) on each input. If instead every row of every head can be repaired by at most \(k\) changes **separately**, the very same (1) holds with that \(k\), without multiplying it by \(H_2\). A weaker aggregate version counts each changed receiver-sender pair once, even if the fit uses it in many heads.

At \(p_i=O(\log N)\), polynomial parameters, and \(r_h\le r,\ r\ge1\), (1) implies
\[
 W_1+W_2=\widetilde\Omega\left(\sqrt{\frac{N}{r(1+k)}}\right).
\]
In particular, \(r,k=N^{o(1)}\) give \(N^{1/2-o(1)}\). In the other direction, a model of polylogarithmic cost would have to produce, on some multiset, weight matrices requiring at least \(N^2/\operatorname{polylog}N\) entry changes to bring every head to any specified polylogarithmic rank. For the probabilistic version the resulting violation occurs with probability greater than \(1/10\) on some input. This is a necessary condition on a proposed solver. High rigidity alone does not imply that it computes Match3.

## 1. Repetition forces rank

**Lemma.** For a matrix \(A\) of rank \(a\) over any field, repeat each column at least \(q\) times. Suppose the repeated matrix agrees with a matrix \(B\) of rank at most \(r\) except in at most \(b\) entries of each row. If \(q>b\), then
\[
                         (q-b)a\le qr .                              \tag{2}
\]
Choose \(a\) independent rows and \(a\) columns giving an invertible minor of \(A\). In these rows there are at most \(ab\) errors. For any chosen column class with no clean copy on those rows, at least \(q\) errors have been used. Thus at least \(a-ab/q\) of the selected columns have clean copies on the same \(a\) rows. They remain independent there. Their clean copies are columns of the restricted \(B\), proving (2). The precise choice of the clean copy may differ from column to column. The rows of \(B\) and its duplicate columns need not respect any symmetry.

In particular \(q\ge2b,\ q\ge1\) gives \(a\le2r\). The factor two is attainable at \(q=2b\) even with strictly positive observed entries. For \(b=1\), repeat the two columns of \(\left(\begin{smallmatrix}1&1\\1&2\end{smallmatrix}\right)\) twice. In one copy of the second column change the first entry to 2, and in the other copy change the second entry to 1. The new rank is one. Repeating that example \(b\) times within each class gives the general case. For \(b\ge q\), the repetition of \(\mathbf1\mathbf1^\top+I\) has unbounded rank yet can be made rank one by changing \(q\) entries per row.

## 2. Tags, private copies and target copies

Let \(0<\delta<1/16\) be a small absolute constant specified in Section 3. Choose
\[
 b=\lceil 8k/\delta\rceil,\qquad q=\max(1,2b),\quad
 R=2(m_2+1)\sum_h r_h,\quad t=\lceil C(R+1)L\rceil.
\]
Here \(C\) is an absolute constant. If \(qt\) exceeds a sufficiently small fixed fraction of \(N\), (1) follows immediately. Otherwise put \(n=\lfloor N/(4qt)\rfloor\) and \(z=\lfloor N/(4t)\rfloor\). Form the distinct symbol pairs \(A_j,B_j\) and targets \(T_i\) of [actual.md, Section 2](actual.md) for \(tn\) bit pairs. Put \(q\) copies of every private symbol into the input, and \(z\) copies of each target. Use the remaining positions for copies of the **single public pad** \(16K\) there, where \(K=4N^2\). The total size is exactly \(N\). All counts and addresses are fixed in advance. The first-layer record of a pad need not be publicly known, so we include one pad representative in the simulation.

For \(N\ge16\) there is no wrap ambiguity in a sum of three signed representatives. For a fixed target, the two other tags must add to 4. Among tags \(1,7,3,10,-4,16\) only \(1+3\) does. This includes the test of two identical witnesses and of extra copies of a target. The low digits then force the same private index in the correct block. Thus each public target answers the corresponding independent length-\(n\) non-disjointness task even for strict indices. The target and its two witnesses have distinct symbols.

On an input satisfying the total edit cap, in each target class select a copy minimizing the number of edited sender positions, counting a position once if any head was changed. For the selected \(t\) rows these counts sum to at most \(kN/z\le 8kt\). Consequently at most \(\delta t\) of those rows have more than \(b\) changed positions. Call the others good. For \(k=0\) all are good. The actual matrix rows of all the copies coincide, so we may use the selected representatives in the argument without communicating their addresses. Under the separate per-row hypothesis take all targets good and \(b=\lfloor k\rfloor\). Only the per-head row bound is needed after this step.

For each head, restrict to good receivers and the \(2tnq\) private senders. Each private symbol gives \(q\) identical columns because the same first-layer record is produced at all its copies. Apply (2). The actual weight matrix there has rank at most \(2r_h\). Multiplying columns by the statutory sender value for any one coordinate does not increase rank. Hence the stack of all private denominator and numerator contributions on those targets has rank at most \(R\). Extra copies of the public targets and the pad can be evaluated directly from \(t+1\) records. This proves the needed span statement on the good targets only.

## 3. Prediction with a small set of discarded outputs

We spell out the probability argument since the omitted targets may depend on the entire input. Use constants \(\alpha,\beta>0\) from [Klauck's strong direct product, Theorem 3](https://arxiv.org/pdf/0908.2940#page=7), as in [actual.md](actual.md). The following construction only needs the rank and span conditions on the particular family above.

On each input, condition the public tape on the structural event of probability at least \(9/10\) **for analysis only**. Conditional error per target is at most \(10/27<1/2\). Choose \(\varepsilon>0\) with binary entropy \(H(\varepsilon)<\alpha/8\). Choose a fixed odd number \(u\) of independent runs making majority error on these conditioned tapes at most \(\varepsilon/4\) per coordinate. The chance all runs are structurally good in the actual experiment is at least \((9/10)^u\), an absolute constant. On that event Markov's inequality makes the probability of at most \(\varepsilon t\) majority errors at least \(3/4\). Choose \(\delta\) so small that \(uH(\delta)<\alpha/8\). In particular all the constants used to choose the input family are independent of its private bits.

For each run publicly guess the omitted index set from at most \(2^{tH(\delta)}\) choices. Guess \(R\) private sender positions (with dummy padding) from at most \((N+1)^R\) choices. Compute the first-layer records at these senders and the \(t+1\) public representatives. A guessed sender identity costs one private bit for its initial label, and repeated blocks in a sum only change known multiplicities. The capped comparison simulation in [actual.md, Section 3](actual.md) uses \(O((t+1+R)W_1\ell)\) communicated bits per run and succeeds on all required records with probability at least \(3/4\) by setting the per-comparison error accordingly. This last convention holds with \(W_1,R\le N\), as we can assume when proving (1).

On the retained targets, the private sum is in the span of the guessed columns for a successful choice. Its unknown coefficients affect only the signs of \(O(t h_2 2^{p_2})\) affine cuts including denominator positivity. The list of attainable ternary patterns costs \(O((R+1)L)\) bits to index, regardless of ties. Use a public guess of this index per run. Even if the Boolean decoder is arbitrary it is now known on all retained targets. Guess all the omitted labels directly at an extra cost of at most \(u\delta t+u\) bits across all runs, shrinking \(\delta\) to ensure \(u\delta<\alpha/8\). A final uniform guess of the majority error set costs at most \(H(\varepsilon)t+1\) bits.

For each fixed input the protocol's probability of guessing sufficient descriptions, getting the simulated records right and correcting all outputs is at least \(2^{-\alpha t/2-O(1)-O(u(R+1)L)}\). By increasing \(C\) this exceeds \(2^{-\alpha t}\). All communications are capped even for failed guesses. The direct product therefore forces
\[
                        u(t+1+R)W_1\ell=\Omega(tn).
\]
Since \(n=\Theta(N/(qt)),\ q=O(1+k),\ t=O((1+R)L)\), this is (1). No conditional distribution has to be sampled by either party.

## 4. Two useful consequences

**A few attained score values per receiver.** Suppose, on every input and tape, each row of head \(h\) has at most \(s_h\ge1\) distinct logit values after dropping at most \(k\) arbitrary entries. The values and the dropped locations may depend on the row and the whole input. Take \(q=\lfloor k\rfloor+1\) private copies. On the private columns every score survives in that row, so there are at most \(s_h\) attained scores there. If the score is a dot product of dimension \(d_h\), interpolate the exponential separately at each row's actual levels by a polynomial of degree \(s_h-1\). Expanding in monomials of the sender key makes the private weight rank at most
\[
                          r_h=\binom{d_h+s_h-1}{s_h-1}.
\]
The coefficients need not be known. Only the resulting column span is used. Thus (1) holds with these \(r_h\) and this \(k\). In particular \(d_h=O(\log N),\ s_h=o(\log N)\) give \(r_h=N^{o(1)}\) by the elementary binomial bound. The rank also stays small for a bounded collection of discrete key types. Small **logit rank** without a level bound does not suffice.

**Internal floors at the final layer.** In [actual.md, Section 5](actual.md) use the two integer matrices \(E,P\) of exponential and product ticks, with absolute entries at most \(2^{p_2}\). Suppose the stacked matrices admit rank \(r_E,r_P\) fits with a total of \(kN\) edits, or at most \(k\) edits per scalar row separately. The same proof gives
\[
 (1+k)(1+r_E+r_P)W_1\ell(p_2+\ell)=\Omega(N).
\]
For the total cap, select target representatives by union of changed sender locations across both matrices and all coordinates. Then apply (2) individually, retaining \(2r_E,2r_P\) as the respective actual rank bounds. Guess the two sets of selected columns and their bounded pivot totals successively. The actual matrices respect copy symmetry even though the second depends on the first through the true denominators. This requires the cap on the **product ticks** as well as the exponential ticks.

Neither the row budget nor the total budget can be silently interpreted as a count of distinct exceptional **symbols** instead of physical entries. A symbol repeated a million times accounts for a million entries at that receiver. The [hybrid proof](hybrid.md) and [distinct-input rigidity argument](rigidity.md) address settings where this repetition argument does not apply.

