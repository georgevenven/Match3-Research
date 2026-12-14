# One witness from a batch of late queries

**Restricted lower bound.** Let \(n=\lfloor N/4\rfloor\). The first \(2n\) tokens are data. The rest are a batch of distinct target values. There are \(N\) workers. Each holds a \(b\)-bit encoding of the data. All encodings and outputs can depend on public randomness and on an arbitrary common \(s\)-bit message about the entire input. A query sees its own value, the message and the public coins. It accepts if any worker makes a positive claim based on this information and that worker's word. The same rule applies to all queries. The workers may use unlimited local computation.

If the complete vector is correct with probability at least \(2/3\) for every input, then
\[
 (s+1)\max(1,b)^2=\Omega(N).
\]
This applies even to a Boolean claim. It therefore applies if the accepting worker must supply one genuine witness, even allowing erroneous claims on failed runs. No requirement to name all witnesses is imposed. Several rounds can be concatenated into the worker word if they respect the same information restriction.

**Inputs.** Take independent uniform bits \(X_i,Y_j\), \(0\le i,j<n\), and \(h=n^2\). The data tokens and possible query tokens modulo \(N^4\) are
\[
 A_i=2h+i+hX_i,\qquad B_j=8h+nj-hY_j,\qquad
 q_{ij}=-10h-i-nj.
\]
For large \(N\) these are distinct. A query can only match one \(A\) and one \(B\), by the ranges. The low part of their sum forces the exact pair of indices, and then \(X_i=Y_j\) is necessary and sufficient. Thus every positive query has just one unordered pair. The query batch is a uniform sample without replacement from the \(n^2\) possibilities, independent of the bits. Other rows can be ignored in the lower bound. For positional batch-specific decoders this argument requires the same predicate for a given value in every batch position.

## Proof including bounded error

Here is a more general version. Sum arbitrary real functions of a worker word and the public query information. At a correct positive the sum must be at least 1, and at a correct negative at most \(-1\). On both, the sum of the absolute values of the terms is at most \(C\ge1\). This gives
\[
 (s+1)\max(1,b)^2 C^3=\Omega(N).
\]
The OR case will follow separately without an absolute-value budget.

Fix the coins. Write \(x_i=(-1)^{X_i}, y_j=(-1)^{Y_j}\). For any fixed real matrix \(A\) and integer \(k\ge1\),
\[
 \Pr(|x^\top A y|> 2e k\|A\|_F)\le e^{-2k}.
\]
Indeed, expansion of the even moment of a signed sum gives \(\|\sum a_i x_i\|_{2k}\le\sqrt{2k}\|a\|_2\) by pairing the indices. Apply it conditional on \(y\), use the triangle inequality in \(L_k\) on the sum of squared row forms, apply the same estimate to each row, then Markov's inequality. A zero matrix satisfies the bound directly.

For a sufficiently large absolute constant \(c\), partition workers into \(G=\lceil N/g\rceil\) groups with \(g=\lceil cC(s+1)\rceil\). If \(g>N\) the conclusion already holds up to constants. In each group build a matrix over all \(n^2\) possible queries by summing its terms and clipping to \([-C,C]\). For a fixed message the worker words fix the whole matrix. Over all groups and all messages there are at most \(G 2^{s+gb}\) candidates. With probability at least \(0.99\) over the data, the displayed correlation inequality holds simultaneously for all of them with \(k=\lceil s+gb+\ln(100G)\rceil\). This union bound allows each encoding to depend on the data in any way.

For any given message, let \(E\) count possible queries violating the signed margin or absolute-value bound. If \(E\le n^2/(8CG)\), the clipped group matrices \(A_u\) satisfy
\[
 \sum_u x^\top A_u y \ge n^2-E-CGE\ge n^2/2,
 \qquad \sum_u\|A_u\|_F^2\le C^2(n^2+GE)\le 2C^2n^2.
\]
Indeed clipping changes nothing at a correct query. Cauchy–Schwarz now gives \(kC\sqrt G=\Omega(n)\). The logarithmic term in \(k\) is harmless whenever the asserted lower bound could fail, since then \(C=O(N^{1/3})\) and \(C\sqrt G\log N=o(n)\). Using \(G\le2N/g\) and \(s\le g\) proves the claim in this case. Otherwise every message has more than \(n^2/(8CG)\) bad queries. A random batch misses these with probability at most \(\exp(-N/(16CG))\le \exp(-g/(32C))\). Even after summing over \(2^s\) messages, this is below \(0.01\) for large enough \(c\). Including the exceptional data, no fixed coins can achieve average success \(2/3\) when the bound fails. Averaging over coins gives the contradiction.

## Positive sums and OR

Suppose the contributions are nonnegative, with a total of at least 1 on correct positives and at most \(1-\delta\) on correct negatives, \(0<\delta\le1\). This includes OR for \(\delta=1\) using unit contributions, and allows arbitrarily many positive claims per query. The resulting bound is
\[
 (s+1)\max(1,b)^2=\Omega(\delta^3 N).
\]
Use \(g=\lceil c(s+1)/\delta\rceil\) and clip each group to \([0,1]\). Use the same simultaneous correlation estimate, including the all-ones matrix with the separate constant \(k=4\). Thus positive and negative query counts differ by at most \(8en\). If \(\delta n\) is bounded, the desired bound already holds. Assume \(\delta n\ge 256e\). If every message makes more than \(\delta n^2/(32G)\) errors, the same batch union bound applies, increasing \(c\) as needed. Otherwise write \(P,L\) for the total clipped masses on positive and negative queries for a message making at most \(E=\delta n^2/(32G)\) errors. Then
\[
 P\ge n^2/2-4en-E,\qquad L\le (1-\delta)(n^2/2+4en)+GE .
\]
Consequently \(P-L\ge (\delta/4)(P+L)+\delta n^2/8\) by substitution. Since \(\sum_u\|A_u\|_F^2\le P+L\), the correlation bound gives \(\delta n=O(k\sqrt G)\) by the arithmetic-geometric mean inequality. The logarithmic term is negligible if \(\delta^3 N\) grows, since \(G\le 2N\delta/c\). This proves the stated bound.

## Scope

For a single softmax threshold with margin, the signed result applies when the normalization is comparable to a query-public scale and the resulting sum of absolute contributions divided by the margin is bounded. No such restriction holds in general. Two individually readable replies already evade this encoding. Read \(X_i\) and \(Y_j\) and accept precisely when they agree. A worker allowed to see the whole query batch could also store the answer for an assigned target. Neither operation is covered by this theorem. In particular the same-length search reduction does not automatically preserve the late-query condition. See `check_lower.py` for exact arithmetic checks and the two-reply counterexample.
