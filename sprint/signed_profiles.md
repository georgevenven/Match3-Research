# A common signed combination for all tests of a few learned rows

## Claim

Use exactly \(N\) positions, modulus \(N^4\), and any deterministic first layer with the following property. On a public two-party input cube whose entries are functions of at most one bit each, the two parties can reconstruct any specified outgoing state with \(h\ge1\) bits of interaction, including its retained data. The state must be a public function of the transcript. Local computation, positions and the number of messages are unrestricted. In particular the tick-bounded internal-floor layer satisfies this with
\[
                h=O(H(m+1)(p+\lceil\log_2(2N)\rceil))
\]
by exchanging the receiving bit, partial exponential sums, and then the partial sums of the floored products using the known denominator. A real comparison at unknown precision is a different primitive.

Fix \(k\ge1\) with \(k(h+\log_2(2N))\le cN\), for a sufficiently small absolute \(c>0\). Write \(Z_j(x)\) for the complete state at row \(j\). With probability \(1-O(1/N)\) over \(N\) independent uniform input values \(x\), the input is distinct and all targets are negative. **Simultaneously for every target and every protected set of at most \(cN\) input positions** there are distinct alternative inputs \(x^1,\ldots,x^s\) and signs \(\sigma_b\in\{-1,1\}\) with the following properties.

1. Each alternative has distinct symbols. It agrees with \(x\) at the target and the protected positions. Its only matching triples are the target with disjoint pairs of other positions. There are at least \(cN\) such pairs in each alternative. Thus both index conventions give the same answers.
2. The same signs work in **every abelian group**, for **all** sets \(S\) of at most \(k\) positions and **all** functions \(f\) on the states there:
\[
      \sum_b\sigma_b=1,\qquad
      f(Z_S(x))=\sum_{b=1}^s\sigma_b f(Z_S(x^b)).                  \tag{1}
\]
3. We can take \(s\le 2^{O(k(h+\log(2N)))}\). Moreover only one side of the public pairing of positions varies in the alternatives.

The unweighted analogue, with nonnegative coefficients, is generally false even for a layer that just retains the input. The signs are essential. The bound is about simultaneous tests, stronger than giving a different indistinguishable input for each set of observed rows. It allows arbitrary amounts of cancellation between the tests.

## Proof

Use the random embedding in [the first-state argument](fresh_states.md) with one target. The target symbol is uniform. Pair the remaining positions arbitrarily, leaving at most one uniform leftover. Each pair has three new independent uniform residues \(A^0,B^0,A^1\), with \(B^1=-x_{\rm target}-A^1\). Choose \(b\) uniformly from \(\{0,1\}^n\) for the \(n=\lfloor(N-1)/2\rfloor\) pairs. Alice uses the complement \(1-b\) to choose the \(A\) alternatives, and Bob uses \(b\) to choose the \(B\) alternatives. For every control string the observed array is iid uniform. All the possible arrays are fixed before drawing \(b\).

Mark all pairs with noncancelling variables in any realized unintended equality or zero sum among the options as in the cited proof. The chance of more than \(n/32\) marked pairs is \(2^{-\Omega(n\log N)}\). Freeze these pairs and the pairs meeting protected positions. Their identities are independent of the controls. Condition on these options and frozen controls. If the fixed positions already have a collision or a hit then there is no original distinct no-instance here, and we need not do anything. Otherwise the free pairs give a cube with \(m\ge n-n/32-cN\) switches on each side. All completions are distinct and only \(11\) in a free pair produces a hit. The remaining \(b\) is uniform on \(m\) bits. We use the entire product cube for communication, even though the original input uses only the complementary pairs.

For each \(S\) of at most \(k\) rows, concatenate their protocols. The possible leaves are disjoint rectangles \(A_\lambda\times B_\lambda\) on which \(Z_S\) is fixed. Include the empty set with its one constant leaf. Across all these protocols the total number of rectangles is at most
\[
          R=\sum_{i=0}^k\binom Ni 2^{hi}\le (1+N2^h)^k.
\]
For each Bob string \(b\) form a single vector \(v(b)\in\{0,1\}^R\) of all indicators \(1[b\in B_\lambda]\). It has a constant one coordinate. This list is the same for every Alice input. For fixed \(a\), any group-valued function of the selected row states is a sum over leaves of the values attached to them, multiplied by \(1[a\in A_\lambda]v_\lambda(b)\).

Partition the \(m\)-bit strings into classes of equal Hamming weight and minimum pairwise distance at least \(m/8\). At most
\[
         (m+1)\sum_{j<m/8}\binom mj\le(m+1)2^{H_2(1/8)m}
\]
classes suffice by greedy coloring, where \(H_2\) is binary entropy. Use the standard subset-sum argument for [dissociated sets](https://arxiv.org/abs/1005.0155). In each class greedily retain a maximal collection with all subset sums of its \(v(b)\)'s distinct in \(\mathbb Z^R\). If \(d\) vectors are retained then \(2^d\le(d+1)^R\), by counting possible sums. Hence \(d\le4R\log_2(2R)\). This uses the monotonicity of \(\log_2(d+1)/d\) for positive \(d\) and the bound at \(4R\log_2(2R)\).

Unless the original \(b\) is retained, adjoining it creates two equal subset sums. Cancel common members and isolate \(v(b)\). Thus
\[
                      v(b)=\sum_l \sigma_l v(b_l)
\]
for distinct retained \(b_l\) of the same class. The constant leaf forces the signs to sum to one. Keep Alice fixed at \(a=1-b\) in all terms. The rectangle formula then gives (1) by ordinary integer addition before mapping to any group. Every \(b_l\) has at least \(m/16\) ones where \(b\) had zeros, since the weights agree and the distance is at least \(m/8\). These are exactly the active pairs.

The fraction of exceptional original columns is at most \(4R\log_2(2R)(m+1)2^{-(1-H_2(1/8))m}\). With \(c\) small enough this is exponentially small in \(N\), even after summing over the targets and \(\sum_{i\le cN}\binom Ni\) protected sets. For each choice, failure on a distinct no-instance is bounded by this exception plus the marking tail. The chance of a duplicate or a hit in the original array is a **single common** \(O(1/N)\) term. Different targets need not use the same alternative inputs.

## Consequences

* One can force preservation of any \(s_0\le k\) specified first-layer states in **every** alternative and retain (1) for all \(k-s_0\) row tests. Discard alternatives disagreeing on the specified states, using (1) with the indicator of agreement times each test. The surviving signs still sum to one.
* Consider a function that is a sum of arbitrary functions of at most \(k\) first-layer states, taking values in any abelian group. Even an adaptive decision tree reading \(k\) states has such a representation, by summing its leaf contributions. If the function vanishes on all inputs positive at the target, it must also vanish on the original no-instance. The conclusion is simultaneous over all such functions, with no coefficient bound or integrality assumption. This also rules out exact decisions by an additive identity on positives, since nonzero on a negative would be required.
* With arbitrary real scores and values in a last **exact mean** layer, testing a coordinate against a fixed value is a sum identity after clearing its positive denominator. To test an entire vector, clear each equality separately and denote its residual by \(e_j\). Use the single sum \(\sum_j a^j e_j\) for an integer \(a\) outside the union of the root sets of the nonzero residual polynomials. Such an integer exists since the input domain is finite. This scalar vanishes exactly on vector equality, even with a different denominator for each coordinate. Each summand uses only the receiver and one source. A union of \(r\) vector equalities is covered by multiplying these \(r\) sums, using at most \(1+r\) states per term. This gives \((1+r)(h+\log(2N))=\Omega(N)\). The representatives may depend on the receiver state. This proof requires ordinary bit protocols in the first layer. The [algebraic-score argument](zeros.md) also treats exact internal real arithmetic in that layer.
* The argument extends to public randomness with no false negatives. Fix a tape which accepts every positive input, possible almost surely on the finite domain. The signed combination can depend on that tape. At a typical independent uniform no-instance the algorithm cannot reject correctly by any of these identities except on the stated small exceptional set of input-tape pairs. This contradicts constant worst-case rejection probability. The same reasoning applies whenever exact rejection indicators have a short expansion.


## Arbitrary decoding of several sums

There are two useful ways to apply the claim to dense later layers. In either case a receiver may use its own previous state and all sources. Every local decoder is unrestricted. On each actual input the receiver is to be reproduced exactly.

**Few possible real totals.** For a fixed receiver state let a layer consult several sums of functions of the receiver and a single source. For its \(i\)-th sum assume at most \(s_i\) distinct possible totals over the actual previous states. The summands may also depend on earlier sum values at that receiver. In that case require the count bound for each fixed prefix of answers. Then a bounded function of the next state expands over the reals into a sum of functions of at most
\[
                              L=1+\sum_i(s_i-1)
\]
previous states per term. Indeed branch on the possible total values. At each node a univariate Lagrange polynomial of degree at most \(s_i-1\) gives the indicator for its chosen branch. Multiply along a path, expand the products of sums and sum over paths. Impossible prefixes vanish before any continuation values matter. Each source factor uses one row in addition to the common receiver. The count bound can use a maximum path budget. Coefficients may be arbitrarily large.

For a true internally rounded head, take the exact sum of exponential ticks first. For a specified denominator each probability and product floor is then local to the receiver-source pair, including the grid convention at zero. One can take the next sums to be the actual returned coordinate totals, including head summation when appropriate. For a real head with output rounding the numerator and denominator sums work, but the number of rounded outcomes alone is not a bound on their ranges.

**Residues, including low bits.** Fix a prime \(p_0\), the same at all these layers. Suppose the \(i\)-th query returns an integer sum modulo \(P_i=p_0^{a_i}\). Use
\[
                         L=1+\sum_i(P_i-1).
\]
This formula does not charge the size of the integer summands, the number of sources, or how many times a sum wraps. It allows negative summands. Over \(\mathbb F_{p_0}\), reduce each summand \(f_j\) to its nonnegative residue and work modulo \(z^{P_i}\). Then
\[
                  \prod_j (1+z)^{f_j}=(1+z)^{(\sum_j f_j)\bmod P_i}
                                      \pmod {z^{P_i}}
\]
because \((1+z)^{P_i}=1+z^{P_i}\). The \(P_i\) possible right sides form a basis by triangularity. A linear functional of their coefficients recovers the indicator of any residue. Every term of degree \(l\) on the left uses at most \(l\) distinct sources, because all constant coefficients are one. Branch and compose as before. This includes decision rules on low binary digits at \(p_0=2\). If a shared denominator is needed it must be known or recoverable from earlier allowed queries. A high bit of an arbitrary sum is not a single parity query.

In either regime apply the expansion to **joint** functions of any requested states, by multiplying their path indicators before moving to the preceding layer. At fixed receiver states the coefficients and tables can be made part of the bounded-arity functions. There is no bound on the number of terms. Using real expansions throughout, or one common prime throughout, the product \(K=\prod_{a=2}^D L_a\) gives
\[
                          K(h+\log(2N))=\Omega(N).               \tag{2}
\]
Apply (1) to the exact zero-one **rejection** indicator, which vanishes on positives. This permits the one-sided error described above. For example at constant depth, with \(O(Hm)\) sums per included layer and a bounded number of low bits per sum, (2) yields \(mpHD=\widetilde\Omega_D(N^{1/D})\) at ordinary word precision. For two layers this is the square-root exponent. This example assumes the residue description covers the computations at that layer. General softmax with an unrestricted normalizer and arbitrary high bits is outside it.

**Why neither sign nor error can be ignored.** For one public target a flag at each coordinate may test \(A_iB_i\). Their sum is zero on negatives and nonzero on positives. With independent random binary coefficients, a parity of those flags is nonzero with probability \(1/2\) on any positive and never on a negative. Two such tests with an OR have success \(3/4\). These examples work on the designated disjointness cube. They rule out reversing the equality or dropping the one-sided requirement in a proof using just that cube. The general all-target question remains open.
