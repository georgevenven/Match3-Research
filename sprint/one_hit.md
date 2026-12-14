# One genuine witness anywhere

Here is a square-root lower bound with no requirement to list all matches, to represent negative answers, or even to avoid false guesses. Its restriction is on how much a **single proposing worker** can learn, not on how much the workers together know.

## Statement

Take exactly \(N\) symbols modulo \(M=N^4\). Split the rows by any balanced three-way partition, public to all parties. In one branch the three parties see their own input lists and may write \(h\) bits in total on a shared board. They can interact adaptively with unlimited computation. A branch proposes a list of at most \(L\) triples of **values**, determined by the transcript and public coins. A pair of values suffices, since the third is fixed modulo \(M\). Different branches can share random coins. Each must be simulable separately within the stated budget. A worker's local proposal can be made public by charging its description, for instance \(O(\log N)\) for a single triple.

Suppose \(N\) branches collectively propose at least one genuine witness on each positive input with probability at least \(2/3\), even just on distinct inputs with a single unordered hit and three different indices. For \(L=o(N^3)\) the required cost per branch is
\[
                       h=\Omega(\sqrt N).
\]
In particular an arbitrary number of incorrect proposals does not spoil the argument within that list bound. One can allow \(aN\) branches for any fixed constant \(a\). The blackboard is a device for proving a lower bound. No external party, extra input row or actual communication round is part of the attention task.

There is a Boolean version. Suppose each branch gives one acceptance bit. If the OR is always sound and succeeds on at least \(2/3\) of coins on each positive input, the same bound holds. For this version take \(N\) branches. Soundness on distinct negative inputs suffices. A joint false-positive probability of \(o(1/N)\) per negative input also suffices. Arbitrary two-sided constant error for an OR of possibly redundant flags is a different condition.

## The test distribution

Use a uniformly random balanced partition. Under \(P\), all inputs are independent uniform residues. Mark one independent uniform index in each part, hiding them from the protocol. Under \(Q\), condition on the three marked values summing to zero. The likelihood ratio on the input and marks is \(M\) times this indicator. The marks, after forgetting the partition, are uniform distinct positions. Under \(Q\) every proper subcollection of the planted triple is independent uniform. All other rows remain independent uniform. With probability \(1-O(1/N)\) the input has no additional unordered match, even with reuse, and all symbols are distinct. Indeed every other unordered triple uses at most two planted indices and matches with probability at most \(3/M\); the probability of any pair collision is at most \(\binom N2/M\). Under \(P\) the sharper bound
\[
 P[\text{any hit}]\le\frac{\binom N3+N(N-1)+3N}{M}
\]
uses the coefficient one in the two-distinct-index case.

For a reduction from an attention algorithm the simulated proposals must be the algorithm's own proposals independently of the artificial partition. More generally it suffices that the promised success holds under the planted joint law of input and partition.

## What a short interactive transcript can reveal

Fix the partition and coins. Write \(n=\lfloor N/3\rfloor\). At each prefix \(\tau\) with positive \(P\)-probability, the possible lists are a Cartesian product, because the next speaker sends a function of its own list and the public history. Thus the lists remain independent under \(P\) given \(\tau\). For one part let \(p_\tau\) denote the conditional law of its marked value, and \(u\) the uniform law on the group. For a terminal transcript \(T\) define
\[
 d_T=\log(1/P[T])/n
\]
with natural logarithms. Then \(D_{\rm KL}(p_T\Vert u)\le d_T\). In fact conditioning on the transcript costs \(\log(1/P[T])\) in total divergence from the product measure. The sum of the one-coordinate divergences is no larger, by entropy subadditivity, and \(p_T\) is their average within its part. A depth-\(h\) binary tree has at most \(2^h\) leaves, so
\[
 P[n d_T> h\log 2+x]\le e^{-x},\qquad \|d_T\|_2=O((h+1)/n).
\]
For any \(0\le f\le1\), including a function chosen separately at each leaf, the entropy inequality gives
\[
 p_T f\le 4d_T+4\log(u e^{f/4})\le4d_T+\tfrac54 u f .
\]
The first inequality follows by comparing to the probability measure proportional to \(e^{f/4}u\), the second from convexity on \([0,1]\).

A value crosses the threshold the first time \(p_\tau(z)>3/(2M)\) along a path. Let \(S_T\) be the set of values that have **ever** crossed for this part and \(a_T=u(S_T)\). It is important to include values that later fall back. We claim
\[
              \|p_T(S_T)\|_2\le44\|d_T\|_2.
\]
To prove it, let \(E_j\) be the set crossing for the first time at step \(j\), \(a_j=u(\bigcup_{i\le j}E_i)\), and \(W_T=\sum_j a_j\mathbf1_{E_j}\). Padding a stopped path changes nothing. Then \(0\le W_T\le a_T\) and \(u W_T\ge a_T^2/2\). By conditioning each term on the prefix at its crossing,
\[
 E_P[p_T W_T]\ge\tfrac32 E_P[u W_T].
\]
On the other hand the entropy inequality with \(f=W_T/a_T\) (zero at \(a_T=0\)) gives \(p_T W_T\le4a_T d_T+\tfrac54 uW_T\). Combining and applying Cauchy–Schwarz gives \(\|a_T\|_2\le32\|d_T\|_2\). Apply the same entropy inequality to \(\mathbf1_{S_T}\) to obtain the claim.

Let \(B\) be the event that in at least two parts the actual marked value ever crosses. Given \(T\) under \(P\), the marked values are independent. The three pair bounds and Cauchy–Schwarz give
\[
 P(B)\le 3\cdot44^2 E_P[d_T^2].
\]
Under \(Q\) they need not be independent. Stop at the first time two parts have crossed. For each fixed prefix only the speaking part's posterior can change at a step. Thus at that time a third part has never crossed. Given this prefix and the other two marked values under \(P\), the required third value has probability at most \(3/(2M)\) if it has not crossed, and contributes zero if it has. For each of the three possible pairs \(i,j\), compare the planted mass stopping with this pair to the base mass of the **first time both of these two have crossed**, with no restriction on the third part on the base side. The latter stopping rule uses only the transcript prefix and the two marked values. For that fixed pair the possible first times are disjoint, even if the third part crossed earlier. Integrating the third value as above and summing gives
\[
 Q(B)\le \tfrac32\sum_{i<j} P[\text{both }i,j\text{ ever cross}]
 \le \tfrac32\cdot3\cdot44^2 E_P[d_T^2]=O((h+1)^2/n^2).
\]
Restricting the comparison mass to the third value having stayed below threshold under \(P\) would be unjustified.
This use of the first crossing time avoids a factor for the number of communication rounds.

## Finishing both bounds

Off \(B\), at least two parts have marked values with final probability at most \(3/(2M)\). For a specified ordered triple and transcript the likelihood-weighted probability of those marked values, conditional under \(P\), is at most \(M(3/(2M))^2=9/(4M)\). Include all six permutations of every proposal. A single branch therefore names the planted triple with probability at most
\[
                    O((h+1)^2/n^2)+\frac{27L}{2M}.
\]
Sum over the branches and add the probability of unintended matches. This proves the witness claim. In particular no test for valid negative answers was used.

For any accepting event \(A\) determined by the transcript, \(Q(A\setminus B)\le3P(A)\). Split according to whether the first part has ever crossed. If it has not, use that part for the last constrained value and bound its contribution by \(3/2\). Otherwise the second part has not crossed and serves the same purpose. Thus for the OR of sound flags,
\[
 Q[\text{any acceptance}]
 \le O(N(h+1)^2/n^2)+3N P[\text{any hit}]
 \le O((h+1)^2/N)+\tfrac12+O(1/N).
\]
The joint completeness requirement forces the result. If repeated inputs are unrestricted add \(3N\binom N2/M=O(1/N)\). With occasional false positives add \(3N\) times their probability under \(P\).

## Even a rough difference can be hard to predict

The proposal bound has a useful extension to **very large** sets of possible triples. For each branch and transcript, consider any relation \(\mathcal R\) of ordered triples of values with sum zero. Suppose that fixing **any one coordinate** leaves at most \(\Delta\) possibilities for the other two. On the planted distribution the probability that any one of \(N\) branches contains the marked triple in some order is at most
\[
                 O((h+1)^2/N)+\frac{81 N\Delta}{2M}.
                 \tag{1}
\]
To check this, fix a terminal transcript outside the crossing event for the marked values. Choose a pair of low coordinates. In the likelihood calculation their two probabilities times \(M\) are at most \(9/(4M)\). Sum the conditional probabilities of the third coordinate, charging at most \(\Delta\) choices each time. There are three choices of low pair and six orders. Finally add the bound for crossing and sum over the workers.

In particular suppose a worker guesses \(g\) as the difference of two values of the planted triple, in either order, up to circular error \(e\) modulo \(M\). Fixing one of those values leaves at most \(2\lfloor e\rfloor+1\) choices for the other. Fixing the remaining value instead gives an equation for **twice** the first value, with at most two solutions per difference even when \(N\) is even. Thus \(\Delta\le2(2\lfloor e\rfloor+1)\) per guess. Even naming **one approximate difference anywhere**, with \(e=o(M/N)\) and constant success, requires \(h=\Omega(\sqrt N)\). The order of the error threshold is real. \(N\) public guesses spaced around the circle achieve error \(\lceil M/(2N)\rceil\) with no input communication. Simply guessing one member of the triple has no such lower bound. Each row can name itself. This explains the requirement on every coordinate of a slice.

### Consequence for a dense last layer

Here all second-layer queries and score choices may be arbitrary. We impose a condition on the **representation of a recovered witness**. Each first-layer worker \(j\) determines up to \(H\) public-coordinate value vectors \(v_{ja}\in\mathbb R^d\) of norm at most \(\sqrt d\). For an arbitrary receiving target \(i\) let
\[
                u_i=\sum_{j,a}w_{ija}v_{ja},\qquad
                \sum_{j,a}|w_{ija}|\le 1 .
\]
The weights may depend on every learned state. The class includes a convex mixture of entire normalized heads with their value projections already applied. The restriction is that a source vector is determined at the source. A receiver-specific transformation of the vector is a different operation.

Fix \(0<\rho\le1\) and public signs \(c_g\in\{-1,1\}^d\) for the \(M\) possible differences, with pairwise inner products at most \(\rho^2 d/2\). Such a choice exists at \(d=O(\rho^{-4}\log M)\) by independent signs, Hoeffding and a union bound. Suppose on a unique-hit input at least one matched target returns a vector with correlation
\[
                     \langle u_i,c_{y-z}\rangle\ge\rho d
\]
for its actual pair of partners, in either order. This need only happen with constant probability over the coins. Then whenever \(H/\rho^2=o(M/N)\), computing the source vectors requires \(h=\Omega(\sqrt N)\) bits per worker. In particular two-layer softmax with this readout has \(mpHD=\widetilde\Omega(\sqrt N)\) at fixed \(\rho\). No sparsity, margin on logits, or public estimate of the softmax denominator is needed.

Indeed some \(v_{ja}\) has absolute correlation at least \(\rho d\). For either choice of sign, one vector can have positive correlation this large with at most \(2/\rho^2\) codewords. If it does so with \(l\), Cauchy–Schwarz against their sum gives \(l^2\rho^2\le l+l(l-1)\rho^2/2\). Each sender can therefore list at most \(4H/\rho^2\) differences using its transcript alone. Apply (1) to the union of their relations with \(e=0\). No worker has to transmit the list. The proof allows any postprocessing used to name these candidates locally.

A rounding perturbation of norm at most \(\rho\sqrt d/2\) costs at most half the correlation. For example, use a code with pairwise inner products at most \(\rho^2d/8\) and apply the argument at \(\rho/2\). On a denominator-\(S\) grid rounding the final mean costs at most \(1/S\) per coordinate. With internally floored probabilities take the actual nonnegative probabilities for \(w\), of total at most one per head. Product floors contribute at most \(N/S\) per coordinate for a convex mixture. Thus \(S\ge 2N/\rho\) suffices for those errors. The result concerns the readout before arbitrary nonlinear decoding. If a small signal can be amplified, or different coordinates can be assembled from unrelated sources with large total weight, the inference of a good individual sender may fail. In particular it cannot be applied to the Boolean-to-witness decoder merely by re-encoding its final answer.


## A stronger statement at any designated target

There is a different guarantee when we ask about a **fixed** target \(i\). Here the communication budget can be nearly linear. Fix its symbol \(a\) and distribute the other positions between two parties, at least \(n=\lfloor(N-1)/2\rfloor\) per side. Take arbitrary public coins and an interactive transcript \(T\) of at most \(h\) bits on these lists. Each finite protocol can be padded with public blanks. The two experiments are as follows.

* Give the parties independent uniform lists and run the protocol. Separately sample a uniform hidden position \(J\) on the left and \(K\) on the right, and an independent uniform residue \(Y\).
* Use the same independent uniform positions and \(Y\), but install \(Y\) at \(J\) and \(-a-Y\) at \(K\) before running the protocol. All other positions are independent uniform.

The total variation distance between the laws of **the entire tuple** \((T,J,K,Y)\), including public coins, is at most
\[
                         \sqrt{h\ln(2)/n}.
\]
Thus even the proposed witness values and their locations can be disclosed after the transcript. Neither can be disclosed to the protocol while it is running.

Indeed fix the coins. For each terminal transcript under the first experiment, write \(p_{T,j}\) and \(q_{T,k}\) for the conditional symbol laws at the indicated coordinates. Independence of the two lists conditional on the transcript gives the exact likelihood ratio of the second tuple to the first,
\[
                    M p_{T,J}(Y)\,M q_{T,K}(-a-Y).
\]
For \(u,v\ge0\), \((1-uv)_+\le (1-u)_++(1-v)_+\). Integrating the **deficit** of the ratio therefore bounds total variation by the expected sum of the two one-coordinate total variations from uniform. Entropy subadditivity as above gives
\[
 E\left[D_{\rm KL}(p_{T,J}\Vert U)+D_{\rm KL}(q_{T,K}\Vert U)\right]
 \le H(T)/n\le h\ln(2)/n .
\]
Pinsker's inequality and Cauchy–Schwarz give the claim. Arbitrary posterior spikes are harmless on the deficit side. Averages over the coins preserve the bound.

In particular a transcript-dependent list of at most \(L\) **individual values** contains a designated oriented partner with probability at most \(L/M+\sqrt{h\ln(2)/n}\) in the planted experiment. The same conclusion for either partner has \(2L/M\) in place of \(L/M\). A list of \(d\) candidate left positions has probability at most \(d/|\text{left}|+\sqrt{h\ln(2)/n}\) of containing the left partner. The protocol may choose its list adaptively. The bounds still hold for lists of values selected after seeing the hidden positions, or lists of positions selected after seeing the hidden values.

For a uniformly random ordered pair of partner positions among the other \(N-1\) rows, first draw the balanced partition uniformly. The same estimates hold by averaging. Choose \(a\) uniformly too. Then the two inputs have, respectively, no hit and exactly one unordered hit with probability \(1-O(1/N)\), by the earlier calculation. Index reuse does not change this conclusion. So for worst-case Boolean accuracy \(2/3\) at the designated target, the transcript needs \(\Omega(N)\) bits. This bound also applies on the two distributions conditioned on no hits and on exactly the planted hit. It avoids testing the solver on a rare, specially tagged negative input.

An adaptive policy can name its next row on the basis of the public transcript, requesting raw symbols or learned first-layer states. The simulation costs \(O(k(H(m+1)(p+\log N)+\log N))\) bits on the internal grid for \(k\) such reads. For the output-rounded convention use the comparison simulation above and include its failure probability. Thus, on ordinary random inputs, inspecting few first-layer states cannot even narrow a planted pair to a small fraction of the vocabulary. This is a statement about reading a few selected states. An attention layer can examine all rows at once.


## What this covers in attention

A named first-layer state on the fixed grid costs \(O(H(m+1)(p+\log N)+\log N)\) board bits. Send the receiving symbol. Each part transmits its partial exponential masses and, once the denominators are known, its partial weighted sums, with the internal tick bounds in [the split-sum proof](direct-product.md).

For exact normalized means with monotone rounding to at most \(2^p\) possibilities per head coordinate, the cost is \(O(Hmp\log^2(2N)+\log N)\) with error \(N^{-5}\) per row. Here are details for three parties, since a two-party comparison protocol alone does not suffice.

* For a fixed query, a threshold is the sign of an additive expression with one weight per position and possible symbol. There are at most \(N^5\) weights. Preserve every weak or strict outcome by integer weights of \(O(N^5\log(2N))\) bits. To see this, keep nonnegative sums nonnegative, scale negative sums to be at most \(-1\), split variables into positive and negative parts, and minimize their sum. A basic optimal solution exists, and clearing the common determinant gives the stated bound by Cramer's rule and Hadamard's inequality. Reverse signs for the other tie convention. This is free local preprocessing for the communication simulation only.
* Each party now holds an integer subtotal. For shift \(j\), the sum \(s_j\) of the three floors after division by \(2^j\) determines the sign if it is nonnegative or at most \(-3\). Only \(-2,-1\) are ambiguous. Moving to a finer shift replaces \(s\) by \(2s+d\) with \(0\le d\le3\). Once resolved it stays resolved. Even at shift zero a negative ambiguous sum is unambiguously negative as an exact integer. Binary search the boundary of the ambiguous range, with this special rule at zero.
* For each shift distinguish \(-2,-1\) and the two adjacent resolved ranges by testing equality to the constant possibilities at the first resolved refinement. At a sufficiently coarse initial shift the only possible sums lie in \([-3,0]\). After an ambiguous shift the first resolved value is in \([-4,1]\). Test membership of \(\{-2,-1\}\) at intermediate shifts by sending the three residues modulo a fresh public random prime. Choose it uniformly from the first \(N^{20}\) primes. A nonzero difference has only \(O(N^5\log(2N))\) prime divisors. The prime and residues cost \(O(\log N)\) bits by the elementary prime count. A union bound over the \(O(\log N)\) shifts and all threshold tests is sufficient. One can assume \(Hmp\le N\) or the desired resource bound already holds.

A public query selecting a row adaptively, and a public output rule after the requested states are known, work in the same way. Extra scans of the raw inputs are allowed whenever the parties can reduce them to a few bits, for instance a local OR per part. As a consequence a detector that accepts if **some** pair of a first-state row and a raw target passes a sound predicate has \(mpH=\widetilde\Omega(\sqrt N)\). For each state, every part scans its own possible targets and reports a bit. The result permits the first state to depend on the entire batch. It also permits certified witness values from any one of the \(N\) workers, followed by raw-input verification.

An arbitrary later layer can combine all \(N\) learned states and may use a different learned query for each target. No low-cost simulation of this case follows. The argument concerns communication, not a running-time assumption about [planted sums](https://eccc.weizmann.ac.il/report/2023/060/).
