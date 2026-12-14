# A direct product for real comparisons

We measure one comparison as one question of the form \(f(x)\ge g(y)\), where Alice knows \(x\), Bob knows \(y\), and both functions can depend on the public coins and all prior responses. Ordinary transmitted bits are allowed at unit cost. This is the comparison model used for a rounded normalized attention head.

**Claim.** There are absolute constants \(\alpha,\beta>0\) such that for all sufficiently large \(t,r\), solving all \(t\) independent non-disjointness problems on \(r\) bits with at most \(\beta tr\) comparisons has worst-input joint success at most \(2^{-\alpha t}\). We also allow nonnegative mixtures of trees in the following sense. For each fixed public tape, sum the output weights of at most \(P\) depth-\(h\) trees, with a fixed label and weight in \([0,1]\) at each leaf. On each actual input the total weight must be at most one. Rejection contributes zero. Success is the expected mass of the correct label. The cost is \(h+\log_2 P\). In particular this includes guessing a unique verifiable certificate. It excludes unlimited credit for many competing guesses.

The proof adapts [Klauck's search reduction and intersection sampling lemma](https://arxiv.org/pdf/0908.2940#page=12) to comparisons. The extra step is a small-rectangle bound with a power strictly larger than \(1/2\). We give the derivation so the use of real comparisons and of nonnegative sums can be checked independently. The comparison split is related to the potential argument in [Chattopadhyay, Lovett and Vinyals](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2019.14). No new lower bound for fully general deep attention is inferred from the communication theorem alone.

## From rectangles to comparison trees

Take \(n\) a multiple of four, \(m=n/4\), and let \(\mu_j\) be uniform on pairs of \(m\)-subsets of \([n]\) with intersection of size \(j\). For a rectangle \(A\times B\), let \(a,b\) be the marginal fractions of the two families among the \(m\)-subsets. By Klauck's Lemma 5, for some absolute \(\gamma>0\), all \(k\le\gamma n/2\) and large \(n\),
\[
 \Delta(A\times B):=\mu_0(A\times B)-2^{k+1}\mu_k(A\times B)\le 2^{-\gamma n}.
\]
Here is a derivation of the sampling inequality, to make explicit its validity at every residual weight. It uses [Razborov's partition experiment](https://people.cs.uchicago.edu/~razborov/files/dis.pdf#page=3). We give constants for all sufficiently large sizes.

Take any weight \(l\) on a universe of size at least \(4l-1\). Choose disjoint sets \(T_1,T_2,\{i\}\) uniformly, of sizes \(2l-1,2l-1,1\). Write \(A_0,A_1\) for the densities of the left family among the \(l\)-sets of \(T_1\cup\{i\}\) excluding or including \(i\), respectively. Define \(B_0,B_1\) on the right in the same way. By symmetry \(E[A_0B_0]\) is the rectangle probability at disjointness and \(E[A_1B_1]\) is its probability at one intersection.

Fix \(S=T_1\cup\{i\}\) and \(T_2\), so \(B_0\) is fixed and \(i\) is uniform in \(S\). Let \(z\) be the left family's density among all \(l\)-sets of \(S\). When \(z>0\), write \(p_j\) for the frequency of \(j\) in a uniform member of that restricted family. Then \(A_1=2zp_i,\ A_0=2z(1-p_i)\) and \(E_i[A_0]=z\). With natural logarithms, entropy subadditivity gives
\[
 2\sum_{j\in S}(p_j-1/2)^2
 \le 2l\ln2-\ln\!\left(z\binom{2l}l\right)
 \le \ln(2l+1)+\ln(1/z).
\]
The first inequality uses \(\ln2-H_{\rm bin}(p)\ge2(p-1/2)^2\), obtained by taking two derivatives. The last uses maximality of the central binomial coefficient.

If \(z\ge2^{-l/10000}\), at most \(200(\ln(2l+1)+l\ln(2)/10000)\le l/25\) indices have \(p_j<9/20\). As \(A_0\le2z\), their total share of \(E_i[A_0 B_0]\) is at most \(1/25\). If \(z\) is smaller, discard this case at additive cost \(2^{-l/10000}\) in the expectation, including empty families. Repeat with the two sides exchanged. On every remaining partition both ratios are favorable, \(A_1\ge(9/11)A_0\) and \(B_1\ge(9/11)B_0\). Thus
\[
 E[A_1B_1]\ge (9/11)^2\bigl((23/25)E[A_0B_0]-2\cdot2^{-l/10000}\bigr).
\]
In particular the disjoint probability is at most twice the one-intersection probability plus \(3\cdot2^{-l/10000}\).

To pass from \(\mu_j\) to \(\mu_{j+1}\), first fix a uniform common \(j\)-subset, then apply this inequality with \(l=m-j\) on the remaining \(n-j\) elements. Both resulting joint laws are uniform by permutation symmetry. Averaging and iterating gives
\[
 \mu_0(A\times B)\le2^k\mu_k(A\times B)+3(2^k-1)\,2^{-(m-k)/10000}.
\]
For instance \(\gamma=10^{-5}\) works in the stated sampling bound for all sufficiently large \(n\). The rest of the comparison proof uses only that bound.


### Small rectangles and signed weights

There is a second bound
\[
 \mu_0(A\times B)\le(n+1)^3(ab)^{2/3}.
\]

For this bound use independent coordinate pairs with probabilities \(1/2,1/4,1/4,0\) on \(00,01,10,11\). Each bit has marginal probability \(1/4\) of one. For nonnegative functions \(u,v\) on one bit,
\[
 E[u(X)v(Y)]\le \|u\|_{3/2}\|v\|_{3/2}.
\]
Indeed Hölder reduces this to \(\|E[v(Y)\mid X]\|_3\le\|v\|_{3/2}\). With \(v(0)=1,v(1)=z^2\) this says
\[
 4(2+z^2)^3+36\le9(3+z^3)^2 .
\]
The difference is \((z-1)^2(5z^4+10z^3-9z^2+26z+13)\), nonnegative by splitting at \(z=1\). Scaling and continuity handle other \(v\). The bound tensorizes by conditioning on the first coordinate pair, applying the induction hypothesis to the remaining coordinates, and applying the one-bit bound to the two resulting norms. Apply it to the indicators supported on the fixed-weight families. Their unconditioned marginal probabilities are at most \(a,b\). Conditioning on counts \((n/2,n/4,n/4)\) costs at most \((n+1)^3\), since these mean counts maximize the multinomial probability. The conditional law is exactly \(\mu_0\).

Taking powers \(1/8,7/8\) of the two bounds gives
\[
 \Delta(A\times B)\le L_n(ab)^{7/12},\qquad L_n=(n+1)^3 2^{-\gamma n/8}.
\]
This also holds for negative \(\Delta\). If \(E\) is the accepting region of a depth-\(h\) comparison tree, then
\[
 \Delta(E\cap(A\times B))\le 100^h L_n(ab)^{7/12}.
\]
For a leaf this is immediate. Split \(A\) into lower and upper halves by the first comparison value, putting ties on either side as necessary. Split \(B\) at the same threshold, with equalities on the side for which the two cross rectangles are settled. For \(f\ge g\) the low \(B\) side includes equality. On the cross rectangles drop one comparison. Each costs at most \(100^{h-1}L_n(ab)^{7/12}\). On the other two rectangles recurse at the same depth with fewer rows of \(A\). If their areas are \(a_i b_i\), then
\[
 \sum_{i=0}^1(a_i b_i)^{7/12}
 \le (2ab/3)^{1/12}\sum_i\sqrt{a_i b_i}
 \le (2/3)^{1/12}(ab)^{7/12}.
\]
Here each half has at most \(2/3\) of \(A\) when \(|A|\ge2\). Since \((2/3)^{1/12}+2/100<1\), the induction closes. With one row of \(A\), its intersection with any event is already a rectangle. Empty sides contribute zero. Strict comparisons are handled by reversing the test and the branch labels.

The comparison step from the signed rectangle hypothesis, including ties and negative weights, is verified in `GTCorruption.acceptSum_univ_le` in the reporting proof file. The sampling and search arguments here are mathematical.

## Search with weighted answers

On a universe of size \(n+k\), give each party \(m+k\) elements. Denote the uniform laws with intersection sizes \(k\) and \(2k\) by \(\nu_k,\nu_{2k}\). The task is to name \(k\) distinct intersection elements. Consider a leaf with accepting region \(E\) and candidate \(I\) of size \(k\). Let \(F=E\cap\{I\subseteq X\cap Y\}\). Conditional on containing \(I\), the two laws on the remaining \(n\) coordinates are exactly \(\mu_0,\mu_k\), and the restricted leaf test still uses at most \(h\) comparisons. Consequently
\[
 \nu_k(F)\le
 \frac{2^{k+1}}{\binom{2k}{k}}\nu_{2k}(F)
 +\frac{100^h L_n}{\binom{n+k}k}.
\]
This follows because the chance of containing \(I\) is \(1/\binom{n+k}k\) or \(\binom{2k}k/\binom{n+k}k\), respectively. Multiply by the leaf weights and sum. The total correct mass under \(\nu_{2k}\) is at most one. Each tree has at most \(2^h\) leaves. The average success under \(\nu_k\) is therefore at most
\[
 2(2k+1)2^{-k}+P\,200^h L_n .
\]
Averaging over public coins does not change this bound. Thus for a sufficiently small absolute \(\beta_0>0\) and some \(a_0>0\), cost at most \(\beta_0 n\) implies success at most \(2^{-a_0 k}\) for large \(k\le\gamma n/2\).

## Passing to simultaneous decisions

Suppose the decision solver has worst-input success \(\sigma\) and cost \(c\). First use it to find an intersection in each nonempty block. Run it once to identify nonempty blocks, then run \(d\) further copies to binary search within them, testing all left halves simultaneously by zeroing unused coordinates. Exchange the remaining \(\lceil r/2^d\rceil\) bits per party per block to finish. The cost is at most
\[
 (d+1)c+2t\lceil r/2^d\rceil .
\]
The probability mass of a completely correct search is at least \(\sigma^{d+1}\) by fresh independent coins. For weighted trees, concatenate a tuple of branch-tree indices, multiplying leaf weights. The total mass stays at most one by induction for every input. Subsequent test functions may use the earlier transcript.

Set \(k=\lfloor\lambda t\rfloor\) for a small fixed \(0<\lambda<1/2\), and \(n=4\lfloor(tr-k)/4\rfloor\). Pad the search input with up to three zero positions and permute the \(tr\) coordinates publicly into the \(t\) blocks. Under \(\nu_k\), the \(k\) intersection positions lie in different blocks with probability at least \((1-\lambda)^k\). A fully correct search in this case names the required set. On all other paths use any default or reject. First choose \(d\) large, then \(r\) large and \(\beta\) small so that \(c\le\beta tr\) implies the displayed cost is at most \(\beta_0 n\) and \(k\le\gamma n/2\). We obtain
\[
 (1-\lambda)^k\sigma^{d+1}\le 2^{-a_0 k}.
\]
Choosing \(-\log_2(1-\lambda)<a_0/2\) proves the claim with an absolute \(\alpha>0\).

## Implication for the attention bounds

In [the one-exception argument](direct-product.md) one can take \(C=Hmp\) for monotone per-head rounding of exact normalized means. Each threshold is a single real comparison. If the party holding a target also owns its query, send its finite code when needed. For the original public targets no query messages are needed. Use \(t=\max(t_0,\lceil(s+2)/\alpha\rceil)\) and ensure \(r\) exceeds the fixed cutoff as in that argument. The strong direct product then removes the comparison-simulation logarithm. The tick-based grid simulation remains unchanged.
