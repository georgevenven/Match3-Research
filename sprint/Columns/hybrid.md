# Two layers with a dense part and exceptional senders

This note proves a Boolean lower bound even when the second layer can use both exact dense pooling and a separate list of exceptional interactions. It allows arbitrary jointly chosen real coefficients in the dense part, unknown list sizes, negative corrections, exact ties, arbitrary first-layer embeddings and an arbitrary Boolean decision at the end. A hard instance can have a **full-rank** second-layer weight matrix. The proof combines [actual-column compression](actual.md) with a product of sign witnesses. Guessing all the exceptions individually would cost too much.

## 1. Setting and theorem

Use exactly \(N\) tokens modulo \(N^4\), with or without positions, and either index convention. The input distribution does not depend on the public random tape. Require success probability at least \(2/3\) for each row of each input. First-layer records include the row symbol and all rounded outputs, with arbitrary subsequent processing and retention. As in [actual.md](actual.md), the first layer uses either exact positive normalized means with monotone \(p_1\)-bit quantizers or the internal grid with individual exponential and product ticks bounded by \(2^{p_1}\). Put
\[
 J=H_1(m_1+1)\big(p_1+\lceil\log_2(2N)\rceil\big),\qquad
 L=p_2+\lceil\log_2(2Nh_2)\rceil,\qquad h_2=H_2m_2.
\]
The quantities \(H_i,m_i,p_i\) are positive integers. In layer two, use exact normalized means with monotone quantization to at most \(2^{p_2}\) values per coordinate, with the same extension convention as in [actual.md](actual.md). The decoder can be any function of these outputs and the target's own record. There is no margin assumption.

On the public targets of the direct-product family in [actual.md, Section 2](actual.md), form the stacked second-layer columns, each containing the numerator and denominator terms at all \(t\) targets. Set aside all target senders. For the outside senders assume the following.

* Write \(c_j=b_j+e_j\). Each of \(b_j,e_j\) is determined from the list of first-layer target records and sender \(j\)'s record, together with public data. The two terms may take either sign. In particular they can be defined by one pair rule at each receiver.
* At most \(kt\) **different outside senders** have \(e_j\ne0\). The set is determined by this rule. Its size need not be available to the network. It suffices that the union over all targets have this size. It need not divide evenly among them.
* \(\sum_j b_j\) lies in the span of at most \(R\) of these \(b_j\)'s. As before, a substitute giving positive denominators and exactly the same Boolean decisions after restoring the other terms suffices. Neither the coefficients nor the selected indices are required to be computable locally.

These conditions are on every actual input and tape of the family, including tapes on which the solver errs. They need hold only at the block counts used below. A nonnegative real \(k\) is allowed. Then
\[
 \boxed{\quad (R+1)L\,(k+1)^2 J^2=\Omega(N).\quad}                      \tag{1}
\]
The statement also holds if the decoder can read all the active records directly. The sparse test must be defined independently of a guessed dense representation. This is not a statement about arbitrary matrix rigidity, where the sparse mask might only be recognizable after seeing the entire input.

**Example.** Suppose at each second-layer head the positive weights agree with a rank-\(q\) matrix except on at most \(s\) entries per target. Suppose its baseline entries can be computed from target and sender records, and the projected values are sender-only. Rank is required on the actual rows, after evaluating the baseline. Then \(R\le H_2(m_2+1)q,\ k\le H_2s\). The baseline can include a sender-dependent factor. At \(p_i=O(\log N)\) and polynomial dimensions, \(q,s=N^{o(1)}\) imply \(W\ge N^{1/5-o(1)}\), where \(W=H_1m_1p_1+H_2m_2p_2\). If the union of all exceptional senders has size at most \(tN^{o(1)}\), this improves to \(W\ge N^{1/3-o(1)}\). Even the full-rank matrix \(\mathbf1\mathbf1^\top+I\) has a rank-one baseline and a single exceptional entry per row. The pure dense case has a stronger bound in [actual.md](actual.md).

## 2. The finite list of predictions

Fix the tape and an input. Guess the \(\le R\) dense sender indices, padded by a dummy. Assume for the moment we can use the following information:

1. the \(t\) first-layer target records and the guessed sender records,
2. the complete set of active outside senders and their records.

All target contributions and all corrections can now be restored exactly. The remaining dense sum is represented with \(R\) real coefficients. The positive-denominator tests and the cuts at all the targets are signs of at most \(tH_2+t h_2 2^{p_2}\) affine forms in these coefficients. The face count in [actual.md](actual.md) gives a list of at most \((1+tH_2+t h_2 2^{p_2})^{2R}\) possible answer vectors for this guess. It includes the true one for some indices. Order the labels lexicographically and pad with a fixed binary vector. Indices and face number together have a description of at most \(C_0(R+1)L\) bits for an absolute \(C_0\).

Importantly, a **fixed description** gives a total, Boolean vector predictor on every input of the family. It is an arbitrary function of the information in 1 and 2. Infeasible choices get a fixed default. The sparse lists still obey the size cap even on wrong guesses. The list of possible descriptions is input-independent, while their **predictions** depend on the input. There is no need to guess the sparse lists, the rounded answers, or any real coefficients.

## 3. Cost of a fixed predictor, including parity of any subset

For a real matrix \(A\), \(\gamma_2(A)\) is the infimum of the product of the maximum row-vector and column-vector lengths in \(A_{xy}=\langle u_x,v_y\rangle\). Direct sums and tensor products give the triangle inequality and submultiplicativity for entrywise products. For any specified \(a\) first-layer records, a function of them bounded by 1 has
\[
                  \gamma_2\le 2^{C_1 aJ}.                          \tag{2}
\]
Indeed disclose the input choice bit at each designated row. Each threshold for one real mean compares an Alice number with a Bob number, since the denominator is positive and the input rows are split. A comparison on the finite input domain is a disjoint union of equality and first-differing-bit tests on ranks of length at most \(N+2\), each of norm at most one by matching prefixes with unit vectors. A quantization interval is a difference of two such comparisons. Multiply over coordinates and sum over all possible labels. For the internal-floor rule ordinary partial-sum communication uses \(O(aJ)\) bits and each leaf is a rectangle. This is the [first-layer estimate](../sparse_layers.md). It holds on every restriction of the input bits as well.

Take any parity of the coordinates of the fixed predictor, in signs. Given target and guessed records, let \(f(A)\) be the sign the predictor would assign if the active outside list were exactly \(A\), including its indicated records. Invalid lists get defaults. If the true active list is \(B\) and \(K=\min(N,\lfloor kt\rfloor)\), then
\[
 f(B)=\sum_{\substack{S\subseteq [N]\setminus\mathrm{targets}\\|S|\le K}}
    [S\subseteq B]\sum_{A\subseteq S}(-1)^{|S|-|A|} f(A).            \tag{3}
\]
This is ordinary subset inversion, valid also at \(B=\varnothing\). Each term uses at most \(t+R+K\) records, even to check \(S\subseteq B\). There are at most \((1+2N)^K\) terms after expansion. Thus for any subset \(I\) of target indices the predictor \(g\) satisfies
\[
 \log_2\gamma_2\left(\prod_{i\in I}g_i\right)
                       \le C_2\big(R+(k+1)t\big)J .                  \tag{4}
\]
An independent majority of a fixed number \(b\) of tapes and a tuple of their descriptions costs at most \(b\) times this exponent, up to an absolute constant. One can apply (3) independently in the \(b\) list arguments of the majority parity, treating all the others as parameters. There is no assumption on any lists computed from counterfactual records.

## 4. A product estimate for a list of signed predictors

Here is the analytic step in full. It is a specialization of the [pattern matrix method](https://arxiv.org/abs/0906.4291). Use \(t\) independent blocks of \(n\) bits each and \(u=\lfloor n/4\rfloor\). Inside each block use \(u\) groups of four. Alice has two private bits \(x_0,x_1\) per group and writes \(x_i\mathbin{\mathrm{xor}}w\) in the slot \((i,w)\). Bob chooses one private slot \((i,w)\) with a one. Unused slots are set to zero. The target bit is the OR of the \(u\) selected bits. Denote its sign by \(F\).

For all large \(u\) there is a real \(\psi\) on \(u\) bits with uniform \(E|\psi|=1,\ E[F\psi]>0.98\) and zero Fourier coefficients below \(d=\lfloor\sqrt{u}/20\rfloor\). To see this, if a lower-degree polynomial approximated this sign within \(0.98\), average it on each Hamming weight to obtain a univariate polynomial \(P\). Then \(|P(j)|\le1.98\) on the integers from 0 through \(u\), and \(|P(1)-P(0)|\ge0.04\). If \(D=\|P'\|_\infty\) on the interval, Markov's inequality and the nearest integer give \(D\le(2d^2/u)(1.98+D/2)<0.04\) after rearranging. This is impossible. Finite-dimensional norm duality gives the claimed function.

There is also an explicit construction, checked at small degrees by [check.py](check.py). For \(d\ge1\) use the nodes \(X=\{0,1\}\cup\{400j^2:1\le j<d\}\). Give each node \(x\) signed mass proportional to \(1/\prod_{y\in X\setminus\{x\}}(x-y)\), normalizing the mass at zero to \(F(0)\). Distribute a node's mass evenly over the bit strings of that weight. Lagrange interpolation, taking the leading coefficient, gives zero moments for all degrees below \(d\). A parity on \(s<d\) bits averages on each weight to a polynomial of degree at most \(s\), by expanding into multilinear monomials and using the corresponding falling factorials. At node \(400j^2\) the absolute mass is
\[
 \frac{2}{400j^2-1}\frac{((d-1)!)^2}{(d-1-j)!(d-1+j)!}
 \le\frac{2}{400j^2-1}.
\]
These masses sum to less than \(0.011\), using \(\sum_{j\ge1}j^{-2}\le2\). Absolute mass at 1 is at least one and its sign is opposite to the mass at zero. Normalizing by total absolute mass and converting to density relative to uniform measure gives the claimed correlation.

Let \(B=4^u\). Evaluate \(\psi\) on the selected bits to form a \(B\times B\) matrix \(\Psi\). As in [the one-block proof](../sparse_layers.md), each Fourier term is a tensor product of all-ones matrices and the matrix \(G_{x,(i,w)}=(-1)^{x_i\mathbin{\mathrm{xor}}w}\). The all-ones matrix and \(G\) have orthogonal row and column spaces and operator norms \(4,2\sqrt2\). Hence distinct Fourier terms have orthogonal domains and ranges, and \(\|\Psi\|\le B\,2^{-d/2}\) since each Fourier coefficient is bounded by 1. Let \(\mu=|\Psi|/B^2\), a probability law, and let \(\tau\) be the entrywise sign of \(\Psi\), arbitrarily filled at zero. Then \(\Pr_\mu[\tau\ne F]<0.01\).

Draw the blocks independently from \(\mu\). For any sign predictor \(g=(g_1,\ldots,g_t)\), suppose every parity in (4) has norm at most \(2^{dt/128}\). For \(|I|\ge t/32\),
\[
 \left|E_{\mu^{\otimes t}}\prod_{i\in I}\tau_i g_i\right|
                    \le 2^{dt/128-d|I|/2}\le 2^{-dt/128}.
\]
To prove the first inequality, fix the blocks outside \(I\), restricting each party's rows and columns. On the remaining \(|I|\) blocks a factorization of maximum length product \(G_0\) has Frobenius product at most \(B^{|I|}G_0\). Pair against \(\Psi^{\otimes |I|}/B^{2|I|}\) and apply the operator bound. Average back over the other blocks.

For each specific error vector the identity \([g_i=\pm\tau_i]=(1\pm g_i\tau_i)/2\) therefore bounds its probability by
\[
             2^{-(1-H(1/32))t}+2^{-dt/128},
\]
where \(H\) is binary entropy. Union over the Hamming ball of radius \(t/8\), of size at most \(2^{H(1/8)t}\). Since \(H(1/32)+H(1/8)<0.75\), for \(d\ge256\) and all sufficiently large \(t\),
\[
           \Pr[\operatorname{dist}(g,\tau)\le t/8]\le 2^{-t/5}.     \tag{5}
\]
This remains true conditionally on any public tape. The norm assumption is on the whole input space for a **fixed** description, which is why a sparse promise only on correct guesses would be insufficient.

## 5. Parameters

Take an absolute odd \(b\) so that majority of the \(b\) independent solver runs has per-target error at most \(0.01\). On every input the list of majority predictors includes the actual majority, with a choice of description for each run. Unconditionally over inputs and tapes the expected number of disagreements between that actual majority and \(\tau\) is at most \(0.02t\). By Markov's inequality some member is within \(t/8\) with probability at least \(0.84\).

Take \(t=\lceil C_3 (R+1)L\rceil\) so large that the list of all descriptions across the \(b\) tapes has size at most \(2^{t/10}\), and \(t\) clears the constant cutoff in (5). Take \(n=\lfloor(N-t)/(2t)\rfloor\). If \(t\) is larger than a sufficiently small constant times \(N\), (1) follows immediately. Otherwise \(n=\Theta(N/t)\) and we can ensure \(d\ge256\). Under the hypothesis of (5), a union bound over the list gives probability at most \(2^{-t/10}\), a contradiction. By (4) we must have \(C_4 b(R+(k+1)t)J>dt/128\), or \((k+1)J=\Omega(\sqrt{N/t})\). This proves (1).

## 6. Two extensions

* **Locally known list sizes.** If the active sender list at each target has known size before accessing any outside records, guess its indices and verify each positive membership. For a sorted list with no repeats and this size, exactly one guess can pass. With per-target caps \(k\), the resulting nonnegative mixture costs \(O((R+(k+1)t)J)\) in real comparisons and log multiplicity. The weighted direct product in [gt-product.md](../gt-product.md) gives \((R+1)L(k+1)J=\Omega(N)\). The dense face guess is a single public random guess in the success exponent. Equivalently one may guess and verify a known-size **union** using all the target records.
* **Internal floors in layer two.** The same proof of (1) works with two rank bounds \(R_E,R_P\) from [actual.md, Section 5](actual.md) and \(R=R_E+R_P\). The full exceptional sender lists for both stages must be identifiable from the individual sender and the first-layer target records *before* learning the true denominators, with the union size capped as above. One may use a superset. The dense baseline for the product stage can then depend on the recovered denominators. For fixed guessed bases and guessed pivot totals the prediction is again a function of exactly the indicated records. The guesses are short since the true outside totals minus the exceptional corrections are bounded integers. This last assertion requires integer, polynomial-tick-bounded **baseline** entries, in addition to the bound on the actual ticks.

These are two-layer statements. No claim is made about arbitrary high-rank dense corrections or the unrestricted two-layer problem.
