# Hiding several intersections in Boolean disjointness

This is a binary version of the [hidden-pair argument](planted_xor.md), with a different base distribution and a shorter proof. The players have correlated inputs even under the law with no hit. All estimates apply to interactive protocols without any bound on local computation or on the number of rounds. In particular, conditioning on a transcript **alone** would not make the inputs independent.

## The two laws

Alice and Bob each hold \(n\) bits. Use independent coordinates, each drawn from one of the laws
\[
 U=\tfrac14\begin{pmatrix}2&1\\1&0\end{pmatrix},\qquad
 V=\tfrac14\begin{pmatrix}3&0\\0&1\end{pmatrix}.
\]
The rows and columns are ordered \(0,1\). The base law \(U\) never has a common one. It chooses one of the parties fairly to receive a fair bit and gives the other zero. Call that choice an orientation. The law \(V\) produces a common one with probability \(1/4\). The difference \(V-U\) has density \(\chi(x)\chi(y)\) against two independent fair bits, where \(\chi(x)=2x-1\).

For a protocol \(\Pi\) using at most \(h\) bits, let \(L_j\) be the transcript distribution with a uniform set of \(j\) coordinates drawn from \(V\), and all others from \(U\). Include public coins in the transcript. For \(1\le k\le n-j\), with \(p=2+h+(k+2)\log_2(2n)\), the claim is
\[
  \left\|\Delta^k L_j\right\|_1
  \le k!\left(\frac{C p}{n-j}\right)^k                      \tag{1}
\]
for an absolute \(C\). Here \(\Delta L_j=L_{j+1}-L_j\). This is a signed-measure norm with no factor \(1/2\). Take all coins to be independent of the input. Fixing them suffices, including any private coins, which may be added to the public tape and ignored by the other party. Forgetting auxiliary coins can only decrease the signed norm. Fix the first \(j\) special positions and their input values publicly, and restrict the protocol to the remaining positions. A random additional \(k\)-set with a copy of \(V-U\) at each position gives exactly the forward difference after averaging, by exchangeability. We may thus take \(j=0\). We keep the same upper bound on \(p\) in the smaller problems.

## A second moment of conditional parities

Consider an experiment with a uniform set \(J\) of size \(r\le k\), **both** parties receiving independent fair bits there. Outside \(J\) sample and fix the orientations of \(U\), averaging over these orientations at the end. Neither party is told the set or the orientations. At each protocol leaf the input rectangle \(A\times B\) has conditional mass \(ab\), with the two factors computed under this independent experiment. Denote by \(u,v\) the respective conditional means of \(\prod_{i\in J}\chi(x_i)\) on \(A\) and \(\prod_{i\in J}\chi(y_i)\) on \(B\). Take zero for a conditional mean on a null set. Define
\[
 S_r=E\sum_{\rm leaves} ab(u^2+v^2),\qquad S_0=2.
\]
For \(r=k\), convexity and \(|uv|\le(u^2+v^2)/2\) give \(\|\Delta^k L_0\|_1\le S_k/2\). For every fixed \(J\ne\varnothing\) and orientation, the rectangles partition the input space, so
\[
                  \sum_{\rm leaves}abuv=0.                     \tag{2}
\]
This cancellation is important. A leaf can require a common one and have no mass under any base orientation.

For each \(T\subseteq J\) let \(b_T\) be Bob's mass with the bits of \(J\setminus T\) fixed to zero and \(T\) fair, leaving the oriented positions alone. Thus \(b_J=b\). Write \(D_B(T)\) for
\[
                       2\sum_{i\in T} b_{T\setminus\{i\}}\le b_T.
\]
If \(D_B(T)\) holds and \(b_T>0\), the conditional probability of even one zero in \(T\) is at most \(\sum_i b_{T-i}/(2b_T)\le1/4\). Thus Bob's conditional parity mean on \(T\), with those exterior zeros, is at least \(1/2\). The same definitions apply to Alice. Successive deletion gives
\[
 b_J \le \sum_{T\subseteq J}2^{r-|T|}(r-|T|)!\,
                               b_T\,1_{D_B(T)}.                 \tag{3}
\]
Indeed at a failing set replace its mass by twice the sum of the masses of its children. The factorial counts deletion orders. When \(D_B(J)\) fails only proper subsets occur. The empty set always passes.

Put
\[
      W=ab\left(u^2 1_{\neg D_B(J)}+v^2 1_{\neg D_A(J)}\right).
\]
For leaves where both tests fail the entire energy is included. If only Alice passes then \(u\ge1/2\) at positive mass, and \(u^2+v^2\le5u^2\). The other case is symmetric. On the leaves where both pass, \(uv\ge1/4\) at positive mass, so \(u^2+v^2\le8uv\). By (2), their total signed mass is at most the sum of \(ab|uv|\) on the other leaves. Thus \(S_r\le25 E\sum W\) for \(r>0\). A stronger pointwise inequality is \(ab(u^2+v^2)\le10W+(5/2)abuv\). If both pass, the ratio of the two positive means is in \([1/2,2]\). If just Alice passes, divide by \(u^2\) at positive mass and use \(v/u\in[-2,2]\), with the maximum of \(1+x^2-(5/2)x\) at \(-2\). The remaining cases follow by symmetry or \(2|uv|\le u^2+v^2\). Summation gives the constant ten. The finite charging step under (2), the bias implication and (3) are checked in the `CheckerEnergy` section of `Match3Reporting.lean`. The Fourier estimate and the protocol bounds below are mathematical proofs.

## Charging the proper subsets

Fix \(t<r\), \(l=r-t\). A typical term for the Alice part after (3), before paying the deletion coefficient, is
\[
                 E\sum_{\rm leaves} a b_T u^2 1_{D_B(T)}.       \tag{4}
\]
Here the split of a random \(J\) into sets \(T,L\) of sizes \(t,l\) is uniform. Equivalently, put independent fair bits on both sides of \(T\). Choose uniform \(L\) outside \(T\), orient every coordinate of \(L\) to Alice and orient every other remaining coordinate fairly. This is exactly the mass \(a b_T\), since Bob has zeros in \(L\) while Alice retains her fair bits. Equivalently we may use the ordinary \(t\)-experiment, sum over all \(l\)-subsets of its Alice-oriented positions, and multiply by \(2^l/\binom{n-t}l\). For fixed \(T\) and these orientations the masses \(a,b_T\), the transcript rectangles and the test \(D_B(T)\) are now **the same** for all these \(L\). The different \(u\)'s are the conditional parity means on \(T\cup L\).


At leaves with \(a\ge2^{-p}\), integrate Alice's indicator against the parity on \(T\), obtaining a function \(g\) of her other fair bits. It has \(|g|\le1\) and \(E|g|\le a\). The level-\(l\) coefficients of \(g/a\) are precisely the \(u\)'s. The [Bonami–Beckner inequality on the Boolean cube](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf#page=262) \(\|T_\rho g\|_2\le\|g\|_{1+\rho^2}\) with \(\rho^2=l/(2p)\) gives
\[
 \sum_{|L|=l} u^2\le\rho^{-2l}a^{-2}a^{2/(1+\rho^2)}
                         \le (4p/l)^l .
\]
Here \(T_\rho\) multiplies a degree-\(d\) Fourier coefficient by \(\rho^d\). At the other leaves use the trivial bound \(u^2\le1\) **before** changing orientations, giving at most \(2^{h-p}\) in (4). For \(k\le n/2\), using \(\binom{n-t}l\ge((n-t)/l)^l\) and \(1_{D_B(T)}\le4v_T^2\) at positive mass in the \(t\)-experiment bounds (4) by
\[
                     4(16p/n)^l S_t+2^{h-p}.
\]
Crucially, no biased exterior bits of Alice have been introduced by this change of experiment. Interchanging the parties gives the other half.

Consequently
\[
 S_r\le 50\sum_{l=1}^r\binom rl 2^l l!
          \left(4(16p/n)^l S_{r-l}+2^{h-p}\right).
\]
It follows by induction that \(S_r\le 2 r!(C p/n)^r\), for example with \(C=10^5\). Dividing by this bound, the first terms contribute at most \(200\sum_{l\ge1}(32/C)^l\). The remaining contribution is at most
\(25 e 2^r 2^{h-p}(n/(Cp))^r<1/4\).
For \(k>n/2\), (1) follows at once from the norm bound \(2^k\) and \(k!\ge(k/e)^k\). This proves (1), including after restoring any \(j\).

## Bounded signed sums

Suppose a sum of bounded labels of \(h\)-bit protocols, possibly averaged over coins, has expected sign margin at least one on every input, positive for an intersection and negative for disjointness. Let its expected value be bounded by \(C_*\ge1\) in absolute value on every input. The sum of the individual absolute bounds is at most \(B\), with no limit on cancellation. The same argument works if this last bound holds on average over coins. Set \(k=\lceil\log_2(2B)\rceil+6\). Then
\[
 C_* k^2\big(h+k\log(2n)\big)=\Omega(n).                           \tag{5}
\]
Write \(f\) for the expected signed sum and \(q(j)\) for its expectation under the input law defining \(L_j\). It suffices to consider \(C_*\le n\). When one coordinate comes from \(V\), the inputs with no intersection have density \(D=3Z_{00}/(2n)\) relative to \(U^{\otimes n}\), where \(Z_{00}\) counts coordinates equal to \(00\). This density is **unnormalized** and has mean \(3/4\). On the other inputs \(f\ge1\). Thus
\[
 q(1)-q(0)\ge \tfrac14+E_U[(1-D)(-f)]
 \ge\tfrac12-\tfrac12(C_*-1)\Pr_U[Z_{00}>2n/3] .
\]
Here \(1\le -f\le C_*\) on the base support and \(D\le3/2\). The probability is at most \(e^{-n/18}\) by the binomial tail, so the change is at least \(2/5\) for large \(n\). In particular a **single** replacement suffices even when the score can be polynomially larger on negative inputs.

Use \(r=\lceil 1000 C_* k^2\rceil\). If \(r>n/2\) there is nothing to prove. Otherwise (1) bounds \(|\Delta^k q(j)|\) by \(B k!(2Cp/n)^k\) on \(0\le j\le r-k\). The discrete Taylor polynomial of degree \(k-1\) around zero has grid error at most \(\binom rk\) times that bound by repeated summation as in the [interpolation argument](planted_xor.md). This is at most \(B(2Cpr/n)^k\), less than \(1/64\) if \(pr/n\) is sufficiently small. The polynomial has magnitude at most \(2C_*\) at integers in \([0,r]\) and changes by more than \(1/3\) between zero and one. The Markov inequality on the whole interval gives derivative supremum \(d\le(2k^2/r)(2C_*+d/2)\). Rearranging gives \(d<1/3\), a contradiction. This proves (5).

This is an error bound for protocols with very small signed advantage. It does not lower-bound an arbitrary threshold of terms with no control on the ratio of the total score to its margin. For example the sum of \(n\) coordinate tests minus \(1/2\) determines disjointness with constant-cost tests, but has range of order \(n\).

## Inspect a small fraction of coordinates first

There is a useful variant for a decision procedure that can reveal both bits at positions of its choice, adaptively. A choice of which position to read, when to stop and which expansion to use is a function only of the independent tape and the bits already inspected. It can do so for at most \(n/100\) positions. Only **after** these disclosures must a bounded signed expansion apply. Its terms may depend on the entire disclosure path. Charging the disclosures to every term would make (5) ineffective for large \(k\).

For the application let the true test be a sign in \([-1,1]\). The sum on every path approximates its conditional value with absolute error at most \(1/100\) at every input after the adaptive choice. Paths that give a public constant fit as well. Under the full \(L_0,L_1\) input laws, assume that the true expected signs differ by at least \(1/3\). Fix an upper bound \(B\) on the sum of absolute term bounds for every path, and protocol cost \(h\) per term on the undisclosed input. Then
\[
                  k^2 (h+k\log(2n))=\Omega(n),
               \qquad k=\lceil\log_2(2\max(B,1))\rceil+6 .       \tag{6}
\]

Generate the disclosure path on the base law \(U^{\otimes n}\), fixing public coins first. The remaining \(m\ge0.99n\) coordinates are independent with law \(U\), since the path tests only disclosed coordinates. Now put \(j\) copies of \(V\) at random **among the remaining coordinates**. Write \(q(j)\) for the expected signed expansion under this procedure. At \(j=0\) this is the original base experiment. At \(j=1\) couple with a uniform position chosen in the entire input, independently of the base experiment and of the tape. If this position is never read on the base path, changing it cannot alter the path. Otherwise resample a uniform unread position for the new experiment. The two experiments differ with probability at most \(1/100\). It follows that \(|q(1)-q(0)|>1/4\), including approximation errors. For every larger \(j\le n/2\) we only need \(|q(j)|\le1.01\), which holds pointwise. **No correctness conditional on the path** is being asserted. Apply (1) separately on each fixed path and average. Interpolate on \(0\le j\le \lceil1000 k^2\rceil\) as before, assuming this endpoint at most \(n/3\) since otherwise the result holds already. This proves (6).

A companion bound uses any upper bound \(G\ge1\) on the factorization norm \(\gamma_2\) of the signed expansion on every path. Then
\[
                             \log(2G)=\Omega(\sqrt n).            \tag{7}
\]
To see this, both \(U,V\) have marginal \(\mu=(3/4,1/4)\). Dividing their entries by the square roots of the two marginal probabilities gives matrices with common orthonormal eigenbasis \((\sqrt\mu,(\sqrt{\mu(1)},-\sqrt{\mu(0)}))\), and eigenvalues \((1,-1/3)\) and \((1,1)\), respectively. Products diagonalize in the corresponding tensor basis. On the component indexed by a set \(S\) of size \(s\), the normalized operator with \(j\) positions changed has eigenvalue
\[
 E[(-1/3)^{s-|S\cap J|}]
 =\sum_{l=0}^s\binom sl(-1/3)^{s-l}(4/3)^l\,
                                \frac{\binom jl}{\binom ml},
\]
a polynomial of degree at most \(s\). Its absolute value for integer \(0\le j\le m/2\) is at most \((1/3+2j/(3m))^s\le(2/3)^s\), by expanding the expectation with positive coefficients after replacing \(-1/3\) by \(1/3\). The factors \(\binom jl/\binom ml\) are at most \((j/m)^l\).

Multiply the output matrix on both sides by the diagonal of square roots of the product marginal. Its nuclear norm is at most \(G\), by the defining factorization and the Frobenius norm inequality. Thus retaining only components with \(s<d=\lceil\log_{3/2}(100G)\rceil\) approximates its expectations to \(1/100\) on the whole integer grid through \(\lfloor n/3\rfloor\). Average the polynomials over paths. The change from zero to one and boundedness on the grid force \(d=\Omega(\sqrt n)\) by the same Markov argument. This adapts [Razborov’s spectral method for symmetric predicates](https://arxiv.org/abs/quant-ph/0204025) to this pair of laws.

For exact deterministic answers on a path with no hits already disclosed, one can instead fix that path and use ordinary disjointness on \(m\) free coordinates. If the expansion is exact, the nuclear norm argument for the tensor power of the disjointness matrix in [the sparse-layer proof](sparse_layers.md) gives \(\log(2G)=\Omega(n)\).


## One unrestricted layer anywhere

Take exactly \(N\) positions, modulus \(N^4\), worst-case Boolean Match3 and success at least \(2/3\) on the outputs together. The argument also works with marginal success on each input, public positions and coins, arbitrary local computation, and either index policy. It uses three successive portions of the network.

* A prefix of \(d\) layers as in [the ranked proof](ranked.md) or [the separated-state proof](stability.md). Use \(A=1\) for an empty prefix, \(A=A_d\) for a ranked prefix, and \(A=C_2(d+1)\log^2(2NH(d+1))B_d\) for a separated prefix, with \(B_d\) as in that proof and \(H\) bounding its head counts. The latter expression can be replaced by the ranked cost for one separated layer using its raw-input representation. Assume \(d\le\log_2 N\), since otherwise the displayed \(A\) already makes the bounds trivial.
* One unrestricted attention layer with \(H_*,m_*,p_*\) and \(J=H_*(m_*+1)(p_*+\lceil\log_2(2N)\rceil)\), using either word convention of [the sparse-layer proof](sparse_layers.md). No control on its score patterns, output stability or normalization scale is needed.
* A suffix with the exact sparse or first-occupied-tier expansion in that proof, or the stable dense expansion of [the normalization proof](normalization.md), or any combination. Let \(K\) be the corresponding product of expansion factors, including the value dimensions in the dense factors as specified there. The empty suffix uses \(K=1\).

Then, writing \(\ell=\log_2(2N)\),
\[
           A^2 K^3 (J+\ell)\ell^3=\Omega(N),\qquad
           A K J=\Omega(\sqrt N).                             \tag{8}
\]
If the solver is deterministic exact and the suffix uses **exact** expansions, then \(A^2 KJ=\Omega(N)\). In particular the randomized bounds permit a dense precision-sensitive layer strictly inside the network. For polylogarithmic \(A,K\) the unrestricted layer needs linear resources up to logarithms. Since \(J\le O(m_*p_*H_*\ell)\), this is also a bound on the complete product including depth. The hypotheses do not cover a sequence of two unrestricted softmax layers.

### Making every input to the unrestricted layer depend on at most one bit

Use the public cube of [the ranked proof](ranked.md) with \(n=\lfloor c N/A^2\rfloor\) disjointness coordinates for a sufficiently small absolute \(c>0\). A public uniform target \(z\), two alternative symbols per switch, and the remaining rows fill exactly \(N\) positions. For each coordinate the two one-options sum to \(-z\) and all other choices are independent uniform. With probability \(1-O(1/N)\) the whole set of at most \(2N\) options is distinct and its only matching unordered triples, even allowing reuse, are the target with the two corresponding one-options. Indeed substituting \(y_i^1=-z-x_i^1\) makes every other sum a nonconstant integral linear form in independent uniform residues with some nonzero coefficient of magnitude at most three. A collision of options has the same bound. A union bound suffices. One may give a public default on the exceptional embeddings. Use the prefix assumptions on the input domain of the cited proofs, including repetitions for the separated-state face estimates.

Amplify to target error at most \(1/100\) with an absolute constant number of independent tapes. For all copies together, the following public adaptive procedure inspects at most \(n/100\) disjointness coordinates, disclosing both bits when either is requested. It either aborts or gives correct univariate or constant prefix records on the **entire remaining cube**. Its abort probability on the base law, averaged over embedding and tapes, can be made at most \(1/100\) for large \(n\). Small \(n\) is trivial for (8). Give the constant \(+1\) at abort. Under the base law the compiled test therefore has expectation at most \(-1+4/100+O(1/N)\). With one \(V\) position it has expectation at least \(-1+2(1/4-1/100)-O(1/N)\) since the chance of a common one is \(1/4\) and abort only helps on such inputs. This gives the required gap.

For a ranked prefix use the deterministic reveal rule in the cited proof. The expected number of requested coordinates on the base law before imposing a cap is \(O(n^2 A^2/N)\) per tape by its five-position charging argument. That argument was pointwise in each disjoint switch setting, so it applies to the present base law. Revealing an additional mate only restricts the cube further. The rule checks actual dependence by enumeration, and termination without truncation guarantees univariate records on the entire cube.

Here is the additional step for a separated prefix. Use the same initial cube and handle the copies successively, in each one processing the prefix layers in order. Whenever a record was proved univariate on a previous cube it stays so on every later restriction. At a new layer \(a\), group its old records by the single remaining **switch** each depends on, keeping constants separate. These are the true records on the current cube. Use fresh independent exponential clocks as in the separated-state proof, and take
\[
 \beta=c_0/(d+1),\quad L=\ln(2NH(d+1)),\quad
 \theta_a=\beta\eta_a/(10^4 L),\quad
 Q_a=\lceil 100 L/\theta_a\rceil
\]
where \(c_0>0\) is a sufficiently small absolute constant. Make \(Q_a\) selections per head at every row. Include the old receiver record in the observation. Apply the deterministic ranked reveal rule to the observations, stopping once every observation is univariate or constant. Now independently choose each remaining switch with probability \(\beta\), disclosing its actual bit and that of its mate when chosen. Check by public enumeration that every actual new record is univariate on the remaining cube. Abort on failed verification or if the inspection budget would be exceeded. All reveals, tests and choices other than the inspected bits are public. In particular, the algorithm does not test any predicate of undisclosed actual bits.

The expected number of requests from the ranked rule is again \(O(n^2 A^2/N)\). For any charged pair of original switches take the cube of the involved pairs and the target as in the cited proofs. A charge requires some true-record clock observation varying in both bits on their face at the actual setting. The small-face estimate in the separated-state proof bounds this by \(O(A^2/N)\), summed over levels, since \(Q_a/\lceil12/\eta_a\rceil=O((d+1)L^2)\). On earlier abort no further charge occurs. Use original clocks sampled in advance in this estimate, without conditioning on surviving earlier inspections. The same pair cannot be charged again because at least one of its switches has been fixed. The extra random disclosures cost at most \(2n\beta\) in expectation per level. Markov's inequality and sufficiently small \(c_0,c\) make the chance of exhausting the budget less than \(1/200\) over the constant number of copies.


To see that verification succeeds with high probability, fix the actual input. At stage entry, before its fresh clocks, consider the actual vertex and all vertices at distance at most two in that cube. At each one, for each row and head, every group of current normalized mass greater than \(\theta_a\) is selected at least once except with probability at most \(e^{-100L}\) per test. A union bound over at most \((2N)^2\) vertices, \(N\) groups, \(NH\) row-head pairs per layer and all stages suffices. This event is checked in the **entry** cube to avoid conditioning on the inspection path.

Fix a row after the ranked reveals but before the random disclosures. Let \(u\) be the possible remaining dependency of its observation. For each setting of \(u\), form the center \(x\) by changing only that bit from the actual assignment. If there is no dependency, use just the actual assignment. All other free switches \(v\) have unselected groups both at \(x\) and at \(x^v\), because a selection would reveal a changing old record or a changing index, while the observation stays fixed. The old receiver is fixed too. A free bit's nonconstant old records remain nonconstant under restrictions of other bits. Write \(Z\) for the head's total at \(x\). Each such group has mass at most \(\theta_a Z\) at \(x\) and at most \(2\theta_a Z\) after its flip, since the complementary mass stays fixed. At \(Z=0\) no such switch can introduce positive mass, so the head is constant.

After the random disclosures every completion at the given \(u\) setting retains total mass at least \(\beta Z/4\) with high probability. Indeed if at least half the center mass is outside these moving groups we are done. Otherwise sum the center masses of moving groups whose switches were independently chosen. Their expectation is at least \(\beta Z/2\); each summand is at most \(\theta_a Z\). The probability of less than \(\beta Z/4\) is at most \(\exp(-\beta/(16\theta_a))\) by the multiplicative Chernoff inequality for independent variables in \([0,1]\) after rescaling. Further disclosures, including those due to mates, can only add retained mass for a surviving setting. Union-bound over both centers, rows, heads and stages.

Along any remaining edge at fixed \(u\), only the flipped group can change. Its share at either endpoint is at most \(8\theta_a/\beta\), so every ideal mean changes by at most \(16V\theta_a/\beta<\eta_a V/2\) with \(V\) the coordinate bound of the separation assumption. This follows by canceling the common normalized remainder. The actual new record is constant along this edge by separation. Connectivity proves constancy at that setting of \(u\) on the whole cube. The two preceding failure probabilities together are below \(1/200\) for large \(N\). This completes the justification of the public check.

### Finishing the reduction

Conditional on a nonaborting path, every input to the unrestricted layer is a public function of at most one private bit. The holder can compute the full state. For each requested receiver reveal at most one further bit within that term to make its query public. There is no need to send an entire prefix state. The suffix expansion reads \(O(K)\) unrestricted-layer rows per term, with the sum of bounds \(B\le 2^{O(K\ell)}\) and approximation error below \(1/500\). The initial majority of constantly many independent executions is included in the expanded bounded function.

Simulate these terms as in the [joint comparison argument](planted_xor.md) with failure at most \(1/(1000B)\) per term. This adds error at most \(1/500\) uniformly and costs \(h=O(K J\ell)\) in ordinary bits. Each simulated term is still bounded with the same bound. Equation (6) gives \(K^3(J+\ell)\ell^3=\Omega(n)\). For (7) instead use the actual comparison terms and their interval expansion as in the sparse-layer norm proof, giving \(\log(2G)=O(KJ)\) on every path, hence \(KJ=\Omega(\sqrt n)\). This proves (8). On a tick-bounded internal grid the ordinary bit simulation has \(h=O(KJ)\), giving the slightly stronger \(A^2K^3(J+\ell^2)\ell^2=\Omega(N)\). In the deterministic exact case with exact suffix, fix a clean embedding and a nonaborting path reached on a disjoint assignment. Such a choice exists by the abort bound. Every completion is handled correctly and the prefix decomposition is valid everywhere on that cube. The exact norm bound applies.
