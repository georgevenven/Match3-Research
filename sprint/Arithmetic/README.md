# Arithmetic tensor geometry and two-layer Match3

## Finding

The two-error bound gives a quantitative lower bound **after** an arithmetic representation has been supplied. A two-layer model can produce an exponentially large diagonal on a Cartesian family using one head, six coordinates and logarithmic precision. Consequently a conversion using only the architecture, word bounds and correctness on that family cannot produce cheap linear restrictions. This holds for an actual Match3 output on distinct tokens and for both rounding conventions. The unrestricted two-layer lower bound is open.

The companion [matrix argument](matrix.md) gives a positive result for a different representation. It uses *weighted* matrix multiplication rank and handles a Boolean zero test, plus some signed thresholds. The two methods charge different resources.

**The zero test can move inside attention.** [The decoder analysis](Decoder/README.md) proves a near-linear degree requirement on the disagreement count with noisy modular corrections. [A second network](Decoder/TickWords.lean) realizes the diagonal with the same six coordinates, one head per layer and logarithmic precision. A marked sender makes the last normalized and rounded output exactly a bit times one tick. An affine readout then gives every answer. [Verification](../../verification/decoder.txt) includes both rounding conventions and all-input word bounds.

## Finite bounds for a diagonal

Take a three-party equality table on $d$ labels. Allow both arbitrary entrywise multiples of $2^q$ and a Frobenius error at most $\rho\sqrt d$. The remaining tensor must be on the $2^{-b}$ grid. The scales $q\ge1$ and $b\ge0$ are integers.

* The [short proof](syndrome.md) bounds complex slice rank below by $(1-\rho^2)d/(36(1+b/q))$. For fixed $0<\rho<1$ an explicit block construction matches the dependence on precision up to a constant.
* The [digit argument](digit-tradeoff.md) and its [bordered determinant lemma](robust-diagonal.md) give an independent approach. Progression-free blocks in the digit argument also match the **ordinary rank and three-site wire cost at the exponent level**.
* [Lean certificate](Robust/RobustNet.lean) and [replay log](../../verification/robust.txt) cover the separate finite bound $3n\le3r+2p+6b+6$ for a sum of at most $2^r$ triangle restrictions of volume at most $2^p$ each, $d=2^n$ and $\rho^2\le1/2$. This includes the physical network and its stored alphabet. The sharper estimates above have mathematical proofs and finite checks.

The network in [Section 4](#4-exponential-diagonal-for-rejection-with-a-small-actual-network) computes the table with logarithmic cost on a promise. Its existence rules out transferring these wire bounds to width solely from promise correctness.

## 1. Source and formal interfaces

We checked the [manuscript source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L302) and the [accompanying Lean scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md). The repository calls the preprint directory December 11. All links here pin commit `0a7d702ba75db81ba09de7600adeefcd637588c1`.

* [Layout.Res](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L166-L182) permits one linear kernel per site, jointly on all legs there. Rows and sites are different objects. A kernel may depend on its site's local input. It cannot inspect another site's input except through the contracted indices.
* [Price.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Price.lean#L61-L81) charges each shared pair index its log-cardinality times its geometric length. `ShortSupply` bounds both the largest cost and the logarithm of the number of terms. `TP` is the asymptotic version on tensor powers.
* [Robust/Spec.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Spec.lean#L23-L66) includes pair and triple targets and their products. Its obstruction uses a discount \(g>0\), divisible-part overhead \(h\ge0\), and integer rates \(u,v\) with \(uh<vg\). Eventually it excludes price budgets \((w-g)n,(w+h)n\), denominator \(2^{un}\), divisibility \(2^{vn}\), and absolute entrywise \(\ell_1\) error at most \(2^{-n}\) together.
* [Final.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Final.lean#L423-L424) gives the final assembly step for that interface. [Theorems.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L151-L161) supplies the assembled result. The formal interface checked here has stronger error assumptions than the finite Frobenius inequality below.

**Verification boundary.** We inspected those upstream definitions and results. We did not rebuild the complete upstream project. The local Lean 4.24 files use the project's own primitives. [Wire.lean](Wire/Wire.lean) verifies the budget and limit calculations with the manuscript inequalities as explicit hypotheses. Its axiom list alone cannot discharge hypotheses. The Match3 encodings, physical model and exact cut obstruction below require no spectral hypothesis.

## 2. Compute the budget before trying to simulate attention

Use base-two logarithms. At planar sites \(S\), let \(\Delta(I)\) be half the convex-hull perimeter of \(I\), with a segment counted twice. The compatible spectral functionals take value \(\Delta(I)\log d\) on an index of size \(d\) shared at \(I\). On \(S\), \(H=\Delta(S)\log\varphi_S\). Restrictions can only decrease the price. Tensor products multiply \(\varphi\), and separate local blocks give additivity on direct sums. Theorem 1.1 uses the supremum \(\mathcal P\) over compatible systems on the whole plane.

For \(Y=Z+G+L\), assume \(Z\in 2^{-b}\mathbb Z\), \(G\in2^q\mathbb Z\) entrywise with \(b\ge0,q\ge1\). Put
\[
 \rho={\|L\|_F\over\|Y\|_F},\qquad
 \alpha=\log(1+3\rho),\qquad \beta={b\over b+q},\qquad u=\alpha+\beta<1.
\]
For a product \(Y\) of shared indices, the finite loss satisfies
\[
 (1-u)\big(w(Y)-\mathcal P(Z)\big)
 \le u\,\operatorname{diam}(S)\log D_Y+\Delta(S)\log 3 ,
\]
where \(D_Y\) counts all entries, even the zeros. If \(Z\) is a sum of \(s\) restrictions, each supplied by pair wires of cost at most \(W\), taking a direct sum and folding each site's blocks gives \(\mathcal P(Z)\le W+\Delta(S)\log s\). No assumption about identical wiring is necessary.

For three sites at unit pairwise distance and \(Y=D_{2^m}\), \(w=3m/2,\ D_Y=2^{3m},\ \|Y\|_F=2^{m/2}\). Hence
\[
 W+\tfrac32\log s\ \ge\ \tfrac32m-
                {3mu+\tfrac32\log 3\over 1-u}. \tag{A}
\]
The leading coefficient is positive for \(u<1/3\). Corollary 1.2 gives \(W\ge 3m/2-o(m)\) when \(\log s=o(m),\ b/q\to0,\ \rho\to0\).

[Theorem 8.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2030-L2064) improves the right-hand loss to
\[
 {(\sqrt3-3/2)m u+\tfrac32\,\mathsf h(1-u,\alpha,\beta)\over 1-u}
\]
by placing the common center at the triangle centroid. Here \(\mathsf h\) is ternary entropy. The rate stays positive for fixed \(u<\sqrt3/2\). The [modular spectral flat existence result](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1279-L1281) supplies the geometric hypothesis. With \(G=0\) this sharper theorem also works over the reals or complexes without a grid, taking \(\beta=0\). With \(L=0\), integral coefficients and congruence modulo two, it gives no loss.

**What error estimates would suffice?** A uniform tensor-entry error \(\eta\) only gives \(\rho\le 2^m\eta\). A Boolean approximation with \(E\) wrong triples and no modular correction has \(\rho=\sqrt{E/2^m}\). Thus \(E=o(2^m)\) suffices for the per-copy conclusion while a small fraction of the \(2^{3m}\) inputs does not. Even the all-zero answer has error fraction \(2^{-2m}\) and relative norm error one. A per-entry bit guarantee or a word-length guarantee says nothing by itself about this norm after decoding. The residue modulus \(M=N^4\) in the **input predicate** imposes no divisibility on the **output tensor error**. A floor with step \(2^{-b}\) also supplies no independent congruence precision \(q\).

## 3. The positive diagonal and its ceiling

Take an injection \(i\mapsto a_i\in[0,H)\) with \(a_i+a_j=2a_k\) only for \(i=j=k\). Put \(B=4H\) and \(40B<M\). The three sites choose
\[
 B+a_i,\quad 3B+a_j,\quad M-4B-2a_k.
\]
All other rows are fixed at \(13B\). With the third row queried, only the first two rows can witness a match. Their sum with the query is \(M+a_i+a_j-2a_k\). Thus the restricted acceptance tensor is the three-party diagonal. One-hot selectors in each site give a linear restriction with no extra wire indices. [AP.lean](AP/AP.lean) proves this including filler, wraparound, both index conventions, and the explicit progression-free family of ternary numbers with digits zero and one.

On paper the size can approach \(H^{1-o(1)}\). Use \(r=\lfloor\sqrt{\log H}\rfloor\) digits from \([0,s)\), \(s=\lfloor H^{1/r}/2\rfloor\), in base \(2s\). There is no carry in a sum of two digits. One squared-norm level contains at least \(s^r/(r(s-1)^2+1)\) vectors, and strict convexity excludes nonconstant midpoint triples. This refinement does not change the logarithmic price scale.

[Cap.lean](Cap.lean) proves an upper bound for any independent fixed allocation of input rows to the three sites and one positive queried bit. The target can even be chosen from the first site's rows as a function of its input. Each diagonal witness must involve the other two sites or the omitted input could change. Therefore the two partner rows are independent of the first site's input. Two first-site choices with identical target label would preserve a witness off the diagonal. The diagonal size is at most \(M\), and at most one for a fixed public target label. This argument uses no special property of addition. It concerns direct input substitutions for one acceptance bit. It does not constrain arbitrary linear combinations of outputs.

## 4. Exponential diagonal for rejection, with a small actual network

Set \(n=\lfloor(N-1)/3\rfloor,\ \ell=N-3n-1,\ N\ge10,\ K=40n,\ M=N^4\). For bit \(i\) the sites \(p=0,1,2\) hold \(X_i,Y_i,Z_i\). If the bit is one, site \(p\) contributes \(A_{3i+p}\). If zero, it contributes \(B_{3i+((p-1)\bmod3)}\), with
\[
 A_u=K+u,\quad B_u=3K-u,\quad T=M-4K,\quad P_j=13K+j\quad(0\le j<\ell).
\]
Include \(T\) and the fillers \(P_j\) once. All tokens are distinct. The only zero triples are \(A_u,B_u,T\). A nonconstant circular three-bit word has precisely one transition \(1\to0\). Consequently
\[
 [\text{target rejects}]=[X=Y=Z]=D_{2^n}(X,Y,Z).
\]
[Cycle.lean](Cycle/Cycle.lean) proves the arithmetic and counts. [Reject.lean](Reject/Reject.lean) has a simpler variant allowing duplicates.

**The architecture.** Fix \(L=\lceil\log N\rceil,\ R=2^L,\ S=R^{192},\ g=192L,\ \tau=1/(2N)\). Each symbol maps to a bucket index \(k\), with \(A_u,B_u\) sharing \(u\), and separate indices for \(T\) and the filler class. The embedding is \((1,k,k^2,[A],[B],[T])\). The first head scores \(-g(k_i-k_j)^2\) and returns the three role indicators averaged over the bucket, up to the grid operation. Thresholding each at \(\tau\) detects presence exactly. Write \(m_i\) for a mixed bucket and \(t_i\) for target visibility. Store \((m_i,1-m_i,(1-t_i)(1-m_i),(1-t_i)m_i,0,0)\). The second head has score zero if \(t_i=1\) or \(m_i=m_j\), and \(-g\) otherwise. It reads \(m_j\) and uses the same threshold. Non-target rows return their own mixed bit. The target returns their OR. There is no residual path, position argument or externally supplied anchor.

The physical verification uses [the project definitions](../../work/PosFree.lean), [bucket arithmetic](Bucket/Bucket.lean), [the actual matrices](Model/BucketNet.lean), [both rounding conventions](Model/Physical.lean) and [all-row correctness](Model/Promise.lean). [Words.lean](Model/Words.lean) gives a common dyadic alphabet of at most \(2^{384L+2}\) entries on **all inputs**. [EndToEnd.lean](Model/EndToEnd.lean) combines these into `CycleNet.certified`, with cost \(12(384L+2)\). The precision claim concerns the model's stated primitives. In `outputGrid` the exponential and normalization are evaluated exactly before the final grid operation. The `fixed` version uses the three actual floors and its grid has \(192L\) fractional bits.

**Obstruction.** Restrict further to \(Z=Y\). The rejection matrix is the \(2^n\)-square identity over any field. With at most \(2^r\) terms and crossing wire alphabet product at most \(2^p\) per term, rank is at most \(2^{r+p}\). Hence \(r+p\ge n\). This exact cut argument is `CycleNet.no_small_compiler` in [EndToEnd.lean](Model/EndToEnd.lean), independent of the manuscript. Equation (A) and its sharper version also exclude \(W+\log s=o(n)\) in the small simultaneous-error regime. Passing from acceptance to rejection costs one extra simple term.

On the subsequence where \(N\) is a power of two, the target's second raw read is exactly \(2\,\#\{i:(X_i,Y_i,Z_i)\text{ nonconstant}\}/N\) under either grid, since \(N\mid S\). This tensor is a sum of at most \(6n\) simple tensors, one per nonconstant pattern at each bit. One final zero test gives the diagonal. Even a polynomial replacement of degree \(d\) in those \(6n\) terms expands to at most \(\binom{6n+d}{d}\) simple terms, subexponential for \(d=o(n)\). Thus a polynomial of sublinear degree cannot implement this replacement exactly or in the per-copy error regime. The count takes only \(n+1\) distinct values.

## 5. Precisely what can be compiled

| Operation | Sufficient accounting | Failure without the hypothesis |
|---|---|---|
| Site-local embedding, feature or lookup | An arbitrary function of one site's input is a vector of coefficients in that site's kernel. | After communication, a worker state can depend jointly on all sites. |
| A deterministic finite transcript | Expand over feasible transcripts. For a protocol with local replies, each transcript is a Cartesian product, costing one simple term per transcript. | Per-row word size does not bound the length of the global transcript. |
| Sum and product of previously supplied tensors | Add term counts for sums. Multiply them for pointwise products and add the corresponding wire costs, then identify copies of each local output. | Many products or unrestricted lookup interpolation can erase the saving. |
| Exact quotient \(S=P/D\) | Where \(S=Y/D\) and \(D\) has \(d\) separated terms, recover \(Y=D\odot S\) with \(d\) copies. In two parties \(D=u(x)+v(y)\) costs two. | The reciprocal of \(u+v\) can be a full-rank Cauchy matrix. Knowing a rounded quotient does not recover the numerator. |
| Scores and softmax | Prove separated rank or a low-degree approximation on the actual domain, with enough downstream stability to bound the **final** tensor error. | Even rank-one scores \(i\log x_j\) exponentiate to a full-rank Vandermonde matrix for distinct positive \(x_j\). |
| Grid floors, comparisons, final Boolean maps | Charge a valid expansion, or control the set of all unstable inputs in a norm accepted by the theorem. | [Floors.lean](Floors/Floors.lean) gives a rank-two pre-floor tensor of size \(d\) whose `Grid.q` image has rank \(d\), including a version away from ties. The rejection example realizes exponential growth with small actual words. |

The obstruction applies to any proposed compiler whose hypotheses hold on the exhibited family. A proof exploiting a solver's correctness **outside** this family remains possible. This is why the diagonal experiment settles a question about the reduction and leaves the general lower bound open.
