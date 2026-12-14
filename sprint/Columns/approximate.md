# Two-layer lower bounds from approximate fits to the actual contributions

This note extends [the repetition argument](repetition.md). The input model, family of hard instances, marginal success probability, both index conventions and the two first-layer rounding rules are the same. In particular the network is position-free and must work on multisets. The first layer can have arbitrary learned embeddings and scores. In particular there is no assumption on the first-layer margin. All references to rank in this note concern the **second** layer.

The two ingredients are a column selection estimate for matrices with repeated observations and a sampling step. One can use the estimates in tick units, with exact recovery of integer totals, or with a tolerance for real means. The fitted matrix is never sent. It need not respect repetitions.

## 1. Column selection with corrupted repetitions

Let \(A\in\mathbb R^{m\times n}\) and repeat every column \(q\ge1\) times. Assume a matrix \(B\in\mathbb R^{m\times nq}\) has rank at most \(r\), with any \(b\le q/4\) positions per row declared exceptional. Put
\[
 e_i=\frac1q\sum_{(j,c)\text{ nonexceptional in row }i}
             |A_{ij}-B_{i,(j,c)}|^2,\qquad E=\sum_i e_i.
\]
No constraint is imposed on the exceptional entries.

**Lemma 1.** Some at most \(4r\) columns of the original \(A\) span a matrix \(D\) satisfying
\[
                   \|A-D\|_F^2\le32E.                         \tag{1}
\]
The phrase “span a matrix” means that each column of \(D\) belongs to the span. This lemma is uniform in \(m,n,q,r\), including unbounded \(B\). For \(r=0\) take \(D=0\), since at least \(3q/4\) copies of each entry are good. If \(\operatorname{rank}A<4r\), take a column basis.

**Proof.** Otherwise put \(s=4r>0\). Restrict \(A\) to any \(s\)-set \(T\) of rows, giving \(M=A_T\). For each column class count the copies hit by at least one exception in \(T\). There are at most \(sb\) hits in total. At most \(s/2\) classes have more than \(q/2\) hits. In these classes allow a new approximant \(F\) to use \(M\)'s column itself. In each remaining class there are at least \(q/2\) clean copies. Choosing one such column of \(B_T\), independently and uniformly, gives
\[
      \operatorname{rank}F\le r+s/2,\qquad
      \mathbb E \|(M-F)_{i,*}\|_2^2\le 2 e_i\quad(i\in T).
\]
Only existence for this particular row set is needed.

Write \(G=MM^\top\). If \(G\) is nonsingular, put \(h_i=(G^{-1})_{ii}\). For every fixed positive diagonal scaling \(D_0=\operatorname{diag}(\sqrt{\lambda_i})\) take the orthogonal projection \(P\) onto the left nullspace of \(D_0F\). Put \(U=D_0M\). By the Frobenius inner product and \(P D_0F=0\),
\[
 \frac s4\le\operatorname{tr}P
  =\langle P D_0(M-F),(UU^\top)^{-1} U\rangle_F
  \le \|D_0(M-F)\|_F\sqrt{\sum_{i\in T}h_i/\lambda_i}.
\]
Square, take expectation, then minimize over the \(\lambda_i\). The infimum of the product of the two sums is \((\sum\sqrt{e_i h_i})^2\), by Cauchy–Schwarz and \(\lambda_i\propto\sqrt{h_i/e_i}\) with a limit if some \(e_i=0\). Thus
\[
 \frac{s^2}{16}\le2\Big(\sum_{i\in T}\sqrt{e_i h_i}\Big)^2
               \le 2s\sum_{i\in T}e_i h_i .
\]
Cofactors now give
\[
       s\det G\le32\sum_{i\in T}e_i
           \det\big(A_{T\setminus i} A_{T\setminus i}^{\top}\big).       \tag{2}
\]
When \(G\) is singular (2) holds directly by nonnegativity. The diagonal scaling in this proof matters when almost all the error belongs to a few rows.

Let \(V_a\) be the sum of squared determinants of all \(a\)-by-\(a\) minors of \(A\), with \(V_0=1\). Sum (2) over \(T\). Cauchy–Binet gives \(sV_s\le32E V_{s-1}\), since for each \((s-1)\)-set the sum of the weights \(e_i\) of rows outside it is at most \(E\).

Select \(s-1\) columns with probabilities proportional to their Gram determinants. The normalizing sum is \(V_{s-1}>0\). For each selected set \(J\) with nonzero determinant, multiplying that determinant by the squared distance of column \(j\notin J\) to their span gives the Gram determinant of \(J\cup\{j\}\). Singular \(J\)'s contribute zero also after adjoining one column. Thus the expected squared error of projecting all columns onto the selected span is \(sV_s/V_{s-1}\), by counting each enlarged set \(s\) times. This proves (1). \(\square\)

**Lemma 2.** Use \(J,D\) from Lemma 1. Choose \(l\) columns \(j_1,\dots,j_l\) uniformly with replacement from the \(n\) original columns, using public coins. The vector
\[
        y=D\mathbf1+\frac nl\sum_{a=1}^l(A_{j_a}-D_{j_a})
\]
belongs to the affine space \(\frac nl\sum_a A_{j_a}+\operatorname{span} A_J\), and
\[
                \mathbb E\|y-A\mathbf1\|_2^2\le 32nE/l .          \tag{3}
\]
Indeed it is unbiased, and expanding the variance of the independent residual samples gives the bound. For the repeated total, multiply \(y\) by \(q\). The sample costs evaluation of the selected first-layer states. Its indices need no guessed advice. The at most \(4r\) pivot column indices **are** guessed, and the real coefficients are handled by a sign-pattern count.

## 2. Application to exact normalized means

Write \(\ell=\lceil\log_2(2N)\rceil\), \(J=H_1(m_1+1)(p_1+\ell)\), \(h_2=H_2m_2\), \(L=p_2+\lceil\log_2(2Nh_2)\rceil\). Here \(J\) denotes the cost parameter and no longer a set of columns. The bit cost of simulating one first-layer row on the hard family is \(O(J\ell)\) in both models, or \(O(J)\) for internal ticks. Write \(J_*=J\ell\) or \(J\) respectively. For two positive normalized-mean layers with outside rounding the first-layer cost can also be replaced by \(O(H_1m_1p_1\ell)\) as in [actual.md](actual.md).

For each second-layer scalar read use a positive tolerance \(\tau_{iho}\), and optionally a shift \(c_{iho}\) known from the first-layer target record and tape. Assume the actual quantizer output at \(\mu_{iho}\) is constant for values
\[
                \mu_{iho}+c_{iho}+[-\tau_{iho},\tau_{iho}].
\]
The tolerances themselves need not be known. This hypothesis allows exact ties. For floor rounding with mesh \(\epsilon\), if every actual mean lies at least \(3\tau\) below the **next strictly larger** cut, take \(c=\tau\) with common \(\tau>0\). At a completely unprotected cut one can take \(c=0\) and impose exact fits as specified below.

For each actual input and tape define \(a_{ihj}=w_{ihj}/\sum_z w_{ihz}\). Stack all the following rows in a single matrix \(A^\circ\) with \(N\) columns, including the public rows as senders:
\[
  N a_{ihj},\qquad
  N a_{ihj}(v_{ihjo}-\mu_{iho})/\tau_{iho}.                         \tag{4}
\]
A pair's unnormalized \(w>0,v\) is computable from the two first-layer records and tape. The row centering and scaling in (4) are for the proof only.

Suppose on every input, with probability at least \(9/10\), there is a real rank-\(r\) fit to (4) with at most \(kN\) exceptional physical entries in total, with squared error on the remaining entries at most \(N^2\Lambda^2\). Counting each receiver-sender position once across heads and coordinates is also sufficient. The summation of squared errors always counts every scalar. There is no division by \(h_2\).

**Theorem 3.** Marginal \(2/3\) correctness on every input implies
\[
             (1+k)J_*\big(1+rL+\Lambda^2\big)=\Omega(N).       \tag{5}
\]
An alternative to the total edit cap is at most \(k\) exceptions in each scalar row. For \(c=0\) one may set \(\tau=0\) on individual scalar reads if the corresponding *unscaled* centered row is fitted exactly outside its exceptional positions. Interpret the stack with arbitrary large finite scaling on those rows, with the same rank and exceptions.

**Proof.** Take a small absolute \(\delta>0\) as in [repetition.md, Section 3](repetition.md). Use \(q=\max(1,4\lceil C_0 k/\delta\rceil)\) private copies, \(t=\lceil C_1(1+rL+\Lambda^2)\rceil\) public targets and block length \(n_0=\lfloor N/(4qt)\rfloor\). If \(qt>c N\) for a sufficiently small absolute \(c\le1/16\), (5) follows directly. Otherwise the block length exceeds the constant cutoff in the direct-product theorem, and we may assume \(J_*\le N\) since the conclusion holds immediately for larger costs. Otherwise use the hard family in [repetition.md, Section 2](repetition.md), with \(z=\lfloor N/(4t)\rfloor\) copies per target. Let \(n=2tn_0\) be the number of different private symbols. In particular \(nq\le N\).

On a structurally good run, for each target choose a copy minimizing the sum of two nonnegative charges. These are the union count of exceptional physical sender positions divided by \(k\) and the total squared error on all its nonexceptional entries divided by \(N\Lambda^2\). Ignore any term with zero denominator, whose numerator then vanishes. Under a per-scalar row edit cap use only the error term. Since \(z\ge N/(8t)\), the selected charges sum to at most \(16t\). Omit at most \(\delta t\) targets to ensure every remaining scalar row has at most \(q/4\) exceptions, taking \(C_0\ge16\). No address is needed to identify a copy because all copies have the same actual records. The retained target stack on the \(n\) private classes has
\[
                   E\le 16tN\Lambda^2/q .
\]
Apply Lemmas 1 and 2 to the retained scalar rows with \(l=t\). The mean squared total error, summed over all these scalar rows **after dividing the repeated totals by \(N\)**, is at most
\[
                 \frac{32q^2 n E}{tN^2}\le512\Lambda^2.
\]
With probability at least \(9/10\), for all except at most \(\delta t\) further targets every error has absolute size less than \(1/4\), by Markov's inequality and sufficiently large \(C_1\).

Add the public target and pad contributions exactly. At retained receivers the estimated denominator is at least \(3/4\) of the true one. The error of the resulting mean before the known shift is at most \(\tau_{iho}/3\). Thus adding that shift gives exactly the required quantizer output. For zero-tolerance rows, take a sequence of auxiliary scaling factors tending to infinity. First pass to a common subsequence on which the pivot set, first-stage omissions, the subset of successful samples and each successful sample's additional omissions are constant. This is possible because the sample space and each of these lists are finite, and at least \(9/10\) of the samples succeed at each scale. For each of those samples restrict to its retained rows. Undo the auxiliary scaling but keep the centered rows and the normalization by the true denominator. The resulting predicted totals belong to a fixed affine space of common raw column combinations after these fixed row operations. They are bounded by the error inequalities, including on the unprotected rows where the centered error is bounded by one fourth divided by the auxiliary factor. Pass to a convergent subsequence. Closedness of the affine space gives a point with zero centered error at every unprotected read. This point can be used for the face guess even when **every finite approximation rounds incorrectly** at a tie. An explicit example is in the [independent audit](../AB/ApproxAudit/REPORT.md).

A common real combination of columns of (4) corresponds to that very same combination of raw numerator and denominator columns. This follows by undoing the row operations in each head. The computation of the raw columns uses the target records and the first-layer records of sampled and guessed senders only. Guess the omitted target sets, pivot indices, and an affine sign pattern in dimension at most \(4r\), including denominator positivity and the shifted cuts. This is \(O(rL)\) bits of success exponent plus at most \(2t H(\delta)+2\) for the sets, with \(H\) binary entropy. Constants, the sampled offsets, and the public columns are known. Ties are counted separately. No values of the fit, scaling, tolerances or unknown real coefficients are communicated.

Now use the amplified marginal-to-joint argument in [repetition.md, Section 3](repetition.md). The constant repetitions of the model use independent tapes conditioned for analysis on structural goodness. Within each run, every good tape has conditional sampling success at least \(9/10\). Equivalently run the original sampling unconditionally and count only the joint event of good tapes, small majority error and successful samples, whose probability is at least an absolute constant. Choose \(\delta\) after fixing the amplification count, then \(C_0,C_1\), so that guessing the omitted sets, majority corrections and all other advice consumes less than \(\alpha t\) bits of success exponent in the notation there. For each run also guess the model's original output bits at the at most \(2\delta t\) omitted rows, charging at most \(2\delta t+1\) further bits and decreasing \(\delta\) if needed. This restores the ordinary majority analysis verbatim. Communication is \(O(tJ_*)\) since \(r\le t\). The direct product forces \(J_*=\Omega(n_0)\), proving (5). \(\square\)

## 3. Exact tick recovery, with optional modular information

Use the true internally rounded second layer. The matrices in tick units are
\[
 E_{(i,h),j}=\lfloor S\exp(s_{ihj})\rfloor,\qquad
 P_{(i,h,o),j}=
 \left\lfloor\left\lfloor\frac{S E_{(i,h),j}}{D_{ih}}\right\rfloor v_{ihjo}\right\rfloor,
 \qquad D_{ih}=\sum_j E_{(i,h),j}.
\]
When the denominator is zero use zero normalized weight. The value \(v\) is in real units. Assume absolute tick bounds \(2^{p_2}\) for both matrices as in [actual.md, Section 5](actual.md). There is **no output margin condition**.

For each stage \(X=E,P\) choose a possibly empty public set of distinct primes \(\mathcal P_X\), with product \(M_X\) (one for the empty set). Choose ranks \(r_X\) and \(r_{X,p}\). On each input, with probability at least \(9/10\), assume simultaneous fits for both stages as follows.

* For each prime \(p\in\mathcal P_X\), the matrix \(X\bmod p\) off the exceptional positions agrees with a matrix over \(\mathbb F_p\) of rank at most \(r_{X,p}\).
* Off the exceptions a real fit of rank at most \(r_X\) to \(X\) has total squared error at most \(N^2\lambda_X^2\) over all scalar entries. This condition may be dropped, setting \(r_X=\lambda_X=0\), whenever \(M_X>2N2^{p_2}\).

Use a joint cap \(kN\) on the number of exceptional physical receiver-sender positions in the union of these fits, or a cap \(k\) on each row of each fit separately. In the latter case the exceptional sets are entirely free to differ. Put
\[
 \mathcal B=1+(r_E+r_P)L+
     \sum_{X\in\{E,P\}}\sum_{p\in\mathcal P_X}
       r_{X,p}(\ell+\lceil\log_2 p\rceil),\qquad
 \lambda^2=\lambda_E^2/M_E^2+\lambda_P^2/M_P^2 .
\]

**Theorem 4.** Under these assumptions every marginally correct model satisfies
\[
 \boxed{\qquad
      \max\!\left\{\frac{(1+k)J_*\mathcal B}{N},
                         J_*^2\,\mathcal B\,\lambda^2\right\}
          =\Omega(1).\qquad}                                    \tag{6}
\]
Here and in (5) constants are absolute. No receiver addresses are present. No prime used for a stage has to work for the other stage.

**Proof.** Suppose both quantities are smaller than sufficiently small absolute constants. Choose \(t=\lceil C\mathcal B\rceil\) and
\[
        q=\left\lfloor\frac{N}{C' t J_*}\right\rfloor
\]
for sufficiently large absolute \(C,C'\), in that order. The first supposition ensures \(q\ge\max(1,4\lceil C_0 k/\delta\rceil)\), by taking its upper bound small enough after choosing these constants. Use the same hard input as above with \(n=2t\lfloor N/(4qt)\rfloor\) different private symbols and \(z=\lfloor N/(4t)\rfloor\) copies per target. In particular \(n\le N/q=O(C'tJ_*)\), and the length of each disjointness block is at least \(C'J_*/8\).

Choose a target copy by the previous argument using the union edit count and the two real squared errors (each normalized separately). With \(C_0\ge24\), omit at most \(\delta t\) targets for edits and ensure \(E_X^{\rm err}\le24tN\lambda_X^2/q\) in the notation of Lemma 1. For the separate row budgets only the two real errors need to enter the choice. Restrict every matrix to the retained targets and the private senders.

First consider the exponential stage. For each prime its **actual** rank on the \(n\) column classes is at most \(2r_{E,p}\) by [the repetition lemma](repetition.md) over that field. Guess a column basis by indices. After simulation of those senders and all target records, the columns are known modulo \(p\). Guess field coefficients for the sum with **one copy of each private symbol**. Restoring all copies only at the end avoids division by \(q\), including when \(p\mid q\). This costs \(O(r_{E,p}(\ell+\lceil\log_2 p\rceil))\) bits of success exponent. A rank budget of zero needs no guess and gives the all-zero residue. Combine the residues of this sum by the Chinese remainder theorem. Use fixed defaults for inconsistent descriptions, including progressions missing the allowed interval.

If \(M_E>2N2^{p_2}\) the signed integer representative in the allowed range is unique. Otherwise use Lemmas 1 and 2 with \(l=t\), predicting the sum **without multiplying by \(q\)**. For the actual second stage the identical estimate applies separately. In units of the corresponding modulus the expected sum of both squared prediction errors is at most
\[
                 768 n(N/q)\lambda^2
                 \le 768(N/q)^2\lambda^2 .
\]
The prescribed second small quantity in (6) makes this as small a constant times \(t\) as desired, since \(N/q=O(C'tJ_*)\) and \(t=O(C\mathcal B)\). Thus with probability at least \(9/10\) we can omit at most \(\delta t\) additional targets so that each surviving scalar error at either stage is strictly below half its modulus. The two applications use the true matrices in the analysis, with independent public samples. Use the union of omissions before running the protocol. A pivot set or an affine predictor valid on the larger retained set still gives the required prediction after deleting further rows.

In the protocol, for each stage the residues are known on the correct guesses. Each surviving predicted scalar is an affine form in at most \(4r_X\) common real coefficients. The choices of nearest allowed integer congruent to its residue are determined by the midpoints of the progression in \([-N2^{p_2},N2^{p_2}]\), with fixed endpoint and tie conventions. The number of tests is \(O(t(H_2+h_2)(1+N2^{p_2}))\). Thus an index of \(O(r_X L)\) bits specifies the entire vector simultaneously by the same face count as in [actual.md](actual.md). The honest pattern recovers the exact integer totals. Multiply private sums by \(q\) and add the direct target and pad contributions.

**Order of stages.** Only after the true \(D_{ih}\)'s are recovered can the parties compute individual second-stage columns, using the two genuine subsequent floors. The sender indices for the two stages can all be guessed or sampled in advance. The coefficients and sign patterns for the second stage refer to the list computed with the first stage's proposed denominators. All paths have fixed caps and defaults, so guessing along this adaptive sequence has the same success exponent. With the correct guesses both phases give exact answers on every surviving target. No assumption that the two tick matrices have the same rank has been made.

The cost of the indices and coefficients is \(O(\mathcal B)\) bits of success exponent, and the number of first-layer records needed is \(O(t)\). As in Theorem 3, guessing omissions, amplifying and correcting the majority consumes less than \(\alpha t\) bits in total for large enough \(C\). The actual communication is \(O(tJ_*)\), contradicting the direct product for large enough \(C'\). This proves (6). \(\square\)

## 4. Consequences and limits

* A single prime can have a very different rank. For \(A_{xy}=[x\cdot y=1\bmod 2]\), \(x,y\in\{0,1\}^d\), the binary rank is \(d\). The real rank is \(2^d-1\) since the nonzero rows are independent differences of Walsh rows. It would be incorrect to use binary column recovery alone to infer integer totals.
* **Limitation of pure modular recovery.** For \(p_2=O(\ell)\), if \(M_X>2N2^{p_2}\), modular recovery alone cannot save an asymptotic factor over *real rank* on the retained private matrix. Let its real rank be \(a>0\), and take a nonsingular \(a\)-minor. Over each prime its rank is at most \(2r_{X,p}\). Subtracting integer combinations of pivot rows leaves at least \((a-2r_{X,p})_+\) rows divisible by \(p\). Thus
\[
 a\log_2 M_X - 2\sum_{p\in\mathcal P_X} r_{X,p}\log_2 p
       \le\log_2|\det|\le a(p_2+\tfrac12\log_2 N).
\]
In particular \(a(p_2+\ell)\le O(\sum_p r_{X,p}(\ell+\log_2 p))\) when \(\log_2 M_X\ge 2(p_2+\ell)\); near the minimum product the same comparison holds for \(p_2=O(\ell)\), with a constant depending on that upper bound. The hybrid use of **smaller** moduli in (6) only needs a real estimate accurate to half the residue spacing.
* With empty prime sets, a full-rank matrix may have a small error parameter. For example \(A=J_0+I_N\) with \(J_0=\mathbf 1\mathbf 1^\top\) has rank \(N\) and a rank-one fit with \(\lambda^2=1/N\). It is also sparse after rank one. The test suite includes dense perturbations and checks the selection bound on singular and ill-conditioned minors.
* In (5) one can set \(r=k=0\) and charge the entire squared norm of (4). For example with all weights at most \(K/N\), values of magnitude at most one and a common allowed tolerance \(\tau\le1\), this gives
\[
           J_* \big(1+O(h_2 K/\tau^2)\big)=\Omega(N).
\]
This permits all weights to be independent and uses only a **final-layer** tolerance. With unbounded score spread the theorem still applies to a fit after sparse exceptions. A solver with sharp decisions at generic dense, high-rank rows can be outside both theorems.

The estimates are mathematical proofs. The [executable checks](approximate.py) exercise the finite lemmas, sampling, quantization and counterexamples. They do not verify the communication theorem in Lean.

