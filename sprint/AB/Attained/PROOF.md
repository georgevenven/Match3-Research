# Few score levels per row with arbitrary exceptions: a polynomial two-layer bound at growing logit dimension

**Status (14 December 2026).** This is a conditional, restricted result, with a full proof. All 18 groups of exact tests pass in about 8 seconds: [verify_attained.py](verify_attained.py), log [tests.txt](tests.txt). It is not an unconditional bound for two-layer Match3. Section 6 locates the remaining gap.

## 0. Summary

**Setting.** We study two-layer, all-row Boolean Match3 modulo \(N^4\) in the model of [hybrid.md](../../Columns/hybrid.md). The embeddings and the entire first layer are arbitrary. Layer 2 computes exact normalized means and then applies monotone \(p_2\)-bit output rounding, which is `PosFree.outputGrid` with `TraceWords.Fits` word sets. The decoder is arbitrary. Each row must be answered correctly with probability at least \(2/3\) on every input.

**Promise \(\mathcal P(L,k)\).** The second-layer scores are \(s^h_{ij}=\langle q^h(i),k^h(j)\rangle\) with \(q^h,k^h\in\mathbb R^d\). Here \(d\) is the *logit dimension*, and biases are absorbed by raising \(d\) by 2. Fix an input of the hard family, a tape, a public target row \(i\) and a head \(h\). Then the outside senders \(j\) have scores in some set \(\Lambda^h_i\) of at most \(L\) reals, except for at most \(k\) of them. Both \(\Lambda^h_i\) and the exceptional set can depend **arbitrarily** on the input, the tape, the receiver and the head. Nothing is assumed about the exceptional scores. In particular the exceptions need not be recognizable by either layer.

**Theorem A.** Put \(R=\binom{d+L-1}{L-1}\). Then
\[
\boxed{\;(1+kH_2)^2\,J^2\;H_2R\,\Big((k+1)\lceil\log_2(2N+2)\rceil+(m_2+1)L_*\Big)=\Omega(N)\;}
\tag{A}
\]
with \(J,L_*\) as in [hybrid.md](../../Columns/hybrid.md). If the exceptions are counted per row over all heads, that is, at most \(k\) exceptional pairs \((h,j)\) per target, replace \(1+kH_2\) by \(1+k\).

**Exponents.** Write \(W=H_1m_1p_1+H_2m_2p_2\) and assume \(p_i=O(\log N)\) with polynomial sizes. Then
\[
W\ \ge\ \widetilde\Omega\Big(\big(N/((k+1)^3R)\big)^{1/5}\Big),
\]
and the exponent becomes \(1/3\) when exceptions are counted per row. At \(d=\Theta(\log N)\), \(L=O(1)\) and \(k=N^{o(1)}\), this gives \(W\ge N^{1/5-o(1)}\), and \(N^{1/3-o(1)}\) in the per-row count. The **\(N^{0.01}\) goal** holds whenever \((k+1)^3R\le N^{0.94}\). For \(d=c\log_2N\) and \(L-1=\alpha\log_2N\), this is the condition \((c+\alpha)H\!\big(\tfrac{\alpha}{c+\alpha}\big)<0.94-3\log_N(k+1)\). Examples: \(\alpha<0.266\) at \(c=1\), and \(\alpha<0.109\) at \(c=16\) (Test 9).

**New ingredient.** Interpolating \(\exp\) on each row's level set factors the weights as row functional \(\times\) **public** sender features, namely the monomials of degree less than \(L\) in the key. One certificate of \(O(kR)\) named senders, shared by all targets, decodes every row's input-dependent functional **exactly**. This holds for *every* certificate that passes a local validity test, not only the true one. A named list of at most \(2kR\) senders absorbs feature directions that are too thin to decode robustly. Consequently the cap "flagged senders \(\subseteq\) exceptions" holds for every description on every promise input. That cap is what the subset expansion of [hybrid.md](../../Columns/hybrid.md) needs. There is no rank descent, so the exponent does not degrade with \(R\). Compare the factor \(1/(r+4)\) and the exact-solver requirement of [rigidity.md](../../Columns/rigidity.md).

**Barriers.** Items 1–3 are checked exactly here. Item 4 is cited from the tests of VectorIndependence. Item 5 is an observation.

1. The dependence on \(R\) is optimal for \(t\)-block restriction arguments, up to \(\mathrm{poly}(k,H_2m_2,\log N)\) (Test 8).
2. The promise must hold on multi-intersection inputs. With unique-intersection inputs only, the statement is false (Test 7).
3. A single off-promise row destroys the cap (Test 5).
4. The levels must be exact, not approximate ([VectorIndependence, Barrier Theorem 1](../../VectorIndependence/REPORT.md)).
5. In the unrestricted problem a row can have \(N^{\Theta(1)}\) distinct logits, so (A) is vacuous there.

**Theorem B** extends (A) to internal floors (`PosFree.fixed`). It replaces \(m_2+1\) by \(m_2(1+U)\) when the values have at most \(U\) public fractional parts per coordinate (Section 7).

## 1. Model and statement

The model is that of [hybrid.md, Section 1](../../Columns/hybrid.md).

- **Input.** There are exactly \(N\) tokens modulo \(N^4\). Either index convention may be used. Positions are allowed.
- **Layer 1.** Either exact positive normalized means followed by monotone \(p_1\)-bit quantizers, or the internal grid with ticks at most \(2^{p_1}\). The *record* of a row is its symbol, its rounded outputs, and any further processing.
- **Layer 2.** There are \(H_2\) heads with \(m_2\) value coordinates each, and \(h_2=H_2m_2\).
  - The weight of sender \(j\) at receiver \(i\) in head \(h\) is \(w^h_{ij}=\beta^h_j\,e^{s^h_{ij}}\). The sender factor \(\beta^h_j>0\) is a public function of \(j\)'s record and index. It is \(1\) in `PosFree`.
  - The score is \(s^h_{ij}=\langle q^h_i,k^h_j\rangle\), where \(q^h_i,k^h_j\in\mathbb R^d\) are public functions of the respective records and indices, given the tape.
  - The values \(v^h_{jo}\) are sender-only.
  - Each head computes exact normalized means, followed by monotone quantization to at most \(2^{p_2}\) values per coordinate, with the extension convention of [actual.md](../../Columns/actual.md).
- **Decoder.** It is arbitrary.

We use \(J=H_1(m_1+1)(p_1+\lceil\log_2 2N\rceil)\) and \(L_*=p_2+\lceil\log_2(2Nh_2)\rceil\).

In `PosFree`, `score` is \(\sum_{a\in F}\) of products, so \(d\le m=|F|\). A rank-\(d\) factorization of \(\sum_a Q_aK_a^\top\) gives a smaller \(d\). For `TraceWords.Fits` the per-head outputs lie in \(S\), so there are at most \(2^p\) reachable values.

**Promise \(\mathcal P(L,k)\).** The *outside senders* \(O\) are all rows other than the \(t\) public targets of the block family of [actual.md, Section 2](../../Columns/actual.md), restricted to the pattern-matrix inputs of [hybrid.md, Section 4](../../Columns/hybrid.md). The block count \(t\) is the one fixed in Section 4 below. The promise is the following. On every input of this family and every tape, for every target \(i\) and head \(h\), there exist \(\Lambda^h_i\subset\mathbb R\) and \(E^h_i\subseteq O\) such that:

- \(|\Lambda^h_i|\le L\) and \(|E^h_i|\le k\);
- \(s^h_{ij}\in\Lambda^h_i\) for every \(j\in O\setminus E^h_i\).

The promise concerns actual rows, including tapes on which the solver errs. Rows other than targets are unconstrained. So are target senders, whose contributions are known.

**Theorem A.** Under \(\mathcal P(L,k)\), inequality (A) holds with an absolute implied constant.

**Theorem A′ (known-feature rigidity).** This is the form actually proved. Suppose that for each head there is a public map \(\varphi^h\) from a sender's record and index to \(\mathbb R^R\). Suppose further that on every input and tape, every target \(i\) has some \(\psi^h_i\in\mathbb R^R\), arbitrary and input-dependent, with
\[
w^h_{ij}=\langle\psi^h_i,\varphi^h_j\rangle\qquad\text{for all but at most }k\text{ senders }j\in O .
\]
Then (A) holds. Lemma 1 below shows that \(\mathcal P(L,k)\) implies this with \(R=\binom{d+L-1}{L-1}\).

## 2. Few levels give public polynomial features (Lemma 1)

**Lemma 1.** Let \(\Lambda\subset\mathbb R\) with \(|\Lambda|\le L\). Pad it to exactly \(L\) distinct reals \(\Lambda'\). Let \(P(s)=\sum_{u<L}c_us^u\) be the interpolant of \(\exp\) on \(\Lambda'\). For multi-indices \(\alpha\in\mathbb N^d\) with \(|\alpha|\le L-1\), put
\[
\psi(q,\Lambda)_\alpha=c_{|\alpha|}\frac{|\alpha|!}{\alpha!}q^\alpha,\qquad \varphi(k)_\alpha=k^\alpha .
\]
Then \(\langle\psi(q,\Lambda),\varphi(k)\rangle=P(\langle q,k\rangle)\) for all \(q,k\), and this equals \(e^{\langle q,k\rangle}\) whenever \(\langle q,k\rangle\in\Lambda\). There are \(\binom{d+L-1}{L-1}\) such indices \(\alpha\).

*Proof.* Apply the multinomial theorem to \(\langle q,k\rangle^u\). \(\square\)

Now take \(\varphi^h_j=\beta^h_j\,\varphi(k^h_j)\) and \(\psi^h_i=\psi(q^h_i,\Lambda^h_i)\). Then \(w^h_{ij}=\langle\psi^h_i,\varphi^h_j\rangle\) for \(j\notin E^h_i\). Test 1 checks 2400 instances, including \(f(s)=2^s\). It also shows that off the level set the identity fails, so exceptions are real deviations.

Note the asymmetry. The row factor \(\psi^h_i\) depends on \(\Lambda^h_i\), and hence on the whole input. The sender factor \(\varphi^h\) is **public**. In [rigidity.md](../../Columns/rigidity.md) both factors of the low-rank fit are unknown, and that is the source of its rank descent.

## 3. The certificate

Fix a head and drop \(h\). Let \(\varphi_j\in\mathbb R^R\) for \(j\in O\).

**Definition.** A *certificate* is a pair \((T,Q)\) of disjoint lists of outside senders. Let \(F_T=\operatorname{span}\{\varphi_j:j\in T\}\). The certificate is *valid* if
\[
\operatorname{span}\{\varphi_j:j\in T\setminus Z\}=F_T\qquad\text{for every }Z\subseteq T\text{ with }|Z|\le2k. \tag{ii}
\]
Validity is a function of the records of \(T\) alone.

**Lemma 2 (decoding).** Let \(T\) be valid and let \((w_j)_{j\in T}\) be real numbers. There is at most one linear functional \(u\) on \(F_T\) with \(u(\varphi_j)=w_j\) for all but at most \(k\) elements of \(T\). Suppose \(w_j=\langle\psi,\varphi_j\rangle\) for all but at most \(k\) elements of \(T\). Then that functional exists and equals \(\psi|_{F_T}\).

*Proof.* Two such functionals agree on \(T\setminus Z\) for some \(Z\) with \(|Z|\le2k\). By (ii) that set spans \(F_T\), so the functionals are equal. Existence is the hypothesis. \(\square\)

**Flags.** Fix a valid \(T\) and a named list \(Q\). For each target \(i\), let \(u_i\) be the functional of Lemma 2 for \(w_j=w_{ij}\), \(j\in T\); put \(u_i=0\) if there is none.

- A sender \(j\in O\setminus Q\) is *flagged for \(i\)* if \(\varphi_j\in F_T\) and \(w_{ij}\ne u_i(\varphi_j)\).
- A sender in \(O\setminus Q\) with \(\varphi_j\notin F_T\) is **never flagged**. It is silently ignored.

Whether \(j\) is flagged is a function of the records of \(i\), of \(T\), and of \(j\).

**Lemma 3 (cap for every valid certificate).** Take any input satisfying the promise and any valid certificate \((T,Q)\), canonical or not. Then for every target \(i\), the senders flagged for \(i\) lie in \(E_i\). The union over all targets therefore has at most \(kt\) elements per head.

*Proof.* At most \(k\) elements of \(T\) lie in \(E_i\), so Lemma 2 gives \(u_i=\psi_i|_{F_T}\). Take \(j\notin E_i\) with \(\varphi_j\in F_T\). Then \(w_{ij}=\langle\psi_i,\varphi_j\rangle=u_i(\varphi_j)\), so \(j\) is not flagged. \(\square\)

**Lemma 4 (canonical certificate).** For every finite family \((\varphi_j)_{j\in O}\) there are a valid \(T\) and a list \(Q\) with the following properties:

- \(|T|\le(2k+1)\dim F_T\le(2k+1)R\);
- \(|Q|\le 2k\big(\dim\operatorname{span}\varphi_O-\dim F_T\big)\le2kR\);
- \(\varphi_j\in F_T\) for every \(j\in O\setminus Q\).

*Proof.*

**Extraction.** For finite \(E\) with \(V=\operatorname{span}\varphi_E\), choose \(B_1,\dots,B_{2k+1}\) greedily. Each \(B_m\) is a basis, taken from the remaining elements \(E\setminus(B_1\cup\dots\cup B_{m-1})\), of the span of those remaining elements. Put \(T(E)=\bigcup_mB_m\).

**Claim.** For every hyperplane \(H\) of \(V\), \(|T(E)\setminus H|\ge\min(2k+1,|E\setminus H|)\).

To see this, look at each step \(m\). Either some remaining element lies outside \(H\), in which case the basis \(B_m\) cannot lie inside \(H\). Or no remaining element lies outside \(H\), in which case \(E\setminus H\subseteq T(E)\) already. The sets \(B_m\) are disjoint, so the claim follows.

**Descent.** Start with \(E_0=O\). Suppose some hyperplane \(H\) of \(V_s=\operatorname{span}\varphi_{E_s}\) has \(|E_s\setminus H|\le2k\). Then move \(E_s\setminus H\) into \(Q\) and set \(E_{s+1}=E_s\cap H\). The dimension drops by at least 1. Otherwise stop with \(T=T(E_s)\).

There are at most \(R\) steps, and each adds at most \(2k\) senders to \(Q\). At the stop, every hyperplane misses at least \(2k+1\) elements of \(E_s\), so by the Claim it also misses at least \(2k+1\) elements of \(T\). Now take \(Z\) with \(|Z|\le2k\). If \(T\setminus Z\) did not span \(V_s\), a hyperplane containing it would miss at most \(2k\) elements of \(T\), which is impossible. Hence (ii) holds with \(F_T=V_s\supseteq\varphi_{O\setminus Q}\). \(\square\)

The Claim also yields an algorithm. Extract \(T\), search for \(Z\) violating (ii), and take a hyperplane \(H\supseteq\operatorname{span}(T\setminus Z)\). The Claim then guarantees \(|E\setminus H|\le2k\). Tests 2–3 run this algorithm and assert the guarantee at each round. Edmonds' base packing theorem would instead give \(2k+1\) disjoint bases with \(|Q|<(2k+1)R\), but the elementary version suffices.

## 4. The predictor and the proof of Theorem A′

**Description.** One description per tape consists of:

- for each head, the lists \(T^h\) and \(Q^h\), each sorted and padded with a null symbol;
- a face label.

This costs at most \(H_2(4k+1)R\lceil\log_2(N+1)\rceil+2R''\log_2(1+L_c)\) bits. Here \(R''=H_2R(m_2+1)\) and \(L_c=tH_2+th_22^{p_2}\), so \(\log_2(1+L_c)\le L_*+1\).

**Predictor \(g_D\).** It is defined on every input of the family.

1. If some \(T^h\) fails (ii), which is checked on its records, output a fixed vector.
2. Otherwise decode \(u^h_i\) for every target \(i\) and head \(h\) (Lemma 2).
3. Let \(B\) be the union of the flagged senders over all targets and heads. For each sender \(j\) flagged for \((i,h)\), put \(e^h_{ij}=w^h_{ij}-u^h_i(\varphi^h_j)\).
4. The unknowns are \(\lambda^h_o\in F_{T^h}\) for \(o=0,\dots,m_2\), written in coordinates of the first basis contained in \(T^h\). They are meant to be \(\sum_{j\in O\setminus Q^h}\varphi^h_jv^h_{jo}\), with \(v_{j0}=1\).
5. Each denominator is the affine form
   \[
   D^h_i(\lambda)=\sum_{\text{targets}}w^h_{ij}+\sum_{Q^h}w^h_{ij}+u^h_i(\lambda^h_0)+\sum_{j\text{ flagged}}e^h_{ij},
   \]
   and the numerators are analogous with values. The positivity tests and the cuts are signs of at most \(L_c\) affine forms in \(R''\) unknowns. The face label picks one of the at most \((1+L_c)^{2R''}\) realized sign patterns, as in [actual.md, Section 3](../../Columns/actual.md).
6. Output the corresponding rounded means and apply the decoder.

So \(g_D\) is a function of the records of the targets, of \(T\), of \(Q\) and of \(B\). Whether a sender belongs to \(B\) is a function of the targets, \(T\) and that sender's own record. For the expansion, \(f_D(A)\) denotes the same computation with an arbitrary list \(A\) in place of \(B\). Corrections are formed only for the rows that flag a sender, and a fixed default rule covers senders outside \(F_T\).

**Correctness of one description.** Fix an input and a tape. Use the canonical certificate of Lemma 4 for each head and the true face.

- Since \(O\setminus Q^h\subseteq F_{T^h}\), the true \(\lambda^h_o\) lies in \(F_{T^h}\).
- By Lemma 3, \(u^h_i=\psi^h_i|_{F}\).
- The following identity is exact:
  \[
  \sum_{j\in O}w_{ij}v_{jo}=\sum_{Q}w_{ij}v_{jo}+u_i(\lambda_o)+\sum_{j\text{ flagged}}e_{ij}v_{jo}.
  \]

So \(g_D\) returns the true outputs. Test 3 checks all numerators and denominators of 32 rows with genuine bilinear scores and per-row levels.

**Subset expansion.** By Lemma 3, \(|B|\le K:=\lfloor kH_2t\rfloor\) on every input of the family, for every valid description. Invalid descriptions give constant predictors. Hence identity (3) of [hybrid.md](../../Columns/hybrid.md) holds exactly for every parity of every \(g_D\). Each term reads at most \(t+H_2(4k+1)R+K\) records, and there are at most \((1+2N)^K\) terms. By (2) there,
\[
\log_2\gamma_2\Big(\prod_{i\in I}g_{D,i}\Big)\le C\big(t+H_2(4k+1)R+kH_2t\big)J .
\]
A majority over \(b\) tapes multiplies this exponent by \(b\), applying the expansion separately in each run's list, as in hybrid.md.

**Parameters.** Follow [hybrid.md, Section 5](../../Columns/hybrid.md) with
\[
t=\Big\lceil C_3b\big(H_2(4k+1)R\lceil\log_2(N+1)\rceil+2H_2R(m_2+1)(L_*+1)\big)\Big\rceil .
\]
Then the list of descriptions across the \(b\) tapes has at most \(2^{t/10}\) members, and \(t\ge H_2(4k+1)R\). This gives \(\log_2\gamma_2\le C'b(1+kH_2)tJ\). The contradiction there forces \(C'b(1+kH_2)J>d/128\) with \(d=\Theta(\sqrt{N/t})\), that is \((1+kH_2)^2J^2t=\Omega(N)\), which is (A). If \(t>c_0N\), then (A) holds directly. With the per-row count, \(K=kt\) and the same argument gives \(1+k\). \(\square\)

## 5. Quantifier, inactive and off-promise checks

1. **Inactive and wrong descriptions.**
   - Invalid certificates give a constant predictor.
   - Valid certificates for a wrong subspace, or with a wrong \(Q\), give wrong predictions, but Lemma 3 still caps their flags. Test 2 checks supersets, shuffled extractions, bulk-only subspaces and random \(Q'\) for \(k=1,2\).

   This replaces hybrid.md's requirement that the sparse test not depend on the guess. [HybridAudit, Test 7B](../HybridAudit/REPORT.md) shows the failure that otherwise occurs.
2. **Silent senders and the named list.**
   - Flagging the senders outside \(F_T\) would be uncapped. A valid two-dimensional certificate would flag 66 senders when \(K=10\) (Test 6b).
   - Naming \(Q\) is necessary. A hyperplane of the full span can miss a single sender, so no certificate can span everything (Test 6a).
3. **No candidate enumeration.** The arrangement uses only the \(t\) actual target records. So the inactive-label filter of [VectorIndependence, Section 1.4](../../VectorIndependence/REPORT.md) is not needed.
4. **Off-promise rows.** Place \(k+1\) exceptions inside \(T\), aligned with a wrong functional. Then the decoder returns that unique wrong functional and flags 13 senders. The truncated Möbius sum becomes \(9439\) instead of \(-1\) (Test 5). So the promise is required on every input of the family and every tape.

   It may fail on a set of (input, tape) pairs of probability at most \(2^{-(bkH_2\lceil\log_2(2N+1)\rceil+1)t}/4\). For the argument, insert the truncated expansion \(P_I\), with \(|P_I|\le(1+2N)^{bK}\), as in the estimate (4) of [rigidity.md](../../Columns/rigidity.md). Polynomially small failure probability is not covered.
5. **Unique-intersection inputs are not enough.** Consider a solver whose layer 2 has one level and \(d=t+1\). Its only exception per row is the flagged own-block sender on unique-intersection inputs, while all-ones inputs give \(n\) exceptions per row. It answers every target exactly. At \(N=2^{40}\) the left side of (A) would be \(4.7\cdot10^6\ll N\) (Test 7). So weakening the quantifier makes the statement **false**. This is the analogue of [HybridAudit, Test 6B](../HybridAudit/REPORT.md).
6. **Edge cases.** Exceptional scores may coincide with a level, lie inside \(T\) or \(Q\), or produce no deviation. The level set may need padding. Corrections may be negative. All of these are covered (Tests 2–3).
7. **What is not trivially implied by hybrid.md.** Three restricted cases do follow from existing notes:

   - With \(k=0\), [score_levels.md](../../score_levels.md) already gives a stronger, all-layer statement.
   - With *global* level sets, the mask \(\{j:s_{ij}\notin\Lambda\}\) becomes local once \(L\) witnesses are named, so hybrid.md applies with named records.
   - With *receiver-known* menus, as in [VectorIndependence, Theorem 1(b)](../../VectorIndependence/REPORT.md), hybrid.md applies directly.

   Per-row, input-dependent level sets are different. Naming per-row witnesses would cost \(tL\log N\) description bits, which exceeds the \(t/10\) budget. They can also not be fed through the expansion, because "first sender at a level" is not a pairwise-local test. The shared certificate is what removes this obstruction.

## 6. Barriers

1. **\(R\) is the right parameter (Test 8).** Assign the constant-weight codewords \(c(i)\in\{0,1\}^d\) of weight \(w\) to the \(t=\binom dw\) blocks. Use the layer-2 query \(Cc(i)\) and key \(f_z\,c(\text{block}(z))\). Each target has a self-reference score \(C(w-\tfrac12)\) with value 0, and each flagged sender has value \(f_z\). This solves the \(t\)-block family exactly with \(L=w+1\) exact levels, \(k=0\), \(H_2=m_2=p_2=1\) and an \(O(\log N)\) layer 1 (mate lookup).

   Thus no \(t\)-block restriction argument can succeed at \(t\le\binom d{L-1}\). On the other hand, \(\binom{d+L-1}{L-1}/\binom d{L-1}\le e^{(L-1)^2/(d-L+2)}\). So the \(R\) in (A) is optimal for this method up to the factors \((k+1)\), \(H_2(m_2+1)\) and \(\log N\) in \(t\).

   At \(d=c\log_2N\), the code barrier kills the method for \(\alpha\ge0.117\) at \(c=16\), while (A) gives \(N^{0.01}\) for \(\alpha<0.109\). The gap is \(0.220\) versus \(0.192\) at \(c=2\). At \(c=1\) the barrier never applies (Test 9).
2. **Dependence on \(k\).** The one-level solver of item 5 in Section 5 has \(R=1\). On all inputs it meets the promise with \(k=n\approx N/(2t)\) exceptions. At the block count \(t\asymp(k+1)\,\mathrm{polylog}N\) used by the method, this means that \(k\approx\sqrt{N/\mathrm{polylog}N}\) exceptions defeat the method. Hence any bound of the shape \((k+1)^a\,\mathrm{polylog}N\cdot W^{O(1)}\ge N\) needs \(a\ge2\). Ours has \(a=3\).
3. **Exact levels are essential.** Johnson–Lindenstrauss codes give scores within \(\pm C\varepsilon\) of two values at \(d=O(\log N)\), and they solve the family cheaply ([VectorIndependence, Barrier Theorem 1](../../VectorIndependence/REPORT.md)). Each row then has about \(t\) distinct exact levels, so \(R\gg N\).
4. **The unrestricted gap.** `TraceWords.Fits` permits up to \(2^p=N^{\Theta(1)}\) distinct exact logits per row, and then \(R\ge\binom{d+N^{\Theta(1)}}{d}\). The open window at \(d=c\log_2N\) is \(L-1\in[\alpha_{\rm ours},\alpha_{\rm bar}]\cdot\log_2N\), for example \([0.109,0.117]\log_2N\) at \(c=16\). It also includes everything with more levels at \(c<2\). Other open cases:
   - unbounded exceptions on dense inputs;
   - approximate levels, which require margin;
   - the internal-floor model with many fractional value parts (Section 7).

## 7. Internal floors (Theorem B)

**Model.** This is `FullHead.head`, the second layer of `PosFree.fixed`, with tick scale \(G\):

- exponential ticks \(E_{ij}=\lfloor Ge^{s_{ij}}\rfloor\) and \(D_i=\sum_jE_{ij}\);
- probability ticks \(A_{ij}=\lfloor GE_{ij}/D_i\rfloor\);
- output \(\sum_j\lfloor A_{ij}v_{jo}\rfloor\), in units of \(1/G\), with at most \(2^{p_2}\) reachable values per head coordinate.

The values satisfy \(v_{jo}\in\mathbb Z+\Phi_o\), where \(\Phi_o\subset[0,1)\) is public and \(|\Phi_o|\le U\). Integer values have \(U=1\).

**Theorem B.** Under \(\mathcal P(L,k)\),
\[
(1+kH_2)^2J^2\,H_2R\big((k+1)\lceil\log_2(2N+2)\rceil+m_2(1+U)L_*\big)=\Omega(N).
\]

*Proof.* Use the same certificates, with three changes.

**(a) Level recovery (Lemma 5).** Let \(T\) be valid and the input satisfy the promise. Put \(\widehat\Lambda_i=\{s:\#\{b\in T:s_{ib}=s\}\ge k+1\}\). This equals the set of scores of non-exceptional senders whose features lie in \(F_T\).

*Proof.* Take a level \(\lambda\) attained by such a sender. Its Lagrange indicator \(\ell_{i,\lambda}\) is the lift of a polynomial of degree less than \(L\), and it is nonzero on \(F_T\). By (ii) it is therefore nonzero on at least \(2k+1\) elements of \(T\), of which at least \(k+1\) are non-exceptional and score \(\lambda\). Conversely, a value attained \(k+1\) times in \(T\) is attained by a non-exceptional sender of \(T\). \(\square\)

A sender is then flagged if its feature lies in \(F_T\) and its score is not in \(\widehat\Lambda_i\). This is still contained in \(E_i\) for every valid \(T\). It is also decided *before* any denominator is known, which is the requirement of hybrid.md, Section 6.

**(b) Clean-count pivots.** For each non-flagged sender in \(F_T\), \(\ell_{i,\lambda}(\varphi_j)=[s_{ij}=\lambda]\). So the clean count at level \(\lambda\) equals \(\ell_{i,\lambda}(\Sigma)\) minus the flagged corrections, where \(\Sigma=\sum_{O\setminus Q}\varphi_j\in F_T\).

The description adds, per head, at most \(\dim F_T\) integers in \([0,N]\). These are the clean counts at a canonical maximal independent set of the restrictions \(\ell_{i,\lambda}|_{F_T}\), with the shifted pivot trick of [HybridAudit, Sharpening 1](../HybridAudit/REPORT.md). Linear propagation then yields every count, hence every \(D_i\) and every \(A_i(\lambda)\).

**(c) Integer split.** Since \(A_i(\lambda)\) is an integer, \(\lfloor A(z+\phi)\rfloor=Az+\lfloor A\phi\rfloor\). So each output is a known part plus
\[
\sum_\lambda\Big(A_i(\lambda)\,\ell_{i,\lambda}(X_o)+\sum_{\phi\in\Phi_o}\lfloor A_i(\lambda)\phi\rfloor\,\ell_{i,\lambda}(Y_{o,\phi})\Big)
\]
minus flagged corrections. The unknowns are \(X_o=\sum_{O\setminus Q}\varphi_j\lfloor v_{jo}\rfloor\) and \(Y_{o,\phi}=\sum_{O\setminus Q}\varphi_j[\{v_{jo}\}=\phi]\), giving \(Rm_2(1+U)\) unknowns per head. Equality with each of the at most \(2^{p_2}\) reachable values is a sign of an affine form.

The rest is Section 4. Test 4 reproduces the denominators and the outputs exactly for 24 rows with \(U=3\) and \(G=7\). \(\square\)

With \(U=2^{p_2}\), that is, arbitrary real values, Theorem B is vacuous at \(p_2=\Theta(\log N)\). This is the same limitation as in the table of [score_levels.md](../../score_levels.md).

## 8. Tests ([verify_attained.py](verify_attained.py), [tests.txt](tests.txt))

| Test | Content |
|---|---|
| 1 | Lemma 1 over \(d,L\le5\) (2400 identities, exact rationals, including \(2^s\)); \(R=\binom{d+L-1}{L-1}\). |
| 2 | Abstract model \(W=\Psi\Phi^\top+E\) with \(k=1,2\). The canonical certificate obeys the size bounds, and every descent round removes at most \(2k\) senders. (ii) is certified (mod-\(p\) ranks; every claimed rank drop rechecked over \(\mathbb Q\)). In 96 adversarial rows the exceptions are inside \(T\) with a planted wrong functional, in \(F\setminus T\), in \(Q\), or silent: decoding is exact and the flags are exactly the deviating exceptions outside \(Q\). The cap also holds for 14 non-canonical valid certificates. |
| 3 | Genuine bilinear scores (\(d=4\), \(L=3\), per-row levels \(\{0,c_i,2c_i\}\), exceptions inside \(F\) and in \(Q\)). The decoded functional equals the Lagrange \(\psi_i\) on \(F\). Exact numerator and denominator identities hold for 32 rows. |
| 4 | Theorem B: level recovery; pivots of at most \(\dim F\) clean counts; exact `FullHead`-style outputs with three fractional parts. |
| 5 | An off-promise row yields a wrong unique functional and 13 flags; the Möbius truncation then fails. |
| 6 | Necessity of the named list \(Q\), and of silence outside \(F\). |
| 7 | The falsification with unique-intersection inputs only (exact solver on the actual.md encoding, checked against brute-force Match3). |
| 8 | The constant-weight code barrier (exact solver, \(t=15\) blocks, \(L=3\), \(k=0\)); the ratio bound between \(R\) and \(\binom d{L-1}\). |
| 9 | Exponent tables at \(N=2^{40},2^{64},2^{128}\) and \(d=c\log_2N\); asymptotic thresholds. |
