# Growing rank and unknown sparse errors on distinct inputs

## 1. Theorem

Consider the two-layer all-output Boolean Match3 problem modulo \(N^4\) with either index rule. The theorem uses **distinct input symbols**. It allows positions, arbitrary learned embeddings, arbitrary row maps after either layer, and success probability at least \(2/3\) per output on every input. The public tape is independent of the input.

Use the conventions in [hybrid.md](hybrid.md). The first layer can use exact normalized positive means with monotone quantization to at most \(2^{p_1}\) values per scalar read, or the internally rounded rule with exponential and product ticks of absolute value at most \(2^{p_1}\). Its score matrix is unrestricted subject to pairwise locality. Given the tape, a first-layer score or value uses only the two original rows and addresses. Each second-layer unnormalized weight uses only its two first-layer records and addresses. A fixed local scaling depending on the receiver record is allowed. A temperature that needs a third record before this pair evaluation is outside the model. Quantization here occurs separately at each head before any local mixing. In the second layer the value of each coordinate depends on the sender record and address only, and each head returns an exact normalized positive mean with monotone quantization to at most \(2^{p_2}\) values per coordinate. The same argument allows the full local first-layer record at the decoder. Put
\[
 \ell=\lceil\log_2(2N)\rceil,\qquad J=H_1(m_1+1)(p_1+\ell),\qquad
 L=p_2+\lceil\log_2(2NH_2m_2)\rceil .
\]

For every input and tape and each second-layer head \(h\), assume its positive weight matrix agrees with some real matrix of rank at most \(r_h\) except at at most \(k_h\) entries **in each receiver row**. The rank, replacement values and locations of errors need no local witnesses. The fit can depend arbitrarily on the entire input and tape. It is enough to assume this for the rows of the public targets on the family below and for the outside senders. Take nonnegative integer edit budgets and rank budgets, and write
\[
 K=\sum_h k_h,\qquad R=\sum_h r_h,\qquad
 B=(1+R)(m_2+1)L+(K+1)\ell^2\sum_h r_h(k_h+1).
\]
All logarithms in bit counts are base two. Then, uniformly in these parameters,
\[
                 \boxed{(1+K)^2 J^2 B=\Omega(N).}                 \tag{1}
\]
One may impose the fit on unnormalized exponentials or on normalized weights, because arbitrary positive row scaling preserves the condition. In the proof all observed columns use **unnormalized** weights.

At \(p_i=O(\log N)\), put \(W=H_1m_1p_1+H_2m_2p_2\). For \(k_h\le k,\ r_h\le r,\ r\ge1\), (1) gives
\[
 W=\widetilde\Omega\!\left((N/(r(k+1)^4))^{1/6}\right).
\]
With \(H_2=O(1)\) the exponent \(1/6\) improves to \(1/3\). In particular the rank need not be fixed. At \(r,k=N^{o(1)}\) the unrestricted-head-count bound is \(N^{1/6-o(1)}\). These conclusions also hold for distinct inputs in the position-free model. For that model on multisets under a uniform bound on erroneous **physical entries**, [repetition.md](repetition.md) gives a stronger estimate. This proof applies, in particular, to a promise counting exceptional sender **labels** on distinct inputs.

The new step is to control every guess of a column space, including an incorrect guess. Outside a few target rows, the only false corrections arise from a limited number of columns. The expansion below can still have negative coefficients and need not represent a prediction on those inputs. Squaring a scalar expression gives a nonnegative test that retains a useful bound even in that case.

## 2. A deterministic estimate for any proposed column space

Here and below, the support of a vector is its set of nonzero coordinates. Consider one matrix \(A\) with \(t\) rows, with an unknown fit \(F\) of rank at most \(r\) and at most \(k\) erroneous entries per row. We can restrict both matrices to any common rows and columns. Fix any subspace \(V\) of dimension at most \(r\) on the retained rows. It can depend on the data. Fix an integer \(u\ge1\). For each retained column \(j\), use the following independent rule.

* If a vector \(v_j\in V\) agrees with \(A_j\) outside at most \(u\) coordinates, choose one such vector by a fixed deterministic procedure, and flag every coordinate of \(A_j-v_j\).
* Otherwise flag nothing. In the eventual predictor the baseline of this column can be taken as zero. There is no assertion that this predicts correctly on an incorrect guess.

The rule can enumerate subsets of at most \(u\) coordinates in order and solve linear equations, setting free variables to zero. Once \(V\) is given, this uses only the one observed column. Write \(m_i\) for the number of flags in row \(i\).

**Lemma.** Except on a set \(D\) of at most \(2r(2u+1)\) rows,
\[
                   \sum_{i\notin D}(m_i-k)_+ \le 2ruk .            \tag{2}
\]
In particular at most \(2r(2u+1)+2ru\) rows have \(m_i>2k\), with the second term unnecessary when \(k=0\).

**Proof.** Put \(U=V+\operatorname{colspan}(F)\), of dimension at most \(2r\). In \(2u+1\) rounds choose a basis of the coordinate functionals of \(U\) among the remaining rows, then remove the chosen rows. Empty bases are allowed. Let \(D\) be their union. If \(w\in U\) has a nonzero entry outside \(D\), each chosen basis contains a coordinate where \(w\) is nonzero. Thus \(w\) has at least \(2u+1\) nonzeros on \(D\).

For each column with a chosen vector put \(w=v_j-F_j\). If \(w\) is nonzero outside \(D\), let \(f_j\le u\) count its column's flags outside \(D\). On \(D\), at most \(u-f_j\) of the \(2u+1\) guaranteed nonzeros are flags. Thus there are at least \(u+1+f_j\) true discrepancies in that column on \(D\). Charge its outside flags at rate
\[
                  f_j/(u+1+f_j)\le u/(2u+1)
\]
per such discrepancy. This costs at most \(u|D|k/(2u+1)\le2ruk\) flags. All other flags outside \(D\) are true discrepancies. Columns without a chosen vector contribute no flags. This proves (2) and the row assertion. The refinement and tight examples are in the [independent audit](../AB/PivotAudit/REPORT.md). \(\square\)

The lemma tolerates completely unrelated fitted and guessed spaces, no conditioning on ranks, and **every** rule for choosing among tied fits.

**A shorter argument for the number of overflowing rows.** In fact at most
\[
                        (2u-1)\,2r
\]
rows have more than \(2k\) flags. Restrict to columns where a vector was chosen and let \(C\) consist of those vectors. Write \(D=F-C\). While any such rows remain, count the flags outside the true error set on the remaining rows. In each row these outnumber the true errors. Thus in some column the clean flags outnumber the true errors. That column of \(D\) is nonzero, has at most \(u\) flags and at most \(u-1\) true errors, and vanishes elsewhere. Remove the rows of its support. The remaining row span has dropped in dimension since all its vectors vanish at the selected column. At most \(\operatorname{rank}D\le2r\) steps suffice. This argument works over any field. The finite matrix statement is [SparsePivot.few_overflows](SparsePivot.lean).

## 3. A short guess that works on each input

Use the family from [actual.md, Section 2](actual.md): \(t\) public targets and \(t\) independent pairs of \(n\)-bit inputs, where \(n=\lfloor(N-t)/(2t)\rfloor\). It uses distinct padding and all its inputs are distinct. Each target computes one length-\(n\) non-disjointness. Take
\[
       u=\lceil C_0(1+K)\ell\rceil,\qquad t=\lceil C_1 B\rceil
\]
for sufficiently large absolute constants in this order. If \(t>N/10\), (1) follows directly. Otherwise \(N\ge16\) by the choice of \(C_1\). We then have \(n=\Theta(N/t)\). We only consider the outside columns, meaning all senders other than the \(t\) public targets.

The following guesses are made for each head. Their lengths are bounded on every input. Require ordered lists with no repetitions, indices in the indicated domains, disjoint heavy and pivot lists and canonical padding. For the column rule enumerate candidate omitted sets in increasing size beginning with the empty set, then break ties lexicographically. The chosen vector is a fixed function of the ordered observed pivot matrix and the column being decoded.

1. Name at most \(\lfloor t k_h/u\rfloor\) outside columns to handle directly. For the correct guess take all those where the true discrepancy count among the \(t\) targets exceeds \(u\). There are at most this many by row summation. Call these columns heavy.
2. Among the remaining columns, name at most \(r_h\) pivots. Name up to \(u\) target row indices per pivot. In the correct guess these pivots are a basis of the corresponding **fitted** columns and the named indices are all their discrepancies. Omit the union of these named rows for this head. On the retained rows form \(V_h\) from the **observed** pivot columns. No real fitted values have been named. For the correct guess the restrictions of all nonheavy fitted columns are in \(V_h\).
3. Apply Section 2 with \(V_h\) to nonheavy columns on the retained rows. Use a correction of size \(A_{ij}-(v_j)_i\) at each flag. Omit also the rows in the union of the supports of all vectors of \(V_h\) supported on at most \(2u\) coordinates. This latter set is computed from \(V_h\) itself and has size at most \(2ur_h\), since a basis of the span of those sparse vectors can be selected from them. The choice of each \(v_j\) uses the rows *before* these additional omissions. For the correct guess every nonheavy column has a chosen vector, and its difference from the fitted column is a vector of \(V_h\) supported on at most \(2u\) entries. Consequently every retained row after both omissions has at most \(k_h\) flags for the correct guess.

Ignore a target if it was omitted for any head. At most \(3uR\) targets are ignored on every syntactically valid guess. The predictor can assign them any fixed signs. For the correct guess, at every remaining target the corrections plus the chosen vectors give all nonheavy columns exactly. This is true simultaneously for every head and there is no approximation at ties.

Given the target records and records of all named columns, both the heavy contributions and public-target contributions are known. The sums of the nonheavy chosen vectors, and of those vectors multiplied by each sender value coordinate, lie in \(V_h\). The total number of unknown real coefficients in these sums over all heads is at most \(R(m_2+1)\). Given also any lists of flags with their records, all correction terms are known, including their signs. As in [actual.md, Section 3](actual.md), the positivity of the denominators and the quantization cuts of the resulting affine ratios give at most
\((1+t H_2+t H_2m_2 2^{p_2})^{2R(m_2+1)}\) possible sign patterns, including equalities. For \(R=0\) there is just one pattern. Order and pad the patterns. Guess one index into this list. For each supplied collection of flag lists this procedure gives a total vector of signs, using fixed defaults for invalid guesses. The same face index can give different predictions on different lists. This will cause no problem.

For an absolute constant \(C\), all the guess lengths together are at most
\[
        C\big((tK/u+R+uR)\ell+(1+R)(m_2+1)L\big).                 \tag{3}
\]
Use fixed-capacity lists with dummy slots. This estimate follows from \(t\le N\), including the bound on the number of cuts. It charges only the pivot and heavy identities and the positions of the pivot errors, never the numerical values. The heavy and pivot records will be charged in the next step.

## 4. A signed expansion whose size is controlled even for wrong guesses

Fix a constant odd number \(b\) of independent tapes and guesses. A single candidate answer is the coordinatewise majority for that tuple. Let \(f_I\) denote its parity in signs on a set \(I\subseteq[t]\), given all the target, heavy and pivot records and a list of flagged senders with their records for each retained (tape, head, target) triple. For omitted rows the defaults above apply. The choices and face labels are evaluated on the supplied lists. Index these list slots by \(a\), and let \(M_a\) denote the actual flagged set of that slot and \(h(a)\) its head. For every \(I\) form the **same truncation rule** on \(f_I\):
\[
 P_I=\sum_{\substack{S_a\subseteq M_a\\ |S_a|\le2k_{h(a)}\ \forall a}}
       \ \sum_{A_a\subseteq S_a\ \forall a}
              (-1)^{\sum_a(|S_a|-|A_a|)}
              f_I((A_a)_a).                                         \tag{4}
\]
For a row omitted at either stage take \(M_a=\varnothing\) in every corresponding slot. These omissions are determined from the target and named records, including the sets of sparse supports computed from the observed pivot spaces. Invalid descriptions use a total fixed default with all lists empty. Formula (4) requires no truth of the specified rank values on guessed data. The structural condition is used on the actual matrices only.

Three facts hold.

* If the correct guesses are used then (4) is the true majority parity on the retained targets, with the stated defaults elsewhere. Indeed subset inversion holds separately in all the slots.
* On **every** input and every guess,
\[
             |P_I|\le 2^{C b u\ell\sum_h r_h k_h}=:2^A.             \tag{5}
\]
First collapse by subset inversion every slot with \(|M_a|\le2k_{h(a)}\), keeping the other arguments fixed. In each remaining slot the sum of the absolute coefficients is at most \((1+2N)^{2k_{h(a)}}\). By (2), for tape and head \(h\) there are at most \(8ur_h\) such slots. The rank-drop argument gives the stronger \(2(2u-1)r_h\). When \(k_h=0\) the absolute factor is one even if there are flags. Multiplication gives (5).
* On the entire input space,
\[
                  \log_2\gamma_2(P_I)\le C' b(1+K)t J.             \tag{6}
\]
For the notation and first-layer estimate see [hybrid.md, Section 3](hybrid.md). Expand (4) before testing \(S_a\subseteq M_a\), using the indicator of this containment. For each tape the term needs at most \(t+tK/u+R+2Kt\) first-layer records. Membership for one flagged sender can be tested from the common records and its own record. Any supplied list \(A_a\) can likewise be evaluated using those records. There are at most \((1+2N)^{2bKt}\) terms after expansion, and \(J\ge\ell,\ R\le t\). The bound on the norm follows by the triangle inequality. No truncation, clipping or selection of a subfamily of **inputs** occurs here.

## 5. Squaring the prediction

Use the independent-block probability law \(\mu^{\otimes t}\), comparator signs \(\tau_i\), and \(d=\lfloor\sqrt{\lfloor n/4\rfloor}/20\rfloor\) from [hybrid.md, Section 4](hybrid.md). The block parameter \(\lfloor n/4\rfloor\) in that reference is unrelated to our column threshold \(u\). In each block \(\tau_i\) agrees with the desired sign except with probability less than \(0.01\). For any real function \(G\) of the two parties' inputs and any \(I\),
\[
         \left|\mathbb E\left[G\prod_{i\in I}\tau_i\right]\right|
                   \le \gamma_2(G)\,2^{-d|I|/2}.                   \tag{7}
\]
For signs \(z\in\{\pm1\}^t\) let \(z_I=\prod_{i\in I}z_i\) and define
\[
                 Q_z=2^{-t}\sum_{I\subseteq[t]} z_I\,\tau_I\,P_I .
\]
On a correct guess this equals one if the discrepancy sign vector between the candidate and \(\tau\) is \(z\), and zero otherwise. On other guesses it may have either sign. Crucially \(Q_z^2\ge0\) everywhere.

Assume \(d\ge256\) and the bound on the right in (6) is at most \(dt/256\). In the square expansion the terms with \(|I\triangle I'|<t/32\) have absolute expectation at most \(2^{2A}\) by (5). For each \(I\) there are at most \(2^{H(1/32)t}\) such \(I'\), with \(H\) binary entropy. For all other terms submultiplicativity of \(\gamma_2\) under entrywise product and (7) give at most \(2^{dt/128-dt/64}\). Hence
\[
           \mathbb E Q_z^2 \le
          2^{2A-(1-H(1/32))t}+2^{-dt/128}.                         \tag{8}
\]
This proof does not require \(P_I P_{I'}=P_{I\triangle I'}\). Using that identity on incorrect guesses could invalidate the estimate.

Take \(b\) so the unmodified majority has error at most \(0.01\) per target. Choose \(C_0\) so large and then \(C_1\) sufficiently large that the total length in (3) over all tapes is at most \(t/32\), \(2A\le t/32\), and \(3buR\le t/64\). These choices are possible by the formula for \(B\). At most \(3buR\) target signs can change after applying the correct descriptions, including any effects of different omitted sets on different tapes. The combined expected number of disagreements of the unmodified majority with \(\tau\) is at most \(0.02t\). Thus with probability at least \(1-0.02/(1/8-1/64)>0.8\) some tuple of correct guesses gives \(Q_z^2=1\) for some \(z\) of Hamming weight at most \(t/8\), where weight counts minus signs.

For each fixed tape tuple, sum (8) over the at most \(2^{t/32}\) descriptions and \(2^{H(1/8)t}\) such \(z\). This is exponentially small in \(t\), since \(H(1/32)+H(1/8)<0.75\). The same bound holds after averaging the tapes. We have a contradiction for large enough absolute \(C_1\). Thus either \(d<256\) or \(C'b(1+K)J>d/256\). In each case \((1+K)^2J^2=\Omega(n)\), and (1) follows from \(n=\Theta(N/t)\) and \(t=O(B)\).

## 6. Sharper budgets for different heads

The [audit](../AB/PivotAudit/REPORT.md) gives the following optimization. In (1) one may replace \(B\) by
\[
 B_*=(1+R)(m_2+1)L+\ell^2 S^2+\ell\sum_{k_h>0}r_h(k_h+1),
 \qquad S=\sum_{k_h>0}\sqrt{r_h k_h(k_h+1)} .
\]
For \(k_h=0\), name only an observed column basis and use its span, with no omissions or corrections. On a wrong guess a vector outside this span can simply be replaced by zero. For \(k_h>0\) and \(r_h>0\), use
\[
 u_h=\left\lceil 2C_0\ell S\sqrt{k_h/(r_h(k_h+1))}\right\rceil .
\]
For \(k_h>0,\ r_h=0\) use \(u_h=\lceil2C_0(1+K)\ell\rceil\). Over the heads with \(k_h>0\), the heavy descriptions have \(\ell\sum k_h/u_h\le 1/C_0\) bits per target before constant factors. The pivot errors, omitted rows and log of (5) are controlled by
\[
  \ell\sum_{k_h>0} u_h r_h(k_h+1)
      \le 2C_0\ell^2 S^2+\ell\sum_{k_h>0}r_h(k_h+1).
\]
Thus all three inequalities used to choose constants in Section 5 still hold. The same norm estimate follows with \(t\sum k_h/u_h\) heavy records. Cauchy–Schwarz gives \(S^2\le K\sum_{k_h>0}r_h(k_h+1)\).

For bounded \(H_2\) this yields
\[
 W=\widetilde\Omega\!\left(\min\{(N/(r(k+1)^2))^{1/3},
                                  (N/(r(k+1)^4))^{1/2}\}\right).
\]
With no edits, arbitrary \(H_2\) gives exponent \(1/3\) here and [actual.md](actual.md) gives the stronger square-root exponent.

## 7. Scope

The earlier [rank descent](rigidity.md) loses a factor per possible rank drop, and requires exact success beyond rank one. Here the only use of the true subspace on incorrect guesses is the deterministic bound (2). This avoids any iteration in the rank. All arguments allow signed or masked pairwise weights if every actual denominator stays strictly positive. The model still requires a sparse fit of the second-layer **weights**. It suffices that the fit hold simultaneously for every input on a common set of tapes of probability at least \(9/10\). Condition on this set before taking independent repetitions. Error per target is at most \(10/27<1/2\). A different good set for each input would leave (5) uncontrolled on failing tapes. No hypothesis that bounds logit rank alone, or that limits the number of bits in the stored words alone, supplies that fit. The theorem gives no lower bound on a completely unrestricted dense second layer.
