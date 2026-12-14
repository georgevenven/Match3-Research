# A lower bound under ordinary row rigidity, with no local mask

Here the exceptional entries of the second layer can be chosen by an omniscient observer **after** seeing the entire input. There is no assumption that either attention layer can identify them. This goes beyond the recognizability hypothesis in [the hybrid argument](hybrid.md) for fixed rank. The cost is a loss per possible drop of rank, and the higher-rank theorem requires exact success.

## 1. Result

Use the two-layer model of [hybrid.md](hybrid.md) with arbitrary embeddings and first layer, a freely chosen Boolean decoder at each row, sender-only values in the second layer, and exact second-layer means followed by monotone external rounding. Use either index convention for Boolean Match3 modulo \(N^4\). Put
\[
 J=H_1(m_1+1)(p_1+\lceil\log_2(2N)\rceil),\quad
 L=p_2+\lceil\log_2(2NH_2m_2)\rceil.
\]
For a given input, stack the positive **unnormalized** second-layer weights of the target rows in all heads as a matrix \(W\) with one row per (receiver, head) and \(N\) columns. A separate positive scaling of any row does not change the rank hypothesis. The condition \(\mathcal R(r,k)\) is that changing at most \(k\) entries in **each row** in an arbitrary way can reduce the rank to at most \(r\). No constraints are put on signs, sizes or computability of the replacements. It suffices that this hold on the public targets of the independent-block family of [actual.md](actual.md) for the parameter \(T\) chosen below. It holds in particular if the full weight matrix stacked over all receivers admits such a change on each input.

Fix \(r\ge1\), and set
\[
 U=1+H_2 k,\quad
 B=(1+k+H_2(m_2+1))L .
\]
For deterministic exact solvers satisfying \(\mathcal R(r,k)\),
\[
 \boxed{\quad J^2 U^2 \,B\,\big(U\log_2(2N)\big)^{r-1}
                            =\Omega_r(N).\quad}                     \tag{1}
\]
Zero-error on each input works by fixing a tape on the finite domain if the structure holds almost surely. At \(p_i=O(\log N)\), \(k=N^{o(1)}\), this gives \(W_{\rm cost}\ge N^{1/(r+4)-o(1)}\) for \(W_{\rm cost}=H_1m_1p_1+H_2m_2p_2\). If \(H_2\) is bounded, this gives \(N^{1/3-o(1)}\) at every fixed \(r\). Separate rank caps for a fixed number of heads are allowed by summing them. The rank here concerns **weights**, not logits.

For \(r=1\) the same conclusion holds with **randomized marginal success \(2/3\)**. In fact each head can have its own unrelated rank-one approximation. In this case one may drop \(k\) from \(B\). The only assumptions on the sparse discrepancies are their number and the existence of the rank-one fit. The proof does not charge score spread or a numerical gap.

## 2. The positive rank-one case

Pick one public reference target row in each head. Against this row take the ratios of any other row's weights on the first \(4k+1\) senders. The case \(4k+1>N\) already satisfies the lower bound. All but at most \(2k\) ratios are the same, by the rank-one fit and positivity at unchanged locations. This majority value therefore gives an exact baseline for every other sender except for at most \(2k\) of them. The support test compares the actual weight with that multiple of the reference weight. It needs just the target records, the \(4k+1\) fixed sender records, and the candidate sender record. No replacement values or mask need be disclosed.

In the proof of [hybrid.md](hybrid.md), add these fixed records to the information given to the predictor. They add \(O(kJ)\) to (4) there, which is absorbed by \(O(UtJ)\). The unknowns in the dense part are the sums of the reference weights and of the reference weights times each projected value, \(H_2(m_2+1)\) real numbers. The actual multi-head, multi-coordinate decisions are again among the faces of the affine cuts in those unknowns. The proof of (1) there now gives the claimed randomized conclusion.

## 3. A robust row test

Suppose \(\mathcal R(s,l)\) holds on the full stacked matrix of \(T\) targets. In this proof \(s\) is a positive integer and \(l\) is a nonnegative integer. For \(s>1\), call \(s\) rows **certified** if they have \(2(s+1)l+1\) pairwise column-disjoint, nonsingular \(s\)-by-\(s\) submatrices. The certificate names the rows and the columns of those submatrices. It can be checked from their first-layer records. No definition of the original sparse set is used.

**If the test passes**, write \(F\) for any rank-\(\le s\) fit and \(P\) for the list of certified rows. Some named minor avoids all the at most \(sl\) corruptions in the pivot rows. Consequently \(F_P\) has rank \(s\). Every \(F_i\) is a linear combination \(\alpha_i F_P\). Solve for the combination using the **observed** pivot and receiver entries on each named minor, and take the strictly most frequent vector. At most \((s+1)l\) minors can touch a discrepancy in any of these \(s+1\) rows, so the result is exactly \(\alpha_i\). Thus
\[
                         W_i=\alpha_i W_P+e_i,\qquad
                         |\operatorname{supp}e_i|\le(s+1)l .
\]
For any named certificate that passes, the membership and size of each correction are now determined by the pivot records, the receiver record and the candidate sender record. This works even if many other certificates pass. The claim uses \(\mathcal R(s,l)\) on the input being evaluated.

**If no disjoint-minor test passes**, the rank can be dropped at the cost of increasing the number of exceptions. Indeed if the fit already has lower rank we are done. Otherwise choose \(s\) independent rows of the fit. In those observed rows a maximal disjoint family has at most \(2(s+1)l\) minors. To make the observed rank drop it suffices to delete **one suitable set of columns**, for instance the union of the family. This union costs up to \(2s(s+1)l\) columns. This gives the replacement
\[
                       \mathcal R(s-1,(2s(s+1)+s+1)l).              \tag{2}
\]
After also deleting the at most \(sl\) discrepant pivot columns, the restricted fit has rank at most \(s-1\), since those pivot rows span the entire fit. Extend it back by zero columns, allowing the extra changes per row. This proves (2), which is all that is needed at fixed \(r\).

An optional sharper version uses the alternative test that the observed \(s\) rows still have rank \(s\) after **any** \(2(s+1)l\) column deletions. It is certified by a subfamily of at most \(s(2(s+1)l+1)\) columns. To see this, repeatedly extract a basis of the remaining column span, removing the extracted columns at each step, for \(2(s+1)l+1\) steps. Any hyperplane missing more than \(2(s+1)l\) original columns misses at least that many plus one extracted columns. At each step either there is still an outside column, in which case the basis includes one, or all have already been extracted. This certifies robustness. Decode by choosing the unique vector fitting all but \((s+1)l\) named columns, using uniqueness on the intersection of any two such fits. When this alternative test fails, at most \(2(s+1)l\) columns suffice to cause the rank drop. Removing also the discrepant columns and paying the original \(l\) gives \((3s+3)l\). For definiteness the rest of the proof uses the disjoint-minor version (2).

## 4. A prediction even outside the promise

Choose \(l_r=k\) and \(l_{s-1}=(2s(s+1)+s+1)l_s\). Thus \(l_s=O_r(k)\). Let \(E_s\) be the event that \(\mathcal R(s,l_s)\) fails on the full \(T H_2\)-by-\(N\) matrix. We have \(E_r=\varnothing\). At each stage evaluate only the first \(t_s\le T\) outputs, but allow guessed pivot rows among **all** \(T H_2\) rows.

Fix a description consisting of a pivot certificate and a face label. This costs \(O_r(B)\) bits. There are \(O_r(1+k)\) named rows and columns, and at most \(sH_2(m_2+1)\) dense real unknowns, namely the sums of each pivot weight multiplied by each value coordinate of each head, including the constant 1. Substitution gives exactly the affine cuts of the hybrid proof. Define the predictor as follows. On invalid certificates choose a fixed sign vector. Otherwise decode the row combinations by the prescribed rule, using a fixed fallback if it fails. Define the corrections by subtraction. Their union over the \(t_s\) targets has size at most \(K_s=(s+1)l_s H_2t_s\) off \(E_s\). The face label, interpreted as in [hybrid.md](hybrid.md), gives a bounded prediction for any supplied list of corrections. At \(s=1\) use the reference rule of Section 2, with \(l_1\) replacing \(k\).

For any subset of the \(t_s\) outputs let \(P_I\) be the **truncated subset expansion** (3) of [hybrid.md](hybrid.md) of the predicted parity, truncated at \(K_s\). This is a real function, possibly different for each parity. The following three facts are sufficient.
\[
 \begin{array}{ll}
  \text{off }E_s:&P_I\text{ is the actual parity of this predictor},\\
  \text{everywhere}:& \log_2\gamma_2(P_I)\le C_r U t_s J,\\
  \text{everywhere}:& |P_I|\le (1+2N)^{K_s}.
 \end{array}                                                        \tag{3}
\]
For the last two, expand first. Every term has magnitude at most one and reads just the \(t_s\) target records, the named records, and the indicated subset of outside records. Each predicate for membership of a sender is a deterministic function of those records on **all** inputs. If \(K_s>N\), truncate at \(N\). For invalid certificates use the default prediction in the expansion as well. Unlike a Boolean predictor defined by clipping a polynomial, this construction gives (3) in the absence of any control on the number of errors on the exceptional inputs.

## 5. Descending with exponentially small exceptional probability

Put \(t_1=\lceil C_r B\rceil\), and, for \(2\le s\le r\), put \(t_s=\lceil C'_r U\log_2(2N)\, t_{s-1}\rceil\), with large constants chosen below. Use \(T=t_r\) independent tasks each of length \(n=\lfloor(N-T)/(2T)\rfloor\). If \(T\) exceeds a sufficiently small fixed fraction of \(N\), the claimed lower bound already holds. Otherwise use the product input law of [hybrid.md, Section 4](hybrid.md) on these tasks. Write \(d=\lfloor\sqrt{\lfloor n/4\rfloor}/20\rfloor\). Assume for contradiction that \(d\ge256\) and \(C_r U J\le d/128\) for a constant covering (3). Otherwise (1) follows by \(n=\Theta(N/T)\) and \(T=O_r(B(U\log(2N))^{r-1})\).

Suppose \(\Pr(E_s)\le\delta\). For a fixed description, on \(E_s^c\) expand the event of predicting a prescribed error vector relative to \(\tau\) at the first \(t_s\) targets. Replace each parity by \(P_I\). Extending the expectation to the full product space costs at most \(\delta(1+2N)^{K_s}\) **after averaging** over the \(2^{t_s}\) terms. On the full product, (3) and the proof of (5) in [hybrid.md](hybrid.md) apply verbatim. The target blocks not in \(I\), including all the remaining \(T-t_s\), are simply fixed and averaged back. The low-order terms use \(E|P_I|\le 1+\delta(1+2N)^{K_s}\). Consequently the probability, off \(E_s\), that some description is within \(t_s/8\) of \(\tau\) is at most
\[
 2^{C''_r B}\left(2^{-t_s/5}
       +2^{H(1/8)t_s+1}\delta (1+2N)^{K_s}\right).                  \tag{4}
\]
The Hamming distance of the true answers to \(\tau\) exceeds \(t_s/8\) with probability at most \(2^{-c t_s}\), for an absolute \(c>0\), by independence of the blocks and their mismatch probability below \(0.01\).

At stage \(s>1\), on \(E_{s-1}\setminus E_s\) a passing certificate exists by (2), and one face description gives the true answers by deterministic exact correctness. At \(s=1\), off \(E_1\) the reference rule always works, so set \(E_0\) equal to the entire space. If \(4l_1+1>N\), the bound is already trivial. Thus at each stage
\[
 \Pr(E_{s-1})\le\delta+2^{-c t_s}+
    2^{C''_r B}\left(2^{-t_s/5}+2^{H(1/8)t_s+1}\delta(1+2N)^{K_s}\right).
\]
Choose \(c_0<\min(c,1/5)/4\). Take the multiplier of \(B\) in \(t_1\) large enough to absorb the list exponent and constant factors, and then the multiplier in the step from \(t_s\) to \(t_{s+1}\) large enough that
\[
 2^{-c_0 t_{s+1}}\,(1+2N)^{K_s}\,2^{H(1/8)t_s+1+C''_r B}
                                      \le 2^{-2c_0 t_s}.
\]
This is possible because \(K_s\le O_r(U t_s)\). Starting at \(\Pr(E_r)=0\), induction gives \(\Pr(E_{s-1})\le2^{-c_0 t_s}\) for every \(s\), contradicting \(\Pr(E_0)=1\). No conditioning of the spectral estimate on a rank event was used.

The induction uses exact correctness on every input to charge the probability of a high-rank event to the success of a predictor. Ordinary marginal success does not imply that charge. Low rank of logits also does not imply low rank of the positive weights, even with no exceptions.
