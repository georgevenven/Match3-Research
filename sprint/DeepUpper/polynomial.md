# Deterministic partner tests with an \(O(N\log N)\)-bit internal grid

> **Reading note.** See the [polynomial audit](../AB/PolyAudit/REPORT.md) for the constant-degree and self-copy requirements. [Correction register](../../docs/corrections.md)

**Theorem.** For each \(N\ge3,\ M=N^4\), there is a deterministic position-free, six-layer Boolean Match3 network on exactly \(N\) physical rows. It works simultaneously at every output, for any multiplicities. There is one version for reuse and another for three distinct indices. It uses [PosFree.fixed](../../work/PosFree.lean) with the three floors of [FullHead.head](../../work/FullHead.lean). The parameters are
\[
      \log_2 S=O(N\log N),\qquad m,H=O(\log N),\qquad
      |\mathcal A|=N^{O(1)}.
\]
Here \(S=2^{192L}\) is the tick scale, \(L\) a positive integer, and \(\mathcal A\) covers the whole [TraceWords.Fits](../../work/TraceWords.lean) trace of the chosen model over all inputs. Each score is nonpositive. The largest genuine word length is \(O(N\log N)\) bits, giving \(O(N\log^3 N)\) total cost if that length is charged. Alphabet **indices** alone would cost \(O(\log^3 N)\) in total. This distinction is essential. The theorem does not give a sub-square-root algorithm in the short-word model.

The construction avoids the false-positive issue in the [hash version](hashes.md). It uses one coefficient of a polynomial per distinct symbol and computes membership of a proposed partner by a field zero test. There is no enumeration of the \(N^2\) pairs in the local maps. Each sender's product floor implements one zero test before summation. We first describe the scalar operations and then give their assignment to rows.

## 1. Arithmetic convention and two simple operations

Write \(U\) for the support, \(c_y\) for a multiplicity and \(d=|U|\). Fix a prime \(p\) between \(4M\) and \(8M\), available by Bertrand's postulate. Use
\[
        G=2^{40}N^{12}p^8,\qquad T=2^{96L}\ge G^{80N},\qquad S=T^2,
\]
taking the least such \(L\). In all formulas with ideal features \(q,k\) in \([0,1]\), take the actual features \(\hat q,\hat k\) rounded down on \(1/T\). The resulting score \(-\hat q\hat k\) is on the \(1/S\) grid. Matrix entries and local maps can use precomputed quantities. All other feature and score operands below are integers of polynomial size or explicit \(1/S\)-grid values.

**Equality lookup.** For integer addresses \(a_i,b_j\) use score \(-(1+\log_2 S)(a_i-b_j)^2\). This dot product has dimension three. The exponential floor is exactly \(S\) ticks at a match and zero elsewhere. If \(c>0\) rows match they receive \(\lfloor S/c\rfloor\) weight ticks each. An integer-valued coordinate on this set is returned with error at most \(N\max|v|/S\) from its exact mean. An empty match gives zero, by the total division in Lean. Thus integers shared by all matching rows are recovered by nearest integer. In particular a self-equality head transmits the row's short state through the block, since rows of an equal label have equal state. We always include this head when the next row map uses that state.

For an exact physical count put the constant value \((N!-1)/S\) on an equality head. If \(c>0\) the returned ticks are \(N!-c\), since
\[
 \frac{\lfloor S/c\rfloor(N!-1)}S
       =\frac{N!}c-\frac1c-\left\{\frac Sc\right\}\frac{N!-1}S .
\]
For \(c=1\) this is \(N!-1\). For \(c\ge2\) the two subtracted terms sum to a number strictly between zero and one, because \(S>2N!\). These codes are nonzero even for \(c=N\). A code of zero signals absence.

**Optional nonzero denominators.** For any possibly absent single-label lookup \(z(t)\) in the repeated-witness tests, put \(z(t)=t\) for an invalid candidate. Use score
\(-(1+\log_2 S)(y-t)^2(y-z(t))^2\). Its five key monomials and five query coefficients are polynomial-range integers. The count is now that of the union of the receiver and candidate labels. Subtract \(c_t\) for distinct valid candidates, and handle invalid or identical candidates locally. This variant from the [independent review](../AB/PolyAudit/REPORT.md) ensures a positive denominator in every active head. All unused heads can have scores and values zero.

## 2. A packed sum primitive with \(N\) possible receivers

Suppose a row holds a state \(s_y\) taken from a public set of polynomial size. Each physical receiver requests one integer \(i\) in \([0,N)\). For any public table \(F(j,s)\in\{0,1\}\), a single head with three value slots, together with the self-copy, recovers
\[
                     a_i=\sum_y c_y F(i,s_y).
\]
It is essential that the receiver itself is among the senders. The number of possible *requests* bounds the precision, and the number of possible *sender states* controls the alphabet.

Set \(X=G^{-1}\). Use the ideal query \(q_i=X^{4N+i}\) and key \(k_y=\sum_{j=0}^{N-1} F(j,s_y)X^{N-j}\). For a fixed request put \(u_y=q_i k_y\) and \(\pi_y=e^{-u_y}/\sum_zc_z e^{-u_z}\). Every depth in \(u_y\) lies between \(4N+1\) and \(6N-1\). In the linear part of \(C\pi_y,\ C=NG^{5N}\), the coefficient at power \(G^0\) is
\[
                   \frac{a_i}N-F(i,s_y).
\]
Indeed the linear expansion of \(\pi_y\) is \(1/N+(\sum c_z u_z-Nu_y)/N^2\). The positive powers of \(G\) are integers because \(N\mid G\), and their sum weighted by \(c_y\) is \(C\). Use the constant values \((C+h)/S\) for \(h=0,1,2\) in three distinct slots, writing \(Y_h\) for their returned ticks. With the actual exponential and normalized-weight floors, the argument of the product floor in slot \(h\) is
\[
                I_y+\frac{a_i+h}N-F(i,s_y)+e_{y,h},
             \qquad I_y\in\mathbb Z,\quad |e_{y,h}|<1/(4N),           \tag{1}
\]
where \(\sum c_y I_y=C\). Error estimates are given in Section 6.

For at least two of \(h=0,1,2\), \(a_i+h\) is nonzero modulo \(N\). On these slots
\[
                  Y_h-C=N\left\lfloor\frac{a_i+h}N\right\rfloor-a_i .
\]
Thus the majority of \((C-Y_h)\bmod N\) gives \(a_i\bmod N\), even if the third slot sits exactly on a boundary. If this residue is zero the answer is either 0 or \(N\), decided by the receiver's own bit \(F(i,s_t)\) using its copied state. This also works when all input symbols coincide.

**Exact sums over distinct labels.** A nonnegative integer table \(f(i,s_y)\le N^{O(1)}\) can now be summed over \(y\in U\), with the result available to the requesting receiver. Put
\[
               g(i,s_y)=\left\lfloor (N+1) f(i,s_y)/c_y\right\rfloor .
\]
Apply the bit primitive in parallel to each binary digit of \(g\). The row map learns \(\sum c_y g(i,s_y)\) exactly. Its deficit from \((N+1)\sum f(i,s_y)\) is at most \(\sum(c_y-1)<N+1\). Divide by \(N+1\) and take the ceiling. This costs \(O(\log N)\) heads, each with one rank-one score and three slots. The query feature may be shared. For any fixed bit position the sender feature is computed from the local state alone. No data-dependent address outside \([0,N)\) enters the packed table.

## 3. Computing a characteristic polynomial with one coefficient per label

Label the support \(y_0<\cdots<y_{d-1}\) by its sorted **distinct** ranks, computed in Section 5. In \(\mathbb F_p\) let
\[
             P(Z)=\prod_{y\in U}(Z-y)=\sum_{j=0}^d a_j Z^j .
\]
Use the \(d\) evaluation points \(r_i=M+i\) for \(0\le i<d\). They are distinct and outside the alphabet. Every \(r_i-y\) is nonzero. Fix a generator of the multiplicative group of the prime field and a table of its discrete logarithms. Each rank \(i\) requests the exact sum of \(\log_g(r_i-y)\) over **distinct** labels using Section 2, with exponents represented as integers in \([0,p-2]\). Reducing modulo \(p-1\) and applying the inverse table gives \(P(r_i)\). Each row holds its own rank and one field element.

Since \(a_d=1\), interpolate the polynomial \(P(Z)-Z^d\) of degree less than \(d\). Its coefficients are linear combinations of the values \(P(r_i)-r_i^d\), with known coefficients depending only on \(i,j,d,N\). In a second application of Section 2, each rank \(j<d\) requests the sum of the canonical nonnegative representatives of these field products. Reducing locally modulo \(p\) gives \(a_j\). The tables are fixed for all \(d\le N\), using the actual \(d\) as an input to the local map. One never stores the whole polynomial at a single row.

## 4. A single product floor for a partner query

We show how to sum the physical multiplicities of the successful probes in any one of a bounded number of groups. Fix a wrap \(w=0,1,2\), put \(s=wM-t\) for receiver \(t\), and divide **the distinct labels** into three nonempty groups. The first group consists of probes \(y\), the second of one different companion for each probe, and the remaining group of coefficient holders. Each label plays exactly one role. Groups and information placement are specified in Section 5.

Over \(\mathbb F_p\) define
\[
   E_a(X)=\sum_{i=0}^d a^i X^i/i!,\qquad Q_t(X)=E_{s/2}(X).
\]
The divisions are legitimate since \(p> d,\ p>2\). To each probe \(y\) assign \(g_y(X)=E_{-y}(X)/c_y\), and to its companion \(z\) assign \(g_z(X)=-E_{-y}(X)/c_z\). Other \(g\)'s are zero. Distribute \(j=0,\ldots,d\) among the coefficient holders. At such a holder \(z\) use
\[
          h_z(X)=\frac1{c_z}\sum_{j\text{ assigned to }z} j!a_j X^{d-j},
\]
and use zero \(h\)'s elsewhere. Arithmetic here is in the prime field. We then have
\[
 \sum_z c_z g_z=0,\qquad \sum_z c_z h_z=\sum_{j=0}^d j!a_j X^{d-j},
 \qquad Q_t^2 E_{-y}=E_{s-y}\pmod {X^{d+1}} .
\]
The last identity follows by the binomial theorem. Consequently
\[
 r_y=[X^d]\,Q_t^2
       \left(g_y\sum_z c_z h_z+h_y\sum_z c_z g_z\right)
   =
 \begin{cases}
      P(s-y)/c_y&y\text{ is a probe},\\
      -P(s-u)/c_y&y\text{ is the companion of }u,\\
      0&y\text{ holds coefficients}.
 \end{cases}                                                       \tag{2}
\]
In particular \(\sum_y c_y r_y=0\) in the field. The pairing eliminates the contribution with roles transposed.

**A single real score product.** In the next display all polynomial coefficients are lifted to integers in \([0,p-1]\) before evaluating at \(X=1/G\). Write \(b_y^+=1\) on coefficient holders and zero otherwise, and \(b_y^-=1\) on coefficient holders and probes and zero on companions. Take
\[
 q_t=X^{12N}Q_t(X),\quad
 k_y=X^{12N}g_y(X)+X^{18N}h_y(X)+b_y^+X^{24N}+b_y^-X^{27N}.
\]
As before \(u_y=q_t k_y\). Put \(F_j=\sum_z c_z u_z^j\). The quadratic expansion of \(2N^3\pi_y\) is
\[
      P_y=2N^2-2N^2u_y+2NF_1+
            N^2u_y^2-2Nu_yF_1+2F_1^2-NF_2 .
\]
The \(g,h,+,-\) depths of \(u_y\) lie, respectively, in \([24N,26N]\), \([30N,32N]\), \([36N,37N]\), \([39N,40N]\). Hence at \(D=54N+d\) only the \(g,h\) mixed products contribute. At this depth \([X^D]u_y^2=0\) for every \(y\) because its two roles are disjoint. The same holds for \(F_2\). By (2) the coefficient of \(u_y F_1\) is \(r_y\) modulo \(p\), and the coefficient of \(F_1^2\) is zero modulo \(p\). Thus the **integer** coefficient \(v_y=[X^D]P_y\) satisfies
\[
                   v_y\equiv-2N r_y\pmod p,\qquad \sum_y c_y v_y=0 .
\]
At depths \(D_+=36N,D_-=39N\) only the indicated flags contribute, since \(Q_t(0)=1\). Their coefficients are \(2N(m_\pm-Nb_y^\pm)\), where \(m_\pm=\sum_y c_y b_y^\pm\). Both \(m_\pm\) lie strictly between zero and \(N\).

**Two slots avoid any zero-margin convention.** Use the following constant-value projections on this head:
\[
 C_\pm=2N^3\left(G^D/p+G^{D_\pm}/(8pN^2)\right),
 \qquad V_\pm=C_\pm/S .
\]
Write \(Y_\pm\) for the ticks returned. Each argument of the product floor is
\[
      I_y^\pm + v_y/p + \frac{m_\pm-Nb_y^\pm}{4pN} + e_y^\pm ,
       \qquad I_y^\pm\in\mathbb Z,\quad
           \sum_y c_y I_y^\pm=C_\pm,\qquad |e_y^\pm|<1/(8pN).       \tag{3}
\]
Indeed take the strictly positive powers of \(G\) in
\((G^D/p+G^{D_\pm}/(8pN^2))P_y\) for \(I_y^\pm\). Divisibility of \(G\) gives integrality and \(\sum c_yP_y=2N^3\) as a polynomial gives their sum. Section 6 handles all remaining terms.

If \(p\nmid v_y\), the two residual floors after removing \(I_y^\pm\) are both \(\lfloor v_y/p\rfloor\). If \(p\mid v_y\), the residual floor is \(v_y/p\) when \(b_y^\pm=0\) and \(v_y/p-1\) when \(b_y^\pm=1\). Thus, exactly,
\[
            (Y_+-C_+)-(Y_--C_-)
              =\sum_{y\text{ probe}} c_y [P(wM-t-y)=0].              \tag{4}
\]
This is the desired count. Since \(p>4M\), the field test means there is a **label in the support**, possibly equal to \(t\) or \(y\), equal as an ordinary integer to \(wM-t-y\). Each \(y\) contributes for at most one wrap: its partner is in \([0,M)\). No per-pair information is exposed to the local decoder.

## 5. Compiling the six layers

1. **Counts and same-label cases.** Use the equality probes of [hashes.md, Section 5](hashes.md) to recover the receiver \(t\), \(c_t\), and the multiplicity of each candidate \(z=-2t\bmod M\) and \(2y=-t\bmod M\), testing the three integer wraps. Test the bit \(B_t\) for validity of a repeated-label witness under the desired index rule. Also compute
   \[
      L_t=\sum_{\substack{y\in U:\ z=-t-y\bmod M\in U\\|\{t,y,z\}|<3}}c_y.
   \]
   This sum only involves the possible \(y=t\), \(y=-2t\bmod M\), and solutions \(y\) of \(2y=-t\bmod M\). The first requires that \(-2t\) be present, the second pairs with \(t\), and the last pair with themselves. Deduplicate these candidates before adding their counts.

   Compute the population of every binary prefix of \(t\) with a prefix-equality count head. For this, the embedding supplies the prefix and its square for each depth, in addition to \(t,t^2,1\). There are \(O(\log N)\) heads and coordinates. The root population is \(N\).
2. **Distinct rank.** At each nonterminal binary prefix of \(t\), use its equality head to return two means, with integer values \(\lfloor (N+1)/c_y\rfloor\) and this value times the indicator that the next bit of \(y\) is zero. The receiver knows the physical population of this prefix from the preceding layer. Multiply each mean by that population and take nearest integer. The floor error is below \(1/2\) by \(S>4N^2(N+1)\). The ceiling trick in Section 2 gives exactly the distinct counts of the prefix and its zero child. The root supplies \(d\). Add the zero-child counts wherever the receiver's next bit is one to recover its sorted distinct rank. Copy the needed ancestor counts, probes and receiver state through a self head. The prefix heads read only sender prefix features and the next-bit values prepared by the preceding row map.
3. **Evaluations.** Apply the first exact sum in Section 3, using rank as request, and copy the short label state. The preceding row map prepares the scalar query and all bit keys from the rank, label and multiplicity. Include \(d\) in the state.
4. **Coefficients.** Apply the second exact sum in Section 3. All requests, data keys and copies are prepared by the third row map. The layer-four self head must copy \(P(r_i)\) along with rank, multiplicity, \(d\), label and repeated-witness information. In particular, the zero-versus-full decision in Section 2 uses the sender’s own interpolation summand. The tuple \((d,i,c_y,P(r_i))\) suffices at a sender to form its keys for every coefficient request.
5. **Placement.** For \(d\ge3\), partition the \(d\) ranks into successive groups of size \(a=\lfloor d/3\rfloor\) and one possible shorter group. There are at most five groups. In each phase its group is the probe set. For a group of size \(b\le a\) starting at rank \(j\), use ranks \(j+b,\ldots,j+2b-1\) cyclically modulo \(d\) as the companions in the same order. The remaining \(d-2b\) labels hold coefficients. Assign the \(d+1\) coefficients cyclically across these holders in increasing rank order. No holder gets more than four. The coefficient \(a_d=1\) is public. Every unused lookup requests rank zero, which is always present, and ignores the returned word. With a constant number of parallel equality heads keyed by rank, each companion fetches the probe label and each holder the coefficients it needs. Every source copy agrees. Copy the receiver's short state too. All request and transmission features are calculated by the fourth row map from \(d\), rank and its locally known scalars. Each phase uses separate slots.
6. **Partner queries.** For the at most fifteen phase and wrap pairs in parallel, execute (4). The fifth row map makes each required query and key from the few fetched words, \(d\), the role, the receiver's label and multiplicity. The two value ticks \(C_\pm\) depend on \(d\) through \(D=54N+d\). The fifth row map stores \(C_+/S,C_-/S\) in two feature coordinates on **every** row. The fixed value matrices of the sixth layer project these two coordinates into their dedicated output slots. Thus no matrix is selected as a function of the input. Include a self head for \(B_t,L_t\). Let \(A_t\) be the sum of (4) over phases and wraps. Output \(B_t\) OR \([A_t>L_t]\). For \(d\le2\) use only \(B_t\), since no triple can have three distinct labels. Unused heads or phases get zero projections. To deactivate phases depending on \(d\) one can set scores to zero by zero features and ignore the resulting constant-value slots. For \(d\le2\) keep \(d\) in the copied state so that the decoder can do this.

All phases at the same depth are simultaneous. The block size can be padded to the maximum \(H,m\) used. Queries and keys are integer equality features or individual projections of precomputed scalar features. Head outputs use disjoint coordinate slots before summation. The self heads copy only polynomial-size integers and do not have to copy long fractional digits through a mean. Ancestor arrays are retained only where used and each array coordinate has polynomially many possibilities. After the second block each row's data for forming **any single** long feature is a tuple of constantly many polynomial-range integers. The uncharged local map is a fixed function of its row, with no access to the input list, the row number or the hidden exponentials.

## 6. Error estimates and trace

For either expansion, with \(u_*=\max u_y<1/8\), substitute a complex variable \(z\) multiplying all \(u_y\). On \(|z|=1/(2u_*)\), the denominator has modulus at least \(N(2-e^{1/2})\). The series for \(2N^3\pi_y\) is bounded there by \(10N^2\), hence the error after degree \(j=1,2\) at \(z=1\) is at most \(10N^2 (2u_*)^{j+1}/(1-2u_*)\). If \(u_*=0\) the expansions are exact. The change from ideal \(\pi_y\) to actual normalized weight divided by \(S\) is at most \(20/T\): truncating the two features changes an exponential by at most \(2/T\), all the unnormalized entries are above \(1/2\), and each floor changes its input by less than \(1/S\) in real units.

For (1) use \(u_*\le NG^{-4N}\). The negative powers of \(G\) in \(C\) times the linear expansion have combined absolute size at most \(2N/G\). The tail costs at most \(40G^{5N} u_*^2\). The shift \(h\le2\) costs at most \(8u_*/N\) relative to its uniform term \(h/N\). Truncation and the two initial floors cost at most \(20(C+2)/T\). These four estimates sum to less than \(1/(4N)\) for the chosen \(G,T\).

For (3) set \(U_0=8N^2p^2\). The coefficient norm of \(u_y\) is at most \(U_0\), and \(u_*\le U_0G^{-24N}\). The quadratic polynomial \(P_y\) has coefficient norm at most \(14N^2(1+U_0)^2\). Thus the negative powers after multiplication contribute at most \(28N^2(1+U_0)^2/G\). The tail costs at most \(300N^2 G^{55N}u_*^3\), and truncation and the two initial floors cost at most \(80N^3G^{55N}/T\). Their sum is less than \(1/(8pN)\).

In the packed sum head each returned tick differs from \(C\) by at most \(N+2\), and in the final partner head each returned tick differs from its own \(C_\pm\) by at most \(N\). The normalized weight floors lose at most one tick per sender and the product floors lose less than one tick per sender. Sum those errors, use integrality of the returned ticks and use \(C_\pm N/S<1\). For inactive phases the same bound holds. Equality means have at most polynomially many possible outputs here: for the integer-valued probes they are an integer numerator of polynomial size times \(\lfloor S/c\rfloor/S\) for some \(c\le N\). Count probes have the explicit codes from Section 1. The copy and query features, scores, heads, disjoint sums and embeddings therefore all lie in a common alphabet of \(N^{O(1)}\) numbers for the fixed model. This is an alphabet-cardinality statement. The internal fractional bit count in the theorem remains necessary for this implementation.

The proof uses bounded support polynomial **degree** and a large radix. The latter feature is what prevents the argument from reaching logarithmic arithmetic precision. Post-normalization rounding of the mean alone would erase both packed operations.

