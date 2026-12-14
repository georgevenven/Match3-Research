# Shorter grids by testing several hash collisions inside a single product floor

This is a precision result for the internal-floor primitive. The width stays bounded independently of \(N\), and the alphabet seen by the network stays polynomial. The **fractional bit count** is still much larger than the logarithmic precision in the main problem.

**Theorem.** Take every \(N\ge3\), \(M=N^4\), exactly \(N\) input rows, any multiplicities, and either reuse or strict distinct-index Match3. There are position-free [fixed-grid networks](../../work/PosFree.lean) of two layers, with at most seven heads per layer and width at most 45, using
\[
  \begin{array}{ll}
  \log_2 S=N^{1+o(1)} &\text{with public randomness, joint success at least }1-N^{-3}
                                  \text{ on each input},\\
  \log_2 S=N^{2+o(1)} &\text{deterministically, correct on every input}.
  \end{array}                                                        \tag{1}
\]
Here \(S=2^{192L}\) with \(L\) a positive integer. All arithmetic is that of [FullHead.head](../../work/FullHead.lean). Scores are nonpositive. Each fixed network satisfies [TraceWords.Fits](../../work/TraceWords.lean) with a common alphabet of polynomial cardinality over all inputs. The dense part of the collision test is a single rank-one score head. For sufficiently large \(N\) width eight suffices. Local computation and the fixed lookup table have the nonuniform interpretation of the model.

The result improves the dependence on \(M\) of [the direct construction](windows.md). Using one small-modulus test *per head* and intersecting the final Boolean answers would lose the identity of the colliding pair. Here the hashes are combined for **each sender before the final floor**, with a separate threshold test inside each summand. A single coordinate aggregates the outcome. The other main issue is that repeating a false partner many times can swamp this test. The weighting below makes every distinct false partner cost at most a constant times its number of hash collisions.

## 1. A family of tests for distinct labels

Put \(\eta=10^{-5}\). A test indexed by \(\nu\) consists of a partition of the label universe into \(T_\nu,Y_\nu,Z_\nu\), hashes \(h_\nu(x)\in[0,p)\) and a receiver hash \(h'_\nu(x)\in[0,p)\), using integer residues. For a receiver \(t\) write \(K_\nu(t,y,z)=1\) if \(t\in T_\nu\), exactly one of \(y,z\) is in \(Y_\nu\) and the other is in \(Z_\nu\), and
\[
             h'_\nu(t)+h_\nu(y)+h_\nu(z)\equiv 0\pmod p.
\]
Otherwise it is zero. This is symmetric in \(y,z\), with all diagonal or receiver-reusing entries zero. Write \(K=\sum_\nu K_\nu\). We will have a positive integer \(R\) and the following two properties on the input support \(U\).

* For any true triple of distinct symbols, \(R/54\le K(t,y,z)\le (1+\eta)R\).
* For all \(t,y\in U\), \(\sum_{z\in U:\ t+y+z\not\equiv0\bmod M}K(t,y,z)\le\eta R\).

In the deterministic version these hold on every support of size at most \(N\) simultaneously. In the randomized version every fixed support has both properties jointly with probability at least \(1-N^{-3}\). We now give all choices and the proof. For the rest of the construction arbitrary tests satisfying these two properties suffice.

### Digit vectors and carries

Write \(x\) in \(d\) base-\(b\) digits \(v(x)\), least significant first, padding so \(b^d>2M\). We can use
\(b=2^{\lceil(\log_2 N)^{1/3}\rceil}\) and the smallest such \(d\). For \(w=0,1,2\) and carries \(a_0=a_d=0,\ a_i\in\{0,1,2\}\) make the integer vector
\[
           \theta_i=v(wM)_i+b a_{i+1}-a_i,\qquad 0\le i<d .
\]
Keep the set \(\Theta\) of distinct vectors. Then \(t+y+z=0\bmod M\) iff \(v(t)+v(y)+v(z)\in\Theta\), by ordinary addition and telescoping. The matching vector, when present, is unique. Put \(F=|\Theta|\le 3^d=N^{o(1)}\).

Use \(R\) independent tests per \(\theta\), each with a fresh independent three-color partition (uniform, independent across labels) and independent uniform \(\alpha\in\mathbb F_p^d\). Set
\[
 h_\nu(x)=\alpha\cdot v(x),\qquad h'_\nu(x)=\alpha\cdot(v(x)-\theta)
\]
in that field, taking canonical representatives. Use a prime \(p>10b\). Distinct integer differences from zero in this calculation remain nonzero modulo \(p\). In counting **false** collisions we may always ignore the colors.

For a true triple its unique matching vector supplies \(R\) independent opportunities with color probability \(2/27\). Other vectors can also collide accidentally. Bound the additional collisions by including, for each \(t,y\), **all** pairs \((\theta,z)\) for which
\(v(t)+v(y)+v(z)-\theta\ne0\) in the error estimate below. We obtain
\[
                  R/54 \le K(t,y,z)\le (1+\eta)R                     \tag{2}
\]
for true triples. The probability of fewer than \(R/54\) true color hits is at most \(\exp(-R/100)\) by the multiplicative Chernoff bound.

### Deterministic choice by fixing a good family

Choose a prime in \([100 NF/\eta,200 NF/\eta]\), increasing the interval if necessary to ensure \(p>10b\). For fixed \(t,y,z\), the number of hits at nonzero differences is a sum of independent Bernoulli variables with mean at most \(FR/p\le\eta R/(100N)\). Its probability of exceeding \(\eta R/N\) is at most \((e/100)^{\eta R/N}\) by the exponential moment bound. Take \(R=\lceil C\eta^{-1}N\log(2N)\rceil\) for a sufficiently large absolute \(C\). Union bound over all \(M^3\) triples and all true color lower tails. Fix a successful family once and for all. Summing over the at most \(N\) distinct \(z\)'s proves the two properties with (2). Both \(p\) and \(FR\) are \(N^{1+o(1)}\).

### Public randomness for each fixed input

A first-moment estimate per receiver and sender would give a constant error for each of \(N^2\) pairs. We need simultaneous control, including arithmetic progressions and highly structured supports.

Put \(a=\lceil(\ln(2N))^{1/3}\rceil,\ D=b^a,\ R=\lceil C\eta^{-1}D\ln(2N)\rceil\). Use a prime between \(P\) and \(2P\), where
\[
          P=\left\lceil 100\eta^{-1} NF(2N)^{30/a}\right\rceil .
\]
Here \(D,FR=N^{o(1)}\) and \(p=N^{1+o(1)}\). For a fixed \(t,y,\theta\) and one trial let \(X\) be the number of distinct \(z\in U\) whose difference vector is **nonzero** and orthogonal to \(\alpha\). Then \(E X\le N/p\). A set of more than \(b^a\) such vectors has rank at least \(a\) over \(\mathbb F_p\). Indeed a subspace of dimension at most \(a\) projects injectively to some at most \(a\) coordinates, and each coordinate here takes at most \(b\) values even after translation. If \(a>d\) the event is empty. Therefore
\[
                    \Pr[X>D]\le N^a p^{-a}\le (2N)^{-30}
\]
by the union bound over independent sets of size \(a\). Union over \(N^2 FR\) choices costs less than \(N^{-6}\) for sufficiently large \(N\).

For one fixed pair \(t,y\), sum \(X'=\min(X,D)\) over the \(FR\) independent trials. Its mean is at most \(FRN/p\le \eta R/100\). For \(0\le X'/D\le1\), the chord bound \(e^s\le1+(e-1)s\) gives
\[
              \Pr\left[\sum X'>\eta R\right]
                      \le\exp(-0.98\eta R/D).
\]
A union bound over the pairs and the true color events, with sufficiently large \(C\), gives (2) and both required properties. For the finite initial range of \(N\) the deterministic family suffices. The prime choices above use only Bertrand's postulate.

## 2. Repeated symbols and the centered statistic

Let \(c_x\) be the physical multiplicity, \(l=\lceil\log_2 N\rceil,\ B=2^l\). Define
\[
  w(y,z)=\sum_{j=0}^l 2^{l-j}[c_y\le2^j][c_z\le2^j].
\]
For present \(y,z\) it lies between \(B/(2\max(c_y,c_z))\) and \(2B/\max(c_y,c_z)\). Thus \(c_z w(y,z)\le2B\) and at least one of \(c_y w(y,z),c_z w(y,z)\) is at least \(B/2\). Define
\[
 d_y=\sum_{z\in U} c_z w(y,z)K(t,y,z),\quad D_t=\sum_y c_y d_y,
 \quad b_y=2D_t-2Nd_y,\quad A_t=\max_{y\in U}|b_y|.
\]
Then \(d_t=0,\ \sum_y c_y b_y=0\). The bounds on the tests imply
\[
 \begin{array}{ll}
 \text{no distinct-symbol triple at }t: & A_t\le4\eta NBR,\\
 \text{at least one such triple}: & NBR/108\le A_t\le 5NBR .
 \end{array}                                                         \tag{3}
\]
Indeed in the positive case some \(d_y\ge BR/108\), while each \(d_y\le 2B(1+2\eta)R\) by uniqueness of the partner value. The maximum distance from the weighted mean is at least half the range. The repeated-symbol part, unrelated to any accidental hash collision, is handled in Section 5.

## 3. Packing all tests into a rank-one score

Call each \((\nu,j)\) one index, so there are \(s=(l+1)FR\) indices. Assign distinct positive integer tags \(a_i\in[D_0,2D_0)\), \(D_0=s^{1+o(1)}\), satisfying
\[
             a_i+a_j+a_k=3a_h\quad\Longrightarrow\quad i=j=k=h .
\]
For completeness, take \(d_0=\max(3,\lceil\sqrt{\ln(2s)}\rceil)\). Among vectors in \([0,b_0-1]^{d_0}\) choose a common squared-norm class of size at least \(b_0^{d_0}/(1+d_0 b_0^2)\ge s\), possible with \(\log b_0=(\ln s+O(\ln d_0))/(d_0-2)+O(1)\). Write their base-\(3b_0\) encodings plus \(D_0=(3b_0)^{d_0}\). Equality of the four encoded numbers gives the vector identity digit by digit. Strict convexity of squared norm gives the claim.

Let \(Q=8p,\ A=100QD_0\), and choose a base \(G\) as specified below. Use these ideal features:
\[
 q_t=\sum_{i=(\nu,j)}[t\in T_\nu]\,
                 G^{-A-Qa_i-h'_\nu(t)},\quad
 k_y=\sum_{i=(\nu,j)}[c_y\le2^j]\left(
   [y\in Y_\nu]\,2^{l-j} G^{-A-Qa_i-2h_\nu(y)}
      +[y\in Z_\nu]G^{-A+3Qa_i-2h_\nu(y)}\right).
\]
Let \(u_y=q_t k_y\), and use score \(-u_y\) before accounting for feature rounding. Define the multiplier
\[
                              J=\sum_{w=0}^2 G^{4A+2wp}.
\]
In the expansion of \(u_yu_z\), terms at depth \(4A+2wp\) have zero tag sum, since the four hash offsets add to at most \(6(p-1)<Q\). Both key terms cannot be of type \(Y\), for the tag sum would be positive. Both cannot be of type \(Z\), since \(4D_0-6D_0<0\). In the mixed case the tag equation forces all four indices equal. The remaining hash equation is exactly the desired collision at wrap \(w\). Thus the sum of these three coefficients of \(u_yu_z\) is \(w(y,z)K(t,y,z)\) and vanishes at \(y=z\).

Write \(\pi_y=e^{-u_y}/\sum_zc_z e^{-u_z}\) and \(F_j=\sum_z c_z u_z^j\). As in [windows.md](windows.md), the degree-two Taylor part of \(2N^3\pi_y\) is
\[
 P_y=2N^2-2N^2 u_y+2NF_1+N^2 u_y^2-2Nu_y F_1+2F_1^2-NF_2 .
\]
Every linear depth lies between \(1.9A\) and \(2.1A\), so linear and constant terms cannot meet a chosen depth. The quadratic coefficient computation gives
\[
       [G^0]JP_y=2D_t-2Nd_y=b_y,\qquad
                    \sum_y c_yP_y=2N^3
\]
as Laurent polynomial identities. In particular the term at the selected depth is exact even though neither the network nor the decoder knows the set of colliding partners.

## 4. Actual finite arithmetic and the final test

Let
\[
 \lambda_i=\frac{(3/2)^i}{16N^2BR}\quad(0\le i\le21).
\]
For \(N\ge2048\) one may use just \(\lambda=256/(N^2 BR)\). Both signs will be used. Put \(U_1=s^2 B\). Choose, for instance,
\[
 G=2^{60}N^{10}BR(1+U_1)^4,\quad
 T=2^{96L}\ge G^{8A},\quad S=T^2
\]
using the least such \(L\). These choices ensure the denominators of the \(\lambda_i\) divide \(G\). Truncate \(q_t,k_y\) down to multiples of \(1/T\), calling them \(\hat q_t,\hat k_y\). For each sign \(\sigma\) and scale set \(C=2N^3\sigma\lambda J\), an integer, and use the constant value \((C+1)/S\). In actual ticks the output is
\[
 E_y=\lfloor S e^{-\hat q_t\hat k_y}\rfloor,\quad
 A_y=\left\lfloor S E_y/\sum_zc_z E_z\right\rfloor,\qquad
 Y=\sum_y c_y\left\lfloor A_y(C+1)/S\right\rfloor .
\]
Floors of negative numbers are toward negative infinity. We have
\[
 A_y(C+1)/S=I_y+1/N+\sigma\lambda b_y+\varepsilon_y,\quad
 I_y\in\mathbb Z,\quad \sum_y c_y I_y=C,\quad
                         |\varepsilon_y|<1/(200N).                  \tag{4}
\]
Here \(I_y\) consists of strictly positive powers of \(G\) in \(\sigma\lambda JP_y\), integral by divisibility. Their weighted sum follows from the polynomial identity. To see the error bound explicitly, the coefficient norm of \(u_y\) is at most \(U_1\), so \(\|P_y\|_1\le 14N^2(1+U_1)^2\). The negative powers therefore contribute at most \(42\cdot312(1+U_1)^2/G\). We have \(u_y\le U_1G^{-1.9A}=u_*\). By the power-series estimate in [windows.md](windows.md) the tail costs at most \(3\cdot312\cdot300G^{4A+4p}u_*^3\). The additional tick contributes error at most \(4u_*/N\) from the uniform mean. Finally \(q_t,k_y\in[0,1]\), so score truncation changes an exponential by at most \(2/T\). All exponentials are at least \(1/2\). The two floors and feature truncation change each normalized weight by at most \(20/T\). Multiply by \(|C+1|\le 2000NG^{4A+4p}\). These four bounds sum to less than \(1/(200N)\), since \(A\ge800p,\ T\ge G^{8A}\) and the displayed \(G\) dominates all coefficient bounds. The estimates hold without any success assumption on the hash family.

Decode a distinct-symbol hit iff some \(Y\ne C\). On a negative input (3) gives \(\lambda A_t\le1248\eta/N\) for every scale, hence all residuals in (4) after subtracting \(I_y\) lie in \((0,1)\). On a positive input choose the first scale with \(\lambda A_t>1.01/N\). It exists by (3). If this is the first scale of the 22, then \(\lambda A_t\le5/16\) even using \(N\ge1\). Otherwise it is at most \(1.515/N\). With the single large-\(N\) scale it is at most \(1280/N\). In all cases \(1.005/N+\lambda A_t<1\). Choosing the sign making an extremizer negative gives at least one negative floor after subtracting \(I_y\), with all others nonpositive. Thus \(Y<C\). On arbitrary inputs and tapes, even failed hash families, (4) and centering imply \(1-N\le Y-C\le1\).

## 5. A concrete first layer and all resource costs

The first layer gets the multiplicities needed by the key feature and resolves all witnesses having a repeated **label**. Use an equality head with the integer score \(-(\log_2 S+1)(t-y)^2\), and six more heads with the difference replaced by \(2t+y-wM\) or \(t+2y-wM\), for \(w=0,1,2\). Each score uses at most three coordinates by expanding the square, with embedding \((1,x,x^2,0,\ldots)\). The exponential floor is exactly \(S\) ticks for a hit and zero otherwise. Each probe has at most one possible symbol. An empty probe returns zero by Lean's totalized division. To return the count \(c\) of a nonempty probe use a constant value of \((N!-1)/S\). The returned ticks are
\[
         c\left\lfloor\lfloor S/c\rfloor (N!-1)/S\right\rfloor=N!-c.
\]
For \(c=1\) this is immediate. Otherwise the integer \(N!/c\) is reduced by \(1/c\) plus an error strictly less than \(N!/S<1/2\) before flooring. Here \(S>2N!\) follows already from \(p>N\) and \(A\ge800p\). Thus 0 and all the nonempty counts are separated for \(N\ge3\). Use the remaining slot of the self-equality head to return the label by value \(y\), taking nearest integer after normalization. The error is at most \(NM/S<1/2\). Each head writes to disjoint slots, for a total width of eight.

From these outputs the row map knows \(t,c_t\), and the multiplicities of all possible repeated-label witnesses. For reuse it suffices that a probe other than the self-copy is nonempty. For strict indices, a triple of value \(t\) alone needs \(3t\equiv0\) and \(c_t\ge3\). A pattern \(t,t,y\) with \(y\ne t\) needs \(c_t\ge2\) and \(c_y\ge1\), and \(t,y,y\) with \(y\ne t\) needs \(c_y\ge2\). Test only patterns obeying the sum condition. Let the resulting flag be \(\beta_t\).

The row map outputs \(1,t,t^2,\hat q_t,\hat k_t,\beta_t\), padded with zeros. The second layer uses the packed head of Section 4 and a separate equality-copy head returning \(\beta_t\) to the nearest integer. Zero heads fill the unused slots. The decoder takes the OR of that flag and the distinct-symbol test. Thus no local state is carried around the attention operation. The large-\(N\) version uses just two packed slots and one flag slot in the second layer.

Across all inputs, the first layer has polynomially many possible embeddings, scores, count and copy outputs. In the second layer there are only \(O(MN)\) possible input records for a fixed tape, hence only polynomially many projections and scores. The packed head outputs are in an interval of \(N+1\) ticks per coordinate around a known constant. This proves the stored-alphabet bound including sums across heads. All stored numbers are on the \(1/S\) grid, since the only product of small nonintegral features in a score multiplies two \(1/T\) values. All magnitudes are at most polynomial in \(N\). The bit length including integer parts is \(O(\log S)\). We charge \(O(\log S)\) even though the number of distinct stored values is polynomial.

Finally \(\log G=O(\log N)\) and \(\log_2 S=O(pD_0\log N)\). For the randomized family \(D_0=N^{o(1)}\), and for the deterministic family \(D_0=N^{1+o(1)}\). This gives (1). The randomized guarantee fixes the input before the hash family. The deterministic family uses a separate union bound before fixing the network.

The construction does not apply to an exact mean with just final rounding. Its constant-value head would return the same number on every input. Nor does splitting the long score into short words automatically give a distributed algorithm. The packed intermediate products and their floors are doing essential work.

