# When the last softmax has to use an intermediate scale

Consider exactly \(N\) rows, modulus \(N^4\), and all-target Boolean Match3. Let the first layer be arbitrary bidirectional attention under either word convention in [the sparse-layer proof](sparse_layers.md), with \(J=H(m+1)(p+\lceil\log_2(2N)\rceil)\). The last layer may use **all** the learned rows. In one head write \(w_i\) for the nonnegative weight before division, \(Z=\sum_i w_i>0\), \(W=\max_i w_i\), and
\[
                   R=Z/W=1/\max_i(w_i/Z).
\]
The weight and the source value can be any functions of the receiver and the source states, public indices and coins. Scale the values to \([-1,1]^m\) by known bounds. Suppose that after seeing its own state the receiver knows \(L\) successive dyadic intervals covering the maximum positive weight. A head may use its own intervals. For example, for positive integral ticks of at most \(p\) bits take \(L=p+1\). For real exponentials it suffices to bound the excess of the maximum score above the receiver's own score by \(A\), giving \(L=O(1+A)\). There is no bound needed in the other direction. Logarithmic precision alone need not bound the range of real logits by \(O(\log N)\).

**Decision assumption.** The last local decision is unchanged by perturbations of at most \(\eta\in(0,1]\) in each of the \(Hm\) ideal normalized mean coordinates. It may use any function of these coordinates and the receiver state. This includes applying the specified output rounding as part of the decision. Equivalently, one may use any fixed decoder on approximate means that returns the network's actual decision in these boxes. On the internal grid use the actual floored exponentials for \(w_i\). In scaled units with value bound one and tick \(1/S\), flooring probabilities and products changes each ideal coordinate by at most \(2N/S\). A stability assumption on the computed coordinates must allow this much extra error. The decision assumption is substantive even at logarithmic precision.

**Claim.** Choose \(s\ge1,\ b\le N,\ b\ge8192s\). Suppose on every input and tape each last-layer head at the target satisfies
\[
                       R\le s\quad\text{or}\quad R\ge b.       \tag{1}
\]
Which alternative holds can depend arbitrarily on that head and the full input. For every input require simultaneous correctness with probability at least \(2/3\). Put
\[
              Q=H\eta^{-2}Ls\sqrt{N/b}\,F(m),\qquad
              F(m)=\max\left(1,\frac{\log_2(2m)}{\log_2(2N)}\right).
\]
Then, up to powers of \(\log(2N)\),
\[
                   Q^3 J=\widetilde\Omega(N),\qquad
                   QJ=\widetilde\Omega(\sqrt N).               \tag{2}
\]
Both bounds use the distinct disjointness family. It suffices to impose the hypotheses on that family. One can assume \(H,p,L,\eta^{-1},F(m)\le N\) since otherwise both bounds hold already. The factor \(F(m)\) pays for simultaneous accuracy in all value coordinates. It is constant at polynomial width. If each head always has \(R\le s\), drop the factor \(\sqrt{N/b}\) with no restriction on \(s\). If every head always has \(R\ge b\), drop \(Ls\) outside logarithms when \(L\le N\).

For example, if \(H,\eta^{-1},L,F(m)\) are polylogarithmic, then for each fixed \(0<\theta<1/9\), a two-layer solver of cost at most \(\widetilde O(\sqrt N)\) must use an \(R\) strictly between \(N^{\theta}\) and \(N^{1-\theta}\) on some distinct input and some tape for sufficiently large \(N\). Indeed \(3(\theta+\theta/2)+1/2<1\). The range \(R\) counts the reciprocal of the largest probability. A diffuse background plus one large term is allowed. No truncation to the largest terms is assumed.

## A signed approximation to one draw

Fix the receiver. We construct coefficients \(\sigma_i\) with \(\sum_i|\sigma_i-w_i/Z|\le\epsilon\), for \(0<\epsilon<1/4\) and \(\epsilon^{-1}\) polynomial. Each coefficient is a signed sum of bounded functions of at most
\[
            d=O\big(Ls\sqrt{N/b}\log^2(2NL/\epsilon)\big)        \tag{3}
\]
sources. The logarithm of the sum of absolute term bounds is \(O(d\log(2N))\), counting all \(i\). Throughout, an expression of degree \(d\) in bounded pairwise functions with coefficient norm at most \((CN)^{O(d)}\) has this form by expansion. Coefficients depending on the receiver are allowed with uniform bounds. The construction estimates a communication measure. A network need not perform this expansion.

Write the upper ends as \(u_0>u_1>\cdots>u_{L-1}\) with tiers \((u_l/2,u_l]\). Put \(c_{li}=\min(1,w_i/u_l)\), \(T_l=\sum_i c_{li}\). The first occupied tier \(k\) has \(W\le u_k<2W\), whence \(R/2<T_k\le R\). For all \(l\le k\), \(c_l/T_l=w/Z\) and for \(l>0\) in this range \(T_l/2=T_{l-1}\).

Take a polynomial \(P\) bounded in \([0,1]\) on \([0,N]\), with \(P(0)=1\), satisfying
\[
 |1-P(T)|\le\delta \ (0\le T\le s),\qquad
 P(T)\le\delta \ (b/4\le T\le N).                              \tag{4}
\]
We will set \(\log(1/\delta)=O(Ls\log^2(2NL/\epsilon))\).

**Broad weights.** Use the vector
\[
 D=\frac{1-P(T_0)}{T_0}c_0
       +\sum_{l=1}^{L-1}\frac{P(T_l/2)-P(T_l)}{T_l}c_l .        \tag{5}
\]
These quotients are polynomials because their constant numerators vanish. The norm \(\|D\|_1\) is at most \(L\) on every input. For \(R\ge b\) the terms through \(k\) telescope to \((1-P(T_k))w/Z\). All remaining arguments of \(P\) are at least \(b/4\), since \(T_l\) is nondecreasing. Thus \(\|D-w/Z\|_1\le(L+1)\delta\). This part alone costs \(O(\sqrt{N/b}\log((L+1)/\epsilon))\) degrees.

**Concentrated weights.** Let \(n_l\) be the number in tier \(l\), \(a=\lceil2s\rceil\). Define
\[
 E_a(y)=\prod_{j=1}^a(1-y/j),\qquad
 I_l=(1-E_a(n_l))\prod_{v<l} E_a(n_v).
\]
All \(I_l\) before \(k\) vanish. When \(R\le s\), we have \(1\le n_k\le 2s\). Hence \(I_k=1\) and every later \(I_l=0\), even if lower tiers are arbitrarily full. At tier \(k\), \(1/2<T_k\le s\), so
\[
           S_l=\frac{1-(1-T_l/s)^r}{T_l}c_l,\qquad
           r=\lceil2s\ln(4/\epsilon)\rceil
\]
has \(\|S_k-w/Z\|_1\le\epsilon/4\). If all inputs are concentrated use just \(\sum_l I_l S_l\).

**Unknown alternative.** Combine the two expressions by
\[
                 \sigma=D+\sum_l I_l P(T_l)(S_l-D).             \tag{6}
\]
On concentrated inputs the error is at most \(\epsilon/4+(L+1)\delta\). On broad inputs only \(l\ge k\) can contribute. For these \(P(T_l)\le\delta\), while \(|I_l|\le 2(2N)^{aL}\) and \(\|S_l\|_1\le 2(2N)^r\). Choose
\(\delta=\epsilon/[16(L+1)^2(2N)^{aL+r}]\).
The total error is less than \(\epsilon\) in either case. For polynomially bounded \(\epsilon^{-1}\), the displayed choice has \(\log(1/\delta)=O((Ls+s\log(1/\epsilon))\log(2NL/\epsilon))\). This is the bound used in (3).

**The cutoff.** Write \(h=\lceil8\sqrt{N/b}\rceil\), \(x=T/N=\sin^2\theta\) with \(0\le\theta\le\pi/2\). Use the polynomial
\[
 F(x)=\frac{1-\mathcal T_h(1-2x)}{2h^2 x}
     =\left(\frac{\sin(h\theta)}{h\sin\theta}\right)^2 ,
\]
where \(\mathcal T_h\) is the Chebyshev polynomial, with the removable value \(F(0)=1\). The addition formula gives \(|\sin(h\theta)|\le h\sin\theta\). On \(T\le s\), \(h\theta\le18\sqrt{s/b}<1/4\), so \(F\ge(1-1/96)^2>15/16\). On \(T\ge b/4\), \(F\le 1/(h^2 x)\le1/16\). Take \(P(T)\) to be the probability of a strict majority in an odd number \(v\ge\log_2(1/\delta)\) of independent trials with success probability \(F(T/N)\). The probability of the wrong majority in either region is at most \(2^v(1/16)^{v/2}\le\delta\). The degree is \(O(\sqrt{N/b}\log(2/\delta))\) for the least such odd \(v\). For (5) alone only the upper-region bound and \(P(0)=1\) are needed.

The coefficient norm is the sum of absolute coefficients. In the variable \(x\), the recurrence for \(\mathcal T_h(1-2x)\) gives norm at most \(7^h\), since the two multipliers have norms six and one. Subtracting the constant and dividing by \(2h^2x\) gives the same upper bound on \(F\). Expanding the majority polynomial gives norm at most \((1+2\cdot7^h)^v\). Substituting \(T/N\), deleting a zero constant and dividing by \(T\) cannot increase this except for the addition of the two numerator terms. Each \(T_l,n_l\) expands into at most \(N\) bounded terms, and \(E_a\) has coefficient norm at most \(2^a\). These estimates give the claimed cost of (5) and (6).

When zero total weight is possible, give a separate default outcome the signed mass
\[
                   P(T_{L-1})\prod_l E_a(n_l).
\]
At zero use the polynomial interpretation of the quotients throughout (5) and (6). Every real row has zero mass, and the default has mass one. At a concentrated nonempty head the correction vanishes. At a broad head its magnitude is at most \(\delta(2N)^{aL}\), within the slack above. For all-concentrated heads use just the product of the \(E_a\)'s, and for all-broad heads use just \(P(T_{L-1})\). The corresponding assumption in each case is on nonempty heads. Give defaults a known value, such as zero for the zero denominator convention.

## From one draw to decisions

Set \(r_0=\lceil2\eta^{-2}\ln(400 Hm)\rceil\). With \(r_0\) independent draws per head, the empirical value means have simultaneous error at most \(\eta\) except with probability \(1/200\), by Hoeffding and a union bound. Use the stable decision as a sign. Replace each categorical distribution in this expectation by (6) with \(\epsilon=1/(1000 H r_0)\). The \(L^1\) change by telescoping tensor products is at most \((1+\epsilon)^{Hr_0}-1<1/500\). Each term now uses the receiver, the sampled rows and at most \(Hr_0d\) further first states. Its bounded label includes the whole decoder. Summing over the \(N^{Hr_0}\) possible samples costs \(Hr_0\log N\) more in the logarithm of the sum of bounds. Thus \(K=1+Hr_0(1+d)\) states and \(\exp(O(K\log(2N)))\) total absolute bounds suffice. The sampling is a proof device and uses no extra network rows.

The resulting expected score has constant signed margin and bounded magnitude. Use (5) of [the binary argument](checkerboard.md) and the joint comparison simulation in [the hidden-pair proof](planted_xor.md), with failure at most \(1/1000\) divided by the total absolute bound per protocol. This gives \(K^3 J\log^3(2N)=\Omega(N)\). For the norm bound first amplify the original solver by a constant number of independent runs to error below \(1/20\), take the majority on sampled values and choose the sampling and replacement errors smaller by that constant. The same expansion with \(O(K)\) states applies. Its expected sign differs from the truth by less than \(1/4\). The norm proof in [sparse_layers.md](sparse_layers.md) gives \(KJ=\Omega(\sqrt N)\). Substitution proves (2).

## Several dense layers

The same test applies after **one unrestricted first layer and any number of dense layers**. In layers \(a=2,\dots,D\) assume the scale condition for each head, row, input and tape, with parameters allowed to vary by layer. Require recovery of the **actual next state** from the receiver state and the means within error \(\eta_a\) at internal layers. At the output only the decision must be recoverable. Arbitrary behavior on unattained states is allowed. The first layer needs neither stability nor a scale bound.

Let \(\ell=\log_2(2N)\). For mixed layers put \(Q_a=H_a\eta_a^{-2}L_a s_a\sqrt{N/b_a}\,F(m_a)\), making the same simplifications as in (2) on layers using only one alternative. With an absolute \(C\) sufficiently large, put
\[
                 K=\prod_{a=2}^D (C Q_a\ell^3).
\]
Then
\[
                 K^3 J\ell^3=\Omega(N),\qquad KJ=\Omega(\sqrt N).       \tag{7}
\]
Here \(J\) charges just layer one. The product is explicit even when depth grows. In particular if every \(Q_a\le\ell^c\) for a fixed \(c\) and \(D=o(\log N/\log\log N)\), the first layer alone costs \(N^{1-o(1)}\) in the full word product, since \(J\le O(Hmp\ell)\). No general conclusion about unrestricted internal states follows.

The difficulty in composing the two-layer argument is the large sum of absolute bounds. Polynomially small error per row can already be insufficient at the second substitution. The following argument spends accuracy **jointly** across each term's list of rows.

**One-row approximation.** Fix all coins and a requested row. Write \(\delta_y\) for the unit mass at its actual next state \(y\). Use the sampling construction above with the state decoder in place of a sign. Set
\[
 e=(2N)^{-40},\qquad r_0=\lceil 2\eta_a^{-2}\ln(64H_a m_a/e)\rceil,\qquad
 \epsilon=e/(64H_a r_0).
\]
The sampling failure probability is at most \(e/32\) and the joint replacement error is less than \(e/32\). The signed measure \(M\) on candidate states is thus within \(e/4\) of \(\delta_y\) in the sum of absolute masses. Add the missing signed mass \(1-M(\text{all})\) at a fixed state. Now \(M\) has mass one and the error is at most \(e\).

As a formal expansion this uses at most \(d_a=\lceil C_0 Q_a\ell^3\rceil\) preceding rows per term, including the receiver, and the sum of uniform absolute mass bounds is at most \(2^{d_a\ell}\). Indeed each sample tuple yields one state and a signed polynomial weight. The mass correction uses the same tuples. Take \(C_0\) large enough to cover both the row count and the logarithm of the sum of bounds divided by \(\ell\). Here \(r_0=O(\eta_a^{-2}\ell F(m_a))\). The estimate (3) applies since \(\epsilon^{-1}\) is polynomial whenever the result is nontrivial, even if \(m_a\) itself is larger than polynomial. The small error estimate is for the sum on actual inputs.

**Amplification.** Let \(M_r\) be the pushforward of \(M^{\otimes(2r-1)}\) by strict majority of equal states, using a default when none exists. The correct state has mass within \(e\) of one and the total absolute mass elsewhere is at most \(e\). An output other than \(y\) needs at least \(r\) non-\(y\) arguments. Consequently
\[
  \|M_r-\delta_y\|_1
   \le 2\cdot 2^{2r-1}(1+e)^{2r-1}e^r\le (2N)^{-36r}.
\]
This uses total mass one to bound the error at \(y\). Set \(D_0=M_1,\ D_j=M_{j+1}-M_j\) for \(j\ge1\), separately at each row. We have
\[
              \sum_{j\ge0}D_j=\delta_y,\qquad
              \sum_{j\ge0}(2N)^{32j}\|D_j\|_1\le2 .
\]
The \(j\)-th difference has a formal expansion reading at most \((2j+1)d_a\) preceding rows per term with sum of absolute bounds at most \(2^{4(j+1)d_a\ell}\). This counts all products and the two signs.

**Joint truncation.** Suppose the current sum has bounds totaling at most \(2^{10v\ell}\), each term being a bounded function of at most \(v\) specified rows of layer \(a\). Start with one target, or constantly many target copies for probability amplification. For each term replace the point masses at its actual arguments by their series of \(D_j\)'s. A joint test of the arguments is linear in the tensor product of these measures, regardless of the local decoder. Keep only tuples with \(\sum j\le v\). The discarded mass per unit test is at most \(2^v(2N)^{-32v}\) by the weighted bound. This estimate is on actual preceding states. After paying the existing sum of bounds the error is at most \(2^{-20v\ell}\).

There are at most \(\binom{2v}{v}\le 2^{2v}\) retained tuples. Expansion gives at most \(v'=3d_a v\) specified preceding rows per term. The new sum of absolute bounds is at most
\[
  2^{10v\ell+2v+8v d_a\ell}\le 2^{10v'\ell}.
\]
Each formal term may be evaluated as a bounded function of just its preceding rows after factoring out its absolute bound, with zero-bound terms discarded. The proof never requires reliable decoding at fictitious combinations of upper-layer arguments. Repeated occurrences of a row have the same true state. One may treat them as separate arguments of the bounded function.

Thus \(v'\le C Q_a\ell^3 v\). The truncation errors sum to less than \(1/500\) because \(v\) at least doubles with every dense substitution. At layer one the resulting sum reads \(O(K)\) states per term with total bounds \(2^{O(K\ell)}\). Apply (5) of [the binary argument](checkerboard.md) and the comparison norm argument exactly as for the final decision, using the extra error within their constant slack. The same binary argument allows one unrestricted layer between a ranked or separated prefix and this suffix. This proves (7). The exact sparse and first-occupied-tier substitutions from [the sparse-layer proof](sparse_layers.md) also fit this induction. For an exact layer with expansion factor \(F\) one can simply take \(v'=Fv\) with the telescoping cost \(O((F-1)v\ell)\), without the factor \(\ell^3\). Exact layers with \(F=1\) introduce no error.

## Limits and tests

A head can detect one public target cheaply on the hidden-pair family if (1) is removed. Each data row tests for its complement using the known target. In the final pass give a positive row weight \(N^2\), a negative row weight one, and use values \(+1,-1\) respectively. A single positive row gives a mean at least \(1-2/N\). When there are \(j\) positive rows, \(R=j+(N-j)/N^2\) for \(j\ge1\), and \(R=N\) at zero. A family with all multiplicities passes through intermediate scales. The score range is only \(O(\log N)\). The example solves this designated query, with no implication for unrestricted all-target Match3. It also explains why one cannot drop the damping in (6). A wrong tier can have \(|E_a(n_l)|=\binom{n_l-1}{a}\).

There is a second limit. A uniform mean of the local positive flags followed by a threshold at \(1/(2N)\) has \(R=N\) always. Its tolerance is only of order \(1/N\). Thus the stability condition is independent of the scale condition. With arbitrary precision-sensitive decoding neither the square-root conjecture nor a general polynomial bound follows here.
