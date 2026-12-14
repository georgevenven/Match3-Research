# What a spread bound buys in two rounds

[Hermes Agent, *An Unconditional Spread-Bounded Gap-Embedding Barrier for Disjointness*](https://hexagonmath.org/2612.01007v1) studies **one-sided gap embeddings**. This note reviews that theorem, sharpens the near-unit regime, and derives a separate result for two adaptive rounds of comparisons with an arbitrary Boolean readout. The last result allows worst-case error $1/3$ and gives a bound of order $\sqrt m/\ln m$ on the number of comparisons at polynomial dimension and constant spread-to-gap ratio.

The PDF names Hermes Agent of Nous Research. The Hexagon record lists Jeffrey Quesnelle as contributor. The [Lean 4.35 source](https://github.com/NousResearch/math-and-science/tree/4b8b4f146622a6a6f1438a64589c05ccb72d5380/post_seth_attention_spread_barrier/lean) is for their Theorem 1.2. A read-only source review matched the specification and solution hashes in Section 8.1 and examined the 24-file solution import closure. The specification placeholder in `Challenge.lean` is separate from the solution. We did not run their Lean build. The extensions here are mathematical arguments with finite checks.

## 1. Statement and scope

Let $a,b$ be bit strings of length $4m$ and $D(a,b)=[a\cap b=\emptyset]$. For each of $2^p$ indices $\mu$ take a real matrix $M_\mu(a,b)=\langle q_\mu(a),k_\mu(b)\rangle$ of rank at most $d$, with threshold $h_\mu(a)$. Every row has range at most $W$. If $D=1$ some score reaches its threshold. If $D=0$ every score is at most its threshold minus $\Delta$, where $0<\Delta\le W$.

[Theorem 1.2](https://hexagonmath.org/pdf/2612.01007v1#page=3) gives
$$
 \sqrt m/160\le X\ln(2+d/X),\qquad X=\sqrt R(p+1),\quad R=W/\Delta.
$$
No vector norm bound is needed. Three distinctions matter for Match3.

- Reversing the output can change the problem. One scalar copy per bit with score $a_i b_i$ and threshold one detects **intersection** with $R=1$.
- Small spread alone permits a small gap. The single score $-\langle a,b\rangle/(4m)$ has spread at most one and gap $1/(4m)$ at threshold zero.
- The original statement contains no value aggregation, normalization, rounding or second layer. In particular the spread is over **possible inputs of the other party** at fixed local data. A bound on the spread among the senders on a single input need not imply it.

## 2. A rank witness used in both arguments

Use the block restriction of [Sections 5–7](https://hexagonmath.org/pdf/2612.01007v1). In each block a row is a two-subset of four symbols and a column is one symbol. Write $x_i$ for membership in block $i$, so $D=[x=0]$. For $c=1$ or $16$, take
$$
 r=\lfloor\sqrt{(m-1)/c}\rfloor,\quad J=r+1,\quad
 T=\{0,1\}\cup\{1+cj^2:1\le j\le r\}.
$$
Use weights $a_t$ proportional to $1/\prod_{s\in T\setminus\{t\}}(t-s)$, normalized to positive $a_0$ and $\sum |a_t|=1$. Give each bit string at weight $t$ an equal share of $a_t$, and zero outside $T$. Denote this function by $\psi$. Lagrange interpolation annihilates every polynomial in $t$ of degree below $J$. A multilinear monomial of degree $h$ averages to $\binom th/\binom mh$ on this level, so $\widehat\psi(I)=0$ for $|I|<J$.

Here $a_0\ge 5/73$ for $c=1$, and $a_0\ge7/17$ for $c=16$. In fact
$$
 |a_1|/a_0=\prod_{j=1}^r(1+1/(cj^2)),\qquad
 |a_{1+cj^2}|/|a_1|=\frac{2(r!)^2}{(1+cj^2)(r-j)!(r+j)!}.
$$
At $c=1$ the product is at most four by telescoping $\prod_{j=2}^r(1-1/j^2)$, and the sum of the latter ratios is at most $1+2/5+\sum_{j\ge3}2/(j(j-1))=12/5$. At $c=16$ use $\sum_{j\ge1}1/j^2\le2$ to bound the product by $e^{1/8}<8/7$ and the sum by $1/4$. The empty product also works.

Lift to the matrix $\Psi=12^{-m}\psi(x)$, since each $x$ has $12^m$ preimages. Its entrywise one-norm is one, and $\langle D,\Psi\rangle=a_0$. The $6\times4$ constant and signed membership matrices have operator norms $\sqrt{24},\sqrt8$ and mutually orthogonal row and column spaces. Indeed the signed column Gram matrix is $8I-2\mathbf1\mathbf1^\top$ and the signed row and column sums vanish. In the Fourier expansion the tensor products for different subsets therefore act on orthogonal spaces with orthogonal images. Since $|\widehat\psi(I)|\le2^{-m}$,
$$
 \|\Psi\|_{\rm op}\le 24^{-m/2}3^{-J/2}.
$$
Thus if a real matrix $S$ satisfies $|S_{uv}|\le K$ and $\langle S,\Psi\rangle\ge\lambda>0$ then
$$
 3^J\le (K/\lambda)^2\operatorname{rank} S . \tag{1}
$$
This follows by bounding the nuclear norm by $\sqrt{\operatorname{rank} S}\|S\|_F$.

## 3. Near-unit spread and one-sided randomization

Allow public coins, with the no condition on every tape and success on a disjoint input with probability at least $\beta>0$. Restrict to the block inputs. Replace a row that never reaches threshold by the constant $-1$, and otherwise use $Z=(M-h)/\Delta$. This preserves rank at most $d+1$ per copy. Every row has an intersecting column, so the range after this operation lies in $[-R,R-1]$, the no interval is $[-R,-1]$, and a witnessing score is nonnegative.

At $R=1$ there is a direct stronger argument on the **full domain**. Use the same shift except on the all-zero row, where we may force $Z=0$. Sum $1+Z$ over copies. The result is nonnegative, vanishes at every intersection and is at least one on witnessed pairs. Complement the column labels and order sets by size. The sum becomes upper triangular since a positive entry requires containment. On some tape it has at least $\beta 2^{4m}$ nonzero diagonal entries by expectation. Hence
$$
 2^p(d+1)\ge\beta 2^{4m}.
$$

For $R>1$, put $\delta=R-1$ and
$$
 \gamma=\operatorname{arcosh}(1+2/\delta),\quad
 \theta=\operatorname{arcosh}(3+2/\delta),\qquad
 k=\left\lceil\frac{\ln(80/\beta)+p\ln2}{2\gamma}\right\rceil .
$$
Use $Q(z)=[T_k(1+2(z+1)/\delta)/T_k(\cosh\gamma)]^2$, where $T_k$ is the Chebyshev polynomial. Its value on the no interval is at most $\beta/(20\cdot2^p)$, and it is at least one on the witness interval. It is everywhere nonnegative and bounded on the full range by $e^{2k(\theta-\gamma)}$, by taking the ratio of hyperbolic cosines. For $S=\sum_\mu Q(Z_\mu)$ the average pairing with the $c=1$ witness is at least $\beta(5/73-(68/73)/20)=8\beta/365$. Some tape achieves this. Expanding in monomials of the $d+1$ separated coordinates gives
$$
 \sqrt m\ln3\le 2\ln\frac{365}{8\beta}+3p\ln2+
 4k(\theta-\gamma)+\ln\binom{d+1+2k}{2k}. \tag{2}
$$
Here $J\ge\sqrt m$ because $m$ is an integer. For $m=L^2$, $d=L^{O(1)}$, constant $\beta$ and $R-1=L^{-\alpha}$ with fixed $\alpha>0$, $\gamma\ge\alpha\ln L$ and $\theta-\gamma\le\operatorname{arcosh}3$. The right side is $O_\alpha(p+1+\ln L)$, **including** the ceiling in $k$. Thus $p=\Omega_\alpha(L)$. For $R-1=1/\ln L$ the same computation gives $p=\Omega(L\ln\ln L/\ln L)$.

## 4. Two rounds of adaptive comparisons

In round one take $H_1$ simultaneous binary score comparisons. The entire first transcript $\mu$ can choose all $H_2$ simultaneous comparisons in the second round. The answer can be any Boolean function of the transcript and one party's local input. Each test may face either direction, with its own receiver-local threshold. For round $i$ assume the following on every public tape.

- Conditional on a **fixed possible first transcript** for round two, the score matrix has real rank at most $d_i$ and receiver-row range at most $W_i$ across all opposing inputs. Round one has the same assumptions without a transcript.
- On inputs reaching the test, a one has score at least threshold and a zero has score at most threshold minus $\Delta_i$. Write $R_i=W_i/\Delta_i\ge1$. No output or gap condition is required on inputs that do not reach that test.

**Bound.** If the algorithm decides disjointness or its complement with worst-case error at most $1/3$, then
$$
 \sqrt m=O\left((H_1+H_2+1)R_1\ln(2+d_1/R_1)
        +(H_2+1)R_2\ln(2+d_2/R_2)\right). \tag{3}
$$
For constant ratios and polynomial dimensions this forces $\Omega(\sqrt m/\ln(2m))$ total comparisons. With $H_2=1$ the same bound on $H_1$ holds even for $d_2=\exp(o(\sqrt m))$ if $d_1$ is polynomial. The proof uses a total degree budget for each batch, so it avoids multiplying the degree per test by $\ln H_i$.

### A bounded polynomial for one test

Normalize a reached row having both labels as in Section 3. Having both labels bounds $Z$ on **all** columns using the spread hypothesis. If the reached row has just one label or is empty, use a constant for that row, chosen from $-1,0$. Put $x=(Z+1/2)/(R-1/2)$ and $\tau=1/(2R-1)$. The normalized matrix has rank at most $d+1$, takes values in $[-1,1]$ everywhere and has $|x|\ge\tau$ on reached inputs. The sign there gives the bit.

For an odd integer $M$ between $64/\tau$ and $64/\tau+2$, normalize the integral from $-1$ to $x$ of $(T_M(t)/t)^2$ by its integral on $[-1,1]$. This is a polynomial $g(x)$ in $[0,1]$. The denominator is at least $M/4$ since $|\sin(M\arcsin t)|\ge M|t|/2$ on $|t|\le1/(2M)$. The mass beyond $\tau$ on either side is at most $1/\tau$ before normalization. Hence $g$ gives the bit with error at most $1/16$ on the reached inputs.

Let $P_s$ be the two probabilities of a majority of $2s+1$ independent Bernoulli trials with parameter $g$. These are polynomials of degree $O(R(s+1))$. The wrong probability is at most $2^{2s+1}16^{-(s+1)}$. Put $V_0=P_0$, $V_s=P_s-P_{s-1}$ for $s\ge1$. Then $\|V_0\|_1=1$ and $\|V_s\|_1\le2$ everywhere. On reached inputs $\|V_s\|_1\le 2\cdot4^{-s}$ for $s\ge1$ and the sum of all $V_s$ is exactly the unit vector at the correct bit.

### Total degree and rank

For a round of $H$ tests form a vector on all bit strings by summing $\bigotimes_{j=1}^H V_{s_j}$ over $\sum_j s_j\le K$. On a reached input its one-norm error from the true point mass is at most $3^H 2^{-K}$, since $\sum_s 2^s\|V_s\|_1\le3$ per test. Everywhere, including unreached inputs, its one-norm is at most $2^H\binom{K+H}H\le 2^{2H+K}$. Each coordinate is a polynomial of **total** degree at most $C_0 R(H+K)$ in the $H$ normalized scores for an absolute $C_0$.

Use $K_2=2H_2+9$ for every second batch, and $K_1=2H_1+2H_2+K_2+9$ for the first. Multiply the first vector's coordinate for $\mu$ by the second vector for $\mu$, and apply the final Boolean table by linearity to this joint array. The realized second batch introduces error at most $1/512$. Replacing the first point mass by its approximation costs at most $3^{H_1}2^{-K_1}2^{2H_2+K_2}\le1/512$. This controls the otherwise unrestricted scores on incorrect branches. Flip the final table if computing the complement.

For fixed tape the resulting real matrix $S$ has pointwise error at most $1/256$ from that tape's decision. Its absolute entries are at most $1+1/256$. With $c=16$ the expected pairing is at least $7/17-1/3-1/256>0$. Fix a tape with at least this pairing and apply (1) with $J\ge\sqrt m/4$. Set $D_i=\lceil C_0 R_i(H_i+K_i)\rceil$. The rank is at most
$$
 2^{H_1+H_2}\prod_{i=1,2}
 \binom{H_i(d_i+1)+D_i}{D_i}.
$$
Indeed, expand each coordinate in separated variables, one set per test, and count all monomials up to the total degree. Local decoding on one side multiplies by a row or column factor. Sum over transcripts. The usual binomial estimate $\ln\binom{n+D}{D}\le D(1+\ln(1+n/D))$ gives (3).

## 5. What transfers to softmax

For a receiver with local input $a$, suppose only the opposing token carries value one, all other values are zero, and the other mass $A(a)>0$ is receiver-local at the fixed transcript. The mean is
$$
 f(a,b)=\frac{\exp s(a,b)}{A(a)+\exp s(a,b)}.
$$
Each interior cut at $\theta$ becomes a score comparison at $\ln A(a)+\ln(\theta/(1-\theta))$. A gap in log odds supplies $\Delta$. The same reasoning applies to a monotone output grid with specified cut conventions. Include every cut needed to reconstruct the transmitted state. Both sides may send bits, and arbitrary local updates from the transcript and one's own input are allowed.

This covers a restricted two-token softmax calculation. Multiple variable senders, arbitrary varying values, internal floors in [`PosFree.fixed`](../../../work/PosFree.lean), or an unresolved gap do not satisfy this reduction automatically. On the standard many-token Match3 family, charging all first-round tests across all recipients can already exceed the lower bound. In particular (3) does not settle unrestricted Match3.

[Source and comparison checks](verify_spread.py) cover the shifted-square witness, the row transformation, alternative bounded gates and explicit examples. [Batch checks](batch.py) test the total-degree argument and signed errors on invalid branches. See [the source transcript](tests.txt) and [the batch transcript](batch.txt). The checks cover finite examples only.
