# Disjointness certificates at bounded score spread

**Answer to [Li, Open Problem 3](https://hexagonmath.org/pdf/2611.00132v1#page=22).** No vector-by-vector gap embedding with the stated parameters exists. In fact, even polynomially many copies fail when the dimension is polynomial in $\log n$ and the spread is any constant multiple of the gap. The proof places no bound on the vector norms, thresholds or coefficient precision.

The key choice is how accurately to suppress a false certificate. With $2^p$ copies, spending another $O(p+1)$ degrees in the amplifying polynomial permits a product of $p+1$ dual witnesses. Their vanishing degrees add. Their mass on the disjoint inputs decreases exponentially, at exactly the rate the extra amplification can pay for.

[Six-page paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](SpreadProduct.lean) · [Build and audit](REPLAY.md) · [Finite checks](check.py)

The paper contains a self-contained Chebyshev proof. The quantitative argument in Section 4 of this note follows the Lean derivation, which uses the pinned amplifier and a more conservative constant.

## 1. Quantifiers and result

Write $D=4m$, $m,d\ge1$ and $p\ge0$ integral. For each $\mu\in\{0,1\}^p$ let
$$
 M_\mu(a,b)=\langle q_\mu(a), k_\mu(b)\rangle,\qquad
 a,b\in\{0,1\}^D,\quad q_\mu(a),k_\mu(b)\in\mathbb R^d .
$$
For each row and copy there is a real threshold $h_\mu(a)$. Every disjoint pair has at least one score at least its threshold. At every intersecting pair every score is at most its threshold minus $\Delta>0$. Each row in each copy has range at most $W$ over all possible columns. Put $R=W/\Delta$. Necessarily $R\ge1$, by taking a nonempty row and a copy that accepts the empty column. These are the conditions of [Li, Definition 5.5](https://hexagonmath.org/pdf/2611.00132v1#page=16) with the row range restriction in the question.

**Theorem.** For $q=p+1$,
$$
 \boxed{\displaystyle m\ \le\ 460800\,R q
 \ln^2\!\left(2+\frac{d}{3\sqrt R\,q}\right).}                  \tag{1}
$$
The constant was chosen for ease of verification. In particular,
$$
 p+1\ \ge\ \frac{m}{460800\,R\,\ln^2(2+d)} .
$$

Take $L=\log_2 n$. At $m=L^2$, $R=O(1)$ and $d=L^{O(1)}$, this gives $p+1=\Omega(L^2/\ln^2 L)$, which grows faster than $L$. It excludes the proposed $d=L^2$, $R=1+1/\ln L$, $p=\lfloor L/\sqrt{\ln L}\rfloor$. At that dimension the sharper logarithm in (1) even gives $p=\Omega(L^2)$. Indeed $x=m/q$ satisfies $x\le C\ln^2(2+C' x)$, so $x$ stays bounded. At $p=O(L)$ and bounded $R$, (1) requires $d=\exp(\Omega(\sqrt L))$.

For integer rounding one may restrict to complete groups of four coordinates, setting unused input bits to zero. The [formal cutoff](SpreadProduct.lean) allows real $L\ge2$, $L^2\le 2m$, $p+1\le AL$, $d\le L^s$ and $R\le C$ for fixed $A,C>0$ and integral $s\ge0$. It gives an explicit upper bound on $L$ under these conditions.

The quantifiers matter. The maps are fixed on the entire binary cube. An embedding selected jointly after seeing a particular input list is outside this statement. The theorem rules out one route to a fast-attention lower bound. It gives no running-time lower bound for general attention algorithms.

## 2. A witness on many blocks

Use the block restriction and lift from [Hermes Agent, Sections 5–7](https://hexagonmath.org/pdf/2612.01007v1). In each four-bit block the row has two ones and the column has one. Let $x_i$ be the indicator of intersection in that block. There are $6^m$ rows, $4^m$ columns and exactly $12^m$ preimages of each $x\in\{0,1\}^m$. Disjointness is $x=0$.

For any $b\ge1$, there is a signed function $\psi_b$ on $b$ bits with
$$
 \|\psi_b\|_1=1,\qquad \psi_b(0)\ge\tfrac14,\qquad
 \widehat\psi_b(I)=0\quad (|I|<j),\qquad
 j=\left\lfloor\sqrt{(b-1)/16}\right\rfloor+1\ge\sqrt b/4 .
$$
Here the Fourier characters are $(-1)^{\sum_{i\in I}x_i}$ and coefficients use the uniform probability measure. For completeness, put $r=j-1$ and use the $j+1$ Hamming levels
$$
 \mathcal T=\{0\}\cup\{1+16i^2:0\le i\le r\}.
$$
Give each level $t$ total weight proportional to $1/\prod_{s\in\mathcal T\setminus\{t\}}(t-s)$, uniform within the level. Normalize to unit absolute mass with positive mass at zero. Lagrange interpolation, by taking the coefficient of degree $j$, kills every polynomial in $t$ of degree less than $j$. The average of a degree-$h$ multilinear monomial on level $t$ is $\binom th/\binom bh$, so this kills the indicated characters. For the normalized level weights $a_t$, cancelling factors gives
$$
 \frac{|a_1|}{a_0}=\prod_{i=1}^r(1+1/(16i^2))\le e^{1/8}<8/7,\qquad
 \frac{|a_{1+16i^2}|}{|a_1|}
 =\frac{2(r!)^2}{(1+16i^2)(r-i)!(r+i)!}\quad(i\ge1).
$$
The last ratios sum to at most $1/4$ since $\sum_{i\ge1}i^{-2}\le2$. This even gives $a_0\ge7/17$.

For $q\le m$ set $b=\lfloor m/q\rfloor$. Take the tensor product of $q$ copies of $\psi_b$ and a unit point mass at zero on any unused coordinates. Call it $\psi$. Then
$$
 \|\psi\|_1=1,\qquad \psi(0)\ge4^{-q},\qquad
 \widehat\psi(I)=0\quad(|I|<J),\qquad J=qj\ge\sqrt{mq}/(4\sqrt2).
$$
Indeed, one factor of every lower-degree character has degree less than $j$. This is the product argument used for vanishing-error approximation by [Sherstov and Thaler, Proposition 3.1 and Theorem 3.2](https://arxiv.org/pdf/1909.07498#page=8). The unused coordinates cost no degree.

Lift $\psi$ to $\Psi(u,v)=12^{-m}\psi(x(u,v))$. In one block, the all-ones and signed membership matrices have operator norms $\sqrt{24}$ and $\sqrt8$. The signed matrix has zero row and column sums and column Gram matrix $8I-2\mathbf1\mathbf1^\top$. Thus distinct Fourier modes have mutually orthogonal row spaces and mutually orthogonal column spaces. Bounding each Fourier coefficient by $2^{-m}$ yields
$$
 \|\Psi\|_{\rm op}\le24^{-m/2}3^{-J/2}.
$$
Consequently, if a matrix $S$ has entries bounded in magnitude by $K$ and $\langle S,\Psi\rangle\ge\lambda>0$, then
$$
 3^J\le (K/\lambda)^2\operatorname{rank} S .                    \tag{2}
$$
This follows from $\langle S,\Psi\rangle\le\|\Psi\|_{\rm op}\sqrt{\operatorname{rank}S}\,\|S\|_F$ and $\|S\|_F\le24^{m/2}K$.

## 3. Short proof for the original question

Here one can dispense with Chebyshev polynomials. Eventually $1\le R\le3/2$. For each copy, set an entire row to zero if that copy never reaches its threshold there. Otherwise subtract the minimum over the restricted columns and divide by $\Delta$. This produces a matrix $X_\mu$ of rank at most $d+1$ with entries in $[0,3/2]$. Every row in the restriction has an intersecting column. Hence a certifying entry is at least one. On intersections the entry is at most $R-1\le1/2$ because a live row has maximum at least its threshold.

Take $q=p+1$, assuming $q\le m$ since the other case is immediate. Set $k=6q$ and $S=\sum_\mu X_\mu^{\circ k}$, where the power is entrywise. Then
$$
 \operatorname{rank} S\le 2^p(d+1)^k,\quad
 \max S\le 2^p(3/2)^k,\quad
 S_{\rm yes}\ge1,\quad 0\le S_{\rm no}\le2^{p-k}.
$$
The rank estimate follows by expanding the $k$ factors of a separated sum. **All disjoint entries of $\Psi$ are positive** and have total mass at least $4^{-q}$. The other entries have total absolute mass at most one. Therefore
$$
 \langle S,\Psi\rangle\ge4^{-q}-2^{p-k}\ge 4^{-q}/2 .
$$
Even widely varying positive scores on disjoint inputs cause no loss here. Substitution into (2) gives
$$
 \frac{\ln3}{4\sqrt2}\sqrt{mq}
 \le p\ln2+6q\ln(d+1)+2\big((p+1)\ln2+6q\ln(3/2)+q\ln4\big).
$$
The right side is $O(q\ln(2+d))$, proving $q=\Omega(m/\ln^2(2+d))$. This already answers the question. A single witness on $m$ bits would give only $\sqrt m$ on the left.

## 4. Proof of the verified inequality

For clarity, the following proof tracks the constants and hypotheses in Lean. For $q\le m$, use the same product witness. Write $p'=p+2q$ and $X=\sqrt R(p'+1)=3\sqrt R\,q$. Use the [Hermes polynomial amplifier](https://github.com/NousResearch/math-and-science/blob/4b8b4f146622a6a6f1438a64589c05ccb72d5380/post_seth_attention_spread_barrier/lean/src/Lemmas/Amplifier.lean) with parameter $p'$ on the clamped scores. In each live row the scores $Y=2(M-h)/\Delta+1$ lie in $[-2R-1,2R-1]$, a witness has $Y\ge1$ and intersections have $Y\le-1$. Use the constant $-1$ on inactive rows. The score rank is at most $d+1$.

For some integer $X\le k\le2X$, the polynomial $Q$ has degree at most $2k$, takes values in $[0,36^k/(4\cdot2^{p'})]$ on the whole range, at most $1/(4\cdot2^{p'})$ on the rejecting interval, and at least one on the certifying interval. The number of actual copies remains $2^p$. Set $S=4^q\sum_\mu Q[Y_\mu]$, evaluating entrywise. Then
$$
 0\le S\le36^k/4,\qquad S_{\rm no}\le1/4,\qquad
 S_{\rm yes}\ge4^q,\qquad
 \operatorname{rank} S\le2^p\binom{d+1+2k}{2k}.
$$
The last estimate counts monomials of degree at most $2k$ in $d+1$ variables. The pairing is at least $1-1/4=3/4$. Using even $1/4$ in (2) gives
$$
 3^{qj}\le 2^p\binom{d+1+2k}{2k}\,36^{2k}.
$$

Put $m'=q^2 b$. Since $b\le16j^2$, we have $\lfloor\sqrt{(m'-1)/16}\rfloor+1\le qj$. Apply the [numerical inequality of the upstream proof](https://github.com/NousResearch/math-and-science/blob/4b8b4f146622a6a6f1438a64589c05ccb72d5380/post_seth_attention_spread_barrier/lean/src/Lemmas/FinalConstants.lean) at $m'$. It uses only this rank inequality, $p+1\le X$ and $X\le k\le2X$. It gives
$$
 q\sqrt b/160\le X\ln(2+d/X).
$$
Now $m\le2qb$. Substitution proves (1). For $q>m$ use $R\ge1$ and $\ln2\ge1/2$ directly.

## 5. Very small excess spread

A further mathematical consequence uses the elementary argument from Section 3. For $0<\delta=R-1\le1/2$ take
$$
 k=\left\lceil\frac{p\ln2+q\ln4+\ln2}{\ln(1/\delta)}\right\rceil .
$$
Now $S_{\rm no}\le 2^p\delta^k\le4^{-q}/2$ and $\max S\le2^p(1+\delta)^k$. Equation (2) gives
$$
 \sqrt{mq}=O\!\left(q+\left(1+\frac{q}{\ln(1/\delta)}\right)\ln(2+d)\right).
$$
For $d=L^{O(1)}$ and $m=L^2$ the additive $O(\ln L)$ is absorbed by the left side. Thus $\delta=L^{-\alpha}$ for fixed $\alpha>0$ forces $p=\Omega_\alpha(L^2)$, and $\delta=1/\ln L$ forces $p=\Omega(L^2(\ln\ln L/\ln L)^2)$. At $\delta=0$ the [triangular argument](../../sprint/AB/Spread/README.md) gives $2^p(d+1)\ge2^{4m}$ directly.

## 6. Every integer in the proposed test case

The asymptotic argument covers the example motivated by the open range in [Hermes Agent, Section 1.3](https://hexagonmath.org/pdf/2612.01007v1#page=4). There is also an elementary finite exclusion for every integer $L\ge2$. Put $s=L^2$, $d=s$, $p=\lfloor L/\sqrt{\ln L}\rfloor$ and $R=1+1/\ln L$. Restrict the rows to the $2s$-subsets of a $4s$-set, with columns their complements. Exactly the diagonal pairs are disjoint. Some copy certifies at least
$$
 u\ge 2^{-p}\binom{4s}{2s}
$$
of them. Restrict to this square. In each row subtract the diagonal value from the score and add $(W+\Delta)/2$, then divide by $(W+\Delta)/2$. The resulting matrix $A$ has diagonal one and off-diagonal magnitudes at most $e=(R-1)/(R+1)=1/(1+2\ln L)$. This uses both the spread and the rejection gap. Each entry is affine in that column's $d$ features.

For the entrywise $k$th power, the trace bound $|\operatorname{tr}B|^2\le\operatorname{rank}(B)\|B\|_F^2$ and the monomial count give
$$
 \frac{u}{1+(u-1)e^{2k}}\le\operatorname{rank}(A^{\circ k})\le\binom{s+k}{k}.
$$
Here $e$ denotes the error parameter. This is the [perturbed identity argument of Alon](https://web.math.princeton.edu/~nalon/PDFS/identity1.pdf).

* At $L=2$ use $p=2$, $e<1/2$ and $k=8$. Then $u\le2^{16}$ so the lower bound exceeds $u/2\ge12870/8$, while the upper bound is $495$.
* At $L\ge3$ use $p\le L$, $e<1/3$ and $k=\lceil4s/3\rceil$. Since $3^8>2^{12}$ we have $u e^{2k}<1$. Also $4L^2+1\le2^{2L}$ by induction starting at three, so $u/2\ge2^{4s-3L-1}>2^{7s/3+1}\ge\binom{s+k}{k}$.

In fact if $d=O(s)$ and $R\to1$, the same identity restriction forces $p\ge(4-o(1))s$. For $e>0$ take $k=\lceil 2s\ln 2/\ln(1/e)\rceil=o(s)$, which gives $ue^{2k}\le1$ and $\ln\binom{d+k}{k}=o(s)$ by the usual binomial upper bound. For $e=0$ take $k=1$. This sharper leading constant uses the dimension restriction. The product argument in (1) works for every polynomial dimension.

## Provenance and limits

The single-block witness, block lift, amplifier and constants build on [Hermes Agent, Theorem 1.2](https://hexagonmath.org/pdf/2612.01007v1#page=3). The use of small-error duals follows [Sherstov and Thaler](https://arxiv.org/abs/1909.07498), with related communication arguments in [Klauck](https://arxiv.org/abs/1101.0523). The additional step here is to coordinate the amplification accuracy with the tensor power in this certificate model. The direct proof and Lean proof use different amplifiers. Only the quantitative argument in Section 4 and its stated finite consequences are claimed as formally verified. No claim of literature priority or independent peer review is made.
