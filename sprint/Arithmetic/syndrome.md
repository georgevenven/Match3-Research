# A direct linear bound for a diagonal with two errors

We study the [same three-party problem](robust-diagonal.md#1-setup-and-cost) at finite size. The argument needs one matrix minor and some random integers. It does not require taking tensor powers. It removes the logarithmic loss from the [digit estimate](digit-tradeoff.md).

**Theorem.** Let $d\ge1$, $b\ge0$ and $q\ge1$ be integers. Write
$$
 D_d=Z+G+E,\qquad 2^b Z\in\mathbb Z^{d\times d\times d},\qquad
 G\in 2^q\mathbb Z^{d\times d\times d}.
$$
Here $D_{ist}=[i=s=t]$, $\rho^2=\|E\|_F^2/d<1$, $\eta=1-\rho^2$ and $C=1+b/q$. Then
$$
 \operatorname{srank}_{\mathbb Q} Z\ \ge\ \frac{\eta d}{24 C},
 \qquad
 \operatorname{srank}_{\mathbb C} Z\ \ge\ \frac{\eta d}{36 C}.
 \tag{1}
$$
The second inequality uses [Derksen's field-extension theorem and slice-rank comparison](https://arxiv.org/pdf/2002.08435#page=3). In order three, $\frac23\operatorname{srank}_{\mathbb Q}\le\operatorname{rk}^G_{\mathbb Q}=\operatorname{rk}^G_{\mathbb C}\le\operatorname{srank}_{\mathbb C}$. Both fields are perfect. See Theorem 2.5, Corollary 3.7 and Proposition 4.9 there. The rational estimate below is elementary. Logs are binary except for $\ln$.

## 1. Remove one direction of slices by a finite message

Take a rational slice decomposition. Let $a$ be the number of slices with singleton vector on the middle leg, and let $h$ count the rest. Put $P=2^{b+q}$. Let $\Lambda\subset\mathbb Z^d$ consist of vectors annihilated by all $a$ middle singleton forms. Send the residue
$$
 S(v)=v\bmod(\Lambda+P\mathbb Z^d).
$$
There are at most $P^a$ residues. Indeed the image of $\mathbb Z^d$ under the forms, after clearing their denominators, is a free abelian subgroup of $\mathbb Z^a$ of rank at most $a$. Its kernel is $\Lambda$. Quotienting the image by $P$ times itself proves the count.

If $S(v)=S(v')$, write $y=v-v'=y_0+Pz$ with $y_0\in\Lambda$ and $z$ integral. For the contraction on the middle leg put
$$
 H=(Z+G)(\cdot,y,\cdot)=\operatorname{diag}(y)-E(\cdot,y,\cdot).
$$
It equals $Z(\cdot,y_0,\cdot)$ plus an integral matrix divisible by $2^q$. The first matrix has rank at most $h$ and denominator dividing $2^b$. The vectors in the decomposition need no height bound.

## 2. Every short collision has small gain

Take $k=\max(1,\lfloor q/2\rfloor)$. For $0\le j<k$ put $u_j=2^{j+1}-1$. Whenever a collision has $\|y\|_\infty\le u=u_j$, define
$$
 \Gamma(y)=\|y\|_2^2-\|E(\cdot,y,\cdot)\|_F^2
 =2\langle\operatorname{diag}(y),H\rangle-\|H\|_F^2 .
$$
We claim
$$
 \Gamma(y)/u^2\le 4 C h. \tag{2}
$$
Suppose $\Gamma(y)>0$, so $s=\operatorname{rank} H>0$. Set $x=\|H\|_F/\sqrt s$. Since the nuclear norm of $H$ is at most $\sqrt{s}\|H\|_F$, we have
$$
 \Gamma(y)\le s(2ux-x^2),\qquad 0<x<2u.
$$
Take any nonzero minor of size $s$. Expand its determinant by columns using the two matrices in Section 1. More than $h$ columns from the first give zero. Each remaining term is an integer multiple of $2^{qs-(q+b)h}$. Hadamard's inequality and the arithmetic-geometric mean give
$$
 2^{qs-(q+b)h}\le|\det|\le x^s,\qquad
 s(q-\log x)\le(q+b)h.
$$
For $q\ge2$, $2u<2^{k+1}$, and $q-\log(2u)\ge q/4$. The last bound follows directly at $q=2,3$, and from $q-k-1\ge q/4$ for $q\ge4$. Thus $\Gamma(y)/u^2\le s\le4Ch$. At $q=1$ we have $u=1$ and $x(2-x)\le4\ln(2/x)\le4(1-\log x)$, proving (2) as well.

## 3. Charge each bit of the message only a constant number of times

Draw a uniform vector $V$ from $\{0,\ldots,2^k-1\}^d$. Its bit planes $B_0,\ldots,B_{k-1}$ are independent uniform binary vectors, with $V=\sum_j2^jB_j$. Let $\mathcal F_j$ record the message $S(V)$ and every plane strictly above $j$. Conditional on $\mathcal F_j$, draw a second independent copy $V'$ from the same fiber. Then $Y=V-V'$ is a collision with $\|Y\|_\infty\le u_j$.

Put $X_j=\sum_{i=0}^j2^i(B_i-\frac12\mathbf1)$ and $\sigma_j^2=(4^{j+1}-1)/12$. The unconditional covariance of $X_j$ is $\sigma_j^2 I$. For any linear map $A$ into a Euclidean space,
$$
 \mathbb E\|AY\|^2=2\sigma_j^2\|A\|_F^2-
    2\mathbb E\|A\,\mathbb E[X_j\mid\mathcal F_j]\|^2
$$
by conditional independence and equal higher bits. Apply this to the identity and to $y\mapsto E(\cdot,y,\cdot)$, dropping the nonnegative correction in the gain. Since $2\sigma_j^2/u_j^2\ge1/6$,
$$
 \frac{\mathbb E\Gamma(Y)}{u_j^2}\ \ge\
 \frac{\eta d}6-2\,\mathbb E\|\mathbb E[X_j\mid\mathcal F_j]/u_j\|^2. \tag{3}
$$

Write $e_i=\mathbb E\|\mathbb E[B_i\mid\mathcal F_i]-\frac12\mathbf1\|^2$. Binary entropy satisfies $1-H_2(p)\ge 2(p-1/2)^2/\ln 2$ by the second derivative. Summing this bound over coordinates, using subadditivity of conditional entropy and then the chain rule from high bits to low bits, gives
$$
 \frac2{\ln 2}\sum_i e_i\le
 \sum_i\big(d-H(B_i\mid\mathcal F_i)\big)
 =H(S(V))\le (b+q)a .
$$
For $i\le j$, $\mathcal F_j$ is contained in $\mathcal F_i$. By conditional Jensen and the weights $2^i/u_j$ summing to one,
$$
 \mathbb E\|\mathbb E[X_j\mid\mathcal F_j]/u_j\|^2
 \le\sum_{i=0}^j\frac{2^i}{u_j} e_i.
$$
For each $i$, $\sum_{j\ge i}2^i/u_j\le 5/3$. The first term is at most one. In the tail use $2^{j+1}-1\ge3\cdot2^{j-1}$. Averaging (3) over the $k$ possible cuts and applying (2) gives
$$
 \frac{\eta d}6\le4Ch+\frac{5\ln 2}{3k}(b+q)a
 \le4C(h+a),
$$
since $q/k\le3$ and $5\ln 2<4$. This proves (1).

## 4. Slice rank is sharp up to a constant

For fixed $\rho>0$ one can match (1) without progression-free sets. In fact, uniformly for all $\rho\ge\rho_0>0$ with $\rho<1$, the minimum possible slice rank over either field is
$$
 \Theta_{\rho_0}\left(1+\frac{\eta d}{C}\right).
$$
The extra one is necessary because even integers cannot approximate all the diagonal ones with relative error below one.

Put $t=\max(q,\lceil\log(2/\rho_0)\rceil)$ and $m=1+\lfloor b/t\rfloor$. For a block of at most $m$ labels indexed from zero take
$$
 Z_{ijk}=2^{t(i-j)}[j=k].
$$
This is one slice, since its first factor is $2^{ti}$. It has denominator dividing $2^b$. Cancel the positive powers by $G$, and the strictly negative powers by $E$. For fixed $j=k$ the squared errors sum to at most $1/(4^t-1)\le\rho_0^2/2$. Use blocks on exactly $d'=\lceil\eta d/(1-\rho_0^2/2)\rceil\le d$ labels. Leave the other $d-d'$ labels to the error, at one squared unit each. All cross-block terms vanish. The total squared error is at most $d-d'(1-\rho_0^2/2)\le\rho^2 d$. This uses at most $\lceil d'/m\rceil$ slices and $m=\Omega_{\rho_0}(C)$. The factors are rational.

A slice can have a matrix factor of arbitrarily high rank. To obtain a comparable **ordinary rank** and single-triangle cost at the exponent level use the [progression-free blocks](digit-tradeoff.md#3-a-matching-construction).

## 5. Consequence for three-site wire budgets

For a sum of $s$ triangle restrictions with largest log volume $W$, the [singleton cuts](robust-diagonal.md#1-setup-and-cost) give
$$
 W+\tfrac32\log s\ \ge\ \tfrac32\log\left(\frac{\eta d}{36(1+b/q)}\right).
$$
The same estimate holds with auxiliary sites and unit distances between the three terminals. For the [cyclic Match3 promise](Robust/RobustNet.lean), $d=2^n$ with $3n+1$ to $3n+3$ input rows. A small network computing the rejection table on this promise therefore need not admit a cheap linear representation, even with both errors allowed.

This proof concerns one diagonal. It does not establish the general planar spectral theorem or a width lower bound for unrestricted attention. The [Lean proof](Robust/RobustNet.lean) covers a separate finite estimate.

[Finite checks](syndrome_check.py) · [Transcript](syndrome_check.txt). These exercise the collision identities, entropy budget, determinant bounds and matching construction.
