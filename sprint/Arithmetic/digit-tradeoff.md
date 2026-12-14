# The exponent of the two-error cost for one three-party diagonal

A [shorter proof](syndrome.md) gives a stronger finite slice-rank estimate. The independent argument below also explains the tensor-power method and its precision costs.

This note builds on the [bordered determinant proof](robust-diagonal.md). It determines the exponent when the Euclidean tolerance is a fixed positive fraction below one. The statement concerns tensors. The [small Match3 network](Robust/RobustNet.lean) is an application showing that this tensor cost can greatly exceed the cost of the network.

**Verification status.** This is a mathematical proof. The Lean files in this folder establish the [separate finite bound](robust-diagonal.md#2-the-finite-lean-result) with linear dependence on the denominator bits. They also verify [the rank-one construction](Robust/RankOne.lean) with the coarser energy bound $\|E\|_F^2\le m^3 4^{-t}$ and [the finite triangle packing](Robust/TriangleAP.lean) given progression-free labels. [Replay log](../../verification/robust.txt).

## Statement

Let $D_d$ be the three-way identity tensor on $d$ labels with integer $d\ge1$. Write
$$
 D_d=Z+G+E,\qquad 2^b Z\text{ integral},\quad
 G\in 2^q\mathbb Z^{d\times d\times d},\quad \|E\|_F\le \rho\sqrt d,
$$
where $q\ge1$, $b\ge0$ are integers, $0\le\rho<1$ and integrality is entrywise. Take slice and ordinary tensor rank over $\mathbb C$. Use the following parameters, with binary logs,
$$
 \eta=1-\rho^2,\quad C=1+b/q,\quad
 L=\max\{2,q,\lceil\log(2d^2/\eta)\rceil\},\qquad J=\lceil\log(8/\eta)\rceil.
$$

**Finite lower bound.** Every such $Z$ satisfies
$$
 \boxed{\operatorname{slice\,rank}(Z)\ge \frac{\eta\,d\,q}{8192\,J\,L\,C}.}
 \tag{1}
$$
The preceding [single-cutoff bound](robust-diagonal.md#3-a-stronger-bound-by-taking-powers) is better for small $C$. A [different proof](syndrome.md) using field descent removes both logarithmic losses. For fixed $\rho<1$ the new estimate loses at most one logarithmic factor in $d$ besides the linear factor $C$.

**Sharp exponent.** Suppose $0<\rho<1$ is fixed, $d\to\infty$, and $\log C/\log d\to\gamma\in[0,\infty]$. Then the minimum possible slice rank and the minimum possible ordinary tensor rank are both
$$
 d^{\max(0,1-\gamma)+o(1)}.
 \tag{2}
$$
The least logarithmic volume $W$ of a **single** triangle admitting such a restriction is
$$
 \tfrac32\max(0,1-\gamma)\log d+o(\log d).
 \tag{3}
$$
For $s$ terms measured by $W_{\max}+\tfrac32\log s$, the minimum has the same asymptotic value. The conclusions also hold for varying $0<\rho<1$ if $\log(1/\eta)=o(\log d)$ and $\log(1+\log(1/\rho))=o(\log d)$. In particular, inverse polynomial tolerance is allowed. At $\rho=0$ the slice rank is always at least $d$, no matter how large $b/q$ is, by the exact modular argument.

## 1. A graded truncation

The two-error [local argument](robust-diagonal.md#3-a-stronger-bound-by-taking-powers) uses balanced words to equalize the diagonal, kills repeated slices in a subspace of tiny relative dimension, then compares a real and a divisibility bound on the same determinant. We modify only its truncation. A correction with a short binary description can cost much less divisibility than $b+q$.

Use a subcube of size $m$ with positive diagonal $a_i$ of $T=Z+G$. Let $A$ be that diagonal, $a$ the geometric mean of the $a_i$, and $F=T-A$. Suppose $|F_{ijk}|<1$ on this subcube. Use the terminating signed binary expansion
$$
 F=\sum_{j=1}^b F_j,\qquad (F_j)_{ist}\in\{0,2^{-j},-2^{-j}\}.
$$
For one entry its nonzero digits all have the sign of that entry. Define nonnegative weights
$$
 W_{ist}=|F_{ist}|+\sum_{j=1}^b 2^{(q+j)/L}|(F_j)_{ist}|,\qquad
 M_i=\sum_{s,t} W_{ist}^2/a_i^2 .
$$
These $W_{ist}$ are used only for estimates and are unrelated to the wire volume $W$. We claim that the slice rank $R$ of the full tensor satisfies
$$
 R\ \ge\ \sum_i\frac{q-\log a_i}{q+b}
       -\frac{L}{2(q+b)}\sum_i\log(1+M_i).
 \tag{4}
$$

Take $k$ through multiples of $m$, use the same balanced words $\mathcal W$ of cardinality $D_0$, and expand $(T-\sum_j F_j)^{\otimes k}$. Retain a term when the **sum of the charges** $q+j$ over its selected $-F_j$ factors is at most $\beta k$. A retained $T$ factor costs zero at this stage. Call the retained tensor $P$.

For any fixed triple of words the absolute value of the discarded sum is at most $2^{-\beta k/L}$ times the product of the single-position majorants
$$
 |T_{ist}|+\sum_{j=1}^b 2^{(q+j)/L}|(F_j)_{ist}|.
$$
Indeed a discarded term has been multiplied by a factor greater than $2^{\beta k/L}$. The majorant on a diagonal position is $a_i$. Off the diagonal it is $W_{ist}$. For a fixed balanced first word, relax the other two type constraints. Summing squares therefore costs at most
$$
 2^{-2\beta k/L} a^{2k}\prod_i (1+M_i)^{k/m}.
$$
It follows that $\|P-a^k D_{\mathcal W}\|_F=o(a^k\sqrt{D_0})$ whenever
$$
 \beta>\frac{L}{2m}\sum_i\log(1+M_i).
$$

For $m=1$, the correction is zero and (4) follows directly from $a_1\ge2^{-b}$ when $R\ge1$, or $a_1\ge2^q$ when $Z=0$. Thus take $m\ge2$.

If (4) failed, choose such a $\beta$ and $\lambda>1/m$ with
$$
 \beta+(q+b)R\lambda<q-\log a.
$$
Take $l=\lceil\lambda k\rceil$. In the remaining $T$ factors expand $T=Z+G$. A term with more than $R(l-1)$ copies of $Z$ is killed by the symmetric-subspace argument. For every other term, keeping its $Z$ copies unexpanded, its binary divisibility exponent is at least
$$
 \nu=qk-\lfloor\beta k\rfloor-(q+b)R(l-1).
$$
Relative to the all-$G$ budget of $qk$, a $-F_j$ costs at most $q+j$, and a $Z$ costs at most $q+b$. The expansion used integer signs only. Sections [3.2–3.4](robust-diagonal.md#32-few-linear-conditions-kill-repeated-slices) now imply $\limsup \nu/k\le\log a$, a contradiction. This proves (4).

## 2. Choosing the subcube

For the full table again let $a_i=T_{iii}$, $z_i=2a_i-a_i^2$, $w_i=1-a_i/2$ and $f_i=\sum_{(s,t)\ne(i,i)}|T_{ist}|^2$. Since $\sum_i(z_i-f_i)\ge\eta d$, the indices with $z_i>f_i$ and $z_i\ge\eta/2$ have total $z_i$ at least $\eta d/2$. They satisfy $\eta/4\le a_i<2$, $w_i>0$ and $f_i<z_i\le1$. Group them in the $J$ consecutive intervals $[c,2c)$ starting at $c=\eta/4$. Some class $I$ has total $z_i$ at least $\eta d/(2J)$.

For $i\in I$ all the off-diagonal entries in its full row have magnitude below one. Put $\xi=1/L\le1/2$. An entry of magnitude $x\in(0,1)$ has first nonzero binary digit at position $j_0$ with $2^{-j_0}\le x$. Since $q\le L$,
$$
 W_{ist}\le x+\frac{2\,2^{-(1-\xi)j_0}}{1-2^{-(1-\xi)}}
 \le 8 x^{1-\xi}.
$$
This also holds for $x=0$. By concavity, the sum of the squared weights in the full row satisfies
$$
 \sum_{s,t} W_{ist}^2
 \le64 d^{2\xi} f_i^{1-\xi}
 \le64 z_i(d^2/z_i)^\xi\le128 z_i.
 \tag{5}
$$
The final step uses $z_i\ge\eta/2$ and the choice of $L$.

Retain each index of $I$ independently with probability $\pi=cq/(512L)$. Apply (4) to the resulting subcube, using zero on the right for the empty cube. Every off-diagonal position requires at least two selected indices. Using $\log_2(1+x)\le2x$ for $x\ge0$, (5), $z_i=2a_i w_i$ and $(q-\log a_i)/(q+b)\ge w_i/C$, we obtain
$$
 \begin{aligned}
 R&\ge \frac{\pi}{C}\sum_{i\in I}w_i-
        \frac{L\pi^2}{q+b}\sum_{i\in I}\frac{128z_i}{a_i^2}\\
  &\ge \left(\frac{\pi}{C}-\frac{256L\pi^2}{c(q+b)}\right)\sum_{i\in I}w_i
   = \frac{\pi}{2C}\sum_{i\in I}w_i\\
  &\ge\frac{q}{4096LC}\sum_{i\in I}z_i.
 \end{aligned}
$$
This proves (1). If $Z=0$, every diagonal of $G$ is even, forcing $\|E\|_F^2\ge d$. Thus rank is at least one. Since $L/q\le O(1+\log d+\log(1/\eta))$, it proves the lower exponent in (2). The [singleton cut bound](robust-diagonal.md#1-setup-and-cost) proves the lower bound in (3).

## 3. A matching construction

We include the size estimate for the progression-free sets used twice below. For an interval of size $H$ choose $r=\lfloor\sqrt{\log H}\rfloor$ and $s=\lfloor H^{1/r}/2\rfloor$. Take $r$ base-$2s$ digits in $[0,s)$. A class with constant sum of squared digits has size at least $s^r/(r(s-1)^2+1)=H^{1-o(1)}$. In a three-term progression, the digit equation holds componentwise without carries. Strict convexity forces all three digit vectors to coincide. Thus $m$ progression-free integers can be put in $[0,H)$ for $H=m^{1+o(1)}$. For the inverse estimate one may first fix any $\epsilon>0$, take $H=\lceil m^{1+\epsilon}\rceil$, then let $\epsilon$ decrease after taking the large-size limit.

**One rank-one block.** Choose $m$ such integers $c_i$. Let
$$
 t=\max\{q,\lceil\log(2\sqrt m/\rho)\rceil\},\qquad
 Z_{ijk}=2^{t(c_i+c_j-2c_k)} .
$$
This is a product of three vectors. It equals one precisely on the diagonal. Cancel the positive powers by $G=-Z$ on those entries and the negative powers by $E=-Z$ on theirs. Then $2^{2Ht} Z$ is integral and $G$ is divisible by $2^q$. For each fixed $k$ and positive deficit $a=2c_k-c_i-c_j$, at most $m$ pairs realize it. Hence $\|E\|_F^2/m\le m/(4^t-1)\le\rho^2$.

**Blocking.** If $\gamma>0$, fix $0<\alpha<\min(\gamma,1)$ and take $m=\lfloor d^\alpha\rfloor$. The required denominator is $2Ht=q\,d^{\alpha+o(1)}\le b$ for all sufficiently large $d$. Divide the $d$ labels into blocks of at most $m$, and use the previous construction in each, using zeros on cross-block entries. The last block can use a subset of the same integers and the same $t$. The squared errors add and the tensor has ordinary rank at most $\lceil d/m\rceil$. Taking the exponent limit and then increasing $\alpha$ gives the upper half of (2). If $\gamma=0$ use the exact diagonal. In the case $\gamma=1$ this limiting argument yields rank $d^{o(1)}$, with no assertion that it must be constant.

**One triangle for all blocks.** A diagonal on $r$ labels is a local restriction of a triangle with all three edge alphabets of size $r^{1/2+o(1)}$ for growing $r$. Take integers $x\in[0,H)$ and $h$ in a progression-free subset of $[0,H)$. For each pair take these three wire labels
$$
 (u,v,w)=(x,\ x+h,\ x+2h).
$$
Choose any $r$ of them when $H|\mathcal A|\ge r$, possible with $H=r^{1/2+o(1)}$ and $\mathcal A$ the progression-free set. Each label is below $3H$. The three sites accept only the chosen incident pairs $(u,v)$, $(v,w)$ and $(u,w)$ respectively. Each accepted pair identifies its triangle uniquely. A global assignment with all three pairs accepted has step sizes satisfying $h_1+h_2=2h_3$, so all three steps agree, and then all three pairs identify the same triangle. Conversely every chosen triangle contributes exactly once. This realizes the diagonal. Replace each of its local basis vectors by the corresponding vector from a rank-$r$ expansion. The result is the desired tensor with $W\le3\log(3H)$. For bounded $r$ one can use bounded dimensions. This completes (3).

### When the allowed error approaches one

There is a further range where the exponent can be read off exactly. Suppose $\eta=1-\rho^2=d^{-\theta+o(1)}$ with fixed $\theta>0$ and $\log C/\log d\to\gamma\ge0$. The minimum rank exponent in (2) becomes $\max(0,1-\theta-\gamma)$, and the wire coefficient in (3) becomes $\tfrac32\max(0,1-\theta-\gamma)$. Indeed (1) loses at most $O((\log d)^2)$ beyond $C/\eta$, and the rank is at least one. For the upper bound keep $d'=\lceil 2\eta d\rceil\le d$ labels, using only residual error on the other diagonal entries. A squared relative error of at most $1/2$ on the retained block suffices. When $\theta\ge1$, $d'=d^{o(1)}$ and the exact retained diagonal already works. Otherwise apply the fixed-tolerance construction on $d'=d^{1-\theta+o(1)}$ labels, with $\log C/\log d'\to\gamma/(1-\theta)$. Extend each factor by zero outside this block. Neither multiplication of the rank nor any extra wires are needed.

## 4. Specialization to Match3

For the one-head network in [the verified example](Robust/RobustNet.lean), $d=2^n$ and $N=3n+1+l$ with at most two fillers. At fixed error below one and $b/q$ polynomial in $N$, the bound is
$$
 W_{\max}+\tfrac32\log s\ \ge\ \tfrac32 n-O(\log N).
$$
For $1+b/q=2^{\gamma n}$ with $0<\gamma<1$ the lower bound from (1) is $\tfrac32(1-\gamma)n-O(\log N)$, with matching leading coefficient by (3). This charges the representation of the decoded rejection table. The network itself uses $O(\log N)$ cost on the promise. A black-box conversion from such networks to inexpensive restrictions with both errors controlled therefore fails. The construction permits large intermediate coefficients in a tensor restriction. It is not an attention implementation with those coefficients, and it makes no claim about all-input correctness of a Match3 solver.

[Finite checks](robust_check.py) cover digit charges, coefficient cancellation and the two progression-free constructions.
