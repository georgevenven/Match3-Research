# Relative approximation of a logarithm modulo a subspace

This lemma controls weighted sums arbitrarily close to a common nonzero value. The input is a finite set $Y$, real numbers $a_y\in[-1,1]$ and an arbitrary subspace $V_0\subseteq\mathbb R^Y$ of dimension $d$. Let
$$
 f(t)_y=\ln(1-ta_y),\qquad |t|\le1-N^{-b}
$$
with fixed $b>0$, $N$ sufficiently large, and $d=O(\ln N)$. Fix a constant $c>0$.

**Lemma.** There is a subspace $V\supseteq V_0$ of dimension $\operatorname{polylog}(N)$ with
$$
 \operatorname{dist}_\infty(f(t),V)\le
 N^{-c}\operatorname{dist}_\infty(f(t),V_0)
 \quad\text{for every such }t.                                      \tag{1}
$$
It needs no lower bound on the separation of distinct $a_y$. If $V_0$ is specified by known coordinate functions, the additional functions defining $V$ can be specified by naming only $O(d+1)$ labels, given the lists of possible coordinate values and $N,b,c$. The receiver can evaluate these functions, even on a label outside $Y$, using arbitrary defaults where necessary.

**Proof.** First adjoin the constants as a generator, which can only decrease the right side of (1). In what follows $V_0$ denotes this enlarged space. Use $k=d+2\ge2$ even when the adjoined generator is redundant. Here $d$ is the original dimension, or an upper bound on the number of generators in a known generating list. A dimension bound instead of an exact dimension also works. If there are fewer than $k$ distinct numbers, use their equality indicators and the conclusion is exact. Otherwise select $k$ labels greedily, starting anywhere and always taking a label whose number is farthest from the set already selected. Write their distinct numbers as $a_1,\ldots,a_k$. The successive distances are nonincreasing. Let $\delta$ be the last such distance capped at one. Pairwise distances are at least $\delta$, and if $\delta<1$ every number is within $\delta$ of some selected number. Ties can be settled in the public order on labels. Send the labels in greedy order so the receiver recovers $\delta$ and the grouping below. Fewer than $k$ labels signal the exact case, with one label for each distinct number.

Choose real $\lambda_i$, with $\sum|\lambda_i|=1$, annihilating the restrictions of $V_0$ to the selected labels. A deterministic nullspace convention uses only the selected labels. Let
$$
 H(t)=\sum_{i=1}^k\lambda_i\ln(1-ta_i).
$$
Thus $\sum\lambda_i=0$. We have $|H(t)|\le\operatorname{dist}_\infty(f(t),V_0)$ and
$$
 H'(t)=\frac{P(t)}{\prod_i(1-ta_i)},\qquad
 P(t)=-\sum_i\lambda_i a_i\prod_{j\ne i}(1-ta_j).
$$
The degree of $P$ is at most $k-2$, since $\sum\lambda_i=0$. For an $i$ with $|\lambda_i|\ge 1/k$,
$$
 \big|a_i^{k-2}P(1/a_i)\big|
     =|\lambda_i|\prod_{j\ne i}|a_i-a_j|\ge\delta^{k-1}/k .
$$
This follows by substitution for $a_i\ne0$ and directly at zero by interpreting the left side as the magnitude of the coefficient of $t^{k-2}$. In that case the terms with $j\ne i$ give the common factor $\prod_{j\ne i}a_j$ up to sign, times $\sum_{j\ne i}\lambda_j=-\lambda_i$. Since $|a_i|\le1$, at least one coefficient has magnitude at least $\delta^{k-1}/k^2$.

Let $\mathcal E$ consist of the endpoints of the parameter interval, the real parts of all complex roots of $P$ clipped to the interval, and all zeros of $H$ there. This set has at most $2k-1$ points, since $P$ is nonzero and Rolle's theorem bounds the zeros of $H$. For $t$ in the interval let $r=\min(1,\operatorname{dist}(t,\mathcal E))$. If $r>0$, throughout $[t-r/2,t+r/2]$ the derivative has constant sign and
$$
 |H'(u)|\ge \frac{\delta^{k-1}}{k^2 2^k}(r/6)^{k-2}.
$$
In fact for a complex root $\alpha$, $|u-\alpha|\ge r/2$ and $1+|\alpha|\le 2+|u-\alpha|$. Hence $|u-\alpha|/(1+|\alpha|)\ge r/6$. The greatest coefficient of $P$ is bounded above by the leading coefficient in modulus times $\prod_\alpha(1+|\alpha|)$, and the denominator of $H'$ is at most $2^k$. Integrate over the half interval in the direction in which $|H|$ decreases. The interval contains no zero, so
$$
 |H(t)|\ge(\delta r/(24 k))^{k}.                                    \tag{2}
$$

Put $D_0=\max(1,b,c)$ and $\xi=N^{-4D_0}$. We use two families of ordinary Taylor expansions, retaining degrees through $m=\lceil100D_0 k\ln N\rceil$. All constants below hold for large enough $N$.

* For every $e\in\mathcal E$ include the sender vectors $f(e)$ and $(a_y/(1-ea_y))^j$ for $1\le j\le m$. If $r\le\xi$ this approximates $f(t)$ with error at most $2(N^b r)^{m+1}$ via $\ln(1-z)=-\sum_{j\ge1}z^j/j$. At $r=0$ the answer is exact.
* If $\delta\le\xi$, group all labels by the nearest selected number. For each group $i$ include $(a_y-a_i)^j$, $0\le j\le m$, masked to the group. This approximates $f(t)$ with error at most $2(N^b\delta)^{m+1}$ for the whole parameter interval by expanding in the sender variable.
* To obtain a uniform absolute approximation, cover the parameter interval by $O_b(\ln N)$ subintervals, each with a center $e$ satisfying $|t-e|\le(1-|e|)/2$. For example split each half by dyadic distances to the closer endpoint of $[-1,1]$ and take midpoints. Include the vectors in the first bullet for each such center. This gives error at most $2^{-m}$.

Let $v=\min(\delta,r)$. When $0<v\le\xi$ one of the first two expansions gives error at most $2v^{(m+1)/2}$, since $N^b v\le\sqrt v$. This is at most $N^{-c}(v^2/(24k))^k$. If $v>\xi$ the third approximation is within $N^{-c}(\xi^2/(24k))^k$. Both are bounded by $N^{-c}|H(t)|$ by (2). All vectors are defined with only the selected labels, their $V_0$ coordinates, and public parameters. The total dimension is $O(d+(k+\ln N)(m+1))$. This proves (1).
