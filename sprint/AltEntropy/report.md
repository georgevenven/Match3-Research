# Refutation of the Alternation-Entropy Conjecture via Subcritical Dyadic Trees

## Executive Summary

Let $P$ be a probability distribution on $\{0,1\}^n$, let $U, V \sim P$ be i.i.d., and let $A = A(U, V)$ be the number of sign changes in the sequence $(U_i - V_i)_{i=1}^n \in \{-1, 0, +1\}^n$ after removing all zeros.

We **disprove all three targets** (polylogarithmic MGF bound, polylogarithmic exponential-tail bound, and any polynomial-power improvement $O(n^{1/2-\varepsilon}(s+1)^{O(1)}\operatorname{polylog} n)$ beyond $O(\sqrt{n(s+1)}\operatorname{polylog} n)$):

1. **Sharp counterexample for $L = \Theta(\log^c n)$ with $c \ge 2$ (including $c=2$ and $c=3$):** For every sufficiently large $n$ and every $s \ge 1$ (and also at $s = 0$ literally for the tail condition), there exists an explicit distribution $P$ on $\{0,1\}^n$ satisfying
   $$\ln \mathbb{E}\!\left[\exp\!\left(\frac{A}{L}\right)\right] \le s \qquad\text{and}\qquad \Pr[A > t] \le \exp\!\left(s - \frac{t}{L}\right) \;\;\forall t \ge 0,$$
   whose Shannon entropy (in bits) satisfies
   $$H(P) = \Omega\!\left(\min\!\left(n,\; \sqrt{n(s+1)L}\right)\right) = \Omega\!\left(\min\!\left(n,\; \sqrt{n(s+1)}\,(\log n)^{c/2}\right)\right).$$
   In particular, **no** power improvement below $\sqrt{n(s+1)}$ is possible—even the $(\log n)^{c/2}$ factor matches the mean-only scaling $\sqrt{n \cdot \mathbb{E}[A]}$ up to constants.
2. **Even at $c = 1$ ($L = \ln n$):** We obtain $H(P) \ge \Omega\!\left(\sqrt{n(s+1)\ln n}\cdot \exp(-3.47\sqrt{\ln n})\right) = n^{1/2 - o(1)}\sqrt{s+1}$, still ruling out any $n^{1/2-\varepsilon}$ bound.
3. **Even with no polylog slack ($L = 1$):** There is an explicit family on $\{0,1\}^n$ with $\mathbb{E}[\exp(A)] \le 5$ (so $\Pr[A > t] \le 5 e^{-t}$ for all $t \ge 0$) and $H(P) = \Omega(n^{\log_2(1.08)}) = \Omega(n^{0.1110})$ (and $\Omega(n^{0.1728})$ with a multi-block variant).
4. **Contrast with the worst-case (almost-sure) regime:** If $A(u,v) \le k$ for *all* $u,v \in \operatorname{supp}(P)$, then $\operatorname{supp}(P)$ cannot shatter any $(k+2)$-subset of $[n]$ (otherwise $(1,0,1,0,\dots)$ and $(0,1,0,1,\dots)$ on that subset would force $A \ge k+1$), so by Sauer–Shelah $|\operatorname{supp}(P)| \le \sum_{j=0}^{k+1}\binom{n}{j}$ and $H(P) \le (k+1)\log_2(n+1)$. The sharp gap between worst-case ($O(k\log n)$) and exponential-tail ($\Omega(\sqrt{n(s+1)L})$) arises because a fractal construction turns block collisions into a **subcritical Galton–Watson branching process**.

---

## 1. The Recursive 3-State Binary-Tree Construction

Fix an integer leaf block length $m \ge 1$ and a parameter $p \in (1/2, 1/\sqrt{2})$. Define
$$q_1 = q_2 = 1 - p, \qquad q_{12} = 2p - 1.$$
Since $1/2 < p < 1$, we have $q_1, q_2, q_{12} > 0$ and $q_1 + q_2 + q_{12} = 1$.

Define a sequence of distributions $Q_d$ on $\{0,1\}^{m 2^d}$ for $d = 0, 1, 2, \dots$ inductively:
- **Base case ($d = 0$):** $Q_0 = \mathrm{Uniform}(\{0,1\}^m)$.
- **Recursive step ($d \ge 1$):** Independently draw a mode $T \in \{\{1\}, \{2\}, \{1, 2\}\}$ with probabilities $(q_1, q_2, q_{12})$ and two i.i.d. strings $X_1, X_2 \sim Q_{d-1}$ of length $h := m 2^{d-1}$. Output
  $$U = \begin{cases}
    (X_1,\; 1^h) & \text{if } T = \{1\}, \\
    (0^h,\; X_2) & \text{if } T = \{2\}, \\
    (X_1,\; X_2) & \text{if } T = \{1, 2\}.
  \end{cases}$$

### Lemma 1 (Entropy Lower Bound)
For every $d \ge 0$, the base-2 Shannon entropy of $Q_d$ satisfies
$$H(Q_d) \ge m (2p)^d.$$

*Proof.* For $d = 0$, $H(Q_0) = m$. For $d \ge 1$, conditioning reduces entropy, so
$$H(Q_d) = H(U) \ge H(U \mid T) = q_1 H(X_1) + q_2 H(X_2) + q_{12} H(X_1, X_2) = (q_1 + q_2 + 2 q_{12}) H(Q_{d-1}).$$
Since $q_1 + q_2 + 2 q_{12} = 2(1-p) + 2(2p-1) = 2p$, induction yields $H(Q_d) \ge m (2p)^d$. $\square$

### Lemma 2 (Deterministic Sign-Change Recursion)
Let $U, V \in \{0,1\}^{m 2^d}$ ($d \ge 1$) be generated from modes $T, S \in \{\{1\}, \{2\}, \{1, 2\}\}$ and sub-strings $(X_1, X_2)$ and $(Y_1, Y_2)$ respectively. Then:
1. If $(T, S) \in \{(\{1\}, \{2\}), (\{2\}, \{1\})\}$, then $A(U, V) = 0$.
2. If $(T, S) = (\{1\}, \{1\})$, then $A(U, V) = A(X_1, Y_1)$.
3. If $(T, S) = (\{2\}, \{2\})$, then $A(U, V) = A(X_2, Y_2)$.
4. If $(T, S) \in \{(\{1\}, \{1, 2\}), (\{1, 2\}, \{1\})\}$, then $A(U, V) \le A(X_1, Y_1) + 1$.
5. If $(T, S) \in \{(\{2\}, \{1, 2\}), (\{1, 2\}, \{2\})\}$, then $A(U, V) \le A(X_2, Y_2) + 1$.
6. If $(T, S) = (\{1, 2\}, \{1, 2\})$, then $A(U, V) \le A(X_1, Y_1) + A(X_2, Y_2) + 1$.

*Proof.* For any concatenation $w = (w^{(1)}, w^{(2)}) \in \{-1, 0, +1\}^*$, deleting zeros gives the concatenation of the nonzero subsequences of $w^{(1)}$ and $w^{(2)}$, which introduces at most one sign change at the junction, so $A(w) \le A(w^{(1)}) + A(w^{(2)}) + 1$; moreover, if one half is identically $0$ then $A(w)$ equals the alternation count of the other half, and any coordinatewise $\ge 0$ or $\le 0$ sequence has $0$ sign changes. Checking $U - V$ in each case:
- $(\{1\}, \{2\})$: $U - V = (X_1,\; 1^h - Y_2) \ge 0$ coordinatewise, so $A(U, V) = 0$ (and symmetrically for $(\{2\}, \{1\})$).
- $(\{1\}, \{1\})$: $U - V = (X_1 - Y_1,\; 0^h)$, so $A(U, V) = A(X_1, Y_1)$.
- $(\{2\}, \{2\})$: $U - V = (0^h,\; X_2 - Y_2)$, so $A(U, V) = A(X_2, Y_2)$.
- $(\{1\}, \{1, 2\})$: $U - V = (X_1 - Y_1,\; 1^h - Y_2)$ with $1^h - Y_2 \ge 0$, so $A(U, V) \le A(X_1, Y_1) + 0 + 1$ (and symmetrically for $(\{1, 2\}, \{1\})$).
- $(\{2\}, \{1, 2\})$: $U - V = (-Y_1,\; X_2 - Y_2)$ with $-Y_1 \le 0$, so $A(U, V) \le 0 + A(X_2, Y_2) + 1$ (and symmetrically for $(\{1, 2\}, \{2\})$).
- $(\{1, 2\}, \{1, 2\})$: $U - V = (X_1 - Y_1,\; X_2 - Y_2)$, so $A(U, V) \le A(X_1, Y_1) + A(X_2, Y_2) + 1$. $\square$

### Lemma 3 (Explicit MGF Fixed Point)
For any $\lambda > 0$, let $M_d := \mathbb{E}_{U,V \sim Q_d}[\exp(\lambda A(U, V))]$. Then for every $d \ge 1$,
$$M_d \le F_\lambda(M_{d-1}), \qquad F_\lambda(M) := 2 q_1^2 + 2 q_1^2 M + 4 q_1 q_{12} e^\lambda M + q_{12}^2 e^\lambda M^2.$$
Furthermore, whenever $\lambda \in (0, 1/100]$, setting
$$\delta := 2\sqrt{\lambda}, \qquad p := \frac{1 - \delta}{\sqrt{2}}, \qquad M^* := 1 + 4\sqrt{\lambda}, \qquad m := \left\lfloor \frac{1}{\sqrt{\lambda}} \right\rfloor,$$
we have $M_d \le M^*$ (and hence $\ln M_d \le 4\sqrt{\lambda}$) for **every** $d \ge 0$.

*Proof.* The recurrence $M_d \le F_\lambda(M_{d-1})$ follows immediately from Lemma 2 by conditioning on $(T, S)$ and using the independence of $(X_1, Y_1)$ and $(X_2, Y_2)$. Note that $F_\lambda$ is increasing on $[0, \infty)$.

Write $M^* = 1 + \varepsilon$ with $\varepsilon = 2\delta = 4\sqrt{\lambda}$, and $a := e^\lambda - 1$. Using the identities
$$2 q_1^2 + 2 q_1^2 + 4 q_1 q_{12} + q_{12}^2 = (2 q_1 + q_{12})^2 = 1$$
and
$$2 q_1^2 + 4 q_1 q_{12} + 2 q_{12}^2 = 2(q_1 + q_{12})^2 = 2 p^2 = (1 - \delta)^2 = 1 - 2\delta + \delta^2,$$
we expand directly:
$$F_\lambda(1 + \varepsilon) - (1 + \varepsilon) = (-2\delta + \delta^2)\varepsilon + q_{12}^2 \varepsilon^2 + a\!\left[4 q_1 q_{12}(1 + \varepsilon) + q_{12}^2 (1 + \varepsilon)^2\right].$$
For $\lambda \le 1/100$:
- $\delta = 2\sqrt{\lambda} \le 0.2$, so $-2\delta + \delta^2 \le -1.8\delta$, and $(-2\delta + \delta^2)\varepsilon \le -3.6\delta^2 = -14.4\lambda$.
- $p < 1/\sqrt{2}$ gives $q_{12} = 2p - 1 < \sqrt{2} - 1 < 0.415$, so $q_{12}^2 < 0.18$ and $q_{12}^2 \varepsilon^2 < 0.18 (4\delta^2) = 2.88\lambda$.
- $4 q_1 q_{12} + q_{12}^2 = (2q_1 + q_{12})^2 - 4 q_1^2 = 1 - 4 q_1^2 \le 1$, and $\varepsilon \le 0.4$ implies $(1 + \varepsilon)^2 \le 1.96 < 2$, so the bracketed factor is at most $2$. Since $a = e^\lambda - 1 \le 1.01\lambda$ for $\lambda \le 0.01$, the third term is at most $2.02\lambda$.

Summing gives
$$F_\lambda(M^*) - M^* \le (-14.4 + 2.88 + 2.02)\lambda = -9.5\lambda < 0.$$
Finally, for $d = 0$, every pair $u, v \in \{0,1\}^m$ satisfies $A(u,v) \le m - 1 < m \le 1/\sqrt{\lambda}$, so
$$M_0 \le \exp(\lambda m) \le \exp(\sqrt{\lambda}) < 1 + 2\sqrt{\lambda} < M^*$$
(since $\sqrt{\lambda} \le 0.1$ and $e^x < 1 + 2x$ on $(0, 0.1]$). By induction, $M_d \le M^*$ for all $d \ge 0$, and $\ln M_d \le \ln(1 + 4\sqrt{\lambda}) \le 4\sqrt{\lambda}$. $\square$

---

## 2. Main Theorems and Corollaries

### Theorem 1 (General Scale $L \ge 100$ and Budget $s \ge 1$)
For every integer $n \ge 2$, every real $L \ge 100$, and every $s \ge 1$, there exists a distribution $P$ on $\{0,1\}^n$ such that
$$\ln \mathbb{E}_{U,V \sim P}\!\left[\exp\!\left(\frac{A(U, V)}{L}\right)\right] \le s, \qquad \Pr_{U,V \sim P}[A(U, V) > t] \le \exp\!\left(s - \frac{t}{L}\right) \;\;\forall t \ge 0,$$
and
$$H(P) \ge \begin{cases}
  n & \text{if } s L \ge n, \\
  0.21\,\sqrt{n s L}\,\exp\!\left(-\dfrac{3.47 \ln n}{\sqrt{L}}\right) & \text{if } s L < n.
\end{cases}$$

*Proof.* If $s L \ge n$, take $P = \mathrm{Uniform}(\{0,1\}^n)$: then $H(P) = n$ and $A(U, V) \le n - 1 < n$, so $\ln \mathbb{E}[\exp(A/L)] \le n/L \le s$.

Now assume $s L < n$. Set $\lambda := 1/L \le 1/100$, and let $Q_r$ be the distribution of Lemma 3 with $m = \lfloor \sqrt{L} \rfloor \ge 10$, $\delta = 2/\sqrt{L}$, and $p = (1-\delta)/\sqrt{2}$. Set
$$k := \left\lfloor \frac{s\sqrt{L}}{5} \right\rfloor \ge 2 \qquad (\text{since } s \ge 1,\; \sqrt{L} \ge 10).$$
Then $k m \le \frac{s L}{5} < \frac{n}{5} < n$. Choose $r := \lfloor \log_2(n / (k m)) \rfloor \ge 2$, so $n' := k m 2^r \in (n/2, n]$. Define $P$ on $\{0,1\}^n$ as the $k$-fold i.i.d. concatenation $Q_r^{\otimes k}$ on the first $n'$ bits, padded with $0^{n-n'}$ on the remaining $n - n'$ bits.

1. **MGF and tail bound:** Padding with zeros does not affect $A(U, V)$. For $U = (U^{(1)}, \dots, U^{(k)}, 0^{n-n'})$ and $V = (V^{(1)}, \dots, V^{(k)}, 0^{n-n'})$, the concatenation bound gives $A(U, V) \le (k - 1) + \sum_{j=1}^k A(U^{(j)}, V^{(j)})$. By independence across the $k$ blocks and Lemma 3,
   $$\ln \mathbb{E}[\exp(A(U, V)/L)] \le \frac{k - 1}{L} + k \ln M_r \le k\!\left(\frac{1}{L} + \frac{4}{\sqrt{L}}\right) \le \frac{5 k}{\sqrt{L}} \le s.$$
   Markov's inequality immediately yields $\Pr[A > t] = \Pr[e^{A/L} > e^{t/L}] \le \mathbb{E}[e^{A/L}] e^{-t/L} \le \exp(s - t/L)$ for all $t \ge 0$.

2. **Entropy bound:** By additivity of entropy on independent blocks and Lemma 1,
   $$H(P) = k H(Q_r) \ge k m (2p)^r = k m \cdot 2^{r/2}(1 - \delta)^r = \sqrt{n' \cdot k m}\,(1 - \delta)^r.$$
   Here $n' > n/2$, and since $s\sqrt{L}/5 \ge 2$ and $\sqrt{L} \ge 10$ we have $k \ge \frac{s\sqrt{L}}{10}$ and $m \ge \frac{9\sqrt{L}}{10}$, so $k m \ge \frac{9}{100} s L$. Finally, since $r \le \log_2 n = \frac{\ln n}{\ln 2}$ and $\delta = \frac{2}{\sqrt{L}} \le 0.2$ (where $1 - x \ge e^{-1.2 x}$ on $[0, 0.2]$),
   $$(1 - \delta)^r \ge \exp\!\left(-1.2 \cdot \frac{2}{\sqrt{L}} \cdot \frac{\ln n}{\ln 2}\right) \ge \exp\!\left(-\frac{3.47 \ln n}{\sqrt{L}}\right).$$
   Combining the prefactors gives $\sqrt{\frac{1}{2} \cdot \frac{9}{100}} = \frac{3}{10\sqrt{2}} > 0.212 > 0.21$. $\square$

### Corollary 1 (Refutation for $L = \Theta(\log^c n)$ with $c = 2, 3$ and $c = 1$)
- **$c = 2$ ($L = \ln^2 n$, $n \ge e^{10}$):** $\frac{\ln n}{\sqrt{L}} = 1$, so $H(P) \ge 0.0065 \min(n, \sqrt{n s}\ln n)$ with $\ln \mathbb{E}[\exp(A/\ln^2 n)] \le s$. (Numerically, tuning $\delta = 1/\sqrt{L}$ raises the constant to $> 0.176 \sqrt{n(s+1)}\ln n$.)
- **$c = 3$ ($L = \ln^3 n$, $n \ge e^5$):** $\frac{\ln n}{\sqrt{L}} = (\ln n)^{-1/2} \to 0$, so $H(P) \ge (0.21 - o(1))\min(n, \sqrt{n s}(\ln n)^{3/2})$.
- **Any log base:** Replacing $\ln n$ by $C \log_b n$ multiplies $L$ by a constant, changing only the constant in $\exp(-3.47 \ln n / \sqrt{L})$ when $c \ge 2$.
- **$c = 1$ ($L = \ln n$, $n \ge e^{100}$):** $H(P) \ge 0.21 \sqrt{n s \ln n}\,\exp(-3.47\sqrt{\ln n}) = n^{1/2 - O(1/\sqrt{\ln n})}\sqrt{s}$, still refuting any $n^{1/2 - \varepsilon}$ bound.

### Corollary 2 (Literally $s = 0$ in the Exponential-Tail Formulation)
For every $L \ge 200$ and $n \ge 2$, let $P_1$ be the distribution of Theorem 1 with scale $L' = L/2 \ge 100$ and budget $s' = \ln 4 \approx 1.386$, so $\mathbb{E}_{P_1}[\exp(2 A / L)] \le 4$. Define the mixture
$$P' := \tfrac{1}{2} \delta_{0^n} + \tfrac{1}{2} P_1.$$
Whenever at least one of $U, V \sim P'$ equals $0^n$ (probability $3/4$), we have $A(U, V) = 0$. Therefore:
- For $0 \le t \le L$: $\Pr_{P'}[A > t] \le \Pr_{P'}[A \ge 1] \le \frac{1}{4} < e^{-1} \le \exp(-t/L)$.
- For $t > L$: $\Pr_{P'}[A > t] \le \frac{1}{4}\Pr_{P_1}[A > t] \le \frac{1}{4}\cdot 4 e^{-2t/L} \le \exp(-t/L)$.

Thus $\Pr_{P'}[A > t] \le \exp(-t/L)$ holds for **every** $t \ge 0$ (literally $s = 0$), while $H(P') \ge \frac{1}{2} H(P_1) = \Omega\!\left(\min(n, \sqrt{n L})\right)$ for $L = \Theta(\log^c n)$, $c \ge 2$.

### Theorem 2 (Polynomial Entropy Even at Scale $L = 1$)
Even with **no** polylogarithmic slack ($\lambda = 1$, $L = 1$), the same 3-state binary tree $Q_r$ with $m = 1$ and $p = 0.54$ ($q_1 = q_2 = 0.46$, $q_{12} = 0.08$) satisfies
$$F_1(5) = 2(0.46)^2 + 2(0.46)^2(5) + 4(0.46)(0.08)e(5) + (0.08)^2 e(25) = 4.97478\ldots < 5.$$
Since $M_0 = 1 < 5$ ($1$-bit strings have $A = 0$ identically), induction yields $\mathbb{E}_{Q_r}[\exp(A)] \le 5$ and $\Pr_{Q_r}[A > t] \le 5 e^{-t}$ for all $t \ge 0$ and all $r \ge 0$, while for $n = 2^r$ (and general $n$ via zero-padding),
$$H(Q_r) \ge (1.08)^r = \Omega\!\left(n^{\log_2 1.08}\right) = \Omega\!\left(n^{0.1110}\right).$$
(A $B$-block recursive variant with $d = 2, B = 55$ achieves $\mathbb{E}[\exp(A)] \le e^3$ and $H = \Omega(n^{\log 2 / \log 55}) = \Omega(n^{0.1728})$.)

---

## 3. Structural Mechanism and Implications for Scalar Match3

1. **Why the 1-level counterexample fails under an exponential tail, while the dyadic tree succeeds:** In the 1-level prefix-shift family ($1^J X 0^{n-J-k}$), all $k$ random bits sit in a single block; a collision occurs with probability $\Theta(k/n)$ and yields $A = \Theta(k)$ all at once, so $\mathbb{E}[e^{A/L}] \ge \Omega((k/n) e^{\Omega(k/L)})$ forces $k = O(L(s + \log n))$. In contrast, our dyadic tree distributes entropy across $r = \Theta(\log n)$ scales. At each node, the expected number of colliding child blocks between two i.i.d. samples $U, V$ is $\mu = 2 p^2 = (1 - \delta)^2 < 1$, so the tree of colliding blocks is a **subcritical Galton–Watson process**. Its total progeny—and hence $A(U, V)$—has an exponential tail of scale $\Theta(1/\delta^2) = \Theta(L)$, while the per-level entropy multiplier $2p = \sqrt{2}(1-\delta)$ accumulates to $\sqrt{n}$ across $r = \log_2 n$ levels.
2. **Why $\sqrt{n(s+1)L}$ is the natural barrier of this class:** At any branching node with $B$ blocks activated with marginal probabilities $p_1, \dots, p_B$, entropy scales by $\sum_b p_b$ while expected collisions scale by $\sum_b p_b^2$; Cauchy–Schwarz forces $\sum_b p_b \le \sqrt{B \sum_b p_b^2} \le \sqrt{B}$ whenever the collision process is subcritical, pinning the entropy exponent at $1/2$.
3. **Consequence for scalar Match3:** No purely combinatorial/distributional inequality deducing $H(P) \ll \sqrt{n(s+1)}(\log n)^{c/2}$ from the law of $A(U, V)$ (even from $\mathbb{E}[\exp(A/\log^c n)] = O(1)$ or $\mathbb{E}[\exp(A)] = O(1)$) exists. Improving the arbitrary-depth scalar Match3 lower bound beyond the quadratic/$\sqrt{n}$ recursion bottleneck requires using structure of the readout distribution $P$ beyond pairwise alternation tails (such as coordinatewise/product structure of the underlying Match3 input $X$ or non-binary/algebraic coupling across reads).

---

## 4. Verification Artifacts

All claims and constants were independently verified in `sprint/AltEntropy/`:
- [verify_binary_tree.py](verify_binary_tree.py): Exhaustive verification of all $16$ cases of Lemma 2 across all $65{,}536$ tuples at $m=3$, exact distribution check at depth $3$ ($n=8$), and asymptotic checks for $c \in \{1, 2, 3\}$ and $L = 1$.
- [verify_theorem.py](verify_theorem.py): Rigorous numerical checks of Lemma 3 across $\lambda \in [10^{-11}, 10^{-2}]$, explicit $L = 1$ verification ($F_1(5) = 4.9748 < 5$), and end-to-end Monte Carlo verification of $P = Q_r^{\otimes k}$ and the $s = 0$ mixture $P'$.
- [explore_extremal.py](explore_extremal.py): Small-$n$ extremal exploration of $H(P)$ vs $\mathbb{E}[A(U,V)]$ and verification of tuned constants ($H/\sqrt{n(s+1)L} \ge 0.176$ at $c=2$, $\ge 0.64$ at $c=3$, and $s=0$ tail checks).
- [verify_recursive.py](verify_recursive.py): Verification of the $B$-block recursive variant.
