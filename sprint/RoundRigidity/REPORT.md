# Rounding Rigidity, Quantitative Lindemann–Weierstrass, and the $W_{ij}=2^{\langle i,j\rangle}$ Barrier for Two-Layer Attention

We analyze Boolean Match3 modulo $M = N^4$ on exact length $N$ (all-output or designated variable target, with arbitrary input reuse) for two-layer networks with a position-free exponential first layer (`PosFree.exactMean id` and genuine `PosFree.outputGrid R` from [`work/PosFree.lean`](../../work/PosFree.lean), [`work/Grid.lean`](../../work/Grid.lean), and [`work/TraceWords.lean`](../../work/TraceWords.lean)) and an unrestricted second layer of one-target simulation cost $C_2$ (as in [`sprint/repeated.md`](../repeated.md) and [`sprint/score_levels.md`](../score_levels.md)). All finite identities, bounds, constructions, and adversarial tests are verified in [`verify_round_rigidity.py`](verify_round_rigidity.py) (output in [`tests.txt`](tests.txt)).

---

## 1. Exact Unrounded First Layer: Score-Level Rigidity, Zero-Grid Simulation, and Square-Root Upgrade to $K \le 0.49 N^2$

Let Layer 1 be a position-free exact unrounded exponential layer on $N \ge 4$ rows over input alphabet $\Sigma$ ($|\Sigma| = M = N^4$). For each head $h \in [H_1]$, receiver $q \in \Sigma$, and sender $y \in \Sigma$, let $w_h(q, y) = e^{s_h(q, y)} > 0$ and $v_{h, o}(y) \in \mathbb{R}$. Any head $h$ whose value coordinates $v_{h, o}$ are all constant on $\Sigma$ outputs constants independent of the input and needs zero communication; call all other heads *active*.

Suppose every active head/coordinate has at most $K$ attainable exact means over all genuine length-$N$ inputs at each receiver $q \in \Sigma$. Denote the score-level count at receiver $q$ by $L_{q, h} := |\{s_h(q, y) : y \in \Sigma\}|$.

### Theorem 1.1 (Exact Unrounded Rigidity and Zero-Grid Simulation)
Fix an active head $h$, a receiver $q \in \Sigma$, and a nonconstant value coordinate $v = v_{h, o}$ attaining $v_{\min} = \min_\Sigma v < \max_\Sigma v = v_{\max}$ at symbols $a, b \in \Sigma$.

1. **Exact two-endpoint recovery (arbitrary real $v$).** For any $(y_2, \dots, y_{N-1}) \in \Sigma^{N-2}$, put
   $$D = w(q, q) + \sum_{j=2}^{N-1} w(q, y_j) > 0, \qquad A = w(q, q)v(q) + \sum_{j=2}^{N-1} w(q, y_j)v(y_j).$$
   On the two genuine length-$N$ inputs $X_a = (q, y_2, \dots, y_{N-1}, a)$ and $X_b = (q, y_2, \dots, y_{N-1}, b)$, the exact means $M_a, M_b$ satisfy $v_{\min} \le M_a \le A/D \le M_b \le v_{\max}$ with $M_a < M_b$ strictly, and uniquely recover $(A, D)$:
   $$D = \frac{w(q, b)(v_{\max} - M_b) + w(q, a)(M_a - v_{\min})}{M_b - M_a}, \qquad A = M_a D + w(q, a)(M_a - v_{\min}). \tag{1}$$
2. **Sublinear $K < N - 1$ forces uniform attention (no algebraicity needed).** If $K < N - 1$, then $L_{q, h} = 1$ for every $q \in \Sigma$ and arbitrary positive weights $w(q, y) > 0$.
3. **Polynomial $K$ with algebraic logits (arbitrary real $v$).** If $s_h(q, y) - s_0(q) \in \overline{\mathbb{Q}}$ for all $y \in \Sigma$ (for some receiver-dependent shift $s_0(q)$), then
   $$\binom{N + L_{q, h} - 3}{L_{q, h} - 1} \le K^2. \tag{2}$$
   In particular, $K \le C N^c$ ($c \ge 0$ constant) forces $L_{q, h} \le \lfloor 2c \rfloor + 1 = O(1)$ for all sufficiently large $N$.
4. **Zero-grid value-sumset bound.** For every score level $s \in S_{q, h}$, every coordinate $o' \in [m_1]$, and every $0 \le k \le N - 2$, let $V_{q, h, s, o'} := \{v_{h, o'}(y) : s_h(q, y) = s\}$. Then the $k$-fold sumset satisfies
   $$|k V_{q, h, s, o'}| \le K. \tag{3}$$
5. **Two-layer Match3 lower bound (unrestricted Layer 2, no Layer-1 word/grid hypothesis).** If Layer 1 uses exact dot-product logits $\langle Q_h(x_i), K_h(x_j) \rangle$ of dimension $m_1$, then any two-layer solver for Boolean Match3 mod $N^4$ (worst-input success $\ge 2/3$, even with public coins) with $\ell := \max_{q, h\text{ active}} L_{q, h}$ satisfies
   $$H_1 \min\!\left(N, \binom{m_1 + \ell - 1}{\ell - 1}\right) \big(m_1 \log_2(2K) + \log_2(2N)\big) + C_2 = \Omega(N). \tag{4}$$
   In particular, $K < N - 1$ gives the **linear** bound $H_1 m_1 \log_2(2N) + C_2 = \Omega(N)$, and $K \le C N^c$ gives $W = m p H D = \widetilde{\Omega}(N^{1/\ell})$ with $\ell \le \lfloor 2c \rfloor + 1$.

**Proof.**
*(1)* Since $v(y) \in [v_{\min}, v_{\max}]$ for all $y$ and $D > 0$, we have $v_{\min} \le A/D \le v_{\max}$. Because $w(q, a), w(q, b) > 0$, $M_a$ is a strictly interior convex combination of $A/D$ and $v_{\min}$ (so $M_a \le A/D$, with equality iff $A/D = v_{\min}$), while $M_b \ge A/D$ (with equality iff $A/D = v_{\max}$). Since $v_{\min} < v_{\max}$, both equalities cannot hold, so $M_a < M_b$. Solving $A - M_a D = w(q, a)(M_a - v_{\min})$ and $A - M_b D = w(q, b)(M_b - v_{\max})$ gives (1).

*(2)* Suppose $w(q, u_1) \ne w(q, u_2)$. For $k \in \{0, \dots, N-2\}$, take $k$ copies of $u_2$ and $N - 2 - k$ copies of $u_1$ in $X_a(k), X_b(k)$. Both $M_a(k)$ and $M_b(k)$ are real Möbius functions of $k$ with positive denominators on $[0, N-2]$, so each is either constant or strictly monotone (hence injective on $\{0, \dots, N-2\}$). They cannot both be constant, because by (1) that would force $D(k) = w(q,q) + (N-2)w(q, u_1) + k(w(q, u_2) - w(q, u_1))$ to be constant. Hence at least one takes $N - 1$ distinct values, contradicting $K < N - 1$.

*(3)* Pick one representative $u_r \in \Sigma$ for each of the $L_{q,h}$ distinct score levels $s_r \in S_{q,h}$. By Lindemann–Weierstrass, $\{e^{s_r - s_0(q)}\}_{r=1}^{L_{q,h}}$ are $\mathbb{Q}$-linearly independent. Thus distinct histograms $n \in \mathbb{Z}_{\ge 0}^{L_{q,h}}$ with $\sum_r n_r = N - 2$ give distinct denominators $D(n) = w(q, q) + e^{s_0(q)} \sum_r n_r e^{s_r - s_0(q)}$, hence distinct pairs $(M_a(n), M_b(n))$ by (1). Counting histograms yields (2).

*(4)* Fix $y^* \in \{y : s_h(q, y) = s\}$. For any $k \le N - 2$ symbols $y_1, \dots, y_k$ at score level $s$, the length-$N$ input $(q, y_1, \dots, y_k, (y^*)^{N-2-k}, a)$ has fixed denominator $D_0 = w(q, q) + (N-2)e^s + w(q, a)$, so the exact mean is an affine bijection of $\sum_{j=1}^k v_{h, o'}(y_j)$, proving (3).

*(5)* Condition on the public network tape. In the two-party non-disjointness reduction of [`sprint/score_levels.md`](../score_levels.md) ($r = \lfloor(N-1)/2\rfloor \le N - 2$ rows per party on distinct inputs), Alice and Bob simulate Layer 1 exactly without any $p_1$-bit word assumption on $Q, K, V$: Bob sends at most $R_h = \min(N, \binom{m_1 + \ell - 1}{\ell - 1})$ basis input tokens in $\mathbb{Z}_{N^4}$ ($O(R_h \log N)$ bits); Alice sends at most $R_h$ pairs `(query token, basis index)` ($O(R_h \log N)$ bits); for each requested subset $S_u = \{j \in B : \langle q_u, k_j \rangle = s_u\}$ of size $k_u \le N - 2$, Bob sends $k_u$ ($\lceil \log_2 N \rceil$ bits) and, for each coordinate $o' \in [m_1]$, the index of $\sum_{j \in S_u} v_{h, o'}(x_j)$ in the public codebook $k_u V_{q_u, h, s_u, o'}$ ($\lceil \log_2 K \rceil$ bits by (3)). Alice recovers the exact real sums and extends them via exact rational combinations to all her queries and levels. Reversing Alice $\leftrightarrow$ Bob and simulating the target in Layer 2 at cost $C_2$ yields (4). $\square$

### Theorem 1.2 (Exact Resultant Square-Root Upgrade up to $K \le 0.49 N^2$)
In Theorem 1.1, suppose additionally that the values $v(y)$ on the nonconstant coordinate are algebraic. If $L_{q, h} \ge 3$ at some receiver $q$, then
$$K \ge \binom{N - 1}{2} - 2(N - 2) = \frac{(N - 1)(N - 6)}{2} + 1. \tag{5}$$
Consequently, whenever $K < \binom{N-1}{2} - 2(N-2)$ (in particular $K \le 0.49 N^2$ for large $N$, breaking well past the $K = N$ barrier of [`sprint/repeated.md`](../repeated.md) and [`sprint/balanced.md`](../balanced.md)), every active head has $L_{q, h} \le 2$, giving the **square-root lower bound**
$$H_1 m_1^2 \log_2(2N) + C_2 = \Omega(N), \qquad W = m p H D = \widetilde{\Omega}(\sqrt{N})$$
even with an unrestricted Layer 2.

**Proof.** Suppose $L_{q, h} \ge 3$. Choose 3 distinct score levels $s_1 < s_2 < s_3$ containing $s(q)$, with representatives $u_1, u_2, u_3$ (taking $u_r = q$ at the level $s_r = s(q)$).
* *Case 1 ($v(u_1) = v(u_2) = v(u_3) = v_0$):* Since $v(a) < v(b)$ and $w(q, a), w(q, b) > 0$, at least one $z \in \{a, b\}$ satisfies $w(q, q)(v(q) - v_0) + w(q, z)(v(z) - v_0) \ne 0$. On the $\binom{N}{2}$ histograms of $N - 2$ variable rows in $\{u_1, u_2, u_3\}$ with row $N = z$, $M_z(n) = v_0 + \text{(nonzero const)}/(D(n) + w(q, z))$ is injective in $D(n)$, so $K \ge \binom{N}{2}$ by Lindemann–Weierstrass.
* *Case 2 ($v_r := v(u_r)$ not all equal):* Consider the $\binom{N-1}{2}$ interior histograms $n = (n_1, n_2, n_3) \in \mathbb{Z}_{\ge 1}^3$ with $n_1 + n_2 + n_3 = N$ (using $q$ as one copy of its own representative). Let $A(n) = \sum_{r=1}^3 n_r v_r e^{s_r}$, $D(n) = \sum_{r=1}^3 n_r e^{s_r}$.
  * *Subcase 2a ($s_1 + s_3 \ne 2 s_2$, Sidon):* All 6 pair sums $s_i + s_j$ ($i \le j$) are distinct. If $A(n) D(n') = A(n') D(n)$, Lindemann–Weierstrass on $\{e^{s_i + s_j}\}$ gives $(v_i - v_j)(n_i n'_j - n'_i n_j) = 0$ for all $i < j$. Since $v_1, v_2, v_3$ are not all equal, at least two of the three pairs $(1,2),(1,3),(2,3)$ have $v_i \ne v_j$, forming a spanning tree on $\{1,2,3\}$. As $n_r, n'_r \ge 1$, this forces $n_1/n'_1 = n_2/n'_2 = n_3/n'_3$; summing to $N$ gives $n = n'$. Thus $K \ge \binom{N-1}{2}$.
  * *Subcase 2b ($s_1 + s_3 = 2 s_2$, arithmetic progression):* Shift so $s_1 = 0, s_2 = \sigma, s_3 = 2\sigma$. By Lindemann–Weierstrass on $1, e^\sigma, e^{2\sigma}, e^{3\sigma}, e^{4\sigma}$, $M(n) = M(n')$ iff $P_n(X)/Q_n(X) = P_{n'}(X)/Q_{n'}(X)$ as rational functions, where $P_n(X) = v_1 n_1 + v_2 n_2 X + v_3 n_3 X^2$ and $Q_n(X) = n_1 + n_2 X + n_3 X^2$ (note $Q_n(1) = N$). The Sylvester resultant is
    $$\mathrm{Res}_X(P_n, Q_n) = n_1 n_3 \Big((v_1 - v_3)^2 n_1 n_3 - (v_1 - v_2)(v_2 - v_3) n_2^2\Big).$$
    If $v_1 = v_3 \ne v_2$, then $P_n(X) - v_1 Q_n(X) = (v_2 - v_1) n_2 X$ and $Q_n(0) = n_1 \ge 1$, so $\gcd(P_n, Q_n) = 1$ everywhere on the interior. If $(v_1 - v_2)(v_2 - v_3) \le 0$ and $v_1 \ne v_3$, then $\mathrm{Res}_X(P_n, Q_n) > 0$ everywhere on the interior. Otherwise $v_2$ lies strictly between $v_1$ and $v_3$, and for each $n_2 \in \{1, \dots, N-2\}$ the quadratic $n_1(N - n_2 - n_1) = \frac{(v_1-v_2)(v_2-v_3)}{(v_1-v_3)^2} n_2^2$ has at most 2 solutions for $n_1$, so at most $2(N-2)$ interior histograms have $\mathrm{Res} = 0$. On all remaining $\ge \binom{N-1}{2} - 2(N-2)$ histograms, $\gcd(P_n, Q_n) = 1$, so $P_n/Q_n = P_{n'}/Q_{n'}$ forces $(P_n, Q_n) = \lambda (P_{n'}, Q_{n'})$, and $Q_n(1) = Q_{n'}(1) = N$ forces $\lambda = 1$, i.e. $n = n'$. $\square$

---

## 2. Genuine `PosFree.outputGrid R`: Forbidden-Gap Weight Bootstrap and Square-Root Bound for $K < N/2$

We now pass to genuine `PosFree.outputGrid R` (exact internal softmax followed by monotone floor $q_R(x) = \lfloor x R^{192} \rfloor / R^{192}$, grid step $\Delta := R^{-192}$; everything below holds for any monotone per-head rounding with maximum bucket width $\Delta$).

### Lemma 2.1 (Exact Perturbation Identity and Gap Lower Bound)
For any two pairs $(A, D)$ and $(A', D')$ with $D, D' > 0$ and $v_{\min} \le A/D, A'/D' \le v_{\max}$, let $\delta_v := v_{\max} - v_{\min} > 0$, $w_{\min} := \min(w(q, a), w(q, b))$, and $M_z, M'_z$ ($z \in \{a, b\}$) be the corresponding exact means. Then:
$$(D' - D)(M'_b - M'_a) = (D + w(q, b))(M_b - M'_b) + (D + w(q, a))(M'_a - M_a), \tag{6}$$
$$M'_b - M'_a \ge \delta_v \cdot \frac{w_{\min}}{D' + w_{\min}}. \tag{7}$$
Consequently, if $q_R(M_a) = q_R(M'_a)$ and $q_R(M_b) = q_R(M'_b)$ (so $|M_a - M'_a| < \Delta$ and $|M_b - M'_b| < \Delta$), then
$$|D' - D| < \frac{\Delta}{\delta_v} \cdot \frac{(2D + w(q, a) + w(q, b))(D' + w_{\min})}{w_{\min}}. \tag{8}$$

**Proof.** Subtracting $D(M_b - M_a) = w(b)(v_{\max} - M_b) + w(a)(M_a - v_{\min})$ from the primed identity gives (6) directly. Writing $A'/D' = (1-\lambda') v_{\min} + \lambda' v_{\max}$ ($\lambda' \in [0, 1]$),
$$M'_b - M'_a = \delta_v \cdot \frac{D'((1-\lambda')w(b) + \lambda' w(a)) + w(a)w(b)}{(D' + w(a))(D' + w(b))} \ge \delta_v \cdot \frac{w_{\min}(D' + w_{\max})}{(D' + w_{\min})(D' + w_{\max})} = \delta_v \cdot \frac{w_{\min}}{D' + w_{\min}},$$
where $w_{\max} = \max(w(a), w(b))$ cancels identically. Combining (6) and (7) yields (8). $\square$

### Theorem 2.2 (Sub-Threshold Weight-Ratio Bootstrap Collapse — No Logit Algebraicity!)
Suppose a `PosFree.outputGrid R` head (bucket width $\Delta = R^{-192}$) has at most $K < N/2$ attainable rounded outcomes on genuine length-$N$ inputs at receiver $q$, and a nonconstant value coordinate of span $\delta_v > 0$. Let $\rho_q := \frac{\max_{y \in \Sigma} w(q, y)}{\min_{y \in \Sigma} w(q, y)}$ and $\eta := \frac{2 N^2 \Delta}{\delta_v}$. Then $\rho_q$ obeys the **forbidden-gap inequality**
$$\rho_q - 1 < \eta \rho_q^2. \tag{9}$$
In particular, whenever $\eta \le 1/8$ and the raw weight ratio satisfies
$$\rho_q \le \frac{1}{2\eta} = \frac{\delta_v R^{192}}{4 N^2} \tag{10}$$
(allowing raw polynomial weights up to $\sim N^{189}$ when $R = N$ and $\delta_v = \Omega(1)$!), **bootstrapping forces near-uniform weights:**
$$\rho_q < 1 + 2\eta \le \frac{5}{4}. \tag{11}$$

**Proof.** Let $u_1, u_2 \in \Sigma$ achieve $w_0 = \min_y w(q, y)$ and $w_{\text{top}} = \max_y w(q, y) = \rho_q w_0$. On the inputs $X_a(k), X_b(k)$ ($k \in \{0, \dots, N-2\}$), $M_a(k)$ and $M_b(k)$ are monotone Möbius sequences, so $\widehat{M}_a(k) = q_R(M_a(k))$ and $\widehat{M}_b(k) = q_R(M_b(k))$ are monotone sequences taking at most $K$ values each. Thus $(\widehat{M}_a(k), \widehat{M}_b(k))$ changes at most $2(K - 1)$ times over the $N - 2$ steps $k \to k + 1$. Since $K < N/2$, $2(K-1) < N - 2$, so some consecutive pair $k, k+1$ collides in both $\widehat{M}_a$ and $\widehat{M}_b$. Applying (8) with $D' - D = w_{\text{top}} - w_0$, $2D + w(a) + w(b) \le 2 N w_{\text{top}}$, $D' + w_{\min} \le N w_{\text{top}}$, and $w_{\min} \ge w_0$ gives $w_{\text{top}} - w_0 < \frac{2 N^2 \Delta}{\delta_v} \frac{w_{\text{top}}^2}{w_0}$, i.e. (9). For $\eta \le 1/8$, the convex quadratic $f(\rho) = \eta \rho^2 - \rho + 1$ satisfies $f(1 + 2\eta) = \eta(4\eta^2 + 4\eta - 1) < 0$ and $f(\frac{1}{2\eta}) = 1 - \frac{1}{4\eta} < 0$; since $f(\rho_q) > 0$ and $\rho_q \le \frac{1}{2\eta}$, we must have $\rho_q < 1 + 2\eta \le 5/4$. $\square$

### Corollary 2.3 (Upgrading `repeated.md` to Square-Root for Sub-Threshold `PosFree.outputGrid R`)
Consider any deterministic (or fixed-value-table) two-layer `PosFree.outputGrid R` solver for Boolean Match3 mod $N^4$ (exact $N$, reuse, unrestricted Layer 2 of simulation cost $C$). If every active head has $K < N/2$ attainable outcomes and satisfies (10) (e.g., logits bounded by $189 \ln N$ at $R = N$), then every active head automatically has weight ratio $\rho_q \le 5/4$ (and inactive heads can be replaced by uniform weight $1$ without changing outputs). Applying [`sprint/balanced.md`](../balanced.md) with $A = 5/4$ yields
$$K r (C + r\ell) \ell^{7/2} = \Omega(N), \qquad W = m p H D = \widetilde{\Omega}\!\left(\sqrt{\frac{N}{K}}\right),$$
upgrading [`sprint/repeated.md`](../repeated.md)'s $(N/K)^{1/6}$ to the square-root exponent $1/2$ without assuming $A = O(1)$ or logit algebraicity.

### Proposition 2.4 (Tightness: Hardmax Escape Above the $\rho_q \sim R^{192}/N^2$ Threshold)
The sub-threshold hypothesis (10) is tight up to $\mathrm{poly}(N)$: if weights may separate by factors $> N R^{192}$, assigning weights $w_r = (2 N R^{192})^r$ and values $v_r = r \bmod 2$ across $L_q = N^4$ distinct score levels causes the maximum-weight present symbol to dominate every length-$N$ mean to within $< \frac{1}{2} R^{-192}$, yielding **only $K = 3$ attainable `outputGrid R` outcomes** $\{0, 1 - R^{-192}, 1\}$ despite $L_q = N^4$ score levels (matching `RealHead.keep` in [`work/RealHead.lean`](../../work/RealHead.lean)).

---

## 3. Genuine `PosFree.outputGrid R` at $K = \mathrm{poly}(N)$: Self-Contained Hermite–Padé Rigidity for Rational Logit Grids

To push `PosFree.outputGrid R` past the $K = N$ barrier (where both `repeated.md` and `balanced.md` are vacuous), we prove a completely self-contained quantitative Lindemann–Weierstrass theorem on rational grids $\frac{1}{Q}\mathbb{Z}$.

### Theorem 3.1 (Self-Contained Quantitative Lindemann–Weierstrass on $\frac{1}{Q}\mathbb{Z}$)
Let $0 = s_1 < s_2 < \dots < s_L = S$ be distinct rational numbers with common denominator $Q \ge 1$ ($Q s_r \in \mathbb{Z}$). For every nonzero integer vector $c \in \mathbb{Z}^L \setminus \{0\}$ with $\|c\|_\infty \le H$,
$$\left|\sum_{r=1}^L c_r e^{s_r}\right| \ge \frac{1}{2 \big(Q L (n + 1)\big)^{(L-1)(n+1)} (1 + S)^{L(n+1)}}, \tag{12}$$
where
$$n := \max\!\left(1,\ \big\lceil 2 e S^L Q^{L-1} \big\rceil,\ \big\lceil \log_2(2 L H e^S S^L Q^{L-1}) \big\rceil\right).$$

**Proof.** For $k \in \{1, \dots, L\}$, define the degree-$d$ polynomial ($d = L(n+1) - 1$)
$$f_k(x) := \frac{1}{n!} (x - s_k)^n \prod_{j \ne k} (x - s_j)^{n+1}, \qquad F_k(x) := \sum_{j=0}^d f_k^{(j)}(x), \qquad P_{k, r} := F_k(s_r).$$
1. *Hermite identity:* Since $\frac{d}{dt}(-e^{-t} F_k(t)) = e^{-t} f_k(t)$, integrating from $0$ to $s_r$ and multiplying by $e^{s_r}$ yields $F_k(0) e^{s_r} - P_{k, r} = \int_0^{s_r} e^{s_r - t} f_k(t)\,dt$.
2. *Integrality:* Expanding $f_k(x)$ around $x = s_r$, all derivatives of order $j < n$ vanish, while for $j \ge n$ the factor $j!/n!$ is an integer multiplying a $\mathbb{Z}$-combination of products of $d - j \le (L - 1)(n + 1)$ differences $(s_r - s_i) \in \frac{1}{Q}\mathbb{Z}$. Thus $Q^{(L-1)(n+1)} P_{k, r} \in \mathbb{Z}$ for every $(k, r)$.
3. *Nonvanishing determinant:* Replacing $s_r \mapsto z s_r$ gives polynomial entries $P_{k, r}(z)$ whose diagonal $(k, k)$ has degree $(L-1)(n+1)$ with leading term $z^{(L-1)(n+1)} \prod_{i \ne k}(s_k - s_i)^{n+1}$, while off-diagonal entries ($r \ne k$) have degree $\le (L-1)(n+1) - 1$. Hence $\Delta(z) := \det(P_{k, r}(z))$ is a polynomial of exact degree $L(L-1)(n+1)$ with leading coefficient $(-1)^{\binom{L}{2}(n+1)} \prod_{i < j} (s_j - s_i)^{2(n+1)} \ne 0$. On the other hand, writing $P_{k, r}(z) = F_k(0) e^{z s_r} - R_{k, r}(z)$ where $R_{k, r}(z) = z^{d+1} \int_0^{s_r} e^{z(s_r - u)} \frac{1}{n!}(u-s_k)^n \prod_{i\ne k}(u-s_i)^{n+1}\,du = O(z^{L(n+1)})$, the rank-$1$ matrix $(F_k(0) e^{z s_r})$ contributes at most one column to every nonvanishing term in the multilinearity expansion of $\det$, so $\Delta(z)$ vanishes to order at least $(L-1) \cdot L(n+1)$ at $z = 0$. Therefore $\Delta(z)$ is a pure monomial and
   $$\det(P_{k, r}) = \Delta(1) = (-1)^{\binom{L}{2}(n+1)} \prod_{1 \le i < j \le L} (s_j - s_i)^{2(n+1)} \ne 0.$$
4. *Completion:* Since $\det(P) \ne 0$ and $c \ne 0$, some $k \in [L]$ has $I_k := \sum_{r=1}^L c_r P_{k, r} \ne 0$, so $|I_k| \ge Q^{-(L-1)(n+1)}$. Summing the Hermite identity gives $F_k(0) \Lambda - I_k = R_k$ ($\Lambda := \sum_r c_r e^{s_r}$) with
   $$|R_k| \le L H e^S \frac{S^{L(n+1)}}{n!} \le \frac{1}{2} Q^{-(L-1)(n+1)} \cdot (2 L H e^S S^L Q^{L-1}) \left(\frac{e S^L Q^{L-1}}{n}\right)^n \le \frac{1}{2} Q^{-(L-1)(n+1)}$$
   by our choice of $n$ (using $n! \ge (n/e)^n$ and $\frac{e S^L Q^{L-1}}{n} \le \frac{1}{2}$). Finally, expanding $f_k(x) = \frac{1}{n!} \sum_{j=0}^d b_j x^j$ gives $\sum |b_j| \le (1+S)^d$, hence $|F_k(0)| \le \frac{d!}{n!}(1+S)^d \le (L(n+1))^{(L-1)(n+1)}(1+S)^{L(n+1)}$. Combining $|F_k(0)||\Lambda| \ge |I_k| - |R_k| \ge \frac{1}{2} Q^{-(L-1)(n+1)}$ proves (12). $\square$

### Theorem 3.2 (Poly-$K$ Score-Level Rigidity and Square-Root Upgrade for `PosFree.outputGrid R`)
Let Layer 1 be `PosFree.outputGrid R` ($\Delta = R^{-192}$) with at most $K \le N^c$ attainable outcomes per coordinate, rational logits in $\frac{1}{Q}\mathbb{Z}$ of span $S = \max s - \min s$, nonconstant value coordinate of span $\delta_v > 0$, and $p$-bit common-grid rational values (denominator $Q_v$, numerator magnitude $\le U_v$). Let $L := \lfloor 2c \rfloor + 2$ (so $\binom{N+L-3}{L-1} > K^2$ for large $N$) and let $n$ be as in Theorem 3.1 with $H = N$.

1. **Score-level rigidity at $K = \mathrm{poly}(N)$.** If the output rounding resolution obeys
   $$192 \log_2 R > (L-1)(n+1)\log_2(Q L (n+1)) + L(n+1)\log_2(1 + S) + \log_2\!\left(\frac{4 N^2 e^{2S}}{\delta_v}\right), \tag{13}$$
   then every receiver has $L_{q, h} \le L - 1 = \lfloor 2c \rfloor + 1 = O(1)$, and [`sprint/score_levels.md`](../score_levels.md) (row 1, exact numerator sums) gives
   $$H_1 \binom{m_1 + \ell - 1}{\ell - 1} m_1 (p + \log_2(2N)) + C_2 = \Omega(N) \qquad (\ell = \lfloor 2c \rfloor + 1). \tag{14}$$
   *Concrete non-vacuous regimes beyond `repeated.md`/`balanced.md`/`score_levels.md`:*
   * **Integer logits ($Q = 1$) with logarithmic span $S = O(\log N)$** (so raw weight ratio $e^S = \mathrm{poly}(N)$ and a priori $L_q = \Theta(\log N)$): (13) requires only **polylogarithmic** output precision $\log_2 R = \Omega((\log N)^L \log\log N)$, yet crushes $L_q$ from $\Theta(\log N)$ to $O(1)$ even at $K = N^c \ge N$.
   * **Bounded-span rational logits ($S = O(1)$, $Q = (\log N)^\gamma$):** (13) again requires only polylogarithmic $\log_2 R = \Omega((\log N)^{\gamma(L-1)} \log\log N)$.
2. **Square-root upgrade up to $K \le 0.49 N^2$.** If $K < \binom{N-1}{2} - 2(N-2)$ and $192 \log_2 R$ satisfies the analogous Theorem 3.1 threshold for the $\le 6$ pair sums $s_i + s_j$ ($L' = 6$, $S' = 2S$, $H' = 2 N^2 Q_v U_v$, against $|A(n)D(n') - A(n')D(n)| < \Delta N^2 e^{2S}$), then any `outputGrid R` collision forces exact equality $A(n)D(n') = A(n')D(n)$, whence Theorem 1.2 gives $L_{q, h} \le 2$ and the **square-root bound** $H_1 m_1^2 (p + \log_2(2N)) + C_2 = \Omega(N)$.

**Proof.** If $L_{q, h} \ge L$, pigeonhole over $\binom{N+L-3}{L-1} > K^2$ histograms produces $n \ne n'$ colliding in $(\widehat{M}_a, \widehat{M}_b)$. Shifting scores by $-s_1$, Lemma 2.1 (8) gives $|\sum_{r=1}^L (n_r - n'_r) e^{s_r - s_1}| < \frac{2 N^2 e^{2S}}{\delta_v} R^{-192}$, contradicting (12) under (13). For (2), if $q_R(M(n)) = q_R(M(n'))$, then $|A(n)D(n') - A(n')D(n)| < \Delta D(n) D(n') \le \Delta N^2 e^{2S}$; multiplying by $Q_v$ gives an integer combination of $\le 6$ exponentials at $s_i + s_j \in \frac{1}{Q}\mathbb{Z}$ with coefficients $\le 2 N^2 Q_v U_v$, which must vanish identically by (12), reducing to Theorem 1.2. $\square$

*Scope note on $Q$:* Hermite–Padé gives $n \sim Q^{L-1} S^L$ (polynomial in $Q$, not $\log Q$). As Theorem 4.1 below shows, score-level rigidity **genuinely fails** once $Q \gtrsim R^{192}$ (logit precision exceeds output precision); closing the intermediate gap $\mathrm{poly}(\log N) \ll Q \ll R^{192}$ is an open Diophantine problem connected to quantitative Schanuel/subspace bounds for exponentials.

---

## 4. Exploiting $W_{ij} = 2^{\langle i, j \rangle}$: Exact 2-Layer `PosFree.outputGrid R` Disjointness Solver and Fixed-Embedding Square-Root Barrier

Let $N = 2^d$ ($d = \log_2 N$) and consider $W_{ij} = 2^{\langle i, j \rangle} = \prod_{t=1}^d 2^{i_t j_t}$ for $i, j \in \{0, 1\}^d$. Then $W = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}^{\otimes d}$ has $\det(W) = 1$ (full rank $N$, invertible over $\mathbb{Z}$), logit matrix $(\ln 2)\langle i, j \rangle$ of rank $d = \log_2 N$, and $d + 1$ score levels at $i = 1^d$.

### Theorem 4.1 (Dyadic `PosFree.outputGrid R` Counterexample to Naive Score-Level Rigidity)
Let $\alpha \in 2^{-b} \mathbb{Z}$ be the nearest $b$-bit dyadic rational to $\ln 2$ with $b = \lceil 192 \log_2 R + 3 \log_2 N + 10 \rceil = O(\log(NR))$. With logits $\alpha \langle i, j \rangle$ and values $v(j) \in \{0, 1\}$, on **all** length-$N$ inputs (with arbitrary reuse) every exact mean differs from a Farey fraction $A/D$ ($0 \le A \le D \le N^2$) by $< \frac{1}{4} R^{-192}$, so `PosFree.outputGrid R` attains at most $2 |\mathrm{Farey}(N^2)| \le 2 N^4 = \mathrm{poly}(N)$ outcomes — despite algebraic (dyadic rational) logits, $L_q = \log_2 N + 1 = \omega(1)$ score levels, logit rank $\log_2 N$, and weight rank $N$.

### Theorem 4.2 (Exact 2-Layer `PosFree.outputGrid R` + `TraceWords.Fits` Solver for $N$-Bit Disjointness with $W = O(\log^2 N)$)
The exact inverse of $W$ is a **signed rank-$(\log N)$ exponential kernel**:
$$(W^{-1})_{k, i} = \left(\begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}^{\otimes d}\right)_{k, i} = (-1)^{|k| + |i|} \, 2^{d - |k| - |i| + \langle k, i \rangle}, \qquad \sum_{i \in \{0, 1\}^d} (x^T W^{-1})_i (W y)_i = \langle x, y \rangle. \tag{15}$$
On the $2N + 1$-token 2-party Disjointness encoding — Alice's tokens $(A, i, x_i)$, Bob's tokens $(B, j, y_j)$ ($i, j \in \{0, 1\}^d$), and target $T$ — there is an explicit **literal `PosFree.outputGrid R` + `TraceWords.Fits` two-layer network** (no positions, no residuals, no local symbol retention) computing exact $\langle x, y \rangle$ (hence Disjointness with zero error) with:
* Depth $D = 2$, width $m = d + 4 = O(\log N)$, heads $H = 2$ (Layer 1) and $H = 1$ **uniform average** (Layer 2, all logits $0$),
* Grid parameter $R = N$ (or $R = 4$), dyadic rational $\alpha \in 2^{-b}\mathbb{Z}$ with $b = \lceil 192 \log_2 R + 3 \log_2 N + 10 \rceil = O(\log N)$,
* Stored alphabet size $|S| = O(N^{2\log_2 3 + 1}) = O(N^{4.17})$ over **all** length-$(2N+1)$ inputs with arbitrary reuse ($p = \lceil \log_2 |S| \rceil \le 5 \log_2 N + O(1)$),
* Total cost **$W = m p H D = O(\log^2 N)$**.

**Construction & Proof Sketch.**
* **Layer 1, Head 1** (dim $d+1$): $q^{(1)}(A, i, x_i) = \alpha(i, 0)$, $q^{(1)}(B, j, y_j) = \alpha(0^d, 1)$, $q^{(1)}(T) = \alpha(0^d, 2)$; $k^{(1)}(A/B, j, \cdot) = (j, 0)$, $k^{(1)}(T) = (0^d, 1)$. Three value coordinates (placed in outputs $0, 2, 3$):
  * $v^{(1)}_0 = y_j$ on Bob rows ($0$ else) $\implies \mathrm{num}_0(i) \approx (W y)_i = u_i \in [0, 3^d]$ with known denominator $Z_1(|i|) = 1 + 2 \cdot 2^{d-|i|} 3^{|i|}$.
  * $v^{(1)}_2 = |j|$ on Bob rows ($0$ else) $\implies r_2 \approx \frac{2^{d-|i|} 3^{|i|}(d/2 + |i|/6)}{Z_1(|i|)}$, strictly monotone in $|i|$ with adjacent gap $> 0.04$, recovering $|i|$ without symbol retention.
  * $v^{(1)}_3 = 1$ on $T$ ($0$ else) $\implies r_3 \le \frac{1}{1+2N}$ on Alice rows vs $\frac{1}{1+N}$ on Bob rows and $\frac{2}{2+N}$ on $T$, uniquely identifying Alice rows.
* **Layer 1, Head 2** (dim $d$): $q^{(2)}(A, i, x_i) = \alpha(i - \mathbf{1})$ (else $0^d$), $k^{(2)}(A/B, k, \cdot) = k$ ($0^d$ on $T$), $v^{(2)}_1 = (-1)^{|k|} x_k$ on Alice rows ($0$ else, placed in output $1$). At Alice row $i$, $\mathrm{num}_1(i) \approx \sum_k 2^{\langle i, k \rangle - |k|} (-1)^{|k|} x_k$ with known denominator $Z_2(|i|) = 1 + 2 \cdot 2^{|i|} (3/2)^{d-|i|}$, so $(-1)^{|i|} 2^{d-|i|} Z_2(|i|) r_1 \approx (x^T W^{-1})_i = w_i \in [-3^d, 3^d]$.
* **Local map `act`:** On non-Alice rows ($r_3 \ge \frac{1}{2}(\frac{1}{1+2N} + \frac{1}{1+N})$), output $0$. On Alice rows, recover $h = |i|$ from $r_2$, round $Z_1(h) r_0$ and $2^{d-h} Z_2(h) r_1$ to nearest integers (error $< 1/4$ for our $b$ and $R$, giving exact $u_i, w_i$), clamp to $[-3^d, 3^d]$, and output $z_i = w_i u_i \in [-9^d, 9^d]$.
* **Layer 2** ($H = 1$, $m = 1$, all logits $0$): uniform average outputs $q_R(\frac{1}{2N+1} \sum_i z_i) = q_R(\frac{\langle x, y \rangle}{2N+1})$, recovering $\langle x, y \rangle$ exactly since $R^{-192} \ll \frac{1}{4(2N+1)}$.
* **Reuse alphabet bound:** On arbitrary length-$(2N+1)$ inputs with reuse, Head 1 and Head 2 denominators/numerators (after multiplying Head 2 by $2^d$) approximate integers of size $O(N^2)$ to within $< \frac{1}{4} R^{-192}$, yielding $O(N^4)$ rounded outcomes; clamped `act` outputs lie in $[-9^d, 9^d]$ ($O(N^{3.17})$ values); Layer 2 outputs $O(N \cdot 9^d) = O(N^{4.17})$ values. Hence $|S| = O(N^{4.17})$ globally. $\square$

### Corollary 4.3 (Fixed-Embedding Square-Root Barrier & Obstruction Analysis for Match3 mod $N^4$)
1. **Why fixed-embedding Disjointness cannot yield $\widetilde{\Omega}(\sqrt{N})$ at $K = \mathrm{poly}(N)$:** Theorem 4.2 solves any fixed (network-known) $N$-bit Disjointness embedding in $W = O(\log^2 N)$ with `PosFree.outputGrid R`, dyadic $O(\log N)$-bit logits, $K = O(N^4)$, $A = O(N)$, and a **trivial uniform-average Layer 2** (consistent with [`sprint/planted_xor.md`](../planted_xor.md) Eq. (14) since exact count has margin ratio $C_* = \Theta(N)$ and vanishes under $\Delta^2$). Hence no black-box Layer-1 protocol over a fixed Disjointness embedding can prove any lower bound $> O(\log^2 N)$ once $K \ge N^4$ and $A \ge N$ are allowed.
2. **Why $W$/$W^{-1}$ does NOT break Match3 mod $N^4$:** Attempting to run Theorem 4.2 on uniform variable-target Match3 mod $N^4$ fails for two structural reasons: (i) the $N$ input rows form a sparse $N$-out-of-$N^4$ sample, breaking completeness of $\sum_{i \in \{0,1\}^d} (W^{-1})_{k,i} W_{i,j} = \delta_{k,j}$ (massive off-diagonal leakage, verified in Test 4d) and making $Z_1(i), Z_2(i)$ input-dependent; (ii) variable target $t$ prevents the fixed embedding `embed` from aligning keys to partners $x_b = -t - x_a$. Any genuine $\widetilde{\Omega}(\sqrt{N})$ lower bound for unrestricted 2-layer `PosFree.outputGrid R` at $p = \Theta(\log N)$ must therefore exploit **uniformity across the $N^4$ symbol domain / variable target $t$** (breaking $W$/$W^{-1}$), rather than fixed-embedding Disjointness alone.
