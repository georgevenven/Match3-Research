# Adversarial Audit of the Exact Unrounded Softmax Lower-Bound Proof

## 1. Verdict Summary

The core algebraic counting lemma ($K \ge \binom{N}{t-1}$) and the anchored-padding exact sum payload mechanism are **mathematically sound** under exact unrounded Layer-1 softmax (`PosFree.exactMean id rfl`), algebraic score differences (or weights that are distinct Laurent monomials in algebraically independent reals), arbitrary real values, and all length-$N$ inputs with repetitions.

However, the audit identifies **three bugs/omissions** in the stated sketch, **three hard falsifications** showing why algebraicity, unroundedness, and per-head bounds cannot be dropped, and **three genuine strengthenings** (including removing the implicit $\Omega_d$ dependence in [exact_alphabet.md](../exact_alphabet.md)).

All claims and counterexamples are verified with exact rational/polynomial arithmetic in [exact_audit.py](exact_audit.py) ([tests.txt](tests.txt)).

---

## 2. Step-by-Step Verification of the Core Algebraic Proof

Let $q \in \Sigma$ be a fixed receiver, $s(y)$ algebraic scores (or $s(y) - s(q)$ algebraic), and $v(y) \in \mathbb{R}$ nonconstant.

1. **Lindemann–Weierstrass & Laurent monomials (Sound):** Choosing a $\mathbb{Q}$-basis of $\mathrm{span}_{\mathbb{Q}}\{s_i - s_1\}$ and clearing integer denominators yields $\mathbb{Q}$-linearly independent algebraic $\beta_1, \dots, \beta_d$ with $s_i - s_1 = \sum_j a_{ij} \beta_j$ ($a_i \in \mathbb{Z}^d$ pairwise distinct). By Lindemann–Weierstrass, $u_j = e^{\beta_j}$ are algebraically independent over $\overline{\mathbb{Q}}$ (hence over $\mathbb{Q}$), giving $F := \mathbb{Q}(u_1, \dots, u_d) \cong \mathbb{Q}(X_1, \dots, X_d)$ and $e^{s_i - s_1} = u^{a_i}$. The same holds immediately if weights $w_i$ are distinct Laurent monomials in any transcendence basis subset.
2. **Arbitrary real values via $F$-linear projection (Sound, no Axiom of Choice needed):** Set $U := \mathrm{span}_F\{v_1, \dots, v_t\} \subseteq \mathbb{R}$, which has $\dim_F U \le t < \infty$. If $v_1 \ne v_2$, extending $\{v_1 - v_2\}$ to an $F$-basis of $U$ gives an $F$-linear $\varphi : U \to F$ with $\varphi(v_1) \ne \varphi(v_2)$. Cross-multiplying $\mu(x) = \mu(y)$ produces a relation $\sum_i c_i v_i = 0$ with $c_i \in F$; applying $\varphi$ and clearing the common nonzero denominator $D(X) \in \mathbb{Q}[X]$ yields $W(y) Z(x) = Z(y) W(x)$ in $\mathbb{Q}[X^{\pm 1}]$.
3. **Primality, non-divisibility, and equal-support bound (Sound for $t \ge 2$ distinct weights, and $t \ge 3$ with one repeated weight):**
   - $W(x) = \sum_{i=1}^t x_i X^{a_i}$ has unit coefficient $X^{a_1}$ on $x_1$, hence is prime in the UFD $\mathbb{Q}[X^{\pm 1}, x]$.
   - Since $\deg_x W = \deg_x Z = 1$, $W \mid Z$ in $\mathbb{Q}[X^{\pm 1}, x]$ forces $Z_i(X) = Q(X) X^{a_i}$ for all $i$, contradicting $\tilde{v}_1 \ne \tilde{v}_2$ (or $z_1 \ne z_2$ on a repeated weight).
   - For at least two distinct monomials in $X$, $W(x)$ has positive directional width along a separating linear functional (or lex order on $\mathbb{Z}^d$), so $W(x)$ divides no nonzero polynomial in $\mathbb{Q}[x]$; by Gauss's Lemma, primality and $W \nmid Z$ persist in $\mathbb{Q}(x)[X^{\pm 1}]$.
   - Hence $W(y) Z(x) = Z(y) W(x)$ over $K = \mathbb{Q}(x)$ implies $W(y) = Q(X) W(x)$ in $K[X^{\pm 1}]$. If $W(y) \ne 0$, comparing lex-max and lex-min exponents of $Q(X) W(x)$ against $\mathrm{supp}(W(y)) \subseteq \mathrm{supp}(W(x))$ forces $\mathrm{supp}(Q) = \{0\}$, so $Q(X) = c \in K$ and $W(y) = c W(x)$, $Z(y) = c Z(x)$. Distinct monomials force $y = c x$ (and for one repeated pair $u_a = u_b$ with $z_a \ne z_b$, $y_a + y_b = c(x_a + x_b)$ plus $Z(y) = c Z(x)$ gives $(y_a - c x_a)(z_a - z_b) = 0 \implies y = c x$).
4. **Signed minors and simplex injection (Sound):** Choosing $t-1$ independent rows of $M(x)$ gives $(t-1) \times t$ matrix $A(x)$ of homogeneous linear forms over $\mathbb{Q}$ with $\ker_K A(x) = K \cdot x$. Its signed $(t-1) \times (t-1)$ minors vector $m(x) \in \mathbb{Q}[x]^t$ satisfies $m_j(x) = R(x) x_j$; since $\gcd(x_1, \dots, x_t) = 1$ ($t \ge 2$), $R(x) = P(x) \in \mathbb{Q}[x]$ is nonzero homogeneous of degree $t - 2$. Substituting $x_1 = N - \sum_{i>1} x_i$ gives nonzero $p(z_2, \dots, z_t)$ of degree $\le t - 2$ on $\Sigma_{t-1, N-1} = \{z \in \mathbb{Z}_{\ge 0}^{t-1} : \sum z_i \le N - 1\}$. Because evaluation $V_{N-1} \to \mathbb{Q}^{\Sigma_{t-1, N-1}}$ is an isomorphism, multiplication by $p$ injects $V_{N - 1 - (t - 2)}$ into $\mathbb{Q}^{\{p \ne 0\}}$, giving $|\{p \ne 0\}| \ge \binom{N}{t - 1}$ for all $2 \le t \le N + 1$ (Test 2).

---

## 3. Bugs, Omissions, and Exact Alignment with `PosFree.lean`

1. **Bug in prompt's Case-2 sketch ($t = 2$ off-by-one):**
   If the only differing $v$ occurs at $q$'s score ($s(y^*) = s(q), v(y^*) \ne v(q)$, and $v(y) = v(q)$ on all other scores), fixing **exactly one** copy ($b = 1$) of $y^*$ gives histograms with $m_1 \ge 2, \sum_{i=1}^t m_i = N$, whose count is $\binom{N + t - 3}{t - 1}$. For $t \ge 3$ this is $\ge \binom{N}{t - 1}$, **but for $t = 2$ it yields $N - 1 < N = \binom{N}{1}$** (Test 1).
   *Fix:* Also include $b = 0$ (all $q$, giving $v(q) \ne \mu|_{b=1}$) for $1 + (N - 1) = N$, or vary $b \in \{0, \dots, N-1\}$ for $1 + \binom{N + t - 2}{t}$ distinct means (matching `exact_alphabet.md` line 33).

2. **Missing $+ C$ term for depth $D \ge 2$:**
   The prompt states $H m R \log(N K) = \Omega(N)$ for "exact unrounded softmax L1". This holds **only at depth $D = 1$**. For depth $D \ge 2$, even in [PosFree.lean](../../work/PosFree.lean) with **no residual connection**, a Layer-1 head with $H_1 = 1, m_1 = 2, \ell_1 = 2, R_1 = 3, K_{\text{per-}q} = N$ ($Q(q)=(q,0)$, $K(y) \in \{(1,0),(0,1)\}$ by parity, $v(y) \in \{0,1\}$) has $H_1 m_1 R_1 \log(N K_1) = O(\log N) \ll N$, yet $\mu(q) = n_{\text{even}} / (n_{\text{even}} + n_{\text{odd}} e^q)$ is strictly injective in $q$, passing every row's exact symbol to Layer 2 (Test 5). Thus depth $\ge 2$ requires $H_1 m_1 R_1 \log(N K_1) + C = \Omega(N)$ as in `exact_alphabet.md` (1).

3. **Constant-value heads must be discarded:**
   A head with constant $v_{h,o}(y)$ across $\Sigma$ can have $\ell = N$ with $K = 1$; such heads must be explicitly discarded first (0 communication bits).

4. **Alignment with [PosFree.lean](../../work/PosFree.lean) and [TraceWords.lean](../../work/TraceWords.lean):**
   - Matches `PosFree.exactMean id rfl` (unrounded) and **not** the repo's rounded primitives `PosFree.outputGrid R` or `PosFree.fixed R`.
   - Relies on per-head `coord` boundedness (`TraceWords.BlockOK.head`), **not** summed `raw` (`BlockOK.sum`): two cancelling heads ($v^{(2)} = -v^{(1)}$) have $K_{\text{raw}} = 1$ at $\ell = N$ (Test 4).
   - Uses all length-$N$ inputs with repetitions (matches `TraceWords.Fits`, fails on distinct-only promises).
   - Note: if `TraceWords.Fits S` uses an **algebraic** alphabet $S \subset \overline{\mathbb{Q}}$ (such as `PortAlphabet.words L`), Lindemann–Weierstrass directly forces $\ell = 1$ for every nonconstant head (`exact_alphabet.md` line 86) without the polynomial-nonvanishing machinery, which is needed specifically when the $K$-element codebook may contain arbitrary transcendental reals.
   - Layer 1 anchored-padding does **not** extend to Layer $\ge 2$, because Layer-2 inputs are coupled outputs of Layer 1 rather than arbitrary multisets.

---

## 4. Explicit Finite Falsifications (Why Hypotheses Cannot Be Dropped)

1. **Algebraic-free falsification (Test 3):**
   Take real scores $s_i = \ln(i)$ ($w_i = i$ for $i = 1, \dots, \ell$) and $v_i = 1/i$. Then $\mu(x) = N / \sum_{i=1}^\ell i x_i$, so
   $$K = (\ell - 1)(N - 1) + 1 = O(\ell N) \ll \binom{N}{t - 1} \qquad (\forall\, t \ge 3).$$
   For $K = N^2$, this permits $\ell = N$, making $R = \min(N, \binom{m+\ell-1}{\ell-1}) = N$ and trivializing the communication lower bound. At $N = 2$, $w_j = j$, $v_1 = 0$, $v_j = 1 + 1/j$ collapses to $K = 2$ for arbitrary $\ell$. (Compare also `exact_alphabet.md` line 92's $w(i,j) = 2^{\langle i,j\rangle}$ example with $K = O(N^4)$ and $\ell = \log_2 N + 1$.)

2. **Post-rounded falsification (Test 4):**
   For `PosFree.outputGrid (2^L)` (grid mesh $2^{-192 L}$), integer scores $s_j = -400 j$ and values $v_j = j$ ($0 \le j < \ell$, $L = 2, N = \ell = 100$) keep every exact mean in $[0, 1.88 \times 10^{-170}) \subset [0, 2^{-384})$, collapsing to $K_{\text{rounded}} = 1$. Even with bounded scores $s_j = j/\ell \in [0, 1]$, dyadic $v_j = j \cdot 2^{-192 L - 20}$ gives $K_{\text{rounded}} = 1$. Arbitrary monotone rounding gives $K_{\text{rounded}} \le 2$ unconditionally.

3. **Summed-head (`PosFree.raw`) falsification (Test 4):**
   Two heads with identical algebraic scores $s_j = j$ and opposite values $v^{(2)} = -v^{(1)}$ give `raw = 0` identically ($K_{\text{raw}} = 1$) at $\ell = N$.

---

## 5. Genuine Strengthenings

1. **Full $t$-range ($2 \le t \le \min(\ell, N + 1)$):**
   The multiplication injection only requires $N - 1 - (t - 2) \ge 0 \iff t \le N + 1$, not $t \le 1 + N/2$ (Test 2). The maximum over $t$ occurs at $t = \min(\ell, 1 + \lfloor N/2 \rfloor)$.

2. **Uniform count-only refinement of `exact_alphabet.md` (eliminates $\Omega_d$!):**
   In `exact_alphabet.md` lines 67–80, when $K < \binom{N}{d+1}$ and values depend only on senders (as in `PosFree.lean`), if some query hits $d+1$ levels then $\Sigma$ partitions into $k \le d+1$ classes $C_1, \dots, C_k$ on each of which the **full value vector** $V(y) \equiv v^{(j)} \in \mathbb{R}^m$ is constant, and every query hits $\le d$ levels on each $C_j$.
   *Strengthening:* In that boundary case, Bob does **not** need to send $m$-coordinate value sums at all—sending only the integer counts $|I_B \cap C_j \cap \{s(q_{j,a}, \cdot) = s_{j,a}\}| \in \{0, \dots, N\}$ on a public basis of size $\le R = \binom{m + d - 1}{d - 1}$ per class suffices to reconstruct both $|B_{q,s}|$ and $\sum_{B_{q,s}} V(y) = \sum_{j=1}^k |B_{q,s} \cap C_j| v^{(j)}$ exactly (Test 6). Cost in that case is $O((d+1) R \log(2N))$ (no $m \log K$ factor), while the $\le d$-level case costs $O(R(\log(2N) + m \log(2K)))$ (no $d+1$ factor). Thus with **absolute constants** (valid even for growing $d = d(N)$):
   $$K < \binom{N}{d+1} \;\Longrightarrow\; H \cdot \min\!\left(N,\; \binom{m + d - 1}{d - 1}\right) \cdot \Big((d + 1)\log(2N) + m \log(2K)\Big) + C = \Omega(N).$$

3. **Algebraic-free exact lower bound ($N \ge 3$):**
   For arbitrary real scores $s_1, \dots, s_\ell$ and nonconstant real $v$ (shifting $v_1 = 0$),
   $$K \ge \max\!\left(N,\; \frac{1}{2}\sqrt{(N - 2)(\ell - 1)}\right).$$
   *Proof:* Case 2 ($v_j = 0$ for $j \ge 2$) yields $K \ge (N-2)(\ell-1) + 2$ via $(N-2)\{w_1, \dots, w_\ell\}$. In Case 1, if $k_0 = |\{j \ge 2 : v_j = 0\}| \ge (\ell-1)/2$, fixing one $a$ with $v_a \ne 0$ gives $K \ge (N-2)k_0 + 1$. Otherwise $k_1 = |Z_+| \ge (\ell-1)/2$; on each fiber $F_{c_1} = \{j \in Z_+ : \mu(u_1 + (N-1)u_j) = c_1\}$, all $u_j$ satisfy $w_j v_j = c_1 w_j + c_1 w_1 / (N-1)$, so on $2 u_1 + (N-2) F_{c_1}$ we have $\mu = c_1 - \frac{N c_1 w_1}{(N-1)(2 w_1 + W)}$, strictly injective in $W \in (N-2)\{w_j : j \in F_{c_1}\}$, giving $K \ge (N-2)(|F_{c_1}| - 1) + 1$. Combining with $K \ge R_1 = |f_1(Z_+)|$, $R_1 \max |F_{c_1}| \ge k_1$, and $K \ge N$ gives $K \ge \frac{1}{2}\sqrt{(N-2)(\ell-1)}$ (verified in Test 3).

---

## 6. Prior Art

- **Transcendence / exponential independence:** Lindemann–Weierstrass (1882/1885); Baker, *Transcendental Number Theory* (1975), Ch. 1 Thm. 1.4.
- **Simplex polynomial nonvanishing:** Alon–Füredi / standard triangular Newton-binomial interpolation on the integer simplex.
- **Communication lower bound:** Razborov (1992) / Klauck (2010) non-disjointness.
- **Repo context:** [exact_alphabet.md](../exact_alphabet.md), [score_levels.md](../score_levels.md), [direct-product.md](../direct-product.md), [repeated.md](../repeated.md), [PosFree.lean](../../work/PosFree.lean), [TraceWords.lean](../../work/TraceWords.lean).
