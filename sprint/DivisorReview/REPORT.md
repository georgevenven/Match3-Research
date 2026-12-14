# Adversarial Review: No-Margin Two-Layer Softmax Lower Bound via Möbius Divisor Counting

## 1. Verdict Summary

The core mathematical mechanism — combining rank-$R$ Taylor approximation of private rows, Hopkins–Kane–Lovett–Mahajan (HKLM, FOCS 2020) Theorem 1.5 point location via real-valued public-coin GT ([repeated.md](../repeated.md)), and fractional-linear $4 \times 4$ determinant vanishing + divisor counting along $u \in \{u_1, u_1 \pm u_2\}$ — is **fundamentally sound** and genuinely breaks the $K < N$ barrier of [repeated.md](../repeated.md) at polynomial uniform-grid resolution $\Delta_{\max} \le N^a \varepsilon$ with **zero margin**.

However, our audit identifies:
- **Five concrete bugs/omissions** in the stated sketch (all fixable, affecting $U_0$ coverage, abort vs. revelation, the $8N^a$ ratio-error amplification, $V_0$-shift height blowup, and exact ternary zero/tie handling at $\rho = 0$).
- **Three hard falsifications** showing why neither arbitrary $K = \mathrm{poly}(N)$ non-uniform thresholds, nor unbounded $\Delta_{\max}/\varepsilon$, nor unbounded logits $B \gg N$ can be handled by this method.
- **Two genuine strengthenings**: (i) completely dropping $B \le a \ln N$ in favor of $d = O(B + a \ln N)$ (since the Möbius discriminant height $|H| = O(N^{3a+3})$ is independent of $B$, yielding the full square-root exponent even at super-logarithmic $B = N^{o(1)}$ for $m = O(1)$, and polynomial bounds up to $B = N^{1/(2m+2)}$), and (ii) removing both the $r^2$ factor and the "fixed-value" caveat to get $r(C + rR) \ge N^{1 - o(1)}$ for **arbitrary** sender values via the deterministic $1 + c_i$ design (matching [curvature.md](../curvature.md)).

All claims, bugs, fixes, and counterexamples are verified with exact rational/integer and 120-digit decimal arithmetic in [verify_divisor.py](verify_divisor.py) ([tests.txt](tests.txt)).

---

## 2. Step-by-Step Audit & Bugs / Required Fixes

### Bug 1 (Omission): Padding symbol $U_0$ must be included in the coverage & leverage event
In the randomized-reference construction, $U_1, \dots, U_L$ receive multiplicities $c_1, \dots, c_L \in \{0, \dots, b\}$ and $U_0$ receives the leftover $c_0 = N - 2n - 1 - \sum_{l=1}^L c_l$ copies.
- The sketch tests "all alternatives/$t$" against $U$, omitting $U_0$.
- If $U_0$ is not tested against $U_1, \dots, U_L$, then:
  1. $v_c(U_0)$ can lie outside $[\min_{l=1}^L v_c(U_l), \max_{l=1}^L v_c(U_l)]$ (prob. up to $2r/(L+1)$), pushing $f(c)$ outside $[\min_U v, \max_U v]$ and breaking the derivative lower bound;
  2. $K_h(U_0)$ can fail leverage against $U_1, \dots, U_L$ (prob. up to $2H(m+1)/(L+1)$), breaking $|s(q, z) - s(q, U_0)| \le \sqrt{L}\cdot\mathrm{spread}_U(s)$ and even breaking exactness at $\rho_U = 0$ (Test 1B: $K(U_1..U_L) = 0$ gives $\rho_U = 0$ while $K(U_0) = 1$ gives $|s(q, z) - s(q, U_0)| = 1$).
- **Fix:** Include $U_0$ in the tested set $\{U_0, t, A_1^0, A_1^1, \dots, B_n^0, B_n^1\}$ against $U = \{U_1, \dots, U_L\}$ (exact constant $1$ in $|s(q,z) - s(q, U_0)| \le \sqrt{L}\cdot \mathrm{spread}_U(s)$ follows by centering at the midpoint $c_q = \frac{1}{2}(\max_U s + \min_U s)$, giving $\frac{\sqrt{L}}{2}\mathrm{spread}_U(s)$ for each of $z$ and $U_0$; Test 1A), adding only $O(r/L)$ to the failure probability. Equivalently, include $U_0$ in $U$ and allow $u_1, u_2$ to implicitly shift $c_0$ via $-e_l$.

### Bug 2 (Logical gap): Must abort on the $O(nr/L)$ bad event rather than revealing violating slots
For each $\mu = f(c) \in [v_{\min}, v_{\max}]$, we verified (Test 2A) that at least one $u \in \{u_1, u_1 + u_2, u_1 - u_2\}$ satisfies the **stronger** bounds $|u \cdot w| \ge \rho$ (not just $\rho/2$) and $|u \cdot w(v - \mu)| \ge \Delta/(2N^a)$, even when $u_1 = \pm u_2$ (where $u_1$ already works and the zero vector is never selected).
- However, this relies critically on $\mu \in [v_{\min}, v_{\max}]$ so that $w(v_{\max})(v_{\max} - \mu)$ and $w(v_{\min})(\mu - v_{\min})$ have the same sign.
- If a violating private alternative were merely "revealed" instead of aborting, a single outlier $v(A_i^{x_i}) \notin [v_{\min}, v_{\max}]$ can pull $\mu$ outside $[v_{\min}, v_{\max}]$, making $u \cdot w(v - \mu) = 0$ simultaneously for **all three** directions $u \in \{u_1, u_1 \pm u_2\}$ (Test 2B: $v \in \{0, 1\}, w \in \{1, 99/100\}, \mu = 100$).
- **Fix:** Because $\Pr[\neg \mathcal{E}_{\text{cov}}] \le (4n+2)\frac{2r + 2H(m+1)}{L+1} \le \frac{24(n+1)r}{L+1} \le \frac{48}{C_0}$, simply take $C_0 \ge 48000$ in $L = C_0 n r$ and **abort** (0 bits, error $\le 1/1000$) whenever $\neg \mathcal{E}_{\text{cov}}$.

### Bug 3 (Constants & Dimension): Ratio-error amplification $8 N^a$ and exact aggregate dimension
- With $w(q, y) = e^{s(q, y) - s_{\max}(q)} \in [W^{-1}, 1]$ ($W := e^B$, so $W \le N^a$ under $B \le a \ln N$) and $\tilde{v}(y) = v(y) - v(U_0) \in [-\Delta, \Delta]$, if each of the $2n$ private rows has weight Taylor error $\le \tau_0$, then $|\hat{Z} - Z| \le 2n \tau_0$ and $|\hat{P}_{\text{centered}} - \tilde{P}| \le 2n \tau_0 \Delta$.
- Since $Z \ge N / W$, the mean error is
  $$|\hat{f} - f| \le \frac{4n \tau_0 \Delta}{\hat{Z}} \le \frac{8n W}{N} \tau_0 \Delta \le 8 W \tau_0 \Delta.$$
  Setting the point-location half-width equal to the per-row error $\tau_0$ fails whenever $n W > N$ (Test 3A shows $10^5\times$ amplification at $N = 1000, n = 100, a = 2$).
- **Clean one-line Taylor bound (uniform over all $\rho \ge 0$, including tiny $\rho$):** By MVT on $\ln$, $S = \mathrm{spread}_U(s) \le W \rho$. Pulling **one** factor of $|z| \le \sqrt{L} W \rho$ out of $|z|^{d+1}$ and bounding the remaining $d$ factors by $B^d$ gives
  $$\tau_0 = e^{s(q, U_0) + \xi - s_{\max}(q)} \frac{|z|^{d+1}}{(d+1)!} \le \rho \sqrt{L} W \frac{B^d}{(d+1)!}$$
  (using $s(q, U_0) + \xi \le s_{\max}(q)$ to eliminate $e^{|z|}$). Thus choosing $d$ so that $\frac{B^d}{(d+1)!} \le \frac{1}{8} N^{-20(a+2) - 1/2} W^{-2}$ yields $|\hat{f} - f| \le \tau \Delta$ with $\tau = \rho N^{-20(a+2)}$ for **every** $\rho \ge 0$ simultaneously, with no case split on tiny $\rho$.
- **Aggregate dimension:** Point location operates on $X = (\zeta^{(h)}, \pi^{(h,o)}, 1) \in \mathbb{R}^{HR + rR + 1}$ of dimension $D \le 2rR + 1$ (the prompt writes $rR$, omitting the $HR$ denominator aggregates and $+1$ homogenizing coordinate). Total HKLM cost with $Q = O(L r N^a)$ hyperplanes and $O(\log^2 N)$-bit real GT per query is $O_a(r R \log^5 N)$ bits.

### Bug 4 (Height bound): Unshifted $y_k$ breaks raw Hadamard / coefficient height for large offset $V_0$
- Along any line $c + j u$ ($j \in \{0, \dots, b\}$, at most $8(b+1)^{L-1}$ lines covering $\{0, \dots, b\}^L$, handling short lines automatically), $g(j) = (P_0 + j P_1)/(Z_0 + j Z_1)$ satisfies:
  $$|D| = |P_1 Z_0 - P_0 Z_1| \ge \frac{\Delta N}{2 W^2}, \qquad |g'(j)| \ge \frac{\Delta}{2 N W^2}, \qquad |g[j_1, j_2, j_3]| \ge \frac{\Delta \rho}{4 N^2 W^2}.$$
- Every near-grid hit has $|g(j_k) - (\theta_0 + y_k \varepsilon)| \le \eta := 2 \tau \Delta \ll \min\big(\frac{\varepsilon}{3}, \frac{\Delta}{4 N W^2}, \frac{\Delta \rho}{8 N^2 W^2}\big)$, guaranteeing unique nearest integer $y_k$ (no half-integer ties), distinct $y_k$, and strict noncollinearity of every triple.
- **Shift subtlety:** If $v(y) \in [V_0, V_0 + \Delta_{\max}]$ for huge $V_0$ (e.g. $V_0 = 10^{30}$), then raw integer grid indices $y_k \approx V_0/\varepsilon$ make raw $3 \times 3$ minors $|A_0|, |A_1|$ blow up as $\Theta(V_0)$ and invalidate naive Hadamard bounds (Test 4A).
- **Fix:** Subtract $y_1$ via column operations, setting $y_k' = y_k - y_1 \in [-N^a - 2, N^a + 2]$. Then $\det[1, j, y, j y] = \det[1, j, y', j y']$, Hadamard yields $|\det(M_{\text{int}})| \le 112 N^{2a+2} (\eta/\Delta) < 1 \implies \det(M_{\text{int}}) = 0$, the first three shifted hits give integer Möbius coefficients with $B_1 = -\det[1, j, y'] \ne 0$, $H = A_0 B_1 - A_1 B_0 \ne 0$ (else $k \le 2$ since $j_i, y_i'$ are distinct), and $|H| \le 27 N^3 (N^a + 2)^3 = O(N^{3a+3})$. Each hit produces a distinct divisor $B_1 j_k + B_0 \mid H$, bounding hits per line by $2 \tau(|H|) = N^{O((a+1)/\log\log N)} = N^{o(1)}$.

### Bug 5 (No-margin rounding, zero/ties, and $\rho = 0$ affine collapse)
- When $\rho = 0$, $g(j)$ is **affine** ($B_1 = 0$) and can hit grid thresholds on **100%** of a line (Test 4B). The proof survives $\rho = 0$ solely because $\tau = 0$ makes the truncated mean **exact**, collapsing $\hat{f} - (\theta \pm \tau\Delta)$ to the single exact hyperplane $P - \theta Z = 0$.
- Consequently, exact **ternary** sign recovery $\{-1, 0, +1\}$ (not merely $\{-1, +1\}$) is required at $\rho = 0$ to support arbitrary open/closed/floor/ceil/round-to-even boundaries with zero margin.
- **Airtight fix (zero precision needed):** Even if HKLM Theorem 1.5 were invoked as a strict-sign $\{-1, +1\}$ black box, running it twice on symbolic lexicographic perturbations $x(\pm \vec{\epsilon}) = x \pm (\epsilon, \epsilon^2, \dots, \epsilon^D)$ — evaluating each query $\langle q, x \rangle$ by one ternary real-valued GT ([repeated.md](../repeated.md), line 97) and breaking exact ties publicly via $\operatorname{sign}(\pm q_{j^*})$ at the first nonzero coordinate $j^*$ of $q$ — recovers exact ternary signs $\{-1, 0, +1\}$ on all $Q$ hyperplanes at $2\times$ queries (Test 5). For $\rho > 0$, any exact hit $f = \theta$ is flagged unresolved and resolved with exact ternary GT.

### Scope Boundaries
- Requires **sender-only** values $v(y)$ (or low-rank $v(q, y)$) for the rank-$R$ aggregate factorization.
- Requires rounding **per head coordinate** before summing heads (`PosFree.outputGrid`, $r = Hm$), not post-sum rounding (`raw`).

---

## 3. Hard Falsifications of Proposed Extensions

1. **Arbitrary $K = \mathrm{poly}(N)$ monotone thresholds (dropping the uniform grid):**
   **Falsified at $K = N + 1$** (Test 6A). Take $m = 1, B = 0.001, v(y) \in \{0, 1\}, w(q, y) \in \{1, e^{0.001}\}$ (optionally perturbed by $10^{-1000} y/M$ to give full exact rank). Placing $K = N + 1$ thresholds at $\theta_k = \frac{e^{0.001} k}{N - k + e^{0.001} k}$ yields **100%** unresolved near-threshold hits across all $c \in \{0, \dots, b\}^L$. The uniform arithmetic progression $\theta_k = \theta_0 + k\varepsilon$ is essential for integer $4 \times 4$ determinants (only subsets of a uniform grid of range $\le N^a \varepsilon$, e.g. rationals of common denominator $\le N^a$, are covered).
2. **Dropping $\Delta_{\max} \le N^a \varepsilon$ on a uniform grid:**
   **Falsified** both for the divisor lemma and for the theorem itself (Test 6B). Setting $H = \operatorname{lcm}(1, \dots, b) = e^{\Theta(b)}$ gives $y(j) = H/j$ with **$b$ (100%) exact grid hits** on one line; and at $\Delta_{\max}/\varepsilon = (N+1)^M$, exact multiset encoding solves Match3 with $r = R = C = 1$. The proof does extend smoothly up to $\Delta_{\max}/\varepsilon \le N^{o(\log\log N)}$ (keeping $\tau(|H|) = N^{o(1)}$).
3. **Arbitrary unbounded logits ($B = \infty$, e.g. $B \gg N$):**
   **Falsified** for the near-grid mechanism (Test 6C). Geometric weights $w(q, y) = e^{100 N \pi(y)}$ ($m = 1$) with $v(y) \in \{0, \varepsilon\}$ ($K = 2$) place 100% of $c$ within $N e^{-100 N}$ of a threshold while forcing Taylor/Chebyshev degree $d = \Omega(B)$.

---

## 4. Two Genuine Strengthenings

1. **Drop $B \le a \ln N$ to arbitrary $B$ via $d = O(B + a \ln N)$:**
   Because the Möbius discriminant height $|H| = O(N^{3a+3})$ is **completely independent of $B$**, tracking $W = e^B$ through all bounds only requires $\frac{B^{d-1}}{d!} \le N^{-2a-5} e^{-5B}$, which holds for $d = \lceil 10 e B + 10(a+3)\ln N \rceil$ (Test 3B). Hence $r^3(C + rR) \ge N^{1 - o(1)}$ (and $r(C + rR) \ge N^{1 - o(1)}$ below) holds for **arbitrary $B$** with $R = \binom{m+d}{d}$:
   - At $m = O(1)$ and **super-logarithmic** $B = N^{o(1)}$ (e.g. $\mathrm{poly}(\log N)$ or $2^{\sqrt{\log N}}$), $R = O_m(B^m) = N^{o(1)}$, preserving the **full square-root exponent**.
   - At $m = O(1)$ and polynomial $B \le N^\gamma$ ($\gamma < 1/m$), it still yields polynomial lower bounds $r(C + r B^m) \ge N^{1 - o(1)}$.
2. **Deterministic $1 + c_i$ design gives $r(C + rR) \ge N^{1-o(1)}$ without fixed values:**
   Using deterministic Match3 tags mod $N^4$ ($S = 2n + 1$, verified zero accidental hits with reuse in Test 7), giving each actual slot $1 + c_i$ copies with leftover $t$, and encoding the even-degree polynomial error radius $E_z = e^B x_z^d / d!$ directly inside the $O(rR)$ aggregate statistics (as in [curvature.md](../curvature.md)) guarantees $f(c) \in [\min_{\text{actual}} v, \max_{\text{actual}} v]$ and $|x_z| \le e^B \rho$ with probability $1$. This eliminates $U$, leverage, and the $r^2$ penalty, yielding **$r(C + rR) \ge N^{1 - o(1)}$** (the $\sqrt{N}$ exponent whenever $R = N^{o(1)}$ and $C = \widetilde{O}(r)$) for **arbitrary** sender values — no fixed-value restriction or adaptive public basis is needed.
