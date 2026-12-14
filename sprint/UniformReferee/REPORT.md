# Adversarial Referee Report: `sprint/uniform_grid.md`

**Target:** [uniform_grid.md](../uniform_grid.md)  
**Inherited dependencies audited:** [rational_depth.md](../rational_depth.md), [grid_depth.md](../grid_depth.md), [interactive_depth.md](../interactive_depth.md), [repeated.md](../repeated.md), [opposite.md](../opposite.md)  
**Executable tests:** [adversarial_tests.py](adversarial_tests.py)

---

## 1. Executive Verdict

**Accept with minor clarifications (no fatal mathematical flaw found).**

The main lower bound (2) is **sound**, and its central mechanisms—Bombieri–Pila curve covering on right-half-plane analytic functions, Artin–Schreier modular jets at $0$, Blaschke interpolation on $\Re z > 0$ after removing $(y - y_\infty)$ factors, shifted cancellation at $y_\infty$, and depth-uniform interactive point location—all survive adversarial audit.

At the same time, this audit identifies:
1. **Five minor statement/proof imprecisions** (key-grid absorption scope, bidirectional-attention assumption, both-sign execution of Step 2, Taylor-degree threshold $> 2ec_a(L+\ell)$, and a version-sensitive theorem number in the HKLM citation).
2. **Sharp adversarial counterexamples** proving that relaxing *any* of the core hypotheses (polynomial height on $a_i$, polynomial denominator on $a_i v_i$ even when $a_i \equiv 1$ and $|v_i| \le 1/2$, rank-1 scores, or $U \ge 1$) completely breaks (2).
3. **Concrete sharpenings**, most notably that the exponent of $\log(2N)$ in (2) is an **absolute constant** independent of *both* depth $D$ and height parameter $a$ (giving $C + a^{O(1)}(\log 2N)^{16}\sum_\lambda \sqrt{U_\lambda} \ge \Omega(N)$ and allowing mildly growing $a(N)$).

---

## 2. Section-by-Section Adversarial Verification

### 2.1 Section 1 & Literature (Multiplicity of $X = 1$)
- **Proof check:** Valid as written, including $p = 2$ ($\zeta = -1$, $2^m \mid P(-1)$). The choice $X_0 = \lceil C_a \sqrt{U}\ell \rceil$ has no circularity because $\ell / (\log(4C_a) + (a/2+1)\ell)$ is increasing on $\ell \ge \ln 2$.
- **Literature & sharpening:** The cyclotomic argument goes back to Amoroso (1990) / Mignotte (1992). Using $\sum_{p \le X_0}(p-1) = \Omega(X_0^2 / \log X_0)$ already sharpens (3) from $O_a(\sqrt{U}\ell^2)$ to $O_a(\sqrt{U/\log(2U)}\,\ell)$. By **Borwein–Erdélyi–Kós (1999, *Proc. LMS*; 2013, *Acta Arith.*)** (cf. Schur 1933), the sharp bound is $m = O(\sqrt{U \log(2\|P\|_1)}) = O(\sqrt{U a \ell})$. Conversely, pigeonhole on $\{0,\dots,H\}^{U+1}$ guarantees nonzero $P \in [-H,H][X]$ divisible by $(X-1)^m$ with $m = \Omega(\sqrt{U \log H / \log(2+U/\log H)})$ (verified in Test 6e: $m = 19 = 1.9\sqrt{U}$ at $U=100, H=1000$). Thus the $\sqrt{U}$ barrier is tight up to logarithms.

### 2.2 Section 2 & Inherited Bombieri–Pila (`rational_depth.md`, §1)
- **Normalization:** Under $\alpha a_i = p_i / D_0$ and $\alpha a_i v_i = r_i / D_0$ ($1 \le p_i \le N^a$, $|r_i| \le N^a$), dividing by $a_{\max}$ cancels $D_0$ and $\alpha$ simultaneously: $\tilde a_i = p_i / p_{\max} \in [N^{-a}, 1]$ and $\tilde a_i v_i = r_i / p_{\max}$ share denominator $p_{\max} \le N^a$. Both $y_0 = T(1)/Z(1)$ and $y_\infty = B_0 / A_0$ have rational height $\le N^{a+1}$ (note: this may exceed $N^a$, which causes no issue since $|\theta - y_*| \ge N^{-(2a+1)}$ still holds for all $\theta \neq y_*$ of height $\le N^a$).
- **Bombieri–Pila check:** Each of the 8 subintervals $I \subset [1,2]$ of length $1/8$ has midpoint $t_c \in [17/16, 31/16]$, so $D(t_c, 1/2)$ lies strictly in $\Re z \ge 9/16 > 0$. Hence $|T(e^{-Qz})| \le N^{a+1}$ and $|Z(e^{-Qz})| \le N$ hold uniformly for *all* $Q > 0$ regardless of logit spread $QU$. Choosing $d = \Theta(a\ell)$ gives $b = (d+1)^2 = \Theta(a^2 \ell^2)$ and $\log \|P\|_1 = O(a^4 \ell^4)$, independent of $K$ and $c_2$ (verified in Test 7).

### 2.3 Section 3 & Inherited Modular Test (`grid_depth.md`, §§1–2)
- **Small scales ($Q \le 1/K$, $\theta \neq y_0$):** Since $K = \lceil \sqrt{U}\rceil$, $QU \le U/K \le K$, so `grid_depth.md` applies with $B = K$ and common denominator $A = \operatorname{lcm}(\operatorname{den}(Q), p_{\max}) \le 2 N^{2a}$. The modular operator $(\partial+\lambda)^p - (\partial+\lambda) \equiv -\partial \pmod p$ (the Artin–Schreier / $p$-curvature identity) annihilates all exponential factors simultaneously and produces a nonzero derivative of order $l \le p \deg_t P = O(a^5 \ell^5 \log(a\ell))$ with $|G^{(l)}(0)| \ge A^{-(d+l)} = \exp(-O(a^6 \ell^6 \log(a\ell)))$. This holds even for polynomial $B = K \le N^{a/2}$ and all edge cases ($y_0 \le 0$, residual $\deg_y \tilde P = 0$; verified in Test 3).
- **Exceptional cut $\theta = y_0$:** Exact; moreover $G_0^{(m)}(0) = m! \alpha_m (-Q)^m$ cancels the $m!$ in Cauchy's derivative bound directly, so the $\log(m!) = O_a(K\ell^3)$ loss in line 68 is avoidable.

### 2.4 Section 4: Large Dyadic Scales ($Q > 1/K$), Changing Cuts, Factor Removal at $y_\infty$, and Shifted Cancellation
- **Arbitrary changing rational cuts $\theta_i \neq y_\infty$ & factor removal at $y_\infty$:** Verified. Bombieri–Pila requires only $|f_Q(t_i) - \theta_i| \le e^{-L_0}$ and rational heights, accommodating arbitrarily varying $\theta_i$ across nodes $t_i$. Removing $(y - y_\infty)^{k_0}$ preserves exact vanishing $\tilde P(t_i, \theta_i) = 0$ because $\theta_i \neq y_\infty \implies (\theta_i - y_\infty)^{k_0} \neq 0$, adds only $O(a d \ell) = O(a^2 \ell^2)$ to $\log \|\tilde P\|_1$, and leaves $p_0(t) = A_0^{\tilde d}\tilde P(t, y_\infty) \not\equiv 0$ (even if $\tilde d = 0$ or $\tilde s = 0$). By $\ell_1$-submultiplicativity, $\sum_{j \ge 0}\|p_j\|_1 \le \|\tilde P\|_1 N^{(a+1)\tilde d} = \exp(O(a^4 \ell^4))$ independently of $U$ and $Q$. Since $|1+t| \ge \max(1, |t|)$ on $\Re t \ge 0$, $H(t) = G(t)/(1+t)^{\tilde s}$ obeys $\|H\|_{H^\infty(\mathbb{H}_+)} \le \exp(O(a^4 \ell^4))$. Among $\tilde s + 1$ integers starting at $\lceil K\ell^{c_0}\rceil$ (already $\ge 4$ for $N \ge 2, c_0 \ge 5$), some $R$ has $p_0(R) \neq 0$; clearing $p_{\max}^{\tilde d}$ gives $|p_0(R)| \ge N^{-a\tilde d}$, while the $j \ge 1$ tail is $\le \exp(O(a^4 \ell^4) - QR)$ with $QR > \ell^{c_0}$. The constant ordering (BP $\to c_0 \to c_1 \to c_2$) is strictly non-circular (verified in Test 4a).
- **Right-half-plane Blaschke interpolation:** Verified. Each $b_i(z) = (z-t_i)/(z+t_i)$ is a Möbius bijection $\mathbb{H}_+ \to \mathbb{D}$ sending $t_i \mapsto 0$, so inductive Schwarz-lemma division requires no boundary continuity. For $R \ge 4$ and $t_i \in [1,2]$, $0 < b_i(R) = 1 - \frac{2t_i}{R+t_i} \le 1 - \frac{4}{3R} < e^{-1/R}$ (verified in Test 4c).
- **Shifted cancellation of top levels at $\theta = y_\infty$:** Verified and **essential**. Test 4b demonstrates concretely with $j_* = 20, Q = 4$:
  1. Unshifted $|f_Q(t) - y_\infty| \approx 1.9 \times 10^{-53} \ll e^{-L}$ across *all* $t \in [1,2]$, which would flag every rational query.
  2. Multiplying un-omitted local Taylor approximations of $j < j_*$ by $e^{Q j_* t}$ amplifies $10^{-30}$ local error to $\sim 1.3 \times 10^{22}$.
  3. Omitting all $j < j_*$ on both sides before Taylor expansion (valid because $s_j^{(A)} + s_j^{(B)} = 0$ for $j < j_*$) keeps $\sum_{j \ge j_*} (|s_j^{(A)}| + |s_j^{(B)}|) = O(N^{2a+2})$ and achieves error $7.6 \times 10^{-22}$.

### 2.5 Section 5 & Inherited Interactive Simulation (`interactive_depth.md`, §1; `repeated.md`)
- **Protocol cost over growing depth:** Verified. Since $U_\lambda \ge 1$, assuming $\sum_\lambda \sqrt{U_\lambda} < N$ (otherwise (2) is trivial) forces $\Lambda < N$ charged reads and $K_\lambda < N$. Empty (local-only) layers cost $0$ bits and $0$ error. Because Sections 1–4 are *worst-input deterministic*, there is zero bad-count failure probability; conditional on prior steps succeeding, every subroutine uses fresh public coins, so telescoping error over $\Lambda < N$ reads stays $\le 1/100$ with $b = O(\ell)$ fingerprint bits and $O(\ell)$ HKLM repetitions—completely independent of $D$. Hard message/flag caps guarantee worst-case communication bounds even on failure paths.
- **Secret irrational rescaling $\alpha$:** Step 1's rank binary search on $\{p/q : 1 \le p,q \le N^a\}$ (cost $O_a(\ell^3)$ bits) recovers exact reduced rationals $p_i/p_{\max}, r_i/p_{\max}$ even when $\alpha$ is unknown and irrational (verified with $\alpha = \sqrt{6}$ in Test 5).
- **Why HKLM point location is needed:** Sending $d' = O_a(L+\ell)$ Taylor coefficients directly to $e^{-2L}$ precision would cost $\Theta(L^2) = \widetilde{\Theta}(U)$ bits, losing the square root. HKLM reduces this to $O(d' \operatorname{polylog} N) = K \ell^{O(1)}$ bits. Notably, Step 4 is insensitive to tie-breaking at $\pm e^{-3L/2}$: even a strict-sign LDT suffices because either tie outcome at $\pm e^{-3L/2}$ remains valid.
- **Last-layer cost $C$:** `repeated.md` line 99 verifies $C = O(1 + H_D m_D p \log^2(2N))$ at error $\le 1/100$ for monotone $p$-bit external rounding (if $H_D m_D p > N$, send the private string directly or note (2) holds trivially).

### 2.6 Section 6 (Match3 Reduction)
- Verified exhaustively for $N \in [4, 19]$ and by adversarial/random sampling through $N = 64$ (Test 1): **valid for all $N \ge 4$** under both distinct-index and reuse-allowed Match3, with all $N$ rows distinct. Total success probability $\ge 2/3 - 1/100 - 1/100 = 194/300 > 3/5$, triggering the $\Omega(n) = \Omega(N)$ randomized non-disjointness bound (Kalyanasundaram–Schnitger 1992; Razborov 1992).

---

## 3. Minor Imprecisions & Clarifications

1. **Key-grid absorption (line 16):** *"The scale and origin of a common key grid can be absorbed in $q$ and a cancelling shift"* requires the *rescaled* query $q_{\text{eff}} = h q$ to satisfy the rational height bound of line 14 (e.g., rational step $h$ of polynomial height). Irrational $h = \ln 2$ breaks `grid_depth.md`'s modular test ($\lambda \notin \mathbb{Q}$), and $h = 2^{-N}$ breaks Section 3's $|Q|^m \ge \exp(-O_a(m\ell))$ lower bound. Also Step 1 exchanges grid indices $j_i \in \{0,\dots,U\}$, not arbitrary unbounded origins.
2. **Global/bidirectional attention implicit in (1):** Equation (1) assumes a shared sender table across all receivers. Interleaved receiver-dependent causal masking ($i \le r$) breaks the shared-$(T,Z)$ protocol.
3. **Both-sign execution of Step 2 (lines 101–102):** Line 101 states *"per direction and sign"* for $y_0, y_\infty$, and Steps 2–5 must likewise be run separately for $q > 0$ (distances from $\max j_i$, giving $y_{+\infty}, j_*^+$) and $q < 0$ (distances from $\min j_i$, giving $y_{-\infty}, j_*^-$), since $y_{+\infty} \neq y_{-\infty}$ and $j_*^+ \neq j_*^-$ in general (exercised in Test 5).
4. **Taylor degree constant (line 103):** The bound $(2Qj)^{d'+1}/(d'+1)!$ for $Qj \le c_a(L+\ell)$ requires the implicit constant in $d' = O_a(L+\ell)$ to strictly exceed $2e c_a$ (for $d' < 2e \cdot \text{cutoff}$, the remainder diverges exponentially, as confirmed during Test 4b).
5. **Citation numbering (line 104):** Hopkins–Kane–Lovett–Mahajan (FOCS 2020, arXiv:2004.11380) is cited as *"Theorem 1.5"*; across arXiv versions Theorem 1.5 can refer to the Barthe/isotropic characterization while the randomized point-location LDT appears as Theorem 1.4/1.5 depending on revision. Citing the point-location theorem explicitly by statement/version avoids ambiguity.
6. **Zero extra bits when all layers satisfy (1) (line 24):** Line 24 says *"take $C = 0$, apart from one output bit."* Because the target starts at a public state and all layer-$D$ read answers are public, both parties already know the output bit locally—literally $C = 0$.

---

## 4. Counterexamples to Relaxed Hypotheses (Verified in Test 6)

On the Section 6 Match3 instance ($n = \lfloor N/4 \rfloor$, $U = n - 1$, $\sqrt{U} = \sqrt{n} \ll N$, last-layer OR cost $C = O(\log^2 N)$), relaxing any single core hypothesis yields a 2-layer solver with 1 first-layer read violating (2):

| Relaxed hypothesis | Explicit construction (keeping all other hypotheses intact) | Result |
|---|---|---|
| **Height bound on $a_i$** | Exact rational $a_i = 2^{-N i^2}$, $j_i = i$, $v_i = y_i \in \{0,1\}$, integer $q_k = \operatorname{round}(2N\ln 2\cdot k) \le 2N^2$, single cut $\theta = 1/2$ | Recovers all $n$ bits of $y$ in **1 read** ($\sqrt{U} = \sqrt{n} \ll N$) |
| **Denominator bound on $a_i v_i$** (even with $a_i \equiv 1, |v_i| \le 1/2$) | $a_i \equiv 1$, Bob sets $v_i = y_i 2^{-N i^2}$, Alice sets $v_i = -\tfrac12 2^{-N i^2}$ at $j = i$, integer $q_k$, single cut $\theta = 0$ | Recovers all $n$ bits of $y$ in **1 read**; also $v_j = (-1)^j\binom{U}{j}/2^U$ gives multiplicity $m = U$ at $X = 1$, breaking §§1,3 directly |
| **Rank-1 scalar score** | Rank-2 score $s(q,k) = -N(q-k)^2$, $a_i \equiv 1$, $v_i \in \{0,1\}$, $U = n-1$ | Recovers all $n$ bits of $y$ in **1 read** |
| **$U \ge 1$** | $U = 0$ (average pooling) over $n$ layers, 1 read/layer | Solves Match3 with $\sum_\lambda \sqrt{U_\lambda} = 0$ |

---

## 5. Sharpenings

1. **Absolute-constant logarithmic exponent (independent of both $D$ and $a$):** Tracking exact $a$-dependence gives $d = \Theta(a\ell)$, $\log\|P\|_1 = O(a^4\ell^4)$, $R = \Theta(a^4 K\ell^4)$ (saving one $\ell$ over $\ell^5$), $u = \Theta(a^8 K\ell^8)$, $L = \Theta(a^9 K\ell^9)$, and HKLM + binary-search GT per read $O(a^{O(1)} K \ell^{16})$ (or $\ell^{15}$ with Nisan's noisy-binary-search GT). Thus (2) sharpens to
   $$C + a^{O(1)} (\log(2N))^{16} \sum_\lambda \sqrt{U_\lambda} \ge \Omega(N),$$
   which even permits mildly growing $a = a(N)$ (e.g., $a = \operatorname{polylog} N$).
2. **Section 1 multiplicity:** Sharpened to $O_a(\sqrt{U/\log(2U)}\,\ell)$ by Chebyshev's prime sum, or $O(\sqrt{U a \ell})$ via Borwein–Erdélyi–Kós (1999).
3. **Generalizing to $a_i \ge 0$ and $U_\lambda = 0$:** Works verbatim for row-independent masking ($a_i \ge 0$, not all zero) by taking extrema over $\{i : a_i > 0\}$, and for $U_\lambda \ge 0$ by replacing $\sqrt{U_\lambda}$ with $\sqrt{1 + U_\lambda}$.
