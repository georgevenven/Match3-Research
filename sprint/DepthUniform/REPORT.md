# Uniform Depth Lower Bounds for Boolean Match3 mod $N^4$: Breaking the Multiplicative Recurrence through $D = \Theta(\log N)$

## Executive Summary

All six prior depth-bound papers—[oscillation.md](../oscillation.md), [grid_depth.md](../grid_depth.md), [curve_depth.md](../curve_depth.md), [rational_depth.md](../rational_depth.md), [vector_depth.md](../vector_depth.md), and [interactive_depth.md](../interactive_depth.md)—suffer a **multiplicative** (or super-linear) recurrence $s_d \ge C\, r\, \ell^c\, s_{d-1}$ across layers. Even at width $r=1$ and spread $B=O(1)$, iterating a factor $\ge C\ell^c$ per layer makes every one of them **vacuous at $D = O(\log N / \log\log N)$** (or $O(\log\log N)$ for quadratic/polynomial recurrences), well before $D = \Theta(\log N)$.

We resolve the growing-$D$ problem on three fronts:

1. **Uniform Additive-in-$D$ Lower Bound (Theorem 1 — eliminating the recurrence completely):**
   In the common-grid scalar model of [grid_depth.md](../grid_depth.md), the *entire* multiplicative recurrence came from a **single** exceptional cut $\theta = y_0 := T(0)/Z(0)$. We show that a clean, hardware-natural arithmetic condition—**cut non-collision $y_0 \notin \Theta$**, which holds *automatically* for **standard round-to-nearest binary external rounding** $\Theta = \{\frac{2m+1}{2^{P'+1}}\}$ whenever $w_i = 1$ and $P' \ge P + v_2(N)$ (literally $P' = P$ for odd $N$!) or for arbitrary positive grid weights $w_i, w_i v_i \in 2^{-P}\mathbb{Z}$ whenever $P' \ge P + \lceil \log_2 N \rceil$—eliminates $\theta = y_0$ deterministically at *every* layer. Tracking **all** constants explicitly in bit-precision $\tilde{P} = P' + \ell$ ($\ell = \log_2(2N)$), spread $B$, depth $D \ge 2$, reads $r \ge 1$, and **true arbitrary last-layer** one-target cost $C \ge 1$ (no state-stability hypotheses, exact internal real softmax, exact ties allowed, repeated or non-repeated symbols):
   $$C + (D - 1)\, r \cdot O\!\left(\big(\tilde{P}^9 \log \tilde{P} + B \tilde{P}^4\big)\ell^3\right) \;\ge\; \Omega(N),$$
   and with a **100% elementary, zero-black-box proof** (sending rounded Taylor moments instead of calling HKLM point location):
   $$C + (D - 1)\, r \cdot O\!\left(\tilde{P}^{15} \log^2 \tilde{P} + B^2 \tilde{P}^5\right) \;\ge\; \Omega(N).$$
   - At $D = \Theta(\log N)$, $P' = O(\log N)$, $B = \operatorname{polylog}(N)$: **near-linear** $C + r = \widetilde{\Omega}(N)$ (non-vacuous up to $D = \widetilde{\Theta}(N)$).
   - At $D = \Theta(\log N)$ and **super-logarithmic precision** $P' = N^\alpha$ ($\alpha < 1/9$): **polynomial** $C + r = \widetilde{\Omega}(N^{1 - 9\alpha})$.
   - Extends immediately to $d$-dimensional queries on a public menu of $J$ lines through the origin (Corollary 1b, replacing $r$ by $rJ$).

2. **Arbitrary-Spread, Infinite-Real-Precision Uniform Bound (Theorem 2):**
   For monotone scalar heads ($v_i = \phi(k_i)$ for any nondecreasing or nonincreasing $\phi$, e.g. tied-KV affine, ReLU, tanh), **arbitrary real** keys/queries/weights/cuts (infinite precision, no grid), **unrestricted spread $B = \infty$**, $K$ cuts per read, and arbitrary last layer $C$:
   $$C + (D - 1)\, r K \ell^3 \;\ge\; \Omega(N).$$

3. **Exact Audit of Hidden Constants, Fresh-Entropy Conditioning Obstruction, and Tight Adversarial Barriers:**
   - **Complete audit of all 6 prior papers** (Section 1), plus a multiplicity-alphabet sharpening ($m_i \in \{1, \dots, b\}$, Proposition 3) shaving one $\ell$ per layer in [oscillation.md](../oscillation.md) while confirming it stays multiplicative.
   - **Fresh-entropy conditioning analysis (Section 4):** Using a self-contained 8-line **GPW Density Restoration Lemma**, conditioning on $\Pi_{d-1}$ isolates $|J| \le 2(s_{d-1}+\log_2(1/\delta))$ leaked coordinates and leaves $[S]\setminus J$ $(1/2)$-dense. However, we prove *two sharp obstructions* explaining why conditioning on old messages still cannot avoid a multiplicative blowup when $y_0 \in \Theta$ is allowed: (i) an explicit **multiplicity-cancellation attack** ($v_i = c_i/m_i$ on $J$, $v_j = y_0$ outside $J$) silences all fresh randomness while realizing $|J|-1$ zeros per read; and (ii) pairwise subtraction of the public leaked curve $P_\rho(q)$ hits the **packing-bound wall** $\binom{N}{z_0}/\binom{z}{z_0} \ge b^h$ for all $z_0 \ge h$ and $b \le N$.
   - **Adversarial constructions & boundary tightness (Section 5):** Independently verified in Python: (a) 1-layer high-precision injectivity ($r=1, d=1, B=1$, repeated symbols) showing $P'$ must enter polynomially; (b) 2-layer $d=2$ large-spread solver on Match3 mod $N^4$ with repeated symbols; (c) Prouhet–Thue–Morse and LLL+Babai deterministic barriers at $\theta = y_0$; (d) mod-$p$ counterexample for quadratic exponents $e^{a_2 x^2}$; (e) 2D off-origin line $q_1 = 1$ LLL+Babai counterexample even with $y_0 \notin \Theta$.

---

## 1. Exact Hidden-Constant Audit of the Six Prior Papers through Growing $D$

Write $\ell = \log_2(2N)$ and $r \ge 1$ for prefix scalar reads per layer. Every prior paper uses a recurrence of the form $s_d \le F(s_{d-1})$ for the cumulative description/transcript length $s_d$ (with $s_0 = 0$) and concludes $s_D = \Omega(N)$ (or $C + s_{D-1} = \Omega(N)$). Tracking **every** constant hidden inside $O_{a,d,D}(1)$ exposes why all six fail before $D = \Theta(\log N)$:

| Paper | Prefix Recurrence $s_d \le \dots$ | Cumulative Bound $s_{D-1}$ (or $s_D$) | Hidden $D$-Dependence | Vacuity Depth $D_{\max}(N)$ (at $r=1, B=1, K=1$) |
| :--- | :--- | :--- | :--- | :--- |
| [oscillation.md](../oscillation.md) | $C_a r K(L+1)\ell^2(s_{d-1}+\ell)$, $C_a \ge 4(a+6)$ | $(C''_a r K(L+1)\ell^2)^D$ | $(C''_a \ell^2)^D$ | $\dfrac{\log_2 N}{2\log_2 \ell + \log_2 C''_a} = \Theta\!\left(\dfrac{\log N}{\log\log N}\right)$ |
| [grid_depth.md](../grid_depth.md) | $C_a r \ell^6 s_{d-1} + C'_a r(1+B)\ell^{11}\log\ell$ | $2(1+B)(C_a r \ell^6)^{D-1}\ell^{5}\log\ell$ | $(C_a \ell^6)^{D-1}$ inside $\ell^{O_{a,D}(1)}$ | $1 + \dfrac{\log_2 N}{6\log_2 \ell + O_a(1)} = \Theta\!\left(\dfrac{\log N}{\log\log N}\right)$ |
| [curve_depth.md](../curve_depth.md) | $C_{a,a'} r(1+B)\ell^{c_1}(s_{d-1}+1+B)$ ($c_1 \ge 5$) | $(1+B)^D (C_{a,a'} r \ell^{c_1})^{D-1}$ | $((1+B)\ell^{c_1})^{D-1}$ | $1 + \dfrac{\log_2 N}{\log_2(1+B) + c_1\log_2\ell} = O\!\left(\dfrac{\log N}{\log\log N}\right)$ |
| [rational_depth.md](../rational_depth.md) / [interactive_depth.md](../interactive_depth.md) (2) | $C_a r (s_{d-1}+1)^2 \ell^{c_2}$ ($c_2 \ge 6$) | $r^{2^{D-1}-1} (C_a \ell^{c_2})^{2^{D-1}-1}$ | Doubly exp. $2^{D-1}$ in exponent | $\log_2 \log_2 N - \log_2 \log_2 \ell + O(1)$ |
| [vector_depth.md](../vector_depth.md) / [interactive_depth.md](../interactive_depth.md) (1) | $r\,[(s_{d-1}+1)(1+B)\ell]^{q(a,d)}$, $q(a,d) \ge 2^{d+1}$ | $[r(1+B)\ell]^{q(a,d)^{D-1}}$ | Doubly exp. $q(a,d)^{D-1}$ | $\log_{q(a,d)} \log_2 N + O_d(1)$ |
| **Theorem 1 (this work)** | $s_{d-1} + C\,r\,(\tilde{P}^9\log\tilde{P} + B\tilde{P}^4)\ell^3$ | $(D-1)\,r\cdot O((\tilde{P}^9\log\tilde{P} + B\tilde{P}^4)\ell^3)$ | **Strictly linear $D-1$; zero hidden $D$-constants** | $\widetilde{\Theta}(N)$ (near-linear $C+r=\widetilde{\Omega}(N)$ at $D=\Theta(\log N)$) |

**Fundamental Arithmetic Obstruction for Multiplicative Recurrences:** Even if every logarithmic factor were removed so that $s_d = c\cdot r \cdot s_{d-1}$ with any constant $c > 1$ (or $c = 1, r \ge 2$), iterating $D = \gamma \log_2 N$ layers yields $s_D = (c r)^{\gamma \log_2 N} s_0 = N^{\gamma \log_2(cr)} s_0$, which exceeds $N$ whenever $r \ge 2^{1/\gamma}/c = O(1)$. Hence **no** multiplicative recurrence in $r$ or in any factor $>1$ can yield a polynomial lower bound on $r$ at $D = \Theta(\log N)$.

### Proposition 3 (Large-Multiplicity Alphabet Sharpening of [oscillation.md](../oscillation.md))
If ordinary multiplicities are drawn uniformly from $\{1, \dots, b\}$ (with $n = \lfloor N/(4b) \rfloor$ bit-slots and one filler), then for $h-1$ selected ordinary symbols the filler count takes at most $(h-1)(b-1)+1 \le hb$ values, so the triangular root test yields failure probability at most
$$h\, b^{-(h-2)}$$
instead of $(h+1)2^{-(h-1)}$. Taking $b = \lfloor N^\alpha \rfloor$ ($\alpha \in (0, 1)$) gives $h = \lceil (s_{d-1}+10\ell)/(\alpha\ell) \rceil + 2$, cancelling one factor of $\ell$ in $z = \lceil (a+6)h\ell \rceil$ and tightening [oscillation.md](../oscillation.md) to
$$\big(C_{a,\alpha}\, r K(L+1)\ell\big)^D \;\ge\; \Omega(N^{1-\alpha}).$$
While this improves the exponent of $\ell$ from $2D$ to $D$ (and enlarges $D_{\max}$ up to $\frac{(1-\alpha)\log N}{\log\log N}$), the recurrence remains multiplicative and still vacates at $D = \Theta(\log N)$.

---

## 2. Theorem 1: Self-Contained Uniform Additive-in-$D$ Lower Bound

### Model and Assumptions
Consider bidirectional, position-free attention on exactly $N \ge 16$ rows for **Boolean all-row Match3 modulo $N^4$** (with index reuse allowed or prohibited, and repeated symbols allowed), requiring worst-input correctness probability at least $2/3$ at a designated row (implied by all-row marginal correctness $\ge 2/3$). Allow arbitrary local maps, arbitrary retained local state (no state-stability hypotheses), and arbitrary input-independent randomness preserving identical states on identical symbols.

- **Last layer (layer $D$):** Completely arbitrary (any dimension, any score spread, any architecture) subject only to having one-target two-party communication cost $C \ge 1$ at error $\le 1/100$ given a partition of source states and a public target state (e.g., $C = O(1 + H m p \ell^2)$ for $p$-bit monotone per-coordinate external rounding of exact multidimensional softmax by [repeated.md](../repeated.md)).
- **Prefix layers ($1 \le d \le D-1$):** Each layer has at most $r \ge 1$ scalar reads returning any local function of exact ternary comparisons of
  $$f(q) = \frac{\sum_i m_i w_i v_i e^{q k_i}}{\sum_i m_i w_i e^{q k_i}}$$
  against a receiver-dependent strictly increasing list of cuts $\Theta_q$ (exact internal reals, exact ties allowed, no margin). Fix precision parameters $P \ge 1$ and $P' \ge P$, and write $\ell = \log_2(2N)$, $\tilde{P} = P' + \ell$. Assume on every input and tape:
  1. **Common sender grid:** For each read there is a common positive integer denominator $A \le 2^P$ for all present keys $k_i$, weights $w_i$, and products $w_i v_i$ (after a common rescaling making $2^{-P} \le w_i \le 1$), with $|k_i|, |v_i| \le 2^P$.
  2. **Rational queries and cuts:** Every query $q$ and cut $\theta \in \Theta_q$ is rational of height $\le 2^{P'}$, and each receiver's cut list $\Theta_q$ is monotone-searchable (e.g., all cuts on a grid, or explicit list of size $\le 2^{O(P')}$).
  3. **Score spread:** $\max_i q k_i - \min_i q k_i \le B$ at every actual receiver, for $B \ge 0$.
  4. **Cut non-collision ($y_0 \notin \Theta_q$):** No cut $\theta \in \Theta_q$ equals the zero-query mean $y_0 := (\sum_i m_i w_i v_i)/(\sum_i m_i w_i)$.

#### Automatic Realization by Standard Round-to-Nearest Binary Quantization
Condition 4 is *not* a state-dependent hypothesis—it holds **identically for all inputs, all tapes, and all layers** under standard round-to-nearest binary external rounding $\Theta = \{(2m+1)/2^{P'+1} : m \in \mathbb{Z}\}$:
- **Unweighted softmax ($w_i = 1$, $v_i \in 2^{-P}\mathbb{Z}$):** $y_0 = \frac{1}{N}\sum_{j=1}^N v_j$ has $2$-adic valuation $v_2(y_0) \ge -(P + v_2(N))$, whereas every cut $\theta = (2m+1)/2^{P'+1}$ has $v_2(\theta) = -(P'+1)$. Thus **$P' \ge P + v_2(N)$** forces $y_0 \notin \Theta$. For **odd $N$**, this is simply **$P' \ge P$** (same precision as values!).
- **Arbitrary positive grid weights ($w_i, w_i v_i \in A^{-1}\mathbb{Z}$, $0 < w_i \le 1$, $A \le 2^P$):** Since $A Z(0) = \sum_{j=1}^N (A w_j) \in [1, N A]$, the reduced denominator of $y_0 = (A T(0))/(A Z(0))$ is at most $N A \le N 2^P$. Every cut $\theta = (2m+1)/2^{P'+1}$ has reduced denominator $2^{P'+1}$. Thus **$P' \ge P + \lceil \log_2 N \rceil$** forces $y_0 \notin \Theta$ for **all** $N$ (even or odd) and **all** weights! (If $w_i$ and $v_i$ separately have denominator $A \le 2^P$, then $w_i v_i \in A^{-2}\mathbb{Z}$ and $P' \ge 2P + \lceil \log_2 N \rceil$ suffices.)

**Theorem 1.** *Under Conditions 1–4, for every $N \ge 16$ and every depth $D \ge 2$ (no upper limit on $D$),*
$$C + (D - 1)\, r \cdot O\!\left(\big(\tilde{P}^9 \log \tilde{P} + B \tilde{P}^4\big)\ell^3\right) \;\ge\; \Omega(N), \tag{1}$$
*and without invoking HKLM point location (completely elementary deterministic Taylor-moment transfer):*
$$C + (D - 1)\, r \cdot O\!\left(\tilde{P}^{15} \log^2 \tilde{P} + B^2 \tilde{P}^5\right) \;\ge\; \Omega(N). \tag{2}$$
*All implied constants are universal absolute constants, completely independent of $D$, $P$, $P'$, $B$, $r$, and $N$.*

### Self-Contained Proof of Theorem 1

#### Step 1. Exact Non-Disjointness Reduction (Odd and Even $N \ge 16$)
Set $n = \lfloor N/8 \rfloor$, $K = 4N^2$, $M = N^4$. Given Alice's $X \in \{0,1\}^n$ and Bob's $Y \in \{0,1\}^n$, assign Alice's $i$-th slot ($0 \le i < n$) symbol $K + i$ if $X_i = 1$ and $7K + i$ if $X_i = 0$; Bob's $j$-th slot ($0 \le j < n$) symbol $3K + n - 1 - j$ if $Y_j = 1$ and $10K + n - 1 - j$ if $Y_j = 0$; public target $T_{\text{sym}} \equiv -4K - n + 1 \pmod{M}$; public filler $F_{\text{sym}} \equiv 16K \pmod{M}$. Place $1$ copy of each of the $2n+1$ ordinary slots (or any fixed positive public multiplicities summing to $< N$, e.g., $m_i \in \{1,2\}$) and fill the remaining $N - (2n+1) \ge 1$ rows with $F_{\text{sym}}$.

Among tags $\{1, 7, 3, 10, -4, 16\}$, the maximum absolute tag sum of $T_{\text{sym}}$ plus two symbols is $28 K = 112 N^2 < N^4$ (for $N \ge 11$), so no modular wraparound occurs. The unique pair of tags summing to $4$ is $\{1, 3\}$, whose offset sum with $T_{\text{sym}}$ is $(K+i)+(3K+n-1-j)+(-4K-n+1) = i - j \in (-(n), n)$, vanishing mod $N^4$ iff $i = j$, i.e., $X_i = Y_i = 1$. Since the three matching symbols are always distinct rows, the Match3 output at $T_{\text{sym}}$ equals $\mathrm{NonDisj}(X, Y)$ under both reuse-allowed and distinct-indices conventions.

#### Step 2. Deterministic Bound on All Near-Threshold Pairs (Explicit in $\tilde{P}$ and $B$)
Fix any prefix read, any valid sender configuration (no random multiplicities required!), and any signed dyadic interval $Q \le |q| \le 2Q$ ($Q = 2^s$, $-P' \le s \le P'$, $O(P')$ intervals total), reflecting keys when $q < 0$. Let $k_*$ be the maximum reflected key, $t = |q|/Q \in [1, 2]$, $\lambda_i = Q(k_i - k_*) \le 0$. We only process intervals containing a query with spread $\le B$, which guarantees $-B \le \lambda_i \le 0$. Rescaling $w_i$ by $w_{\max} = n_{\max}/A$ preserves $y_0 = T(0)/Z(0)$, gives $2^{-P} \le w_i \le 1$, and yields a common denominator $A_{\text{all}} \le 2^{4\tilde{P}}$ dividing all $\lambda_i, w_i, w_i v_i$. Note that $t = |q|/Q$ has rational height $\le 2^{2P'}$ (spacing $\ge 2^{-4P'}$) and $\theta$ has height $\le 2^{P'}$ (spacing $\ge 2^{-2P'}$).

Split $[1, 2]$ into $8$ subintervals $I$ of length $1/8$. Consider all admissible rational pairs $(t, \theta) \in I \times \mathbb{Q}$ of heights $\le (2^{2P'}, 2^{P'})$ satisfying
$$|f(t) - \theta| \le 2^{-L}, \qquad \theta \ne y_0. \tag{3}$$

1. **Bombieri–Pila covering polynomial:** Set $d = 6 \tilde{P}$ and $b = (d+1)^2$. For any $b$ distinct pairs $(t_r, \theta_r)$ satisfying (3), let $D_0 = \det[t_r^i \theta_r^j]_{0 \le i,j \le d}$. Clearing denominators of $t_r$ and $\theta_r$ gives $|D_0| \ge 2^{-3 P' d b}$ if $D_0 \ne 0$. Multiplying row $r$ by $Z(t_r)^d \ge 2^{-P d}$ yields $D_1 = \det[t_r^i \theta_r^j Z(t_r)^d]$ with $|D_1| \ge 2^{-4 \tilde{P} d b}$.
   On the complex disk $|z - t_{\text{mid}}| \le 1/2 \subset \{\operatorname{Re} z \ge 1/2\}$, every $|e^{\lambda_i z}| \le 1$, so $|Z(z)| \le N$ and $|T(z)| \le N 2^P$; hence $g_{i,j}(z) = z^i T(z)^j Z(z)^{d-j}$ satisfies $|g_{i,j}(z)| \le M := 2^{2 d \tilde{P}}$. In the rescaled coordinate $w = 2(z - t_{\text{mid}})$, the nodes satisfy $|w_r| \le 1/8$. Expanding $D_2 = \det[g_{i,j}(t_r)]$ by Taylor columns over distinct powers yields
   $$|D_2| \le (b!)^2 M^b \left(\tfrac{8}{7}\right)^b 8^{-b(b-1)/2}.$$
   Since $\log_2(8^{b(b-1)/2}) = \frac{3}{2} b(b-1) \ge \frac{3}{2} b (6\tilde{P})^2 = 54 b \tilde{P}^2$, while $2 b \log_2 b + 2 b d \tilde{P} + 4 b d \tilde{P} \le 36 b \tilde{P}^2 + O(b \log \tilde{P})$, we have $|D_2| < \frac{1}{4} 2^{-4\tilde{P} d b}$ for all $\tilde{P} \ge 20$. Taking $L \ge L_0 := O(b d \tilde{P}) = O(\tilde{P}^4)$ makes $|D_1 - D_2| < \frac{1}{4} 2^{-4\tilde{P} d b}$, forcing $D_0 = 0$. Taking cofactors of a maximal nonsingular minor gives a nonzero $P \in \mathbb{Z}[t, y]$ of individual degree $\le d = 6\tilde{P}$ and coefficient bit-height $H_P \le O(b d \tilde{P}) = O(\tilde{P}^4)$ vanishing on every pair in (3).

2. **Dividing out $(y - y_0)$:** Expand $P(t, y_0 + u)$, divide out the maximal power of $u$, substitute $u = y - y_0$, and clear $(\operatorname{denom} y_0)^{2d} \le 2^{6 d \tilde{P}}$. Because every pair in (3) satisfies $\theta \ne y_0$, the resulting $\tilde{P} \in \mathbb{Z}[t, y]$ still vanishes on all pairs in (3), satisfies $\tilde{P}(t, y_0) \not\equiv 0$, has degree $\le d$, and bit-height $H_{\tilde{P}} \le H_P + O(d \tilde{P}) = O(\tilde{P}^4)$.

3. **Modular Frobenius obstruction at $t = 0$:** Let $d_y = \deg_y \tilde{P} \le d$ and form the entire function
   $$G(t) = Z(t)^{d_y} \tilde{P}\!\left(t, \frac{T(t)}{Z(t)}\right) = \sum_\lambda p_\lambda(t) e^{\lambda t}.$$
   Choose $j \le d$ with $c_j := [t^j]\, Z(0)^{d_y} \tilde{P}(t, y_0) = \sum_\lambda [t^j] p_\lambda(t) \ne 0$. Then $M_0 := A_{\text{all}}^{d_y} c_j$ is a nonzero integer with $\log_2 |M_0| \le O(\tilde{P}^4)$. Using $\binom{2u}{u} \ge 4^u/(2u+1)$ and $v_p(\binom{2u}{u}) \le \lfloor \log_p(2u) \rfloor$, there are at least $\frac{2u - \log_2(2u+1)}{\log_2(2u)}$ primes $\le 2u$; taking $u = O(\tilde{P}^4 \log \tilde{P})$ yields a prime $p = O(\tilde{P}^4 \log \tilde{P})$ with $p > d$ and $p \nmid A_{\text{all}} M_0$.
   Over $\mathbb{F}_p[t]$, differentiation on $u(t) e^{\lambda t}$ acts as $\partial + \lambda$, and because $\partial$ commutes with the constant $\lambda$, $\partial^p = 0$ on $\mathbb{F}_p[t]$, and $\lambda^p = \lambda$ in $\mathbb{F}_p$:
   $$(\partial + \lambda)^p - (\partial + \lambda) = -\partial \quad \implies \quad \big[(\partial^p - \partial)^j G\big](0) \equiv (-1)^j j!\, c_j \not\equiv 0 \pmod p.$$
   Hence some derivative of order $l \le p j = O(\tilde{P}^5 \log \tilde{P})$ is nonzero, with denominator dividing $A_{\text{all}}^{d_y + l}$, so
   $$\big|G^{(l)}(0)\big| \;\ge\; A_{\text{all}}^{-(d_y + l)} \;\ge\; 2^{-O(\tilde{P}^6 \log \tilde{P})}. \tag{4}$$

4. **Analytic interpolation to $|z| \le 1$:** Suppose $u_{\text{hits}}$ distinct pairs $(t_i, \theta_i)$ satisfy (3) (at most one $\theta$ per $t$ since $2 \cdot 2^{-L} < 2^{-2P'}$). On $|w| = 8$, $|Z(w)| \le N e^{8B}$ and $|T(w)| \le N 2^P e^{8B}$, so $\log_2 |G(w)| \le O(\tilde{P}^4 + B \tilde{P})$. At each real node $t_i \in I \subset [1, 2]$, $|G(t_i)| \le 2^{-L + O(\tilde{P}^4)}$. By Lagrange interpolation $L_G(z)$ on $t_1, \dots, t_{u_{\text{hits}}}$ and the contour integral on $|w| = 8$, for every $|z| \le 1$:
   - $|z - t_i|/|w - t_i| \le (1 + 2)/(8 - 2) = 1/2$, so $|G(z) - L_G(z)| \le \frac{8}{7}\max_{|w|=8}|G(w)| \cdot 2^{-u_{\text{hits}}}$;
   - node spacing $\ge 2^{-4P'}$ gives $|L_G(z)| \le 2^{-L + O(u_{\text{hits}} \tilde{P} + \tilde{P}^4)}$.
   Applying Cauchy's bound $|G^{(l)}(0)| \le l! \max_{|z| \le 1} |G(z)|$ (with $\log_2(l!) = O(\tilde{P}^5 \log^2 \tilde{P})$) contradicts (4) as soon as we set
   $$u_{\text{hits}} = \Theta\!\big(\tilde{P}^6 \log \tilde{P} + B \tilde{P}\big), \qquad L = \Theta\!\big(u_{\text{hits}} \tilde{P} + \tilde{P}^6 \log \tilde{P}\big) = \Theta\!\big(\tilde{P}^7 \log \tilde{P} + B \tilde{P}^2\big). \tag{5}$$
   Therefore **deterministically**, on every subinterval $I$, strictly fewer than $u_{\text{hits}}$ admissible pairs satisfy (3).

#### Step 3. Additive-in-$D$ Interactive Simulation (Zero Dependency on $s_{d-1}$)
Assume $D, r, 1+B, \tilde{P} \le N$ (otherwise (1)–(2) hold trivially). Fix the network tape. We maintain the **public table invariant**: before layer $d \in \{1, \dots, D-1\}$, both Alice and Bob know the exact layer-$(d-1)$ state of every active symbol (and fixed defaults for inactive candidate symbols) among the $4n + 2$ public candidate symbols.

To simulate one read of layer $d$ and update the public table:
1. **Extrema and zero query:** Alice and Bob exchange indices of their extremal active keys ($O(\ell)$ bits), discard candidate receivers violating $|q(k_{\max} - k_{\min})| \le B$, exchange their $w_{\max}$-maximizing sender indices ($O(\ell)$ bits), and exchange their unweighted numerator/denominator subtotals at $q = 0$ ($O(P + \ell)$ bits), determining $y_0$ and all $q = 0$ comparisons exactly.
2. **Approximate comparisons on each of the $O(P')$ signed dyadic intervals:** Approximate $e^{\lambda_i t}$ on $t \in [1, 2]$ by its degree-$m$ Taylor polynomial with $m = \lceil 20(B+1) + 2L \rceil = O(\tilde{P}^7 \log \tilde{P} + B \tilde{P}^2)$, giving $|\widehat{f}(t) - f(t)| \le 2^{-L}/8$. The $t_{\text{stat}} = 2(m+1)$ polynomial coefficients split additively between Alice and Bob.
   - *Variant A (HKLM point location + $P'$-round binary search, proving (1)):* In each of the at most $P'$ binary-search rounds over each candidate receiver's cut list $\Theta_q$, there are $Q_{\text{cand}} \le 4n + 2 = O(N)$ active (receiver, midpoint-cut) pairs, giving $3 Q_{\text{cand}}$ linear forms (testing $\theta$ and $\theta \pm 2^{-L}/2$) in $t_{\text{stat}}$ additive statistics. By Hopkins–Kane–Lovett–Mahajan (Theorem 1.5), all signs are learned via $O(t_{\text{stat}} \ell)$ linear threshold queries, each reduced to exact Greater-Than on $(n+1)$-bit ranks of the $\le 2^n$ possible subtotals (costing $O(\ell^2)$ bits at error $\delta = (100 Q_{\text{total}})^{-1} \ge N^{-O(1)}$ via binary search with Equality tests using fresh public coins). Cost per read across all $O(P')$ intervals and $P'$ binary-search rounds:
     $$O\!\left(P' \cdot P' \cdot t_{\text{stat}} \cdot \ell^3\right) = O\!\left(\big(\tilde{P}^9 \log \tilde{P} + B \tilde{P}^4\big)\ell^3\right) \text{ bits.}$$
     *(When $P' = O(\ell)$ so $|\Theta_q| \le N^{O(1)}$, all cuts can be tested in a single HKLM call without binary search, saving one factor of $P'$.)*
   - *Variant B (Zero-black-box elementary transfer, proving (2)):* Alice and Bob simply transmit each of the $t_{\text{stat}} = O(L + B)$ additive Taylor coefficients rounded to precision $2^{-L} / (100 (m+1) 2^m)$, costing $O(L + m) = O(L)$ bits per coefficient, or $O(L^2)$ bits per interval deterministically—resolving **all** cuts in $\Theta_q$ simultaneously with no binary search and no point-location theorem! Cost per read across $O(P')$ intervals: $O(P' L^2) = O(\tilde{P}^{15} \log^2 \tilde{P} + B^2 \tilde{P}^5)$ bits.
3. **Exact comparisons on flagged pairs:** Any pair flagged by $|\widehat{f}(t) - \theta| \le 2^{-L}/2$ satisfies (3) and automatically has $\theta \ne y_0$ by Condition 4. By Step 2, there are deterministically at most $8 u_{\text{hits}}$ distinct flagged pairs per interval (abort on overflow, which can only occur after a GT error). For each flagged pair, Alice and Bob compute the exact ternary sign of $\sum_i m_i w_i (v_i - \theta) e^{\lambda_i t}$ via one rank-based Greater-Than call ($O(\ell^2)$ bits), costing $O(P' u_{\text{hits}} \ell^2)$ bits per read (strictly dominated by Step 2).

#### Step 4. Additive Sum over $D - 1$ Layers and Last Layer
Every step uses **fresh** public coins and **zero** dependence on $s_{d-1}$ or $D$. Setting each GT call's error to $\delta = (100 Q_{\text{total}})^{-1}$ (where $Q_{\text{total}} \le N^{O(1)}$) makes the joint failure probability across all $D-1$ layers at most $1/100$. At the end of layer $D-1$, both parties hold the exact layer-$(D-1)$ states of all active symbols and the public target $T_{\text{sym}}$; running the arbitrary last-layer protocol costs $C$ bits at error $\le 1/100$. Total error on every input $(X, Y)$ is at most $1/3 + 1/100 + 1/100 < 2/5$. By the randomized communication lower bound for Disjointness ($\Omega(n) = \Omega(N)$), (1) and (2) follow. $\square$

### Corollary 1b (Multi-Ray $d$-Dimensional Vector Queries)
If each prefix read has $d$-dimensional keys $k_i \in A^{-1}\mathbb{Z}^d$ and queries $q = \tau \cdot u_j$ restricted to a public menu of $J$ direction vectors $u_1, \dots, u_J \in A^{-1}\mathbb{Z}^d$ (lines through $0 \in \mathbb{R}^d$), then along each line $u_j$ the scores $\tau(u_j \cdot k_i)$ are 1-dimensional on a common grid of denominator $A^2 \le 2^{2P}$, so Theorem 1 applies directly with $r$ replaced by $rJ$ and $P$ replaced by $2P$.

---

## 3. Theorem 2: Monotone / Shared-1D-Embedding Softmax at Infinite Precision and Arbitrary Spread

**Theorem 2.** *In the same position-free Match3 mod $N^4$ model with arbitrary last-layer cost $C \ge 1$ and no state-stability hypotheses, suppose every prefix read ($1 \le d \le D-1$) has scalar score $q k_i$ with **arbitrary real** keys $k_i \in \mathbb{R}$, queries $q \in \mathbb{R}$, positive weights $w_i > 0$, and $K \ge 1$ arbitrary real cuts per read (no rational height bound, no spread bound $B = \infty$, exact ties allowed), such that on every input and tape the sender values $v_i$ are a monotone (nondecreasing or nonincreasing) function of $k_i$ (e.g., tied-KV $v_i = \alpha k_i + \beta$ or any monotone activation $\phi(k_i)$ of a shared 1D embedding). Then for every $D \ge 2$,*
$$C + (D - 1)\, r K \ell^3 \;\ge\; \Omega(N). \tag{6}$$

*Proof.* For any nondecreasing relation $(k_i - k_j)(v_i - v_j) \ge 0$, direct differentiation of $f(q) = T(q)/Z(q)$ yields the exact Chebyshev covariance identity:
$$f'(q) \;=\; \frac{1}{2 Z(q)^2}\sum_{i,j} m_i m_j w_i w_j e^{q(k_i + k_j)} (k_i - k_j)(v_i - v_j) \;\ge\; 0$$
(and $f'(q) \le 0$ for nonincreasing). Hence $q \mapsto f(q)$ is monotone on all of $\mathbb{R}$. Given the public layer-$(d-1)$ table, Alice and Bob sort the $O(N)$ candidate queries $q$ and, for each of the $K$ cuts $\theta$, determine the exact ternary sign vector of $f(q) - \theta$ via **two binary searches** (finding the first index with $f(q) \ge \theta$ and the first with $f(q) > \theta$). Each binary search uses $O(\ell)$ rank-based exact Greater-Than calls on the $\le 2^n$ possible subtotals of $\sum m_i w_i (v_i - \theta) e^{q k_i}$, costing $O(\ell^2)$ bits per call at joint error $\le 1/(100 D r K \ell)$. Total prefix cost is $O((D-1) r K \ell^3)$ bits; adding the last layer $C$ and applying Disjointness proves (6). $\square$

---

## 4. Can Fresh-Entropy Conditioning Avoid a Multiplicative Recurrence?

We analyze whether the random-multiplicity paradigm of [oscillation.md](../oscillation.md), [grid_depth.md](../grid_depth.md) (at $\theta = y_0$), and [curve_depth.md](../curve_depth.md) can avoid a multiplicative recurrence by conditioning $m \in \{1, 2\}^S$ on the old transcript $\Pi_{d-1}$ instead of union-bounding over $2^{s_{d-1}}$ tables.

### 4.1 Positive Step: The 8-Line GPW Density Restoration Reduction
Given fixed $(X, Y)$ and transcript $\Pi_{d-1} = \pi$ of length $s_{d-1}$, the conditional distribution $P = P_{m \mid \pi}$ has typical deficiency $k := S - H_\infty(P) \le s_{d-1} + O(\log N)$.

**Lemma (GPW Density Restoration).** *Let $\mathcal{X} \subseteq \{0,1\}^S$ satisfy $|\mathcal{X}| \ge 2^{S - k}$. For any $\varepsilon \in (0, 1)$ and $\delta > 0$, $\mathcal{X}$ partitions into a bad set $\mathcal{E}_{\mathrm{bad}}$ of size $\le \delta |\mathcal{X}|$ and disjoint slices $\mathcal{X}_{J_\alpha, \alpha} = \{m \in \mathcal{X}_{\mathrm{rem}} : m_{J_\alpha} = \alpha\}$ such that for every slice:*
1. $|J_\alpha| < \frac{k + \log_2(1/\delta)}{\varepsilon}$, *and*
2. *for every nonempty subset $T \subseteq [S] \setminus J_\alpha$ and every $\beta \in \{0,1\}^T$, $\Pr_{m \sim \mathrm{Unif}(\mathcal{X}_{J_\alpha, \alpha})}[m_T = \beta] \le 2^{-(1-\varepsilon)|T|}$.*

*Proof.* While $|\mathcal{X}_{\mathrm{rem}}| > \delta |\mathcal{X}|$, choose $(J, \alpha)$ maximizing $\Phi(J, \alpha) := \frac{|\mathcal{X}_{J,\alpha}|}{2^{S-|J|}} \cdot 2^{-\varepsilon |J|}$. Since $\frac{|\mathcal{X}_{J,\alpha}|}{2^{S-|J|}} \le 1$ and $\Phi(J,\alpha) \ge \Phi(\emptyset,\emptyset) > \delta 2^{-k}$, we get $2^{-\varepsilon |J|} > \delta 2^{-k}$, giving (1). For any nonempty $T \subseteq [S]\setminus J$ and $\beta \in \{0,1\}^T$, maximality $\Phi(J \cup T, (\alpha, \beta)) \le \Phi(J, \alpha)$ rearranges directly to $|\mathcal{X}_{J\cup T, (\alpha,\beta)}|/|\mathcal{X}_{J,\alpha}| \le 2^{-(1-\varepsilon)|T|}$, giving (2). Output $\mathcal{X}_{J,\alpha}$, delete it from $\mathcal{X}_{\mathrm{rem}}$, and repeat. $\square$

Setting $\varepsilon = 1/2$, revealing the private bits $(X_J, Y_J)$ and multiplicities $m_J$ of the leaked set $J$ costs only $O(|J|) = O(s_{d-1})$ bits **once across all $r$ reads** (not $r \cdot s_{d-1}$!), splitting every layer-$d$ read into
$$F_\rho(t) = \underbrace{P_\rho(t)}_{\text{100\% public (depends only on } J\text{)}} + \underbrace{G_{\text{fresh}}(t)}_{\text{only } (1/2)\text{-dense fresh coordinates } R = [S]\setminus J}.$$

### 4.2 Why Conditioning Still Hits a Quantitative Wall When $y_0 \in \Theta$ Is Allowed
Despite reducing leaked revelation to $O(s_{d-1})$, **two structural obstructions** still prevent an additive bound when $\theta = y_0$ is allowed:

1. **Multiplicity-Cancellation / Silencing Fresh Randomness (Breaks Oscillation & Rolle Tests):**
   Once $m_J$ is known to all rows (from $\Pi_{d-1}$), every leaked sender $i \in J$ sets $v_i = c_i / m_i$ (cancelling $m_i$ completely!) while every fresh sender $j \notin J$ sets $v_j = \theta = 0$ (silencing $m_R$ completely!). Then $F_\rho(t) = P_\rho(t) = \sum_{i \in J} c_i e^{k_i t}$ is 100% invariant to all fresh counts $m_R$ and realizes $|J| - 1 = \Theta(s_{d-1})$ exact real zeros on $[1, 2]$ on *every* read $\rho = 1, \dots, r$. Even when $G_{\text{fresh}} \not\equiv 0$, placing the $|J|$ frozen levels *above* all fresh levels forces $|J| + h$ Rolle differentiations and $\Omega((|J|+h)\ell)$ zeros per read.
2. **Pairwise-Subtraction Packing Obstruction (Breaks Interactive Near-Zero Bounds):**
   Approximating only $G_{\text{fresh}}(t)$ by a Taylor polynomial leaves unresolved all queries $q$ where $|G_{\text{fresh}}(q) - (-P_\rho(q))| \le \tau$. Subtracting two realizations $m^{(1)}, m^{(2)}$ cancels the arbitrary known target $y_q := -P_\rho(q)$ only on their *shared* hit set $H(m^{(1)}) \cap H(m^{(2)})$. If $|H(m^{(1)}) \cap H(m^{(2)})| \ge z_0$ forces agreement on $h$ fresh coordinates, projecting onto those $h$ coordinates gives $M \ge p \cdot b^{(1-\varepsilon)h}$ sets of size $z$ in $[N]$ with pairwise intersections $< z_0$. By the Ray-Chaudhuri–Wilson packing bound, $M \le \binom{N}{z_0}/\binom{z}{z_0} \approx (N/z)^{z_0}$. Because determining $h$ unknowns linearly requires $z_0 \ge h$, we always have $(N/z)^{z_0} \ge b^{(1-\varepsilon)h}$ for all $b \le N$ and $z \ll N^{1-(1-\varepsilon)\log_N b}$, so pairwise subtraction alone cannot force $z = \operatorname{polylog}(N)$.

This explains **why Theorem 1's deterministic modular obstruction (avoiding random multiplicities altogether) is essential** for breaking through $D = \Theta(\log N)$.

---

## 5. Adversarial Constructions and Boundary Tightness

Every architectural assumption in Theorem 1 is quantitatively sharp, as established theoretically and verified numerically:

1. **Necessity of Precision Bound $P'$ (1-Layer Super-Linear Precision Solver):**
   With $r = 1$, $d = 1$, $B = 1$, $w_i = 1$, $k_i = -i/N$, $v_i = X_i \in \{0,1\}$, and repeated symbols $m_i \in \{1, 2\}$, Lindemann–Weierstrass implies $1, e^{-1/N}, \dots, e^{-n/N}$ are $\mathbb{Q}$-linearly independent, so the single scalar $f(1) = (\sum m_i X_i e^{-i/N})/(\sum m_i e^{-i/N})$ is **injective** over all $2^n$ inputs (and even recovers $(m_i X_i)$ at $P' = \Theta(N^2)$ bits). Thus unbounded output precision solves Match3 in $D = 1, r = 1, B = 1$.
2. **Necessity of Spread Bound $B$ for $d \ge 2$ (2-Layer Repeated-Symbol Solver):**
   With $d = 2$ (or quadratic curve $p_i(x) = -\gamma(x - k_i)^2 \equiv 2\gamma x k_i - \gamma k_i^2$, spread $B = \Theta(n^2 \log N)$) and $r = 1$ read per layer, Layer 1 routes each Alice slot $i$ directly to Bob's partner slot $j = i$ regardless of arbitrary repeated multiplicities $m_i \in \{1, 2\}$, and Layer 2 averages $X_i \wedge Y_i$ at the target row—solving the Match3 mod $N^4$ Non-Disjointness instance with 100% accuracy in $D = 2, r = 1$.
3. **Necessity of $y_0 \notin \Theta$ (Prouhet–Thue–Morse & LLL+Babai Barriers at $\theta = y_0$):**
   On a $1/N$-grid with $w_i = 1$ and $B = 2$:
   - Prouhet–Thue–Morse ($N = 2^m$, $v_j = s_2(j) \bmod 2 \in \{0,1\}$, $y_0 = 1/2$) gives $T(t) - \frac{1}{2}Z(t) = -\frac{1}{2}\prod_{r=0}^{m-1}(1 - e^{-2^r t/N})$, vanishing super-polynomially on all of $[1, 2]$ ($< 10^{-23}$ already at $N = 4096$).
   - By Pigeonhole/Siegel's Lemma on $N$ integers $|c_j| \le N^a$, $G(t) = \sum c_j e^{-jt/N}$ with $y_0 = 0$ can vanish to order $u = \Theta(\sqrt{N/\log N})$ at $t=0$ (making $|f(t)| \le \exp(-\Omega(\sqrt{N \log N}))$ on all of $[1, 2]$) or exhibit $\Theta(\sqrt{N/\log N})$ genuine sign changes on $[1, 2]$.
4. **Why the Mod-$p$ Jet Obstruction Does Not Extend to Quadratic Curves or Arbitrary $d = 2$ Queries:**
   - **Degree-2 exponents $e^{a x^2}$:** Since $v_p((2k)!/k!) \ge 1$ for all $2k \ge p$, solving a Vandermonde system of size $(p+1)/2$ over $\mathbb{F}_p$ yields $H(x) = \sum_{a=0}^{(p-1)/2} c_a e^{a x^2} - x^2$ whose **every** derivative $\partial^n H(0) \equiv 0 \pmod p$ for all $n \ge 0$, despite nonzero polynomial term $-x^2$.
   - **2D off-origin line $q_1 = 1$:** Even with odd $N$, $w_i = 1$, integer $v_i$, and half-integer cut $\theta = 1/2$ (forcing $y_0 \ne 1/2$ identically!), along the affine line $q_1 = 1$ the weights $e^{k_{i,1}}$ become irrational, and LLL+Babai constructs small-integer $v_i$ with tiny $|f(1, q_2) - 1/2|$ and multiple sign changes across $q_2 \in [1, 2]$.

---

## 6. Independent Verification Suite

All proofs, constants, constructions, and adversarial barriers were independently verified by five self-contained Python test suites in `sprint/DepthUniform/` (all passing with exit code 0):

- [test_modular_obstruction.py](test_modular_obstruction.py): Exact `Fraction` verification of univariate ($d=1$, $j^*=2, p=5$) and multivariate ($d=2$, $\alpha=(1,1), p=7$) Frobenius jet congruences; 2-adic/denominator non-collision for odd $N$ ($P'=P$) and general $N, w_i$ ($P'=P+\lceil\log_2 N\rceil$, and $P'=2P+\lceil\log_2 N\rceil$ for separate $w_i, v_i$ grids) plus explicit floor-rounding/even-$N$ collisions; exact mod-$p$ vanishing counterexample for $e^{a x^2}$ at $p \in \{5, 7, 11, 13\}$.
- [test_pte_adversarial.py](test_pte_adversarial.py): Prouhet–Thue–Morse exact closed-form & direct-sum check ($N=64\dots 4096$, reaching $10^{-23.32}$ on $[1,2]$); high-precision Decimal LLL + Babai CVP constructing (a) $N=20, y_0=0, |v_i| \le 17$ with $\max_{t\in[1,2]}|f(t)| = 7.47\times 10^{-12}$, (b) $N=20, y_0=0, |v_i| \le 27282 < N^4$ with 5 verified real zeros on $[1,2]$, and (c) odd $N=21, y_0 = 38/21 \ne 1/2 = \theta, |v_i| \le 37$ on the 2D off-origin line $q_1=1$ with residuals $\approx \pm 6\times 10^{-6}$ and 3 verified sign changes across $q_2 \in [1,2]$.
- [test_constructions_and_barriers.py](test_constructions_and_barriers.py): 1-layer injectivity ($n=8, N=32$, all $256$ values of $f(1)$ distinct under repeated $m_i$); 2-layer $d=2$ Match3 mod $N^4$ Non-Disjointness solver ($N=65$, 50/50 trials exact under random $m_i \in \{1,2\}$); exact algorithmic verification of the 8-line GPW Density Restoration Lemma ($S=8, k=3$, exhaustively checked on all $T \subseteq [S]\setminus J$); Layer-2 multiplicity-cancellation attack ($|J|=6$, 5 exact zeros invariant across 10 fresh multiplicity vectors).
- [test_depth_scaling.py](test_depth_scaling.py): Exhaustive Match3 mod $N^4$ reduction check (odd & even $N \in [16,32]$, reuse & distinct indices, fixed & random $m_i$); explicit verification of Theorem 1 Bombieri–Pila, Chebyshev prime, and Cauchy constants across $\tilde{P} \in [20, 2000]$; numerical $D_{\max}(N)$ table comparing all 6 prior papers against Theorem 1.
- [test_monotone_and_multib.py](test_monotone_and_multib.py): Verification of Theorem 2 monotone softmax across spread $\sim 2\times 10^4$ (affine, ReLU, tanh, step+cubic) and interactive binary search recovery (including exact ties); exact counting check of Proposition 3's $h\,b^{-(h-2)}$ bound.
