# Sprint AB/B10: Independent Audit of the One-Head, Constant-Width Strengthening of B5

**Verdict: VALID (with minor formal clarifications), plus sharp ablations, a $3\times$ width / $3.8\times$ bit-length tightening, and an exact 1-head strict-index extension.**

The proposed strengthening of [`sprint/AB/B5/REPORT.md`](../B5/REPORT.md) is mathematically sound for every $N \ge 3$ and $M \ge 2$ under the literal, **residual-free** [`PosFree.fixed`](../../../work/PosFree.lean) (`FullHead.head`) model and [`TraceWords.Fits`](../../../work/TraceWords.lean). It strictly dominates Theorem B5.1 on every structural axis:

| Construction | Task | Heads | Score rank | Width | Residual-free `PosFree`? | Stored alphabet | Internal $\sigma = \log_2 S$ |
|---|---|---|---|---|---|---|---|
| [`precision.md`](../../DeepUpper/precision.md) (CRT) | any symm. map | 2 | 2 | 5 | Yes | $O(M^2 + N)$ | $2^{\Theta(N\log N)}$ |
| [`B5.1`](../B5/REPORT.md) | reuse Match3 | 2 | 2 | $\le 12N + 5$ | **No** (assumed local $3t\equiv 0$) | $O(M^2 + N^2)$ | $\sim 144 M \log_2 N$ |
| **Proposed B10** | reuse Match3 | **1** | **1** | **71** | **Yes** | **$O(M^2 + N)$** | $\sim 400 M \log_2 N$ ($T \ge N^{20} G^{100M}$) |
| **Tightened B10** (Sec. 5) | reuse Match3 | **1** | **1** | **23** | **Yes** | **$O(M^2 + N)$** | $\sim 104 M \log_2 N$ ($D_{\max} = 26M$) |
| **Strict-Index B10** (Sec. 6) | **strict-index Match3** | **1** | **5** | **41** | **Yes** | **$O(M^2 + N)$** | $O(M^2 \log N)$ |

All claims, counterexamples, ablations, the tightened reuse model, and the strict-index extension are independently checked by literal tick-exact `FullHead.head` simulation with provable interval-certified $\lfloor S e^s \rfloor$ in [`verify_b10.py`](verify_b10.py) (transcript in [`tests.txt`](tests.txt)): **0 errors** across all exhaustive and adversarial suites.

---

## 1. Model Audit: Residual-Free `PosFree.fixed` & B5's Hidden Residual Bug

In [`work/PosFree.lean`](../../../work/PosFree.lean), a block applies `step P A X i := A.act (raw P A X i)`: the local map `A.act` receives **only** the head output `raw`, with **no residual connection** to `X i`.

* **Hidden flaw in B5.1.** B5's `act` checked `$3t \equiv 0 \pmod M$` directly while all value coordinates were constant across senders ($B_{\omega, j} = C_{\omega, j} + 1$). On any singleton histogram $\{t^N\}$, softmax weights are identically $A_j = \lfloor S / N \rfloor$, independent of $t$. Thus B5 without a non-constant value coordinate produces identical `raw` outputs on $\{0^N\}$ (YES) and $\{1^N\}$ (NO), and cannot realize reuse Match3 in residual-free `PosFree.fixed`. Even on nonsingleton $\{0^1, 1^2\}$ ($M=5$), all six $w \in \{1, 2\}$ windows vanish at both $t=0$ (YES) and $t=1$ (NO).
* **How the proposed B10 fixes it.** Adding (i) the sender-dependent coordinate $B_y = \lfloor 3N/2 \rfloor g(y)$ with $g(y) = \mathbf{1}[3y \equiv 0 \pmod M]$ and (ii) the $w=0$ window `fix_0` at $D = 20M$ completely eliminates the residual dependency:
  * **All-$g$ inputs (including every YES-singleton $\{0^N\}, \{(M/3)^N\}, \{(2M/3)^N\}$):** Since $\widehat\pi_{ty} = \frac{1}{N} + O(G^{-17M})$, for $g(y) = 1$,
    $$\widehat\pi_{ty} \left\lfloor \frac{3N}{2} \right\rfloor = \frac{\lfloor 3N/2 \rfloor}{N} + O(G^{-17M}) \in \left[\frac{4}{3},\ \frac{3}{2}\right] + O(G^{-17M}) \quad (\forall N \ge 3),$$
    which has distance $\ge 1/3$ from $\mathbb{Z}$. Hence $\lfloor \widehat\pi_{ty} B_y \rfloor = g(y)$, so $Y_g = \sum_y c_y g(y) \in \{0, \dots, N\}$, and $Y_g = N \iff \forall y \in U,\; 3y \equiv 0 \pmod M$. Soundness holds because $t \in U \implies 3t \equiv 0 \pmod M$.
  * **Nonsingleton $3t \equiv 0 \pmod M$:** If $t = 0$ ($1 \le c_0 \le N-1$), `fix_0` has $y^* = 0 \in U$ and fires. If $3t = wM$ with $w \in \{1, 2\}$ ($t = M/3$ or $2M/3$, $1 \le c_t \le N-1$), `fix_w` (and `dbl_w`) already has $y^* = s_w = t \in U$ with $1 \le c_t \le N-1$ and fires!
* **Stored alphabet & magnitudes (`TraceWords.Fits`).**
  * Score is rank 1: $s_{ty} = -\langle q_t \rangle_T \langle k_y \rangle_T \in (-1, 0)$, with `embed(t)` $= (\langle q_t \rangle_T, \langle k_t \rangle_T, 1, g(t), 0, \dots, 0) \in [0, 1]^{71}$, $Q$ selecting coord 0 ($+1$), $K$ selecting coord 1 ($-1$), and $V$ mapping coord 2 (constant $1$) to $(1 \pm 2NcG^D)/S \in (-1, 1)$ and coord 3 ($g$) to $\lfloor 3N/2 \rfloor / S \in (0, 1)$.
  * Because $|a(y)| < 2N^2$ on **every** input (Sec. 3), every window output shift $\Phi = Y - (\pm 2NcG^D)$ lies in $[-3N, 2N]$, taking at most $5N+1$ values per coordinate. With constant width $71$, the total stored alphabet drops from B5's $O(M^2 + N^2)$ to **$O(M^2 + N)$**, all on $S^{-1}\mathbb{Z} \cap [-1, 1]$.

---

## 2. Mode Separation & $w = 0$ Interference Analysis

Expanding $\varepsilon_y = q_t k_y = (G^{t-10M} + G^{2t-15M})(G^{2y-10M} + G^{y-17M})$ yields four Order-1 modes over $t, y, z \in \{0, \dots, M-1\}$ ($M \ge 2$):

| Order / Mode | Exponent formula | Exact range | Target windows |
|---|---|---|---|
| Ord 1: $A$ (`fix`) | $t + 2y - 20M$ | $[-20M,\ -17M - 3]$ | `fix_0` ($-20M$), `fix_1` ($-19M$), `fix_2` ($-18M$) |
| Ord 1: $B$ (`cross2`) | $2t + 2y - 25M$ | $[-25M,\ -21M - 4]$ | none |
| Ord 1: $C$ (`cross1`) | $t + y - 27M$ | $[-27M,\ -25M - 2]$ | none |
| Ord 1: $D$ (`dbl`) | $2t + y - 32M$ | $[-32M,\ -29M - 3]$ | `dbl_1` ($-31M$), `dbl_2` ($-30M$) |
| Ord 2: $A + A$ (`pair`) | $2(t + y + z) - 40M$ | $[-40M,\ -34M - 6]$ | `pair_1` ($-38M$), `pair_2` ($-36M$) |
| Ord 2: $A + B$ | $3t + 2y + 2z - 45M$ | $[-45M,\ -38M - 7]$ | **below `pair_1`, but hits $-40M$!** |
| Ord 2: $A + C$, $B + B$, rest | $\le \max(A+C, B+B)$ | $\le -42M - 5$ | strictly below $-38M$ |
| Ord $\ge 3$ | $\le 3\max(A)$ | $\le -51M - 9$ | strictly below $-38M$ |

**Key findings on $w = 0$ interference:**
1. **`fix_0` at $e = -20M$ has ZERO interference.** All other Order-1 modes lie $\le -21M - 4 < -20M$, and Order $\ge 2$ lies $\le -34M - 6 < -20M$. Terms of $A$ with $t+2y > 0$ lie in $[-20M+1, -17M-3]$, so multiplication by $G^{20M}$ makes them multiples of $G$ (absorbed into the integer part $I_y$, whose $c_y$-weighted sum vanishes by $\sum_y c_y a_e(y) = 0$). Finally, $t + 2y = 0 \iff t = 0 \wedge y = 0$, so `fix_0` vanishes identically whenever $t \neq 0$.
2. **Why `pair_0` at $e = -40M$ MUST NOT be used (explicit false-positive counterexample).** The cross-mode $A+B$ spans $[-45M, -38M-7]$, which **contains $-40M$** whenever $3t + 2y + 2z = 5M$. For $N=3, M=8$ and nonsingleton histogram $\{4^1, 7^2\}$ at receiver $t=4$: $3(4) + 2(7) + 2(7) = 40 = 5M$, so $A+B$ hits $-40M$ with nonzero coefficient, while $4 + \{4,7\} + \{4,7\} = \{12, 15, 18\} \not\equiv 0 \pmod 8$ (a genuine NO-instance!). Verified tick-exact in [`verify_b10.py`](verify_b10.py) (`[4E]`): adding `pair_0` produces a false positive.
3. **Note on `dbl_0` ($-32M$).** `dbl_0` is also interference-free ($\max(\text{Ord } 2) = -34M-6 < -32M$, $\min(C) = -27M$), and is redundant with `fix_0` since $2t+y=0 \iff t=y=0$.

---

## 3. Formal Expansion, Decoder Proof & Necessary Clarifications

With score $s_{ty} = -\varepsilon_y$ ($\varepsilon_y = q_t k_y > 0$), expanding $e^{-\varepsilon_y} = 1 - \varepsilon_y + \tfrac12\varepsilon_y^2 + O(\varepsilon^3)$ gives
$$2N^3 \pi_y = 2N^2 + \underbrace{\big(-2N^2\varepsilon_y + 2N E_1\big)}_{\text{negated linear}} + \underbrace{\big(N^2\varepsilon_y^2 - 2N\varepsilon_y E_1 + 2E_1^2 - N E_2\big)}_{\text{unchanged quadratic}} + O(N^3\varepsilon^3).$$
For value ticks $B = 1 + s \cdot 2N c G^D$ ($s \in \{+1, -1\}$, $c \in \{1/4, 3/8, 9/16, 27/32, 81/64\}$), since $64 N^2 \mid G$ and $\operatorname{den}(c) \mid 64$, every exponent $e > -D$ contributes $s \frac{c a_e(y)}{N^2} G^{e+D} \in \mathbb{Z}$, giving
$$X_y = B\widehat\pi_{ty} = I_y + \frac{1}{N} + s\frac{c\,a(y)}{N^2} + \eta_y, \qquad I_y \in \mathbb{Z},\quad \sum_y c_y I_y = s\cdot 2N c G^D.$$

* **Universal coefficient bound $|a(y)| < 2N^2$ and applicable lower bound $M_a \ge N$.**
  * For `fix_w` ($w \in \{0,1,2\}$) and `dbl_w` ($w \in \{1,2\}$): whenever $1 \le c^* \le N-1$, $M_a = 2N\max(c^*, N-c^*) \in [N^2, 2N(N-1)] \subset [N, 2N^2)$.
  * For `pair_w` ($w \in \{1,2\}$) in the applicable case ($y^*, s_w \notin U$, some witness $y \neq z$): $a(t) = 2P_w \ge 4$ and $a(y) = 2P_w - 2Nc_z$, so $a(t) - a(y) = 2Nc_z \ge 2N \implies M_a = \max_u |a(u)| \ge N$ (attained at $N=4$, $c_t=2, c_y=c_z=1$: $a=(+4,-4,-4)$). Also $2P_w \le (N-1)^2 < N^2$ and $2Nc_z - 2P_w < 2N(N-2) < 2N^2$. (Even outside the applicable case, $|a_{\text{pair}_w}(y)| < 2N^2$ holds unconditionally, bounding the stored alphabet!)
* **Five-scale $c$-coverage.** Each $c$ maps $M_a \in [\frac{1.1}{c}N, \frac{0.6}{c}N^2]$ into $m = \frac{cM_a}{N^2} \in [\frac{1.1}{N}, 0.6]$. Consecutive ratios $c_{k+1}/c_k = 3/2$ overlap because $\frac{0.6 N^2/c_k}{1.1 N/c_{k+1}} = \frac{4}{11}N \ge \frac{12}{11} > 1$ for all $N \ge 3$, and the union covers $[0.87N, 2.4N^2] \supset [N, 2N^2]$. Choosing $s \in \{+1, -1\}$ so $s\,a(y_0) = -M_a$ gives $\frac{1}{N} + u_{y_0} \le -\frac{0.1}{N}$ (floor $-1$) and $\frac{1}{N} + u_y \le \frac{1}{3} + 0.6 = \frac{14}{15} < 1$ for all $y$ (floor $\le 0$), so $\sum c_y \lfloor X_y \rfloor - s\cdot 2NcG^D \le -c_{y_0} \le -1$.
* **Necessary clarifications / quantitative parameter bounds (not specified in the sketch):**
  1. **Explicit lower bound on $G$:** The tightest cut margin is $|\eta_y| < 0.1/N$. Using the crude sum of all Order-1/2 coefficients ($\le 112 N^2$), $|\eta_y^{\text{tail}}| \le \frac{150}{G}$, so any multiple of $64N^2$ with $G \ge 2048 N^2$ makes the proof immediate without case-splitting. Using exact nearest-lower-exponent bounds ($|a_{-D-1}| \le 2N^2$ at `fix`/`dbl`, and parity gap $G^{-2}$ at `pair`), **even $G = 64N^2$ already suffices** for all $N \ge 3$ ($\frac{2.6}{64N^2} \le \frac{0.0136}{N} < \frac{0.1}{N}$, confirmed tick-exact).
  2. **Negative value ticks & floor convention:** For $s = -1$, $B = 1 - 2NcG^D < 0$ is negative, so $I_y < 0$. Correctness relies on floor toward $-\infty$ (`Int.floor` in Lean's `FullHead.head` and Python `//`), NOT truncation toward $0$: $\lfloor I_y + r \rfloor = I_y + \lfloor r \rfloor$ holds identically for $I_y < 0$.
  3. **Logit rounding error:** $|\tilde{s}_{ty} - s_{ty}| < 3/T \implies |\widehat\pi_{ty} - \pi_{ty}| < 50/(NT) \implies |\eta_y^{\text{round}}| < 200 G^{38M}/T$. Thus $T \ge N^{20} G^{100M}$ is vastly more than needed; $T \ge 2^{16} N G^{38M}$ already gives $|\eta_y^{\text{round}}| < 0.004/N$.

---

## 4. Concrete Counterexamples & Ablations (All Verified Tick-Exact)

1. **Missing `fix_0`:** $N=3, M=5$, hist $\{0^1, 1^2\}$, $t=0$ — YES-instance, all $w \in \{1,2\}$ windows and $Y_g$ fail to fire (pred $= 0$).
2. **Missing `g(y)` coordinate:** $N=3, M=5$, hist $\{0^3\}$, $t=0$ — YES-instance, all 7 windows vanish identically (pred $= 0$); also refutes residual-free B5.
3. **Positive-only ticks ($1 + 2NcG^D$, dropping $s=-1$):** Fails on the **full** model already at $N=3, M=7$, hist $\{1^1, 2^1, 4^1\}$, $t=1$: `pair_1` has $a = (+4, -2, -2)$, and for **all 5** values of $c \in \{1/4, \dots, 81/64\}$ with $s=+1$, every $\frac{1}{3} + \frac{c a(y)}{9} \in (0, 1)$, so every floor is $0$ (pred $= 0$).
4. **Negative-only ticks ($1 - 2NcG^D$, dropping $s=+1$):** Fails on the **full** model at $N=6, M=7$, hist $\{1^4, 2^1, 4^1\}$, $t=1$: `pair_1` has $a = (+4^{\times 4}, -8, -8)$, and for **all 5** values of $c$ with $s=-1$, every floor is $0$ (pred $= 0$).
5. **Including `pair_0` ($-40M$):** Tick-exact false positive at $N=3, M=8$, hist $\{4^1, 7^2\}$, $t=4$ (truth $= 0$, `pair_0` fires via $A+B$).

---

## 5. Improvements: Tightened Reuse Construction (Width 23, $3.8\times$ Fewer Bits)

Three orthogonal tightenings preserve 1 head, rank 1, residual-free `PosFree.fixed`, and all $N \ge 3, M \ge 2$:
1. **Single $c = 3/8$ for all 5 linear windows (`fix_0,1,2`, `dbl_1,2`):** Because $M_a \in [N^2, 2N(N-1)]$, $c = 3/8$ satisfies $\frac{1}{N} - \frac{3M_a}{8N^2} \le -\frac{1}{24}$ and $\frac{1}{N} + \frac{3M_a}{8N^2} \le \frac{5}{6} < 1$ for every $N \ge 3$. Cuts linear coordinates from $50$ to $10$.
2. **Three $c$'s $\{1/4, 5/8, 5/4\}$ for `pair_1, pair_2`:** At $N=3$ only $M_a=4$ is attainable ($c=5/4 \implies 5/9 \in [0.367, 0.617]$); at $N=4$ only $M_a \in \{4, 8\}$ are attainable (both hit by $c=5/4$); for $N \ge 5$, $\{1/4, 5/8, 5/4\}$ covers all $[N, 2N^2]$ into $[1.1/N, 0.75]$ with margin $\ge 0.05$ below $1$. Cuts pair coordinates from $20$ to $12$, reducing **total width from $71$ to $23$** (and denominator $\operatorname{lcm} = 8$ instead of $64$, so $G = 16N^2$ suffices!).
3. **Tighter exponent packing:** $q_t = G^{t-7M} + G^{2t-12M}$, $k_y = G^{2y-7M} + G^{y-10M}$ keeps all Order-1, Order-2, and Order-$\ge 3$ ranges strictly disjoint for all $M \ge 2$, cutting $D_{\max}$ from $38M$ to $26M$. Together with $T \ge 2^{20} N G^{26M}$, $\sigma \approx 52M \log_2(16N^2) \sim 104 M \log_2 N$ (vs $\sim 400 M \log_2 N$ proposed and $\sim 144 M \log_2 N$ in B5.1).

---

## 6. Strict-Index Match3 Extension (1 Head, Width 41, $O(M^2 \log N)$ Bits)

In **strict-index Match3**, row $i$ outputs $1$ iff there exist **pairwise distinct** $i, j, k$ with $x_i + x_j + x_k \equiv 0 \pmod M$.

**Why reuse B10 fails (four distinct failure modes, all verified in `tests.txt`):**
1. $3t = wM$ requires $c_t \ge 3$, not $c_t \ge 1$ (e.g. $N=3, M=6, \{2^2, 1^1\}, t=2$ is reuse-YES, strict-NO).
2. `dbl_w` requires $c_t \ge 2$ AND $c_{s_w} \ge 1$, whereas $a_{\text{dbl}_w}$ is independent of $c_t$ (e.g. $N=4, M=7, \{1^1, 5^1, 2^2\}, t=1$).
3. `fix_w` ($y^* \neq t$) requires $c_{y^*} \ge 2$, not $c_{y^*} \ge 1$ (e.g. $N=4, M=7, \{1^1, 3^1, 2^2\}, t=1$).
4. **Pair contamination:** When $c_{y^*} = 1$ or ($c_t = 1, c_{s_w} \ge 1$), invalid reuse pairs $(y^*, y^*)$ and $(t, s_w)$ make $a_{\text{pair}_w} \not\equiv 0$ even when NO strict pair exists (e.g. $N=6, M=10, \{1^1, 8^2, 2^3\}, t=1$).

**Exact 1-head, 1-block, constant-width construction (rank 5, width 41, $O(M^2 \log N)$ bits):**
1. **Exact multiplicity readout on linear windows:** For any indicator window with $a(y^*) = -2N(N-c^*), a(y) = +2Nc^*$, using $s=-1$ with $c = 1/3$ fires iff $2 \le c^* \le N-1$, and $c = 1/5$ fires iff $3 \le c^* \le N-1$. Adding a self-match mode $t - y = 0$ (plus indicators $g_1(y)=[3y=M], g_2(y)=[3y=2M]$) lets `act` recover $\min(c_t, 3)$ and $[3t = wM]$ exactly without a residual connection, and test $c_{y^*} \ge 2$ on `fix_w` directly.
2. **Exact algebraic cancellation of $(y^*, y^*)$ and $(t, s_w)$ inside `pair_w`:**
   * When $c_{y^*} = 1$, the $(y^*, y^*)$ contamination in $a_{\text{pair}_w}(y)$ is $(N^2-2N)[y=y^*] - (N-2) = \frac{N-2}{2N}(2N^2[y=y^*] - 2Nc_{y^*})$ — an **exact scalar multiple** of a linear `fix_w` term! Adding $-\frac{N-2}{2N} G^{2t+4y - D_{\text{pair}}}$ to the score cancels $c_{y^*}=1$ identically.
   * For $3t \neq wM$, the $(t, s_w)$ contamination in $a_{\text{pair}_w}(y)$ is $-2Nc_{s_w}[y=t] - 2Nc_t[y=s_w] + 4c_t c_{s_w}$. Adding a **positive-sign** mode $+E_1 = +(1-g(y))G^{6M(t-y) - L_{E_1}}$ alongside $-E_2 = -G^{4t+2y - L_{E_2}}$ with $L_{E_1} + L_{E_2} = D_{\text{pair}}$ produces the bilinear cross-term $+2Nc_{s_w}[y=t] + 2Nc_t[y=s_w] - 4c_t c_{s_w}$ (since $6M(t-y)+4t+2z = 2wM \iff y=t \wedge 2t+z=wM$), **cancelling $(t, s_w)$ identically for every $c_{s_w}$!** (And whenever $3t \equiv 0 \pmod M$ and $3t \neq wM$, $s_w = wM-2t \notin [0, M-1]$, so $(1-g(y))$ drops no valid case.)
   * When $3t = wM$ and $c_t = 2$ ($N \ge 4$), the diagonal self-pair contamination is $(N^2-4N)[y=t]+8-2N = \frac{N-4}{2N}(2N^2[y=t]-4N)$, cancelled identically on a second pair band `pair_w_ct2` using $-\frac{N-4}{2N}G^{2t+4y - D_{\text{pair}'}}$.
   * Because $6M(t-y)$ spans $\Theta(M^2)$, spacing the 7 bands by $U = 7M^2$ with collision-free offsets `(e2=15, ap=17, a=18, e1=21, s0=23, g1=24, g2=25)` keeps all modes and Order-$\ge 3$ ($\le -45U$) separated, yielding $D_{\max} = 36U = 252M^2$ and $\sigma = O(M^2 \log N)$. (Whether $O(M \log N)$ bits is achievable in 1 block for strict-index remains an open question; 2 blocks easily suffice if block 1 flags $c_t$ and $c_{y^*}$ before filtering.)

---

## 7. Independent Verification Summary

Full transcript in [`tests.txt`](tests.txt), produced by [`verify_b10.py`](verify_b10.py) (pure stdlib, certified interval arithmetic for every $\lfloor S e^s \rfloor$):

* **Mode separation:** Verified algebraically for all $M \in [2, 20]$ for both proposed and tightened schedules; `pair_0` false positive verified tick-exact.
* **Decoder coverage & $g(y)$ margins:** Verified exact integer coverage over $N \in [3, 200]$ and $\lfloor 3N/2\rfloor / N \in [4/3, 3/2]$ over $N \in [3, 500]$.
* **Proposed B10 (width 71, $G=64N^2$):** 99 exhaustive checks at full prompt scale $T \ge N^{20} G^{100M}$ on $(3,2),(3,3),(3,5)$; 1,879 exhaustive checks across 13 $(N,M)$ pairs up to $(3,9),(4,6),(5,4)$; 19 adversarial larger-$(N,M)$ families up to $(8,15)$ — **0 errors**.
* **Ablations:** All 5 ablations (drop `fix_0`, drop `g`, $+1$-only, $-1$-only, add `pair_0`) confirmed tick-exact.
* **Tightened Reuse B10 (width 23, $D_{\max}=26M$, $G=16N^2$):** 1,285 exhaustive checks across 14 $(N,M)$ pairs — **0 errors**.
* **Strict-Index B10 (width 41, rank 5, 1 head):** 613 exhaustive checks across 11 $(N,M)$ pairs up to $(3,6),(4,5),(5,3)$ plus 7 adversarial $N=5, M=6$ contamination cases — **0 errors**.
