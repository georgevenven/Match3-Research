# SenderPartition: Dual Two-Layer Lower Bounds with Deterministic Keys and Arbitrarily Randomized Queries

We prove the **exact dual** of [opposite_two.md](../opposite_two.md). Whereas `opposite_two.md` partitions *receivers* by deterministic first-layer queries $q_h(x)$ and allows arbitrarily randomized keys $k_h(y)$, here we partition *senders* by **deterministic first-layer keys** $k_h(y)$ and allow **arbitrarily randomized first-layer queries** $q_h(x)$ with unbounded scores, arbitrary external affine-grid floor at polynomial grid precision, and an unrestricted depth-two ($D=2$) final layer.

All core algebraic identities, pruning invariants, conditional tail bounds, end-to-end 2D simulations, and adversarial counterexamples are independently verified in [test_sender_partition.py](test_sender_partition.py) (transcript in [tests.txt](tests.txt)).

---

## 0. Model, Summary of Variants, and Scope Boundaries

### Model
Use exactly $N$ position-free input rows modulo $M = N^4$, arbitrary symbol repetitions, and either index convention, requiring worst-input correctness probability at least $2/3$ at a designated target row. The first layer has $H \ge 1$ heads of score dimensions $d_1, \dots, d_H \ge 1$ (total key dimension $e := \sum_{h=1}^H d_h$, or $e = Hd$ for uniform $d$) and altogether $r \ge H$ scalar value coordinates (before head mixing). On any fixed network tape $\omega$ (independent of the input), equal symbols behave identically. First-layer scores are
$$s_h(x, y) = q_h(x) \cdot k_h(y) + c_h(x)$$
with:
- **Deterministic real keys** $k_h(y) \in \mathbb{R}^{d_h}$ (independent of $\omega$; no bound on magnitudes, spacing, or bit complexity). More generally, any deterministic common sender representation $u(y) \in \mathbb{R}^e$ in which every head's score is affine in $u(y)$ uses this single dimension $e$ (a deterministic sender-only bias $b_h(y)$ adds at most $1$ coordinate per head).
- **Arbitrarily randomized real queries** $q_h(x) \in \mathbb{R}^{d_h}$ and **arbitrarily randomized receiver-only biases** $c_h(x) \in \mathbb{R}$ (arbitrary functions of $(x, \omega)$, with no bound on magnitudes, spacing, or bit complexity; $c_h(x)$ cancels identically in score differences and softmax).
- **External affine-grid floor:** each scalar read $c \in [r]$ returns $\lfloor (f - a_0)/\epsilon \rfloor$ of the exact softmax mean $f$, where mesh $\epsilon > 0$ and offset $a_0 \in \mathbb{R}$ may depend on receiver $x$, coordinate $c$, and tape $\omega$. Except in Theorem 4 ($K=1$), sender values in each read satisfy the alphabet range bound $\max_z v_c(z) - \min_z v_c(z) \le N^a \epsilon$ for fixed $a \ge 1$.
- **Unrestricted last layer ($D=2$):** let $C \ge 1$ be the communication cost (at error $\le 1/100$) of the one-target last-layer protocol of [interactive_depth.md](../interactive_depth.md) when each source state is known on its assigned side and the target state is public (for logarithmic external rounding at layer 2, $C = O(1 + H_2 m_2 p_2 \log^2(2N))$).

Set $W_* := C + r$ and $\ell := \log(2N)$. Constants may depend on $H, d_h, a$ and the communication error budget.

### Summary of Theorems and Strongest Exponents

| Variant | Assumptions on $v$ and Cuts | Ref. Size $T$ | Partition Size $J$ | Strongest Lower Bound on $W_* = C + r$ | Near-Linear ($r = N^{o(1)}$) |
|---|---|---:|---:|---|---|
| **Thm. 1 (Mixture of values w/ gap to cuts)** | Arbitrary randomized $v_\omega$, **$v$-gap-free**, value–cut gap $\|v_c(y) - \theta\| \ge N^{-a}\epsilon$ | $O_{a,\delta}(r\ell^3)$ | $(K r\ell^4)^e$ | $W_* \ge N^{\min(1/2,\; 4/(1+2e)) - o(1)}$ (**$\sqrt{N}$ for $e \le 3$**) | $C \ge N^{1-o(1)}$ |
| **Thm. 2 (Activation w/ generic cut)** | Arbitrary randomized $v_\omega$, **$v$-gap-free**, random grid offset $a_0 \sim \mathrm{Unif}[0,\epsilon)$ or generic threshold cut(s) | $O_{a,\delta}(r\ell^3)$ | $(K r\ell^4)^e$ | $W_* \ge N^{\min(1/2,\; 4/(1+2e)) - o(1)}$ (**$\sqrt{N}$ for $e \le 3$**) | $C \ge N^{1-o(1)}$ |
| **Thm. 3 (No value–cut gap: det. $v$ or rand. $v$)** | Deterministic $v$ (Iterative Pruning) **or** arbitrary randomized $v_\omega$ (Case-1 disclosure); distinct-value spacing $\ge N^{-a}\epsilon$ | $O_{a,\delta}(r^2\ell^3)$ | $(K r\ell^4)^e$ | $W_* \ge N^{\min(1/3,\; 2/(1+e)) - o(1)}$ (**$N^{1/3}$ for $e \le 5$**; upgrades to **$\sqrt{N}$** if non-mode mass $\gamma_0 = \Omega(1)$) | $C \ge N^{1-o(1)}$ |
| **Thm. 4 ($v$-gap-free, no cut gap, fixed cuts)** | Deterministic $v$, **$v$-gap-free**, $K$ fixed non-generic cuts $\theta_{c,1}, \dots, \theta_{c,K}$ per coordinate ($K=1$: no range bound needed) | $O_{a,\delta}(r^2\ell^3)$ | $(K' r\ell^4)^{e+rK}$ | $(C+r^2)r^{2(e+rK)} \ge N^{4-o(1)}$ or $r(C+r^2) \ge N^{1-o(1)}$ | $C \ge N^{1-o(1)}$ (fixed $H,d,r,K$) |

### Explicit Scope Boundaries (No Randomized Keys or i.i.d. Geometry)
- First-layer keys $k_h(y)$ **must be deterministic** (independent of $\omega$). We explicitly **do not** claim randomized keys $k_h(y,\omega)$, randomized sender-only biases $b_h(y,\omega)$, or i.i.d. randomized geometry: as proved in Theorem 1 of [GeoMix/REPORT.md](../GeoMix/REPORT.md), randomized 2D keys defeat every $k$-party NIH/NOF Layer-1 state simulation (even with dynamic coloring, $H_1 = 1, r = 1, v \in \{0, 1\}, a = 1$), and i.i.d. geometry heuristics fail at the multi-scale tent barrier.
- As in `opposite_two.md`, the proofs do not allow separate internal probability floors inside the first-layer softmax, and the exponents deteriorate as $e = \sum_h d_h$ grows.

---

## 1. Sender Partition, Branch Dichotomy, and Reference Control

Let $X, Y$ be disjoint alphabets of size $L \le M$, and set $\Delta := \lceil (10a + 50)\log N \rceil$. Apply the **Partition Lemma** of [opposite_two.md, Section 1](../opposite_two.md#L31-L45) independently to the $L$ deterministic concatenated key vectors $\{k(x) : x \in X\} \subset \mathbb{R}^e$ and $\{k(y) : y \in Y\} \subset \mathbb{R}^e$, obtaining $J$ disjoint groups $X_1, \dots, X_J \subset X$ and $Y_1, \dots, Y_J \subset Y$, each of size $k := \lfloor L/(2J) \rfloor$. Write $\mathcal{X} := \bigcup_{i=1}^J X_i$ and $\mathcal{Y} := \bigcup_{j=1}^J Y_j$ (size $Jk$). For **every** affine function $g : \mathbb{R}^e \to \mathbb{R}$, its ternary sign (`+`, `0`, `-`) varies on a fraction at most $O_e(\ell J^{-1/e})$ of the $J$ groups.

### 1.1 The Dual Branch Dichotomy (Eliminating Multi-Group Taylor Moments)

For a fixed private sender group $Y_0 \in \{Y_1, \dots, Y_J\}$, receiver $x$, head $h$, and tape $\omega$, define the **group score diameter**
$$\operatorname{diam}_{q_h(x)}(Y_0) \;:=\; \max_{y \in Y_0} s_h(x, y) - \min_{y \in Y_0} s_h(x, y).$$
Because $Y_0$ and $\omega$ are public, Alice knows $\operatorname{diam}_{q_h(x)}(Y_0)$ locally for every candidate receiver $x$ without communication:

- **Branch 1 (Near group: $\operatorname{diam}_{q_h(x)}(Y_0) \le \Delta$).**
  No public reference is needed at all. Using the single receiver-adapted shift $c_* := \tfrac12(\max_{Y_0} s_h + \min_{Y_0} s_h)$, every $y \in Y_0$ satisfies $s_h(x, y) - c_* \in [-\Delta/2, \Delta/2]$. Bob's single transmitted max-volume basis of sender monomials $u_y$ (Section 3.2) covers **every** receiver $x$ in Branch 1 simultaneously to relative error $\xi$, with **zero** value-gap or reference requirements.
- **Branch 2 (Far/wide group: $\operatorname{diam}_{q_h(x)}(Y_0) > \Delta$).**
  No band $[s_h(x, s) - \Delta, s_h(x, s)]$ can contain all of $Y_0$. Consequently, for any public reference $s \in R_B$, if the two affine hyperplanes
  $$H_0(s) : s_h(x, y) = s_h(x, s), \qquad H_\Delta(s) : s_h(x, y) = s_h(x, s) - \Delta$$
  do **not** split $Y_0$ (constant ternary signs on $Y_0$) and $s_h(x, y) \le s_h(x, s)$ on $Y_0$, then **necessarily**
  $$\max_{y \in Y_0} s_h(x, y) \;<\; s_h(x, s) - \Delta. \tag{1}$$
  Indeed, if $\max_{Y_0} s_h \ge s_h(x, s) - \Delta$, then $\min_{Y_0} s_h < \max_{Y_0} s_h - \Delta \le s_h(x, s) - \Delta$, contradicting constant ternary sign of $H_\Delta(s)$ on $Y_0$. Thus in Branch 2, whenever $Y_0$ is dominated without splitting, **all of $Y_0$ is strictly in the dropped tail**!

### 1.2 Primary Reference Control ($s^{(1)}$ alone — Theorems 1 & 2)

Sample $R_B = (s_1, \dots, s_T) \sim \mathrm{Unif}(\mathcal{Y})^T$ (with replacement) and $Y_0 \sim \mathrm{Unif}\{Y_1, \dots, Y_J\}$ independently. Fix any tape $\omega$, any receiver $x$, and any head $h$. Attach independent continuous tie-breakers $\tau_1, \dots, \tau_T \sim \mathrm{Unif}[0,1]$ to $R_B$, and let $s^{(1)} = s_{i^*} \in R_B$ maximize $(s_h(x, s_i), \tau_i)$.

**Lemma 1 (Primary Domination).** *For every fixed $(x, h, \omega)$,*
$$\Pr_{R_B, Y_0}\Bigl[H_0(s^{(1)}) \text{ or } H_\Delta(s^{(1)}) \text{ splits } Y_0,\;\text{or }\exists y \in Y_0 : s_h(x, y) > s_h(x, s^{(1)})\Bigr] \;\le\; O_e(\ell J^{-1/e}) + \frac{1}{T + 1}. \tag{2}$$

*Proof.* Because $s^{(1)}$ is determined by $(x, h, \omega, R_B, \tau)$ **independently** of $Y_0$, the Partition Lemma bounds the probability that either affine function $H_0(s^{(1)})$ or $H_\Delta(s^{(1)})$ varies in ternary sign on $Y_0$ by $O_e(\ell J^{-1/e})$. Outside that crossing event, $\exists y \in Y_0 : s_h(x, y) > s_h(x, s^{(1)})$ implies $\forall y \in Y_0 : s_h(x, y) > s_h(x, s^{(1)})$, so an independent uniform $y_* \in Y_0$ (which is marginally uniform on $\mathcal{Y}$ and independent of $R_B$) strictly beats all $T$ draws of $R_B$ in score. By exchangeability of $(s_1, \dots, s_T, y_*)$ with independent continuous tie-breakers, this occurs with probability at most $1/(T+1)$. $\square$

### 1.3 Rare Nonconstant $y$ and Secondary Reference Control ($s^{(2)}$ — Theorem 3)

When there is **no** value–cut gap (so $\theta = v_c(s^{(1)})$ is allowed), $s^{(1)}$ alone fails if top-scoring values equal $v^* = v_c(s^{(1)})$ while a single rare $y \in Y_0$ has $v_c(y) \neq v^*$. We handle this with two mechanisms — **Iterative Pruning** (deterministic $v$) and **Case-1 Disclosure** (arbitrary randomized $v$) — coupled with a single exact conditional tail bound.

**Lemma 2 (Iterative Pruning for Deterministic $v$).** *For deterministic $v : Y \to \mathbb{R}^r$ and any group $Y_j$ of size $k$, iteratively execute: while there exist $c \in [r]$ and $\alpha \in \mathbb{R}$ with $0 < |\{y \in S : v_c(y) \neq \alpha\}| < k/(2r)$, delete all $y \in S$ with $v_c(y) \neq \alpha$ from $S$. This loop terminates in at most $r$ steps at a deterministic subset $Y_j^{\mathrm{clean}} \subseteq Y_j$ satisfying:*
1. $|Y_j^{\mathrm{clean}}| > k/2$;
2. *for every $c \in [r]$ and every $v^* \in \mathbb{R}$, either $v_c(y) = v^*$ for all $y \in Y_j^{\mathrm{clean}}$, or $|\{y \in Y_j^{\mathrm{clean}} : v_c(y) \neq v^*\}| \ge k/(2r)$.*

*Proof.* Once coordinate $c$ triggers pruning at $\alpha$, $v_c \equiv \alpha$ on all remaining points of $S$, so $c$ can never trigger again (for $\beta \neq \alpha$, $|\{y \in S : v_c(y) \neq \beta\}| = |S| > k/2 \ge k/(2r)$). Thus at most $r$ iterations occur, each deleting strictly fewer than $k/(2r)$ points, leaving $|Y_j^{\mathrm{clean}}| > k - r \cdot \frac{k}{2r} = k/2$. $\square$

**Lemma 3 (Exact Conditional Secondary Tail Bound, Allowing Arbitrary Score Ties).** *Fix $(x, c, \omega)$ with head $h$, and fix any parameter $\gamma \in (0, 1/2]$. Let $s^{(1)} = s_{i^*} \in R_B$ maximize $(s_h(x, s_i), \tau_i)$ with $v^* := v_c(s^{(1)})$, and let $s^{(2)} \in R_B$ maximize $s_h(x, s_i)$ among all $i \neq i^*$ with $(s_h(x, s_i), \tau_i) < (s_h(x, s^{(1)}), \tau_{i^*})$ and $v_c(s_i) \neq v^*$ (setting $s_h(x, s^{(2)}) = -\infty$ if none exists). Call a group $Y_j$ **$\neq v^*$-active** if $|\{y \in Y_j : v_c(y) \neq v^*\}| \ge \gamma k$. Let $M$ be the number of $\neq v^*$-active groups $Y_j$ satisfying $\max_{y \in Y_j} s_h(x, y) < s_h(x, s^{(1)})$ and $\min_{y \in Y_j} s_h(x, y) > s_h(x, s^{(2)})$. Then*
$$\mathbb{E}_{R_B, \tau}\!\left[\frac{M}{J}\right] \;\le\; \frac{1}{\gamma(T - 1)}. \tag{3}$$

*Proof.* Condition on $(i^*, z = s_{i^*}, \tau_{i^*})$. The remaining $T - 1$ draws $(s_i, \tau_i)$ ($i \neq i^*$) are i.i.d. uniform over $\{(y, \tau) \in \mathcal{Y} \times [0, 1] : (s_h(x, y), \tau) < (s_h(x, z), \tau_{i^*})\}$, which has total measure $N_0 := |\{y : s_h(x, y) < s_h(x, z)\}| + \tau_{i^*} |\{y : s_h(x, y) = s_h(x, z)\}| \le Jk$. Crucially, every point $y$ in any group $Y_j$ counted by $M$ satisfies $s_h(x, y) < s_h(x, z)$ **strictly**, so its conditional draw probability is $1/N_0 \ge 1/(Jk)$ (not scaled by $\tau_{i^*}$!). Order all points of $\mathcal{Y}_{< z} \cap \{v_c \neq v^*\}$ by decreasing score. If $M \ge m$, these $m$ disjoint groups contribute at least $\lceil m \gamma k \rceil$ points of $\mathcal{Y}_{< z} \cap \{v_c \neq v^*\}$ scoring strictly above $s^{(2)}$, so all $T - 1$ draws must miss the top $\lceil m \gamma k \rceil$ such points:
$$\Pr[M \ge m \mid i^*, z, \tau_{i^*}] \;\le\; \left(1 - \frac{m \gamma k}{N_0}\right)_+^{T - 1} \;\le\; \left(1 - \frac{m \gamma}{J}\right)_+^{T - 1} \;\le\; e^{-(T - 1) m \gamma / J}.$$
Summing over $m = 1, \dots, J$ and using $\sum_{m=1}^\infty e^{-m u} = 1/(e^u - 1) \le 1/u$ for $u = \gamma(T-1)/J > 0$ yields
$$\mathbb{E}\!\left[\frac{M}{J} \;\middle|\; i^*, z, \tau_{i^*}\right] \;=\; \frac{1}{J} \sum_{m=1}^J \Pr[M \ge m \mid i^*, z, \tau_{i^*}] \;\le\; \frac{1}{J} \cdot \frac{J}{\gamma(T-1)} \;=\; \frac{1}{\gamma(T-1)}. \qquad \square$$

Observe why $M$ captures **every** Branch-2 failure of $s^{(2)}$: in Branch 2 ($\operatorname{diam}_{q_h(x)}(Y_0) > \Delta$), if $H_0(s^{(1)}), H_\Delta(s^{(1)}), H_0(s^{(2)}), H_\Delta(s^{(2)})$ do not split $Y_0$ (crossing probability $\le O_e(\ell J^{-1/e})$, since both $s^{(1)}, s^{(2)}$ depend only on $(x, c, \omega, R_B, \tau)$ independently of $Y_0$!) and $s_h(x, y) \le s_h(x, s^{(1)})$ on $Y_0$, then $\max_{Y_0} s_h < s_h(x, s^{(1)}) - \Delta < s_h(x, s^{(1)})$ strictly! And if $s^{(2)}$ fails to satisfy $\max_{Y_0} s_h < s_h(x, s^{(2)}) - \Delta$, then by no-splitting $\min_{Y_0} s_h > s_h(x, s^{(2)})$ strictly — so $Y_0$ is counted by $M$! Hence, whenever $Y_0$ is $\neq v^*$-active,
$$\Pr_{R_B, \tau, Y_0}\bigl[\text{Branch-2 } (s^{(1)}, s^{(2)}) \text{ fails at } (x, c)\bigr] \;\le\; O_e(\ell J^{-1/e}) + \frac{1}{T + 1} + \frac{1}{\gamma(T - 1)}. \tag{4}$$

---

## 2. Hard Instance, Rich-Sum Matching, and Quantifier Order

Take $L = \lfloor M/100 \rfloor$, $L_* = 4L$, first alphabet $X = L_* + [0, L)$, second alphabet $Y = 3L_* + [0, L)$, and target $-4L_* - t \bmod M$ for $0 \le t \le 2L - 2$. As verified in `opposite_two.md` Section 2 (and exhaustively in Test 6 for $N \ge 4$), the only zero-sum triple at the target (allowing reuse) is one symbol from $X$, one from $Y$, and the target, with offsets summing to $t$.

Assume
$$J^2 n + J T^2 = o(N^4). \tag{5}$$
Sample $(X_0, Y_0, R_A, R_B)$ independently as in Section 1 ($X_0 \in \{X_1, \dots, X_J\}$, $Y_0 \in \{Y_1, \dots, Y_J\}$, $R_A \sim \mathrm{Unif}(\mathcal{X})^T$, $R_B \sim \mathrm{Unif}(\mathcal{Y})^T$). Let $X_0' \subseteq X_0$ and $Y_0' \subseteq Y_0$ be the active sender subsets ($X_0^{\mathrm{clean}}, Y_0^{\mathrm{clean}}$ in Deterministic-$v$ Theorem 3 and Theorem 4; full $X_0, Y_0$ in Theorems 1, 2, and Randomized-$v$ Theorem 3). Delete $R_A$ from $X_0'$ and $R_B$ from $Y_0'$, leaving $X_{\mathrm{priv}}, Y_{\mathrm{priv}}$ of sizes $\ge k/2 - T \ge 0.49 k$ (or $\ge 0.99 k$ when unpruned).

**Lemma 4 (Rich-Sum Matching Density).** *Ignore the at most $T^2$ forbidden sums $r + s$ ($r \in R_A, s \in R_B$) and retain only **rich** sums $t \in [0, 2L - 2]$ having $M_t := |\{(a, b) \in X_{\mathrm{priv}} \times Y_{\mathrm{priv}} : a + b = t\}| \ge |X_{\mathrm{priv}}||Y_{\mathrm{priv}}|/(4L)$. For large $N$ under (5):*
1. *Every rich sum satisfies $M_t \ge 3n$, and the set $P_{\mathrm{good}}$ of pairs belonging to rich non-forbidden sums satisfies $|P_{\mathrm{good}}| \ge \tfrac13 |X_{\mathrm{priv}}||Y_{\mathrm{priv}}| \ge k^2 / 13$ (or $\ge k^2 / 3$ when unpruned).*
2. *Draw $t$ with probability $M_t / |P_{\mathrm{good}}|$, then draw $3n$ pairs $(a_1, b_1), \dots, (a_{3n}, b_{3n})$ uniformly **without replacement** from the $M_t$ pairs of $t$. Assign $n$ pairs as 1-bit options, $n$ left endpoints as Alice's 0-bit options, and $n$ right endpoints as Bob's 0-bit options (forming candidate sets $A \subset X_{\mathrm{priv}}, B \subset Y_{\mathrm{priv}}$ of size $2n$ each). Then every single chosen symbol $a \in A$ (resp. $b \in B$) has marginal probability at most $13/k$ (resp. $3/k$ when unpruned) on every element of $X_0$ (resp. $Y_0$).*

*Proof.* Forbidden sums remove at most $T^2 \min(|X_{\mathrm{priv}}|, |Y_{\mathrm{priv}}|) = o(k^2)$ pairs by (5), and non-rich sums contain at most $2L \cdot \frac{|X_{\mathrm{priv}}||Y_{\mathrm{priv}}|}{4L} = \frac12 |X_{\mathrm{priv}}||Y_{\mathrm{priv}}|$ pairs, leaving $|P_{\mathrm{good}}| \ge \frac13 |X_{\mathrm{priv}}||Y_{\mathrm{priv}}|$. Picking $t \propto M_t$ and a uniform pair of $t$ makes the pair uniform on $P_{\mathrm{good}}$; each $y \in Y_{\mathrm{priv}}$ appears in at most $|X_{\mathrm{priv}}|$ pairs of $P_{\mathrm{good}}$, giving marginal density $\le |X_{\mathrm{priv}}| / |P_{\mathrm{good}}| \le 3/|Y_{\mathrm{priv}}|$, which is $\le 3/k$ (unpruned, $|Y_{\mathrm{priv}}| \ge 0.99 k$ adjusted to $3.1/k$ or $3/k$ with $\frac12 - o(1)$) and $\le 13/k$ (pruned, $|Y_{\mathrm{priv}}| \ge 0.49 k$). Sampling $3n$ pairs without replacement preserves every marginal identically. $\square$

### Public Failure Identification, Case-1 Disclosure, and Fixing the Instance Before $\omega$

Set $S := 2n + 2T + 1$ slots ($n$ Alice private, $n$ Bob private, $T$ Alice public $R_A$, $T$ Bob public $R_B$, $1$ public target). As in [curvature.md](../curvature.md), give each slot $1 + c_i$ copies with independent public $c_i \sim \mathrm{Unif}\{0, \dots, b\}$, $b = \lfloor N/S \rfloor - 1$, and fill remaining rows with the target (putting one copy at the designated row).

Define the **random tape-dependent remediation cost** $\mathrm{Rem}(\omega)$ of a candidate instance $(X_0, Y_0, R_A, R_B, t, A, B)$:
1. **Case-1 Disclosure (Randomized-$v$ Theorem 3 only):** Set $\gamma := \delta / (16 r)$. On realized $\omega$, for each coordinate $c \in [r]$ where $Y_0$ has a mode $\alpha_0$ with $|\{y \in Y_0 : v_c(y) \neq \alpha_0\}| < \gamma k$, Bob reveals 1 bit ($Y_j$) for every private slot $j \in [n]$ having either alternative in $B$ with $v_c(y) \neq \alpha_0$ (and symmetrically for Alice on $X_0, A$). After disclosure, every remaining unrevealed sender in $B$ satisfies $v_c(y) = \alpha_0$; if $\alpha_0 \neq v_c(s^{(1)})$, then $|\{y \in Y_0 : v_c(y) \neq v_c(s^{(1)})\}| \ge (1 - \gamma)k \ge k/2$, so $Y_0$ is automatically $\neq v_c(s^{(1)})$-active! By Lemma 4 and linearity of expectation, expected disclosed bits across both sides are at most $2 \cdot (2n \cdot \frac{4}{k} \cdot \gamma k \cdot r) = 16 r n \gamma = \delta n$.
2. **Failed Receiver-Coordinate Binary Search (all theorems):** A candidate pair $(x, c) \in (A \cup R_A) \times [r]$ (symmetrically $(y, c) \in (B \cup R_B) \times [r]$) is **flagged failed** if $(x, h)$ is in Branch 2 and fails the variant's Branch-2 reference control (or generic-cut gap in Theorem 2). Crucially, this flag depends **only** on $(X_0, Y_0, R_A, R_B, t, A, B, \omega)$ — **100% public and independent of $(X, Y, c_i)$**. For every flagged pair $(x, c)$, Alice and Bob compute its exact grid floor directly via binary search over the at most $N^a + 2$ grid cuts using the rank-comparison protocol of [interactive_depth.md](../interactive_depth.md), costing $C_a \ell^3$ bits per flagged pair ($O(\ell^2)$ bits for a single cut).

**Keeping public references cheap (why $R_A, R_B$ do NOT cost $T r \ell^3$):** By independence of $(X_0, R_A, \omega)$ from $(Y_0, R_B)$ and Lemma 4, every $(x, c) \in (A \cup R_A) \times [r]$ fails with marginal probability at most $p_{\mathrm{coord}}$ (and symmetrically on Bob's side). Total expected binary-search bits across **both** private candidates ($4n$) and public references ($2T$) are at most
$$2 \cdot (13 n + T) \cdot r \cdot p_{\mathrm{coord}} \cdot C_a \ell^3. \tag{6}$$
Because $p_{\mathrm{coord}} \le \frac{\delta}{C'_a r \ell^3}$ cancels the factor $r \ell^3$, the public reference contribution is only $O(\delta T)$ — **linear in $T$, NOT $T r \ell^3$** — requiring only $T \le n$!

**Averaging over $(X_0, Y_0, R_A, R_B, t, A, B, \omega)$:** Fix **one** deterministic, tape-independent instance $(X_0, Y_0, R_A, R_B, t, A, B)$ whose expectation $\mathbb{E}_\omega[\mathrm{Rem}(\omega)]$ is at most the average bound above. All private alternatives, reference lists, and target are now fixed **before** sampling $\omega$, private strings $(X, Y)$, and counts $c_i$.

---

## 3. Computing Assigned Receiver States

Assign all candidate receivers in $A \cup R_A$ to Alice and $B \cup R_B$ to Bob. Compute the target's first-layer state publicly by binary search in $r \ell^{O_a(1)}$ bits. Both parties compute all flagged failed pairs $(x, c), (y, c)$ by binary search as above.

### 3.1 Small-Spread Branch (Spread $\le 1/(2d_h)$)
Identical to [opposite_two.md, Section 3](../opposite_two.md#L81-L83): relative to the target key $k_h(t)$, each side names a maximum-volume basis of its occupied key differences $k_h(z) - k_h(t)$ (at most $2e$ labels, $O(e\ell)$ bits). For every candidate receiver $x$ and head $h$, both parties publicly test whether $|q_h(x)\cdot(k_h(z) - k_h(t))| \le 1/(2d_h)$ on all named basis vectors.
- If YES: every occupied sender has $|s_h(x, z) - s_h(x, t)| \le 1/2$, so total spread is $\le 1$. Apply the bounded-spread HKLM point-location protocol of [curvature.md, (3)–(7)](../curvature.md#L50-L67) with $B = 1$ (which allows arbitrary tape-dependent $q_h, k_h, v_c$). This costs $O_{d,a}(r \ell^{d+5})$ bits before repairs.
- If NO: the spread across actual occupied senders exceeds $1/(2d_h)$, guaranteeing $\rho := 1 - \min_i w_i \ge 1 - e^{-1/(2d_h)} = \Omega_d(1)$.

### 3.2 Branch 1 ($\operatorname{diam}_{q_h(x)}(Y_0) \le \Delta$): Single Sender Feature Basis with Receiver-Adapted Shifts
Fix coordinate $c \in [r]$ (head $h$). Let $B_{\mathrm{occ}} \subseteq B \subseteq Y_0$ be Bob's actual occupied unrevealed private senders. Choose Taylor degree $l := \lceil 3\Delta + (8a + 40)\ell \rceil = O_a(\ell)$ so that $P_l(z) := \sum_{j=0}^l z^j / j!$ satisfies the **relative error** bound
$$|P_l(z) - e^z| \;\le\; \xi e^z \quad \forall z \in [-\Delta/2,\, \Delta/2], \qquad \xi := N^{-8a - 35}. \tag{7}$$
(Indeed $e^{\Delta/2} (\Delta/2)^{l+1}/(l+1)! \le e^{-\Delta/2} e^{\Delta} (e\Delta/(2(l+1)))^{l+1} \le e^z e^{\Delta - 2\Delta} 2^{-(8a+40)\ell} \le \xi e^z$.)

For every $y \in B_{\mathrm{occ}}$, Bob forms the **single** sender feature vector
$$u_y \;:=\; \Bigl(\bigl(k_h(y)^\alpha\bigr)_{|\alpha|\le l},\;\; \bigl(v_c(y)\,k_h(y)^\alpha\bigr)_{|\alpha|\le l}\Bigr) \;\in\; \mathbb{R}^{t_0}, \qquad t_0 := 2 \binom{d_h + l}{d_h} = \ell^{O_{d_h}(1)}.$$
If $B_{\mathrm{occ}} = \emptyset$, Bob sends a 1-bit empty flag. Otherwise, Bob selects an exact maximum-volume basis $u_{y_1}, \dots, u_{y_m}$ ($1 \le m \le t_0$) of $\{u_y : y \in B_{\mathrm{occ}}\}$ in their span and sends the labels $y_1, \dots, y_m$. By Cramer's rule, every $u_y$ ($y \in B_{\mathrm{occ}}$) expands as $u_y = \sum_{j=1}^m \alpha_{y, j} u_{y_j}$ with $|\alpha_{y, j}| \le 1$, so $\sum_{y \in B_{\mathrm{occ}}} m_y u_y = \sum_{j=1}^m \beta_j u_{y_j}$ with $|\beta_j| \le N$. Bob sends $\hat{\beta}_j$ rounded to $|\hat{\beta}_j - \beta_j| \le \xi$ in $O_a(\ell)$ bits per coordinate (total over all $r$ coordinates and both directions: $O_{d,a}(r \ell^{d+1})$ bits).

**Lemma 5 (Universal Branch-1 Approximation & Local Error Certificate).** *For **every** receiver $x$ in Branch 1 ($\operatorname{diam}_{q_h(x)}(Y_0) \le \Delta$) and **every** real cut $\theta$, set $c_* := \tfrac12(\max_{Y_0} s_h(x, \cdot) + \min_{Y_0} s_h(x, \cdot))$ and define the linear functional on $\mathbb{R}^{t_0}$*
$$\Lambda_{x, c_*, \theta}(u_y) \;:=\; e^{c_*} P_l\bigl(q_h(x) \cdot k_h(y) - c_*\bigr)\,(v_c(y) - \theta).$$
*Then Alice computes $\widehat{S} := \sum_{j=1}^m \hat{\beta}_j \Lambda_{x, c_*, \theta}(u_{y_j})$ and $M_{\mathrm{basis}} := \max_{j=1}^m W_{y_j} |v_c(y_j) - \theta|$ locally (evaluating $P_l(s_h(x, y_j) - c_*)$ directly without expanding monomials!), and:*
1. $\max_{y \in B_{\mathrm{occ}}} W_y |v_c(y) - \theta| \;\le\; 2 t_0 M_{\mathrm{basis}}$;
2. $\bigl|\widehat{S} - \sum_{y \in B_{\mathrm{occ}}} m_y W_y(v_c(y) - \theta)\bigr| \;\le\; 4 N t_0 \xi M_{\mathrm{basis}} \;\le\; N^{-4a - 14} \widetilde{R}_\theta$, *where $\widetilde{R}_\theta := \max_{i \text{ actual}} W_i |v_c(i) - \theta|$.*

*Proof.* Since $P_l(q_h(x)\cdot k_h(y) - c_*)$ is a degree-$l$ polynomial in $k_h(y)$ whose coefficients depend only on $(q_h(x), c_*)$, $\Lambda_{x, c_*, \theta}$ is an exact linear functional on $u_y$, so $\sum_{j=1}^m \beta_j \Lambda(u_{y_j}) = \sum_{y \in B_{\mathrm{occ}}} m_y \Lambda(u_y)$. Every $y \in B_{\mathrm{occ}} \subseteq Y_0$ has $z_y = s_h(x, y) - c_* \in [-\Delta/2, \Delta/2]$, so by (7), $(1 - \xi) W_y |v_c(y) - \theta| \le |\Lambda(u_y)| \le (1 + \xi) W_y |v_c(y) - \theta|$. Since $|\alpha_{y, j}| \le 1$,
$$(1 - \xi) W_y |v_c(y) - \theta| \;\le\; \sum_{j=1}^m |\Lambda(u_{y_j})| \;\le\; (1 + \xi) t_0 M_{\mathrm{basis}} \;\Longrightarrow\; W_y |v_c(y) - \theta| \;\le\; 2 t_0 M_{\mathrm{basis}}$$
for $\xi < 1/3$. Hence rounding error is at most $\xi \sum_{j=1}^m |\Lambda(u_{y_j})| \le 2 t_0 \xi M_{\mathrm{basis}}$ and Taylor error is at most $\sum_{y \in B_{\mathrm{occ}}} m_y \xi W_y |v_c(y) - \theta| \le 2 N t_0 \xi M_{\mathrm{basis}}$, summing to $\le 4 N t_0 \xi M_{\mathrm{basis}}$. Because every $y_j \in B_{\mathrm{occ}}$ is an actual occupied sender, $M_{\mathrm{basis}} \le \widetilde{R}_\theta$, giving $\le N^{-4a-14} \widetilde{R}_\theta$ for large $N$. If $M_{\mathrm{basis}} = 0$, claim (1) forces $v_c(y) = \theta$ for all $y \in B_{\mathrm{occ}}$, so error radius is $0$ (exact). $\square$

### 3.3 Branch 2 ($\operatorname{diam}_{q_h(x)}(Y_0) > \Delta$): Dropping $B_{\mathrm{occ}}$
For any non-flagged receiver pair $(x, c)$ in Branch 2, Alice sets $\widehat{S} = 0$ (dropping $B_{\mathrm{occ}}$) and adds her local, public, and disclosed terms exactly:
- **Theorem 1 (value–cut gap $\ge N^{-a}\epsilon$):** By (1), $\max_{Y_0} s_h < s_h(x, s^{(1)}) - \Delta$. Since $|v_c(y) - \theta| \le N^a\epsilon + |v_c(s^{(1)}) - \theta| \le 2 N^{2a} |v_c(s^{(1)}) - \theta|$, the dropped sum is at most $2 N^{2a+1} e^{-\Delta} W_{s^{(1)}} |v_c(s^{(1)}) - \theta| \le N^{-4a-14} \widetilde{R}_\theta$ (with **no** distinct-value spacing).
- **Theorem 2 (generic cut / random offset $a_0 \sim \mathrm{Unif}[0, \epsilon)$):** Set $\eta_0 := \delta / (C_a r \ell^3) \ge N^{-2}$ (for $r \le N$, otherwise the theorem holds trivially). Flag $(x, c)$ if $\mathrm{dist}(v_c(s^{(1)}), a_0 + \epsilon \mathbb{Z}) < \eta_0 \epsilon$, which occurs with probability at most $2\eta_0$ over $a_0$ (independent of $q, k, v$, hence expected binary-search cost $2(13n+T) r \cdot 2\eta_0 \cdot C_a \ell^3 = O(\delta(n+T))$!). On every non-flagged $(x, c)$, $|v_c(s^{(1)}) - \theta| \ge \eta_0 \epsilon \ge N^{-2}\epsilon$, giving dropped error $\le 2 N^{a+3} e^{-\Delta} W_{s^{(1)}} |v_c(s^{(1)}) - \theta| \le N^{-4a-14} \widetilde{R}_\theta$.
- **Theorem 3 (no value–cut gap, $v$-spacing $\ge N^{-a}\epsilon$):** If $v_c(y) = v_c(s^{(1)})$ for all unrevealed $y \in Y_0'$, then $W_y |v_c(y) - \theta| \le e^{-\Delta} W_{s^{(1)}} |v_c(s^{(1)}) - \theta|$ (exact $0$ if $v_c(s^{(1)}) = \theta$). Otherwise, by Lemma 2 (deterministic $v$) or Case-1/Case-2 disclosure (randomized $v$), $Y_0$ is $\neq v_c(s^{(1)})$-active, so on non-flagged $(x, c)$ both $s^{(1)}, s^{(2)}$ satisfy (1), giving $\min(W_{s^{(1)}}, W_{s^{(2)}}) \ge e^\Delta \max_{Y_0} W_y$. Since $|v_c(s^{(1)}) - v_c(s^{(2)})| \ge N^{-a}\epsilon$, one has distance $\ge \frac12 N^{-a}\epsilon$ from $\theta$, so $|v_c(y) - \theta| \le 4 N^{2a} \max_{s \in \{s^{(1)}, s^{(2)}\}} |v_c(s) - \theta|$, giving dropped error $\le 4 N^{2a+1} e^{-\Delta} R_\theta \le N^{-4a-14} \widetilde{R}_\theta$.

---

## 4. Curvature Repairs, Variant Exponents, and Theorem 4 ($v$-Gap-Free Fixed Cuts)

### 4.1 Curvature Repairs and Communication Lower Bound
In both Branch 1 and Branch 2, Alice knows a certified error radius $E \le N^{-4a - 14} \widetilde{R}_\theta$ (with $E = 0$ exact when $M_{\mathrm{basis}} = 0$ or $R_\theta = 0$). For the floor convention $f \ge \theta$, a nonnegative lower endpoint $\widehat{\mathrm{Num}} - E \ge 0$ settles weak equality. Whenever a cut $\theta$ is unresolved, the true signed numerator satisfies $|Z(f - \theta)| \le 2E \le 2 N^{-4a - 14} \widetilde{R}_\theta$. Dividing by $\max W$ (with $w_i = W_i / \max W$, $Z/\max W \ge 1$, maximum-weight actual sender $0$, $G = \max_{i \text{ actual}} w_i |v_i - v_0|$) gives
$$\frac{\widetilde{R}_\theta}{\max W} \;=\; \max_{i \text{ actual}} w_i |v_i - \theta| \;\le\; G + |v_0 - \theta| \;\le\; (N + 1)G + |f - \theta|.$$
If $G = 0$, all actual senders share $v_0$, forcing $f = \theta = v_0$, hence $\widetilde{R}_\theta = 0$ and $E = 0$ (no repair needed). Otherwise,
$$|f - \theta| \;\le\; G N^{-2a - 6}. \tag{8}$$
Notice that (8) depends **only** on $(X, Y, c_i, \omega)$, independent of the transmitted basis or rounding errors. Because $\rho \ge 1 - e^{-1/(2d_h)} = \Omega_d(1)$, the 5-direction curvature bound of [curvature.md](../curvature.md#L205-L220) (and [opposite_two.md, Section 4](../opposite_two.md#L120-L129)) implies that each candidate and coordinate has an unresolved cut with probability at most $N^{o(1)}/(b+1) \le N^{o(1)} S / N$ over the random multiplicities $c_i$ (and for a **single** threshold cut $\theta$ per coordinate, strict monotonicity $|f[i,j]| \ge G/(8N^2) > 2 G N^{-2a-6}$ yields **at most 1 hit per progression**, tightening this to $O(S/N)$ with no divisor loss!).

Naming each unresolved cut and resolving it by fresh-coin rank comparison costs $O_a(\ell^2)$ bits, so expected repair cost across all $4n + 2T$ candidates and $r$ coordinates is $N^{o(1)} r (n + T) S / N$.

### 4.2 Exact Parameter Choices and Exponent Proofs

1. **Theorems 1 & 2 (Value–cut gap OR generic cut, arbitrary randomized $v$, $v$-gap-free):**
   Choose $T = \lceil K_{a,\delta} r \ell^3 \rceil$, $J = \lceil (K_{e,a,\delta} r \ell^4)^e \rceil$, and $n = \lceil c_0(C + r \ell^{c_1}) \rceil$ (with $c_1$ large for $r \ell^{O_d(1)}$ Taylor, small-spread, and target costs, and $T \le n$). Then $S = 2n + 2T + 1 = O(n)$, $p_{\mathrm{coord}} \le \delta / (C'_a r \ell^3)$, so expected remediation (6) is $O(\delta n)$, and expected curvature repairs are $N^{o(1)} r n^2 / N$. Any infinite sequence with
   $$r(C + r) \le N^{1 - \eta} \qquad\text{and}\qquad (C + r) r^{2e} \le N^{4 - \eta}$$
   satisfies (5) ($J^2 n + J T^2 = o(N^4)$, since $e + 2 \le 2e + 1$) and gives total capped communication below the linear non-disjointness budget at error $< 2/5$ (by Markov on random costs + union bound on comparisons and layer 2), contradicting Razborov's randomized disjointness lower bound. Thus
   $$W_* = C + r \;\ge\; N^{\min(1/2,\; 4/(1+2e)) - o(1)},$$
   hitting **$\sqrt{N}$** for $e \le 3$, and **$C \ge N^{1-o(1)}$** whenever $r = N^{o(1)}$.

2. **Theorem 3 (No value–cut gap, $v$-spacing $\ge N^{-a}\epsilon$, deterministic $v$ or arbitrary randomized $v$):**
   With $\gamma = 1/(2r)$ (deterministic $v$, Lemma 2) or $\gamma = \delta/(16r)$ (randomized $v$, Case-1 disclosure), (4) gives $p_{\mathrm{coord}} \le O_e(\ell J^{-1/e}) + O_\delta(r / T)$. Choose $T = \lceil K_{a,\delta} r^2 \ell^3 \rceil$, $J = \lceil (K_{e,a,\delta} r \ell^4)^e \rceil$ (note $J$ does **not** grow with $T$ because only the $4$ hyperplanes of $s^{(1)}, s^{(2)}$ are tested per $(x, c)$!), and $n = \lceil c_0(C + r^2 \ell^{c_1}) \rceil$. Then $T \le n$, $S = O(n)$, remediation (6) plus Case-1 disclosure is $O(\delta n)$, and curvature repairs are $N^{o(1)} r n^2 / N$. Any sequence with
   $$r(C + r^2) \le N^{1 - \eta}, \qquad r^{2e}(C + r^2) \le N^{4 - \eta}, \qquad r^{e+4} \le N^{4 - \eta}$$
   violates disjointness. Since $\min(1/3,\, 2/(1+e),\, 4/(e+4)) = \min(1/3,\, 2/(1+e))$ for all $e \ge 1$,
   $$W_* = C + r \;\ge\; N^{\min(1/3,\; 2/(1+e)) - o(1)},$$
   hitting **$N^{1/3}$** for $e \le 5$, and **$C \ge N^{1-o(1)}$** whenever $r = N^{o(1)}$. (If every non-constant coordinate has non-mode mass $\gamma_0 = \Omega(1)$, then $T = O(r\ell^3)$ and we recover the full $\min(1/2,\, 4/(1+2e))$ bound.)

3. **Theorem 4 ($v$-gap-free, NO value–cut gap, deterministic $v$, $K$ fixed non-generic cuts per coordinate):**
   For deterministic $v$ and fixed cuts $\{\theta_{c, j}\}_{c \in [r],\, j \in [K]}$, augment the deterministic sender vector to dimension $e' := e + rK$:
   $$\tilde{k}(y) \;:=\; \Bigl(k_1(y), \dots, k_H(y),\; \bigl(\log_0 |v_c(y) - \theta_{c, j}|\bigr)_{c \in [r],\, j \in [K]}\Bigr) \;\in\; \mathbb{R}^{e + rK}, \qquad \log_0(0) := 0.$$
   Partition $X, Y$ by $\tilde{k}$ into $J = \lceil (K' rK \ell^4)^{e + rK} \rceil$ groups. Iteratively prune each group $Y_m \to Y_m^{\mathrm{clean}}$ on the $rK$ binary indicators $\mathbf{1}[v_c(y) = \theta_{c, j}]$ at threshold $\gamma = 1/(2rK)$ (retaining $|Y_m^{\mathrm{clean}}| > k/2$). For each $(c, j)$ where $Y_0^{\mathrm{clean}} \not\subseteq \{v_c = \theta_{c, j}\}$, the shifted score $u_{x, c, j}(y) := q_h(x)\cdot k_h(y) + \log |v_c(y) - \theta_{c, j}|$ is **affine** in $\tilde{k}(y)$ on $\{v_c \neq \theta_{c, j}\}$.
   - **Branch 1 ($\operatorname{diam}_{u_{x, c, j}}(Y_0^{\mathrm{clean}} \cap \{v_c \neq \theta_{c, j}\}) \le \Delta$):** Bob sends one max-volume basis per $(c, j)$ of $\operatorname{sgn}(v_c(y) - \theta_{c, j}) \cdot (k_h(y), \log_0 |v_c(y) - \theta_{c, j}|)^\alpha$ ($|\alpha| \le l$, dimension $t_1 = \binom{d_h + 1 + l}{d_h + 1}$; points with $v_c(y) = \theta_{c, j}$ map identically to $\mathbf{0}$). Receiver-adapted shift $c_*$ gives relative error $\le 4 N t_1 \xi M_{\mathrm{basis}} \le N^{-14} \widetilde{R}_{\theta_{c, j}}$!
   - **Branch 2 ($\operatorname{diam}_{u_{x, c, j}} > \Delta$):** Let $s^* \in R_B$ maximize $u_{x, c, j}(s)$ over $\{s \in R_B : v_c(s) \neq \theta_{c, j}\}$. By Lemma 3 (directly on $u_{x, c, j}$ without needing $s^{(1)}$!), failure probability is $\le O_{e'}(\ell J^{-1/e'}) + 2rK / T$; non-flagged groups satisfy $\max_{Y_0^{\mathrm{clean}} \cap \{v_c \neq \theta_{c, j}\}} u_{x, c, j} < u_{x, c, j}(s^*) - \Delta$, so dropping $B_{\mathrm{occ}}$ incurs error $\le N e^{-\Delta} R_{\theta_{c, j}}$.
   - For $K = 1$ (threshold activation $\mathbf{1}[f \ge \theta_c]$ with arbitrary non-generic cut $\theta_c$), single-cut curvature monotonicity gives $\le 1$ hit per progression with **no upper value range bound $\max v - \min v \le N^a \epsilon$ needed at all**, and single-cut remediation costs $O(\ell^2)$ bits per failed pair! For fixed $H, d, r, K$, this yields **$C \ge N^{1 - o(1)}$**.

---

## 5. Sharpness and Adversarial Obstructions (Verified in Test 5)

We exhibit four explicit witnesses showing why each assumption in Theorems 1–4 is tight for the sender-partition mechanism:

1. **Triangular-Block & One-Hot $T = \Omega(r^2)$ Barrier (Theorem 3 sharpness):**
   On a 1D line $k(y) \in \mathbb{R}$ (or $r$ concentric circles in $\mathbb{R}^2$ for randomized directions $q_\omega(x)$), partition the $J$ groups into $r$ ordered score blocks $B_1 > \dots > B_r$ of sizes $\frac{2b}{r(r+1)} J$, with $v_1, \dots, v_b$ one-hot inside each group of $B_b$ ($v_{b+1} = \dots = v_r \equiv 0$). Then for every group $Y_0 \in B_b$, the total mass of $\{v_b = 1\}$ above $Y_0$ is at most $\frac{2}{r(r+1)}$ of $\mathcal{Y}$, so uniform $R_B$ of size $T = 3r$ fails on coordinate $b$ with probability $> 0.90$ (Test 5d). Even for uniform one-hot $v(y) = e_{c(y)}$ on a single line, the expected number of failed coordinates per receiver is $r \int_0^1 e^{-Tu/r}\,du = \Theta(r^2 / T)$, forcing $T = \Omega(r^2 \ell^3)$ to keep per-coordinate binary-search repair $O(\delta n)$.
2. **Parabola Cancellation Witness ($v$-gap-free obstruction for unshifted $k$-Taylor):**
   With $H = 1, d = 1, r = 1$, deterministic $k(y) = y$, deterministic $v(y) = e^{-C y^2}$ (range $\le 1$, no $v$-spacing), $q(x) = 2C y_0$, and cut $\theta = 0$, we have $W_y (v(y) - 0) = e^{C y_0^2 - C(y - y_0)^2}$. An interval group $Y_0$ around $y_0$ has unshifted score spread $200 \gg \Delta$, yet peaks $8103\times$ above every outside reference — making unshifted dropping and unshifted $k$-Taylor impossible, whereas Theorem 4's shifted-log basis $(k(y), \log|v(y) - 0|)$ achieves relative error $1.27 \times 10^{-15}$ (Test 5a).
3. **Score–Value Tilt Witness (Defeating Naive Quantile Trimming Without $v$-Spacing):**
   With groups $Y_j = [200j, 200j + 200]$ having $k/2$ points at $200j$ ($v = e^{-200j}$), $k/2 - 1$ points at $200j + 200$ ($v = 0$), and $1$ bad point at $200j + 200$ ($v = e^{-200j}$), quantile trimming deletes $0$ points in every group, yet every bad point exceeds every reference's contribution at $\theta = 0$ by $e^{+200}$ (Test 5b).
4. **Anti-Diagonal Witness (Defeating 2D Pareto Dominance):**
   Setting $|v(y) - v^*| = e^{-s_h(x, y)}$ makes $100\%$ of all points Pareto-maximal in $(s_h(x, y), |v(y) - v^*|)$ (Test 5c), explaining why 1D shifted-score ordering (Theorem 4) rather than 2D dominance is required when $v$-spacing is absent.
