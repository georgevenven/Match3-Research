# High-Dimensional Attention at $m = \Theta(\log N)$: Sharp Spread Barriers, Moving Clusters, Transverse Perturbations, and Bochner Signed-Importance Bounds

This report investigates Match3 modulo $N^4$ in the position-free matrix attention model (`work/PosFree.lean`, both `outputGrid` and `fixed` primitives) under the three prioritized regimes:

1. **Priority 1:** Growing query–key dot-product dimension $m = \Theta(\log N)$.
2. **Priority 2:** Unbounded (or logarithmic/polynomial) score spread $B$.
3. **Priority 3:** Multi-layer and depth-uniform ($D$ growing) networks.

Our central finding is a **sharp phase transition** at $m = \Theta(\log N)$ for every lower bound proved via two-party Set Disjointness reductions (the engine behind `score_levels.md`, `curvature.md`, `uniform_grid.md`, `window.md`, `residue_span.md`, and `vector_depth.md`):

* **Sharp Upper-Bound Barriers (Obstructions 1A–1B):** At $m = O(\varepsilon^{-2} \log N)$, two-layer Disjointness-encoded Match3 is **deterministically** solvable by $H = 1, r = 1$ at spread $B = (1 + O(\varepsilon))\ln N$—using only $\ell = 2$ moving score clusters, a uniform integer score lattice of $O(\log N)$ levels, constant margin $1/4$, and either `outputGrid` or `fixed` at $O(1)$ precision (**Obstruction 1A**). With public randomness and polynomial precision $p = O(\log N)$, randomized JL-averaging achieves $H = \widetilde O(N^{\max(0, 1 - 2c) + \varepsilon})$ at $B = (c + \varepsilon)\ln N$, breaking the $N^{1/2}$ barrier at $c = 1/4$ and breaking **every** polynomial lower bound at $c = 1/2$ (**Obstruction 1B**).
* **New Substantive Lower Bounds (Theorems 1–4):** Navigating precisely around these sharp barriers, we derive four new results at $m = \Theta(\log N)$ with unbounded spread and/or arbitrary depth, none of which reduce to few exact levels or fixed-rank embeddings:
  * **Theorem 1 (Transverse Perturbation + Unbounded Longitudinal Spread):** $s(q, z) = c(q) + u(q) k_\parallel(z) + q_\perp \cdot k_\perp(z)$ with unbounded real $k_\parallel(z)$ and $m$-dimensional transverse spread $B_\perp = o(\log N)$ yields $W \ge N^{1/2 - o(1)}$ at $D = 2$ with **zero margin** (via factored Taylor basis + shifted-anchor curvature) and $W \ge N^{1 - o(1)}$ at **arbitrary depth $D$** under polynomial margin or dithered grid.
  * **Theorem 2 ($\ell$ Moving Score Clusters + Unbounded Inter-Cluster Spread — Tight vs. Obstruction 1A):** If each row's scores fall into $\ell = O(1)$ moving intervals of half-width $\delta = o(\log N)$ with completely unbounded inter-cluster gaps $G_c(q)$ (permitting $N$ distinct exact scores per row), a **Beta-polynomial cluster isolator** $I_t(u)$ (and hierarchical scale-separation tree for $\ell \ge 2$) cancels $G_c(q)$ algebraically and yields $W \ge N^{1/2 - o(1)}$ at $D = 2$ with **zero margin**, and $W \ge N^{1 - o(1)}$ at **arbitrary depth $D$** under polynomial margin or dithered grid. Obstruction 1A ($\ell = 2, \delta = \Theta(\log N)$) proves the threshold $\delta = o(\log N)$ is tight.
  * **Theorem 3 (Dimension-Free, Depth-Uniform Bochner Signed-Importance Bound up to $B_2 = c\ln N$, $c < 1/2$):** Centroid-centering ($\tilde Z(q) \ge N$ by Jensen) plus Hubbard–Stratonovich / Bochner trigonometric signed-importance features yields an $m$-independent, depth-uniform bound $C + \sum_\lambda (m_\lambda + e^{2 B_{2,\lambda}}/\gamma_\lambda^2)\operatorname{polylog}(N) \ge \Omega(N)$ for both `outputGrid` and `fixed`—breaking past `curvature.md`'s $B = o(\log N)$ ceiling up to $c < 1/2$ and matching Obstruction 1B's $N^{1-2c}$ exponent.
  * **Theorem 4 (Dimension-Free Multivariate Cyclotomic Prime-Residue Kernel):** Extends `residue_span.md` Section 1 to $k_i \in \{0, \dots, U\}^m$ for **arbitrary** $m$, proving $\dim \ker A_m \le O_a(s^2 \ell^8 / M_0^2)$ independent of $m$ (and $\dim \ker A_m = 0$ for $U = O(1)$ at $M_0 = O_a(U \log N)$), alongside an explicit audit of the unisolvent-query obstruction to direct multi-D `window.md` lifting.

---

## Summary Phase Diagram at $m = \Theta(\log N)$

| Regime at $m = \Theta(\log N)$ | Spread $B$ | Depth $D$ | Margin / Rounding | Result | Source |
|---|---|---|---|---|---|
| General $q \cdot k$ | $B = o(\log N)$ | $D = 2$ | Zero margin, `outputGrid` | $W \ge N^{1/2-o(1)}$ | `curvature.md` |
| General $q \cdot k$, $\|q\|_2 \|k - \bar k\|_2 \le B_2$ | $B_2 = c\ln N$ ($c < 1/2$) | **Arbitrary $D$** | Margin $\gamma$, `outputGrid` & `fixed` | $r_{\mathrm{tot}} \ge \widetilde\Omega(N^{1-2c}\gamma^2)$ | **Theorem 3** |
| General $q \cdot k$ (randomized, $p = O(\log N)$) | $B = (c+\varepsilon)\ln N$, $c \in (0, 1/2]$ | $D = 2$ | `outputGrid` & `fixed` | **Solved** in $H = \widetilde O(N^{\max(0,1-2c)+\varepsilon})$ | **Obstruction 1B** |
| General $q \cdot k$ (deterministic, $O(\log N)$ score lattice, 2 clusters $\delta = \Theta(\log N)$) | $B = (1+O(\varepsilon))\ln N$ | $D = 2$ | Margin $1/4$, `outputGrid` & `fixed` | **Solved** in $H = 1, r = 1$ | **Obstruction 1A** |
| 1D unbounded backbone + $m$-D transverse $B_\perp = o(\log N)$ | **Unbounded** | $D = 2$ (zero margin) / **Arbitrary $D$** (poly margin or dither) | `outputGrid` | $W \ge N^{1/2-o(1)}$ / $N^{1-o(1)}$ | **Theorem 1** |
| $\ell = O(1)$ moving clusters, width $\delta = o(\log N)$ | **Unbounded** | $D = 2$ (zero margin) / **Arbitrary $D$** (poly margin or dither) | `outputGrid` | $W \ge N^{1/2-o(1)}$ / $N^{1-o(1)}$ | **Theorem 2** |

---

## Part I — Honest Obstructions and Sharp Barriers

### Obstruction 1A: Deterministic Spread, Score-Lattice, and Cluster-Width Barrier at $B = (1+O(\varepsilon))\ln N$

**Proposition 1A.** *Fix any $\varepsilon \in (0, 1/4)$. For all sufficiently large $N$, there is a deterministic two-layer `PosFree.Model` with $H = 1$ head per layer ($r = 1$ scalar read in layer 1), query–key dimension $m_0 = \lceil 4\varepsilon^{-2} \ln N \rceil = \Theta(\log N)$ (taken even), key coordinates in $\{-1, 0, +1\}$, query coordinates in $\{-\alpha/m_0, 0, +\alpha/m_0\}$, binary values in $\{0, 1\}$, worst-case symbol-domain score spread $B \le \frac{1+\varepsilon}{1-\varepsilon}(\ln N + 2) = (1 + O(\varepsilon))\ln N$, constant margin $\ge 1/3$ from $\theta = 1/2$, and $O(1)$ output precision ($S = 16$) under **both** `outputGrid` and `fixed`, that solves Set Disjointness-encoded Match3 modulo $N^4$ on $n = \lfloor N/4 \rfloor$ bits (both distinct and repeated encodings).*

**Proof.** Choose $n$ codewords $c(0), \dots, c(n-1) \in \{-1, +1\}^{m_0}$ with pairwise coherence $|\langle c(i), c(j) \rangle| \le \varepsilon m_0$ for all $i \ne j$. By Hoeffding's inequality and a union bound over $\binom{n}{2} < N^2/2$ pairs, a random choice fails with probability at most $N^2 e^{-\varepsilon^2 m_0 / 2} < 1$ when $m_0 \ge 4\varepsilon^{-2} \ln N$. Fix one such codebook deterministically and set $\alpha = \frac{\ln N + c_0}{1 - \varepsilon}$ with $c_0 = 2$.

In Layer 1 (using the standard tag encoding of `curvature.md` / `uniform_grid.md`):
* Every Bob slot $j \in \{0, \dots, n-1\}$ (both $Y_j = 1$ and $Y_j = 0$ tags) maps to key $k(j) = c(j) \in \{-1, +1\}^{m_0}$ and value $v(j) = Y_j \in \{0, 1\}$.
* All remaining rows (Alice, target, padding) map to $k = 0 \in \mathbb{R}^{m_0}$ and $v = 0$.
* Every Alice $X_i = 1$ row maps to query $q(i) = \frac{\alpha}{m_0} c(i)$; all other rows map to $q = 0$.

For any Alice $X_i = 1$ row, Bob's slot $j = i$ is always present with score $\alpha$ and value $Y_i$; every Bob slot $j \ne i$ has score in $[-\varepsilon\alpha, \varepsilon\alpha]$; every non-Bob row has score $0$ and value $0$. Thus:
* If $Y_i = 1$: the exact softmax mean is at least $\frac{e^\alpha}{e^\alpha + N e^{\varepsilon\alpha}} = \frac{1}{1 + e^{-c_0}} > 0.88$.
* If $Y_i = 0$: the exact softmax mean is at most $\frac{n e^{\varepsilon\alpha}}{e^\alpha + n e^{\varepsilon\alpha}} < e^{-c_0} < 0.14$.

Even with internal rounding `fixed` at $S = 16$ (shifting exponents by $\max s$, or scaling by $e^{-\alpha}$), $E_i = 1$ and every $E_j$ for $j \ne i$ satisfies $E_j \le e^{-(1-\varepsilon)\alpha} = e^{-c_0}/N$, so rounding preserves the gap $[0, 0.15]$ vs. $[0.85, 1.0]$. Layer 2 computes a uniform average ($q^{(2)} = k^{(2)} = 0$, spread $0$) of $\mathbf{1}[X_i = 1 \wedge \text{out}_1(i) \ge 1/2]$, which is positive at the target iff $\exists i: X_i = Y_i = 1$.

**Three structural consequences of Proposition 1A:**
1. **Score-lattice obstruction:** Because $m_0$ is even and $c(i) \in \{-1, +1\}^{m_0}$, every exact score $q(i) \cdot k(z)$ belongs to the uniform 1D integer lattice $\frac{2\alpha}{m_0} \mathbb{Z} \cap [-\varepsilon\alpha, \alpha]$, which has at most $\frac{1+\varepsilon}{2} m_0 + 1 = O(\log N)$ levels. Hence restricting **scores** (as opposed to 1D keys as in `uniform_grid.md`) to a small integer lattice of $O(\log N)$ points gives **no** lower bound at $m = \Theta(\log N)$.
2. **Tightness of $\ell = 2$ moving clusters (Theorem 2):** In every Alice $X_i = 1$ row, all scores fall into **two** moving clusters: $C_2(i) = \{\alpha\}$ (width $0$) and $C_1(i) \subseteq [-\varepsilon\alpha, \varepsilon\alpha]$ (half-width $\delta = \varepsilon\alpha = \Theta(\log N)$). Thus Theorem 2's intra-cluster width condition $\delta = o(\log N)$ is sharp.
3. **Obstruction to two-party layer simulation:** No $o(N)$-bit two-party simulation of a single attention layer can exist once $m = O(\varepsilon^{-2} \log N)$ and $B \ge (1 + O(\varepsilon))\ln N$. $\square$

---

### Obstruction 1B: Randomized JL-Averaging Sub-Threshold Barrier at $B = c\ln N$ ($c \in (0, 1/2]$)

**Proposition 1B.** *Fix $c \in (0, 1/2]$ and $\varepsilon \in (0, 1/4)$. For sufficiently large $N$, there is a two-layer public-coin `PosFree.Model` with $p = O(\log N)$ bits ($S = N^3$), query–key dimension $m = O(\varepsilon^{-2}\ln N)$, worst-case symbol-domain spread $B \le (c + \varepsilon)\ln N$, and*
$$H = \left\lceil 100 \ln(2N) \cdot N^{\max(0,\, 1 - 2c) + \varepsilon} \right\rceil$$
*Layer-1 heads (total scalar reads $r = 2H + 1$) plus one uniform Layer-2 head, that solves distinct-input Set Disjointness-encoded Match3 modulo $N^4$ with worst-input error $O(1/N)$.*

**Proof.** Take $\delta = \varepsilon / (4c)$, $C = \lceil \max(8/\delta^2,\, 4c^2/\varepsilon) \rceil$, $m = \lceil C \ln N \rceil$, and $\alpha = c \ln N$. Using public coins independent of $(X, Y)$, draw $H$ independent random codebooks $c^{(h)}(0), \dots, c^{(h)}(n-1) \in \{-1, +1\}^m$. By Hoeffding and a union bound over $H n^2 \le N^3$ triples, the event
$$\mathcal{E} := \left\{\max_{1 \le h \le H,\, i \ne j} \left|\frac{\alpha}{m} \langle c^{(h)}(i), c^{(h)}(j) \rangle\right| \le \delta \alpha\right\}$$
holds with probability $\ge 1 - 2 H n^2 e^{-\delta^2 m / 2} \ge 1 - 2/N$. Resampling public coins on $\mathcal{E}^c$ (independent of the input) enforces worst-case domain spread $B \le (1 + \delta)\alpha \le (c + \varepsilon)\ln N$ deterministically on every tape.

In each head $h \in \{1, \dots, H\}$ (with two value coordinates):
* Bob slot $j$ has $k^{(h)}(j) = c^{(h)}(j)$, $v^{(1)}(j) = 2 Y_j - 1 \in \{-1, +1\}$, $v^{(2)}(j) = 0$.
* The single public target row $t$ has $k^{(h)}(t) = 0$, $v^{(1)}(t) = 0$, $v^{(2)}(t) = 1$.
* All other rows have $k^{(h)} = 0$, $v^{(1)} = v^{(2)} = 0$.
* Alice $X_i = 1$ row has $q^{(h)}(i) = \frac{\alpha}{m} c^{(h)}(i)$.

One extra uniform head ($q = k = 0$) reads $f_0 = \frac{1}{N} \sum_{j=0}^{n-1} v^{(1)}(j) = V/N$. Let $X_{ij}^{(h)} = \frac{\alpha}{m}\langle c^{(h)}(i), c^{(h)}(j) \rangle$ and $\mu = \mathbb{E}[e^{X_{ij}^{(h)}}] = (\cosh(\alpha/m))^m \le N^{c^2/(2C)}$. At resolution $S = N^3$, since $Z_i^{(h)} = \sum_j e^{X_{ij}^{(h)}} + (N - n) = \Theta(N \mu)$, row $i$ locally computes $f_{h,1}(i)/f_{h,2}(i) - \mu N f_0 = S_i^{(h)} \pm O(N^{-1})$ and averages:
$$\bar S_i = \frac{1}{H}\sum_{h=1}^H S_i^{(h)} = v_i (e^{\alpha} - \mu) + \frac{1}{H} \sum_{h=1}^H \sum_{j \ne i} v_j \bigl(e^{X_{ij}^{(h)}} - \mu\bigr) \pm O(N^{-1}).$$
Conditioned on $(c^{(1)}(i), \dots, c^{(H)}(i))$, the $H(n-1)$ variables $Z_{h,j} = v_j(e^{X_{ij}^{(h)}} - \mu)$ are mutually independent with mean $0$ and variance
$$\sigma^2 = \bigl(\cosh(2\alpha/m)\bigr)^m - \bigl(\cosh(\alpha/m)\bigr)^{2m} \le e^{2\alpha^2/m} - 1 \le N^{2c^2/C} \le N^{\varepsilon/2}.$$
Defining the truncated variables $\widetilde Z_{h,j} = Z_{h,j} \mathbf{1}[|X_{ij}^{(h)}| \le \delta\alpha]$, we have $|\widetilde Z_{h,j}| \le N^{\delta c} = N^{\varepsilon/4}$, $|\mathbb{E}[\widetilde Z_{h,j}]| \le 2 N^{-3}$, and $\operatorname{Var}(\widetilde Z_{h,j}) \le N^{\varepsilon/2}$. By Bernstein's inequality at $t = \frac{1}{3} H N^c$,
$$\Pr\left[\left|\sum_{h, j \ne i} (\widetilde Z_{h,j} - \mathbb{E}[\widetilde Z_{h,j}])\right| \ge t\right] \le 2 \exp\!\left(-\frac{t^2/2}{H N^{1 + \varepsilon/2} + \frac{1}{3} N^{\varepsilon/4} t}\right) \le 2 N^{-5}$$
for our choice of $H$. A union bound over $n$ rows and $\mathcal{E}^c$ recovers $Y_i$ for every row $i$ simultaneously with probability $1 - O(1/N)$. $\square$

**Consequences:**
* For $c > 1/4$, $H = o(\sqrt{N})$, **falsifying** any extension of `curvature.md`'s $W \ge N^{1/2-o(1)}$ bound to $B = 0.26 \ln N$ at $m = \Theta(\log N)$.
* For $c = 1/2 + \varepsilon$, **$H = O(1)$** (even $H = 2$ at $N = 1024$ in our checks!) solves Disjointness.
* At $B = o(\log N)$, $e^{2B} = N^{o(1)}$ and $\sigma^2 \approx B^2 / m$, so the same signal-to-noise ratio requires $H m = \widetilde\Omega(N)$—consistent with `curvature.md`.

---

### Obstruction 2: Fixed-Dimension Polynomial-Spread Lookup ($m \ge 2$)

For any fixed $m \ge 2$, map $\{0, \dots, n-1\}$ injectively into $\{0, \dots, L-1\}^{m-1}$ with $L = \lceil n^{1/(m-1)} \rceil$. Assign every Bob slot $j$ the key $k(j) = (p(j), -\frac{1}{2}\|p(j)\|_2^2) \in \mathbb{R}^m$ and value $v(j) = Y_j$; assign non-Bob rows $(-1, 0, \dots, 0, -\frac{1}{2})$ and value $0$; assign Alice $X_i = 1$ the query $q(i) = \alpha (p(i), 1) \in \mathbb{R}^m$ with $\alpha = 2 \ln N + 6$. Then $q(i) \cdot k(j) - \frac{\alpha}{2}\|p(i)\|_2^2 = -\frac{\alpha}{2}\|p(i) - p(j)\|_2^2$, which is $0$ for $j = i$ and $\le -\ln N - 3$ for all other $N - 1$ rows. Hence $D = 2, H = 1, r = 1$ solves Disjointness at spread
$$B = \frac{\alpha}{2}\bigl(L^2 + (m - 2)(L - 1)^2\bigr) = O\bigl(m N^{2/(m-1)} \log N\bigr).$$
This gives the exact spread barrier explaining why `vector_depth.md` must restrict $B$ even at $m = 2$.

---

### Obstruction 3: Honest Audit of Three Natural Proof Strategies

1. **(3a) Single-row Mahler transcendence measures never beat `score_levels.md`.** If all scores in row $r$ lie on a rational grid $\delta \cdot \{0, \dots, U_S\}$ ($\delta = a_0/b_0$), then $F(q_r) = P_r(e^\delta)$ for $P_r \in \mathbb{Z}[X]$ of degree $\le U_S$ and height $H = N^{O(1)}$. By Mahler's measure, nonzero $P_r(e^\delta)$ satisfies $\ln|P_r(e^\delta)| \ge -C U_S(\ln H + U_S \ln U_S + \ln(a_0+b_0))$. To match this tolerance by Taylor approximation $B^d / d! \le |P_r(e^\delta)|$ requires degree $d = \Omega(U_S \ln H) \ge U_S$, yielding $\binom{m+d}{d} \ge \binom{m+U_S}{U_S}$—strictly worse than `score_levels.md`'s exact polynomial indicator of degree $U_S - 1$ (which requires neither rationality nor spread bounds).
2. **(3b) Two obstructions to lifting `window.md` directly to $m \ge 2$.**
   * *Hyperplane collapse breaks Cauchy–Schwarz block uniqueness:* Even at $m = 2, B = O(1)$, keys $k_i = (i, 0)$, $k'_i = (i, 1)$ ($i = 1, \dots, N$) with queries $q_r = (r/N, 0)$ admit an $N$-dimensional space of differences ($d(k_i) = -d(k'_i)$) vanishing identically on all $N$ queries while remaining arbitrary off $q_2 = 0$.
   * *Affine shifts break integrality:* Along an affine line $q(t) = q_0 + t u$ with $q_0 \cdot k_i \ne 0$, $F(q_0 + t u) = \sum_i (c_i e^{q_0 \cdot k_i}) e^{t(u \cdot k_i)}$ has transcendental coefficients $c_i e^{q_0 \cdot k_i}$, invalidating the integer-rounding step ($\sum d_i j_i^l = o(1) \implies 0$) in `window.md` Section 2.
3. **(3c) Non-concentration blocks direct iteration of `curvature.md` to depth $D \ge 3$.** Iterating `curvature.md` via table union bounds (`vector_depth.md` Section 5) would require the event "many unresolved queries / high unresolved rank" to have probability $\le 2^{-s_1}$ over the count cube $\{0, \dots, b\}^S$. This fails: take $S = 2n$ slots with $k_i = i$, $v_1 = \dots = v_n = 1$, $v_{n+1} = \dots = v_{2n} = 0$, cut $\theta = 1/2$, and $n$ distinct queries $q_j = \varepsilon_0 j$ with $\varepsilon_0 n S \ll \lambda$. Whenever $\sum_{i \le n}(1+c_i) = \sum_{i > n}(1+c_i)$—which occurs with probability $\Theta(1/(b\sqrt{S})) = \Omega(N^{-3/2})$—**all $n$ queries** satisfy $|f(q_j) - 1/2| \le \lambda$ simultaneously, while the exact matrix $M_{j,i} = e^{q_j k_i}(v_i - 1/2)$ is generalized Vandermonde of **full rank $n$**.

---

## Part II — New Substantive Lower Bounds at $m = \Theta(\log N)$

### Theorem 1: High-Dimensional Transverse Perturbation with Unbounded Longitudinal Spread

**Model.** Use the two-layer position-free model of `curvature.md` (exact softmax with external grid mesh $\epsilon$, range $N^a \epsilon$, distinct sender values separated by $\ge N^{-a}\epsilon$, one-target last-layer cost $C$). Suppose each first-layer scalar read partitions candidate receivers into at most $J$ known families with scores
$$s(q, z) = c(q) + u(q)\, k_\parallel(z) + q_\perp \cdot k_\perp(z), \qquad u(q) \ge 0,\quad q_\perp, k_\perp(z) \in \mathbb{R}^m,$$
where $u(q) > 0$ lies in at most $L$ prescribed dyadic intervals $[U, 2U)$ per family, $k_\parallel(z) \in \mathbb{R}$ is **unbounded** (no grid, no spacing, no spread bound), and $|q_\perp \cdot (k_\perp(z) - k_\perp(z'))| \le B_\perp$ on the symbol domain.

**Theorem 1.** *Choose even integers $d_1, d_\perp \ge 2$ and integer $d_\parallel \ge 2$ such that*
$$e^{5(1+3B_\perp)} \frac{(1+3B_\perp)^{d_1 - 1}}{d_1!} \le N^{-2a-8}, \qquad e^{B_\perp} \frac{B_\perp^{d_\perp}}{d_\perp!} \le \frac{1}{3}\xi, \qquad \frac{\bigl(2(B_\perp + \ln(1/\xi))\bigr)^{d_\parallel}}{d_\parallel!} \le \frac{1}{3} e^{-B_\perp} \xi,$$
*where $\xi = e^{-5 B_\perp} N^{-4a-12}$. Set*
$$R := \binom{m + 1 + d_1}{d_1} + (L + 1) d_\parallel \binom{m + d_\perp}{d_\perp}.$$
*Then (with **zero margin** at $D = 2$):*
$$r\bigl(C + r J R\bigr) \ge N^{1 - o(1)}.$$
*In particular, at **$m = O(\log N)$**, $B_\perp = o(\log N)$, $J = N^{o(1)}$, $L = O(\log N)$, and **completely unbounded** total score spread, $R = N^{o(1)}$ and $W \ge N^{1/2 - o(1)}$.*

*Moreover, for **arbitrary depth $D$** (distinct inputs, public-candidate induction as in `residue_span.md` Section 2), if every prefix read satisfies the same decomposition and either has rounding margin $\gamma \ge N^{-C_0}\epsilon$ or uses a freshly dithered grid offset $a_0 \sim \mathrm{Unif}[0, \epsilon)$ (with $\xi$ lowered to $e^{-5B_\perp} N^{-4a-C_0-12}$), then*
$$C + (\log(2N))^{O_a(1)} \sum_{a=1}^{D-1} r_a J_a R_a \ge \Omega(N),$$
*yielding $W \ge N^{1 - o(1)}$ at $m = O(\log N)$, $B_\perp = o(\log N)$, arbitrary depth $D$, and unbounded spread.*

**Proof.** Fix a family and read. As in `curvature.md`, Alice and Bob exchange labels of an actual sender $z_0$ maximizing $k_\parallel(z)$ (with $k_0 = k_\parallel(z_0)$, $v_0 = v(z_0)$), a sender $z_{\min}$ minimizing $k_\parallel(z)$, and a sender $z_1$ maximizing $k_\parallel(z)$ among $v(z) \ne v_0$, in $O(r J \log(2N))$ bits.

*Case 1:* $u(q)(k_0 - k_\parallel(z_{\min})) < 1 + B_\perp$. Then for every actual sender $z$, $s(q, z) - s(q, z_0) \in [-1 - 2 B_\perp, B_\perp]$, so total actual spread is at most $1 + 3 B_\perp$. Apply the bounded-spread protocol of `curvature.md` directly in dimension $m + 1$ with keys $(k_\parallel(z) - k_0, k_\perp(z) - k_\perp(z_0))$ and degree $d_1$, costing $\binom{m+1+d_1}{d_1}$ statistics. (Expanding jointly preserves the exact factor $\rho$ in $|x_z| \le e^{1+3B_\perp}\rho$ even when longitudinal and transverse terms cancel.)

*Case 2:* $u(q)(k_0 - k_\parallel(z_{\min})) \ge 1 + B_\perp$. Then $s(q, z_0) - s(q, z_{\min}) \ge 1$, so the normalized weights $\tilde w_i = w_i / W_{\max}$ (where $w_i = e^{s(q, z_i) - s(q, z_0)} \in (0, e^{B_\perp}]$ and $W_{\max} = \max_i w_i \in [1, e^{B_\perp}]$) satisfy $\rho := 1 - \min_i \tilde w_i \ge 1 - e^{-1} > 1/2$. Set $E := e^{s(q, z_1) - s(q, z_0)}$ (public for each candidate $q$) and $G := \max_i \tilde w_i |v_i - v_0|$. Since $\tilde w(z_1) = E / W_{\max} \ge E e^{-B_\perp}$ and $w_i \le E e^{B_\perp}$ for all $v_i \ne v_0$,
$$E e^{-B_\perp} N^{-a} \epsilon \le G \le E e^{B_\perp} N^a \epsilon \implies E N^a \epsilon \le e^{2 B_\perp} N^{2a} G.$$
Rewrite the exact signed numerator relative to $z_0$:
$$N(q, \theta) = (v_0 - \theta) \sum_i e^{-u(q)(k_0 - k_\parallel(z_i))} e^{q_\perp \cdot (k_\perp(z_i) - k_\perp(z_0))} + E \sum_{i:\, v_i \ne v_0} e^{-u(q)(k_1 - k_\parallel(z_i))} e^{q_\perp \cdot (k_\perp(z_i) - k_\perp(z_1))} (v_i - v_0).$$
For each dyadic interval $[U, 2U)$:
1. Discard terms with $k_\alpha - k_\parallel(z_i) > (B_\perp + \ln(1/\xi))/U$ ($\alpha \in \{0, 1\}$); each discarded exponential is at most $\xi$.
2. On surviving terms, $x = u(q)(k_\alpha - k_\parallel(z_i)) \in [0, 2(B_\perp + \ln(1/\xi))]$ and $|y| = |q_\perp \cdot (k_\perp(z_i) - k_\perp(z_\alpha))| \le B_\perp$. **Factor the exponential** by multiplying the 1D degree-$d_\parallel$ Taylor polynomial $P_\parallel(x)$ for $e^{-x}$ with the $m$-dimensional degree-$d_\perp$ Taylor polynomial $P_\perp(y)$ for $e^y$. Then
$$|P_\parallel(x) P_\perp(y) - e^{-x} e^y| \le |P_\parallel(x) - e^{-x}| e^{B_\perp} + |P_\perp(y) - e^y| + |P_\parallel - e^{-x}||P_\perp - e^y| \le \xi.$$
The tensor-product monomial basis $\{(k_\alpha - k_\parallel(z))^j (k_\perp(z) - k_\perp(z_\alpha))^\beta : j < d_\parallel, |\beta| \le d_\perp\}$ has dimension only $d_\parallel \binom{m + d_\perp}{d_\perp}$ (crucially avoiding $\binom{m + d_\parallel}{d_\parallel}$!).

Bracketing $N(q, \theta)$ by radius $N\xi(|v_0 - \theta| + E N^a\epsilon)$ and using $Z = \sum_i w_i \ge 1$, $|f - v_0| \le NG$, any unresolved cut satisfies
$$|f - \theta| \le 2 N \xi \bigl(|f - \theta| + N G + e^{2 B_\perp} N^{2a} G\bigr) \le G e^{-3 B_\perp} N^{-2a - 6} =: \lambda.$$

*Shifted-anchor curvature.* Unlike `curvature.md`, here $\tilde w_0 = \tilde w(z_0) = 1/W_{\max}$ need not equal $1$, only $\tilde w_0 \in [e^{-B_\perp}, 1]$. Setting $g_i = \tilde w_i (v_i - f)$, the identity
$$\tilde w_i (v_i - v_0) = g_i - \frac{\tilde w_i}{\tilde w_0} g_0$$
gives $|\tilde w_i(v_i - v_0)| \le (1 + e^{B_\perp}) \max_j |g_j|$, hence $\max_j |g_j| \ge \frac{1}{2} G e^{-B_\perp}$. The 5-direction determinant-basis argument of `curvature.md` now produces at every count vector a direction $u'$ with $|u' \cdot \tilde w| \ge \rho/2 > 1/4$ and $|u' \cdot g| \ge \frac{1}{8} G e^{-B_\perp}$. Along any qualifying progression, first and second divided differences have magnitudes at least $\frac{G e^{-B_\perp}}{8 N^2}$ and $\frac{G e^{-B_\perp}}{32 N^3}$, both $\gg 4\lambda$. Moreover $\lambda / \epsilon \le e^{-3 B_\perp} N^{-a-6}$, keeping the $4 \times 4$ integer determinant perturbation $< 1$. Signed divisors, HKLM point location, and Razborov's disjointness bound yield $r(C + r J R) \ge N^{1-o(1)}$.

For arbitrary depth $D$ with margin $\gamma \ge N^{-C_0}\epsilon$ (or dithered offset $a_0 \sim \mathrm{Unif}[0, \epsilon)$, where the probability any of the $\le 2 N r D$ means falls within $\lambda$ of a cut is $o(1)$), zero comparisons remain unresolved, eliminating variable multiplicities and making communication additive across all $D - 1$ layers. $\square$

---

### Theorem 2: $\ell$ Moving Score Clusters with Unbounded Inter-Cluster Spread (Tight vs. Obstruction 1A)

**Model.** Same two-layer model as `curvature.md`, with rational/grid values and cuts obeying $|v_i - \theta| \ge N^{-a}\epsilon$ whenever $v_i \ne \theta$ (as in `vector_depth.md` / `interactive_depth.md`). Suppose for each first-layer read and each candidate receiver $q$, all scores $s(q, z) = q \cdot k(z)$ ($q, k(z) \in \mathbb{R}^m$) on the symbol domain lie in at most $\ell$ moving intervals
$$q \cdot k(z) \in \bigcup_{c=1}^{\ell} \bigl[s_c(q) - \delta,\ s_c(q) + \delta\bigr], \qquad s_1(q) < \dots < s_\ell(q),$$
where the centers $s_c(q)$ may move arbitrarily with $q$, intra-cluster scores may be all distinct (up to $N$ distinct exact scores per row!), and inter-cluster gaps $G_c(q) = s_{c+1}(q) - s_c(q)$ are **completely unbounded**.

**Theorem 2.** *For fixed $\ell = O(1)$, if $\delta = o(\log N)$, then there is a polynomial degree $D_{\mathrm{poly}} = O_{\ell, a}\!\left(\frac{\ln N}{\ln(\frac{\ln N}{1 + \delta})}\right) = o(\log N)$ such that with $R = \binom{m + D_{\mathrm{poly}}}{D_{\mathrm{poly}}}$:*
* *At $D = 2$ with **zero margin**: $r(C + r R) \ge N^{1 - o(1)}$. In particular, at $m = O(\log N)$ and $\delta = o(\log N)$ with unbounded inter-cluster spread, $W \ge N^{1/2 - o(1)}$.*
* *At **arbitrary depth $D$** with polynomial margin $\gamma \ge N^{-C_0}\epsilon$ or dithered grid offset: $C + (\log(2N))^{O_a(1)} \sum_{a=1}^{D-1} r_a R_a \ge \Omega(N)$, giving $W \ge N^{1 - o(1)}$.*

**Proof (Core mechanism for $\ell = 2$, followed by the hierarchical tree for $\ell \ge 2$).**

*Step 1: The Beta-Polynomial Cluster Isolator and Gap Cancellation.* For integer $t \ge 1$, define the degree-$(2t-1)$ polynomial
$$I_t(u) := \frac{\int_0^u x^{t-1}(1-x)^{t-1}\, dx}{\mathrm{B}(t, t)}, \qquad \mathrm{B}(t, t) = \frac{((t-1)!)^2}{(2t-1)!}.$$
For any $\eta \in (0, 1/8)$:
* If $|u| \le \eta$: $|I_t(u)| \le \frac{\eta^t (1+\eta)^{t-1}}{t\, \mathrm{B}(t, t)} \le \sqrt{t}\, (5\eta)^t$.
* If $|u - 1| \le \eta$: $|1 - I_t(u)| = |I_t(1 - u)| \le \sqrt{t}\, (5\eta)^t$.

Fix a query $q$ with two clusters $C_1(q) = [s_1 - \delta, s_1 + \delta]$ and $C_2(q) = [s_2 - \delta, s_2 + \delta]$, gap $G = s_2 - s_1$, and $B_0 := \sqrt{(1 + \delta)\ln N} = o(\log N)$. Set $u(q, k) := (q \cdot k - s_1)/G$ and $\eta := \delta / G$.

* *Case A ($G \le B_0$):* Total domain spread is $\le B_0 + 2\delta = o(\log N)$; handle directly by `curvature.md` with degree $d_A = O_a\bigl(\frac{\ln N}{\ln(\ln N / B_0)}\bigr) = o(\log N)$.
* *Case B ($G > B_0$):* Here $G / (5\delta) \ge \frac{1}{5} \sqrt{\frac{\ln N}{1+\delta}} \to \infty$. Let $\xi_0 := e^{-10\delta} N^{-(10a+40)}$, choose even $d_\delta = O_a\bigl(\frac{\ln N}{\ln(\ln N/(1+\delta))}\bigr)$ with $\frac{(5\delta)^{d_\delta}}{d_\delta!} \le \xi_0$, and choose $t = d_\delta + t_0$ with $\sqrt{t}(5\delta / B_0)^{t_0} \le \xi_0$, so $D_{\mathrm{poly}} = (2t - 1) + d_\delta = o(\log N)$.

Consider the product $I_t(u(q, k)) \cdot T_{d_\delta}(q \cdot k - s_2)$, where $T_{d_\delta}$ is the degree-$(d_\delta - 1)$ Taylor polynomial of $\exp$. On $C_2(q)$, it equals $e^{q \cdot k - s_2} \pm O(e^\delta \sqrt{t} \xi_0)$. **Crucially, on $C_1(q)$**, even though $|T_{d_\delta}(q \cdot k - s_2)|$ grows as $(G + \delta)^{d_\delta - 1} / (d_\delta - 1)!$, multiplying by $|I_t(u)| \le \sqrt{t}(5\delta / G)^t$ yields
$$\bigl|I_t(u(q, k)) \cdot T_{d_\delta}(q \cdot k - s_2)\bigr| \le \sqrt{t} \left(\frac{5\delta}{G}\right)^t \frac{(G + \delta)^{d_\delta}}{d_\delta!} \le \sqrt{t}\,\frac{(5\delta)^{d_\delta}}{d_\delta!} \left(\frac{5\delta}{G}\right)^{t - d_\delta} \le \sqrt{t}\,\xi_0.$$
Because $t \ge d_\delta$, **the unbounded gap $G$ cancels completely**—larger $G$ only *reduces* leakage! All resulting sums are linear in the query-independent $O(R)$ monomial statistics $\{\sum_j k_j^\alpha,\, \sum_j k_j^\alpha v_j,\, \sum_j k_j^\alpha v_j^2 : |\alpha| \le D_{\mathrm{poly}}\}$.

*Step 2: Occupancy, Sub-branches, and Quadratic Variance Tie-Detection.* Using point location on $\sum_j I_t(u(q, k_j))$ vs. $1/2$ (and similarly for $1 - I_t$), Alice and Bob determine exactly whether $C_1(q)$ or $C_2(q)$ is empty. If either is empty, all active keys lie in one cluster of spread $\le 2\delta$ and are handled directly. Otherwise both are nonempty, forcing $\rho = 1 - \min_j \tilde w_j > 1/2$.
* *Subcase B1 ($B_0 < G \le (4a + 15)\ln N + 2\delta$):* Every key in $C_1$ has $\tilde w_j \ge e^{-4\delta} N^{-(4a+15)}$, so any non-constant value list has $G_{\mathrm{sig}} = \max_j \tilde w_j |v_j - v_{\mathrm{top}}| \ge \frac{1}{2} e^{-4\delta} N^{-(5a+15)}\epsilon$. The combined polynomial $I_t(u) T_{d_\delta}(q\cdot k - s_2) + e^{-G}(1 - I_t(u)) T_{d_\delta}(q\cdot k - s_1)$ approximates $e^{q \cdot k - s_2}$ to error $O(e^\delta \sqrt{t}\xi_0)$ on all keys, giving $|f - \theta| \le G_{\mathrm{sig}} e^{-3\delta} N^{-2a-6}$ for unresolved cuts.
* *Subcase B2 ($G > (4a + 15)\ln N + 2\delta$, arbitrarily large):* For each cut $\theta$, test the **quadratic variance statistic**
  $$V(q, \theta) := \sum_j I_t(u(q, k_j)) (v_j - \theta)^2 = \sum_j I_t(u) v_j^2 - 2\theta \sum_j I_t(u) v_j + \theta^2 \sum_j I_t(u),$$
  which is **linear** in our $O(R)$ monomial statistics!
  * If $V(q, \theta) \ge \frac{1}{4} N^{-2a}\epsilon^2$, some actual key in $C_2(q)$ has $v_j \ne \theta$ ($|v_j - \theta| \ge N^{-a}\epsilon$). Either all keys in $C_2(q)$ share one $v_0 \ne \theta$ (so $|f - \theta| \ge \frac{1}{2}N^{-a}\epsilon$ is resolved immediately by $N_2(q, \theta) = \sum_j I_t(u) T_{d_\delta}(q\cdot k - s_2)(v_j - \theta)$), or $C_2(q)$ has $\ge 2$ distinct values (so $G_{\mathrm{sig}} \ge \frac{1}{2} e^{-2\delta} N^{-a}\epsilon$ and unresolved cuts again satisfy $|f - \theta| \le G_{\mathrm{sig}} e^{-3\delta} N^{-2a-6}$).
  * If $V(q, \theta) < \frac{1}{4} N^{-2a}\epsilon^2$, then **every** actual key in $C_2(q)$ satisfies $v_j = \theta$ **identically**! Consequently, the exact signed numerator simplifies to $N(q, \theta) = e^{-G} S_1(q, \theta)$ with $S_1(q, \theta) = \sum_{j \in C_1(q)} e^{q\cdot k_j - s_1}(v_j - \theta)$. Evaluate the rescaled lower-cluster approximation
    $$N_1(q, \theta) := \sum_j \bigl(1 - I_t(u(q, k_j))\bigr) T_{d_\delta}(q \cdot k_j - s_1) (v_j - \theta).$$
    Because $v_j - \theta = 0$ on **all** of $C_2(q)$, there is **exact zero leakage** from $C_2(q)$ into $N_1(q, \theta)$! Testing $V_1(q, \theta) = \sum_j (1 - I_t(u))(v_j - \theta)^2 < \frac{1}{4} N^{-2a}\epsilon^2$ detects an exact tie $f(q) = \theta$; otherwise some key in $C_1(q)$ has $v_j \ne \theta$, so $G_{\mathrm{sig}} \ge e^{-G - 2\delta} N^{-a}\epsilon$, and any unresolved $N_1(q, \theta)$ satisfies $|f - \theta| = e^{-G}|S_1|/Z \le G_{\mathrm{sig}} e^{-3\delta} N^{-2a-6}$.

In all cases, picking $z_0 \in C_2(q)$ with maximum score gives $\tilde w(z_0) = 1$ and $\rho > 1/2$, so `curvature.md`'s 5-direction curvature and signed-divisor bound yield $r(C + r R) \ge N^{1-o(1)}$ at $D = 2$, and the margin/dithered version is additive over arbitrary depth $D$.

*Step 3: General $\ell \ge 2$ via Hierarchical Scale-Separation Tree.* First merge adjacent clusters whenever their gap is $\le \Gamma \cdot (\text{max current diameter})$ with $\Gamma = \bigl(\frac{\ln N}{1 + \delta}\bigr)^{1/(4\ell^2)}$, producing $\ell' \le \ell$ intervals of diameter $\widetilde\delta = o(\ln N)$ and all gaps $> \Gamma \widetilde\delta$. Naive Lagrange interpolation $L_c(s) = \prod_{a \ne c} \frac{s - \mu_a}{\mu_c - \mu_a}$ can blow up by $(G_{\mathrm{far}}/g_{\mathrm{near}})$ on multiscale configurations (e.g., centers $(0, 10, 20, 10^{10})$). Instead, sort the $\ell' - 1$ consecutive gaps $g_{(1)} \le \dots \le g_{(\ell'-1)}$:
* If every ratio $g_{(r+1)}/g_{(r)} \le \Gamma_1 := \Gamma^{1/(2\ell^2)}$, all intervals lie within a single scale ratio $\Gamma_1^{\ell'}$, so $|L_c(s)| \le (\ell' \Gamma_1^{\ell'})^{\ell'-1}/\Gamma \le \Gamma^{-1/2}$ on every $I_b$ ($b \ne c$) and $L_c(s) = 1 \pm \Gamma^{-1/2}$ on $I_c$; set $\Psi_c(s) := I_t(L_c(s))$.
* Otherwise split at the largest ratio $g_{(r+1)}/g_{(r)} > \Gamma_1$: every component on each side has diameter $\le \ell' g_{(r)}$ while all inter-component distances exceed $g_{(r+1)} > \Gamma_1 g_{(r)}$. Construct outer component isolators $\Phi_{\mathrm{comp}}$ with Beta exponent $t_{\mathrm{out}} \ge D_{\mathrm{in}} + t_0$ and multiply by the recursively constructed inner isolators $\Psi_{\mathrm{in}}$ of degree $D_{\mathrm{in}}$; the factor $g_{(r+1)}^{D_{\mathrm{in}} - t_{\mathrm{out}}}$ cancels the outer gap uniformly. Total degree stays $O_{\ell, a}\bigl(\frac{\ln N}{\ln(\ln N/(1+\delta))}\bigr) = o(\log N)$. Applying the same top-down variance peel $V_c(q, \theta) = \sum_j \Psi_c(q\cdot k_j)(v_j - \theta)^2$ locates the highest cluster with $v_j \not\equiv \theta$ and completes the proof. $\square$

---

### Theorem 3: Dimension-Free, Depth-Uniform Bochner Signed-Importance Bound up to $B_2 = c\ln N$ ($c < 1/2$)

**Theorem 3.** *Let $D \ge 2$ be arbitrary, and let each prefix read $\lambda$ have arbitrary query–key dimension $m_\lambda \ge 1$ (including $m_\lambda = \Theta(\log N)$ or $m_\lambda = \operatorname{poly}(N)$), distinct inputs, and centered Euclidean product bound*
$$B_{2,\lambda} := \left(\max_q \|q\|_2\right) \cdot \left(\max_i \|k_i - \bar k\|_2\right), \qquad \bar k := \frac{1}{N} \sum_{i=1}^N k_i.$$
*Suppose every actual mean $f_\lambda(q)$ has relative margin at least $\gamma_\lambda \Delta_\lambda$ from its rounding cuts (where $\Delta_\lambda = \max v - \min v$). Then under `outputGrid`—and under `fixed` whenever internal precision $S \gg N \Delta_\lambda / \gamma_\lambda$—solving Match3 modulo $N^4$ with probability $\ge 2/3$ requires*
$$C + \sum_{\lambda} \left(m_\lambda + \frac{e^{2 B_{2,\lambda}}}{\gamma_\lambda^2}\right) \operatorname{polylog}(N/\gamma_\lambda) \ge \Omega(N).$$
*In particular, at $m = O(\log N)$, $B_2 = c\ln N$ ($c \in (0, 1/2)$), and constant (or polylogarithmic) margin $\gamma$, this gives $r_{\mathrm{tot}} \ge \widetilde\Omega(N^{1 - 2c})$ at **arbitrary depth $D$**—matching Obstruction 1B's exponent $1 - 2c$ and breaking past `curvature.md`'s $B = o(\log N)$ ceiling.*

**Proof.** Maintain public candidate states across layers (`residue_span.md` Section 2). At read $\lambda$:
1. *Centroid centering and Jensen lower bound:* Alice and Bob exchange rounded partial sums of $k_i$ to coordinate error $\frac{1}{100\sqrt{m_\lambda}\max\|q\|_2}$, costing $O(m_\lambda \log(N m_\lambda))$ bits, obtaining a public center $\hat k$ with $|q \cdot (\hat k - \bar k)| \le 0.01$. Shifting $\tilde k_i = k_i - \hat k$ leaves softmax invariant, and by Jensen's inequality
   $$\tilde Z(q) = \sum_{i=1}^N e^{q \cdot \tilde k_i} \ge N e^{q \cdot (\bar k - \hat k)} \ge 0.99 N.$$
2. *Bochner signed-importance features:* Balance norms by public scalar $\sigma = \sqrt{\max_i \|\tilde k_i\|_2 / \max_q \|q\|_2}$ so $\|\sigma q\|_2, \|\sigma^{-1}\tilde k_i\|_2 \le \sqrt{B_{2,\lambda}}$ and $\frac{1}{2}(\|\sigma q\|_2^2 + \|\sigma^{-1}\tilde k_i\|_2^2) \le B_{2,\lambda}$. By the Hubbard–Stratonovich / Bochner identity,
   $$e^{q \cdot \tilde k_i} = e^{\frac{1}{2}(\|\sigma q\|_2^2 + \|\sigma^{-1}\tilde k_i\|_2^2)} \, \mathbb{E}_{\omega \sim \mathcal{N}(0, I_{m_\lambda})}\bigl[\cos(\omega \cdot (\sigma q - \sigma^{-1}\tilde k_i))\bigr].$$
   Using public randomness, sample $R = \lceil 32 e^{2 B_{2,\lambda}} \gamma_\lambda^{-2} \ln(2000 Q) \rceil$ i.i.d. $\omega_t \sim \mathcal{N}(0, I_{m_\lambda})$, where $Q = \operatorname{poly}(N)$ bounds all candidate `(query, cut)` pairs. For a fixed pair $(q, \theta)$ with $c_i = v_i - \theta$ ($|c_i| \le \Delta_\lambda$), the $t$-th signed-importance estimator
   $$X_t(q, \theta) = e^{\frac{1}{2}\|\sigma q\|_2^2} \operatorname{Re}\!\left(e^{i \omega_t \cdot (\sigma q)} \sum_{i=1}^N c_i e^{\frac{1}{2}\|\sigma^{-1}\tilde k_i\|_2^2} e^{-i \omega_t \cdot (\sigma^{-1}\tilde k_i)}\right)$$
   is unbiased for $\sum_i c_i e^{q \cdot \tilde k_i}$ and bounded uniformly by $|X_t(q, \theta)| \le N \Delta_\lambda e^{B_{2,\lambda}}$.
3. *One-round communication (no HKLM needed):* For each $t \le R$, Alice and Bob exchange their four partial sums $\sum e^{\frac{1}{2}\|\sigma^{-1}\tilde k_i\|_2^2} \phi(\omega_t \cdot \sigma^{-1}\tilde k_i) \psi_i$ ($\phi \in \{\cos, \sin\}$, $\psi_i \in \{1, v_i\}$) rounded to additive error $\frac{\gamma_\lambda}{100} e^{-B_{2,\lambda}/2}$ (times $\Delta_\lambda$ for $v_i$). Each scalar needs $O(B_{2,\lambda} + \log(N/\gamma_\lambda))$ bits; total cost per read is $O\bigl((m_\lambda + R)\log(N m_\lambda/\gamma_\lambda)\bigr)$ bits. By Hoeffding's inequality,
   $$\Pr\left[\left|\frac{1}{R}\sum_{t=1}^R X_t(q, \theta) - \sum_{i=1}^N c_i e^{q \cdot \tilde k_i}\right| \ge \frac{1}{4}\gamma_\lambda N \Delta_\lambda\right] \le 2 \exp\!\left(-\frac{R \gamma_\lambda^2}{32 e^{2 B_{2,\lambda}}}\right) \le \frac{1}{1000 Q}.$$
   Since $|\sum_i c_i e^{q \cdot \tilde k_i}| = \tilde Z(q)|f_\lambda(q) - \theta| \ge 0.99 \gamma_\lambda N \Delta_\lambda$, every actual sign is recovered simultaneously across all layers with probability $\ge 1 - 1/500$. Disjointness lower bound completes the proof. (For unbounded longitudinal backbone + $m$-D transverse $B_{2,\perp} = c\ln N$, tensoring 1D degree-$O(\log(N/\gamma))$ Taylor with Bochner RFF gives the same bound at cost $O(\log(N/\gamma) \cdot R)$.) $\square$

---

### Theorem 4: Dimension-Free Multivariate Cyclotomic Prime-Residue Kernel

To test whether `residue_span.md` and `window.md` extend to high-dimensional integer key lattices $k_i \in \{0, \dots, U\}^m$, we prove that the **algebraic kernel step** extends with **zero dimension dependence**, pinpointing that the sole remaining bottleneck is analytic unisolvence.

**Theorem 4.** *Let $k_1, \dots, k_s \in \{0, \dots, U\}^m \subset \mathbb{Z}^m$ be $s \le 2N$ distinct keys in **any** dimension $m \ge 1$ ($U \le N^a$), and let $c \in \mathbb{Z}^s$ satisfy $\|c\|_1 \le N^A$. Suppose all multivariate moments of total degree $< M_0$ vanish:*
$$\sum_{i=1}^s c_i k_i^\alpha = 0 \qquad (\forall \alpha \in \mathbb{Z}_{\ge 0}^m,\ |\alpha| < M_0).$$
*Then for every prime $p \le M_0 / \ell^2$ (for large $N$, $\ell = \ln(2N)$) and every residue vector $r \in \mathbb{F}_p^m$,*
$$\sum_{i:\, k_i \equiv r \pmod p} c_i = 0.$$
*Consequently, the multivariate prime-residue incidence matrix $A_m$ satisfies*
$$\dim \ker A_m \le O_a\!\left(\frac{s^2 \ell^8}{M_0^2}\right) \qquad \text{(independent of } m\text{)},$$
*and whenever $U < p$ for some prime $p \le M_0/\ell^2$ (e.g., binary hypercube keys $k_i \in \{0, 1\}^m$ at $M_0 > \log_2 \|c\|_1$, using $p = 2$), $\dim \ker A_m = 0$, i.e., $c \equiv 0$.*

**Proof.** Form $P(X_1, \dots, X_m) = \sum_{i=1}^s c_i X^{k_i} \in \mathbb{Z}[X_1, \dots, X_m]$. Vanishing of all moments of total degree $< M_0$ implies $P$ vanishes to total order $\ge M_0$ at $(1, \dots, 1)$. For any integer weight vector $w \in \mathbb{Z}_{\ge 0}^m$, the univariate specialization $P_w(T) := P(T^{w_1}, \dots, T^{w_m}) = \sum_{i=1}^s c_i T^{w \cdot k_i} \in \mathbb{Z}[T]$ satisfies $(T - 1)^{M_0} \mid P_w(T)$ and $\|P_w\|_1 \le \|c\|_1 \le N^A$. For every prime $p \le M_0/\ell^2$, $p^{M_0} > \|P_w\|_1^{p-1}$ for large $N$, so the cyclotomic divisibility lemma (`uniform_grid.md` Section 1) forces $P_w(\zeta_p) = 0$ for every $w \in \mathbb{F}_p^m$. Since $P_w(\zeta_p) = \sum_{r \in \mathbb{F}_p^m} \bigl(\sum_{k_i \equiv r \pmod p} c_i\bigr) \zeta_p^{w \cdot r}$ is the discrete Fourier transform on $\mathbb{F}_p^m$ of the residue-class sums, Fourier inversion on $\mathbb{F}_p^m$ gives $\sum_{k_i \equiv r \pmod p} c_i = 0$ for every $r \in \mathbb{F}_p^m$.

In the Gram matrix $A_m^\top A_m$, every diagonal entry is $t = \pi(M_0/\ell^2) = \Omega(M_0/\ell^3)$. For $i \ne j$, $k_i \ne k_j$ differs in at least one coordinate $u \in [m]$ with $0 < |k_{i,u} - k_{j,u}| \le U \le N^a$; every prime $p$ with $k_i \equiv k_j \pmod p$ divides $|k_{i,u} - k_{j,u}|$, so $(A_m^\top A_m)_{ij} \le \log_2 U \le a \log_2 N$ **independently of $m$**. Hence $(\dim \ker A_m) t^2 \le \|A_m^\top A_m - t I\|_F^2 \le s(s-1)(a\log_2 N)^2$, proving the bound. For $U = 1$ ($k_i \in \{0, 1\}^m$) and $p = 2$, $2^{M_0} \mid P_w(-1)$ forces $P_w(-1) = 0$ for all $w \in \mathbb{F}_2^m$ whenever $M_0 > \log_2 \|c\|_1$, so Walsh–Hadamard inversion yields $c \equiv 0$; this is tight for the alternating subcube $P(X) = \prod_{j=1}^k (1 - X_j)$ ($M_0 = k = \log_2 \|P\|_1$). $\square$

*Honest obstruction to analytic lifting:* Triggering Theorem 4 from near-zeros of $F(q) = \sum c_i e^{q \cdot k_i}$ at arbitrary queries $q_1, \dots, q_p \in \mathbb{Q}^m$ requires a unisolvent query set of size $\ge \binom{m + M_0 - 1}{M_0 - 1}$, which already exceeds $2N$ at $m = \Theta(\log N), M_0 = \Theta(\log N)$—and fails completely when queries concentrate on a hyperplane (Obstruction 3b).

---

## Part III — Falsifiable Verification Suite

Two standalone, dependency-free Python verification scripts in `sprint/HighScore/` empirically stress-test every obstruction and theorem:

* [check_obstructions.py](check_obstructions.py):
  * **Test 1A (Obstruction 1A):** Tested $N \in \{64, 128, 256\}$ across 24 adversarial instances each; 100% exact accuracy under both `outputGrid` (gap `[0.000, 0.938]`) and `fixed` (`[0.000, 1.000]`) at $S = 16$, $H = 1, r = 1$, $m = 28 \ln N$, with all scores verified on a uniform even-parity lattice of $\le 28$ levels.
  * **Test 1B (Obstruction 1B):** Tested sub-threshold spreads $B/\ln N \approx 0.81$ ($c = 0.58, H = 2$ at $N = 512, 1024$) and $B/\ln N \approx 0.49$ ($c = 0.35, H = 16$ at $N = 1024$ and $H = 22$ at $N = 2048$, both $< \sqrt{N}$); 10/10 exact full-vector recovery with $\min(\text{Signal}/\max|\text{Noise}|) \in [3.08, 4.05]$.
  * **Test 2 (Obstruction 2):** Verified exact lookup for $m = 2, 3, 4$ at $N = 256$, matching $B \le \frac{\alpha}{2}(L^2 + (m-2)(L-1)^2)$ tightly.
  * **Test 3c (Obstruction 3c):** At $n = 10, S = 20, b = 4$, 100% of exact ties ($1822/30000$, empirical probability $0.0607$ vs. theory $0.0631 = \Omega(1/(b\sqrt{S}))$) leave all $n$ queries simultaneously unresolved despite generalized Vandermonde full rank.
* [check_theorems.py](check_theorems.py):
  * **Test T1 (Theorem 1):** Factored Taylor max error `9.60e-27` at total spread $10^9$, $m = 30, B_\perp = 1.5$; shifted-anchor curvature ratios $\ge 2.21$ and $\ge 19.73$ over 50 random trials.
  * **Test T2 (Theorem 2):** Beta-isolator leakage $|I_t(u) T_{d_\delta}(s - s_2)|$ decays monotonically as $G$ grows from $20$ (`2.02e-17`) to $10^{12}$ (`4.03e-113`); 4-cluster multiscale `(0, 10, 20, 1e10)` exposes naive Lagrange blowup (`1.00e+06`) vs. hierarchical tree (`9.08e-80`); Sub-branch 2 at $G = 1000$ detects $v \equiv \theta$ (`V_stat = 3.01e-68`) and recovers the exact sign of the $e^{-1000}$-suppressed lower cluster (`|N1 - S1| = 7.76e-22`).
  * **Test T3 (Theorem 3):** Fixed $R = 1200$ across $m \in \{10, 50, 200\}$ ($20\times$ dimension jump) at $B_2 = 0.25 \ln N$: Jensen bound $Z/N \ge 1.002$ and max normalized error stays `0.0029–0.0050` (dimension-free).
  * **Test T4 (Theorem 4):** Verified alternating-subcube tightness on $\{0, 1\}^m$ ($m = 4, 8, 12$) and dimension-free prime-residue Gram bound across $m = 2, 6, 12$ (`max_off_diag <= 3 <= log2(200)`, `dim ker A_m = 0`).

Reproduce both suites with:
```bash
python3 sprint/HighScore/check_obstructions.py
python3 sprint/HighScore/check_theorems.py
```
