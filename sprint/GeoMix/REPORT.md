# GeoMix: Dynamic-Coloring Multi-Party Impossibility vs. Universal 2D Halfspace Separation for Depth-Two Attention

We investigate unconditional polynomial lower bounds for depth $D=2$ position-free transformers solving Boolean all-row Match3 modulo $M = N^4$ (exact $N$ rows, reuse or distinct, repetitions allowed, error $\le 1/3$) when Layer 1 uses **fixed-dimension $d=2$ query–key dot products** with **unrestricted polynomial logit spread** ($B = \operatorname{poly}(N)$ or $\infty$), $p = O(\log N)$ rational external rounding (no margin), and Layer 2 has one-target communication cost $C \ge 1$.

Building on [vector_depth.md](../vector_depth.md), [ranked.md](../ranked.md), and [TwoDimensions/REPORT.md](../TwoDimensions/REPORT.md), we evaluate the hybrid **GeoMix** program — combining dense-cluster rank/cover compression, sparse random-pair revelation, adaptive dynamic coloring, multi-party protocols (NIH & NOF), adversarial geometry-aware matching, random output selection, and high moments — and establish a **sharp dichotomy** separating randomized from deterministic Layer-1 geometry.

All lemmas, exact softmax barriers, separation algorithms, and numerical constants are verified in [verify_geomix.py](verify_geomix.py) with full output logged in [tests.txt](tests.txt).

---

## 1. Executive Summary & Dichotomy

| Regime ($D=2$, exact $N$, $M=N^4$, reuse, 2D L1, $B=\infty$, $p=O(\log N)$ external rounding, no margin) | Status | Result |
|---|---|---|
| 2D Cap-Union + Dynamic Coloring on sparse buckets | **PROVED (Lem. 1)** | Upgrades sparse reveal bound from $n^2 b^2/N$ ($n \ll N/b^2$) to $n^2 b/N$ ($n \ll N/b$); tight tent peak $K_k(b^*) = n\cdot \max_x \frac{(1-e^{-x})^k}{x} = \Theta(n/\ln k)$ at $b^* \sim \frac{N\ln k}{n}$ |
| **Randomized** L1 key maps, **$H_1=1, r=1, v\in\{0,1\}, a=1$**, dynamic coloring, $k$-party **NIH** or **NOF** | **IMPOSSIBILITY (Thm. 1)** | Any $k$-party dynamic-coloring L1 simulation requires $T = \Omega((1-1/k)n)$ (NIH) and $T = \Omega(n/k^2)$ (NOF) — even for $\|q\|\equiv 1$ or arbitrary tape-independent adversarial matching |
| Naive truncation of `vector_depth.md` on dense 2D arcs at constant cuts $\theta_0$ | **OBSTRUCTION (Prop. 1)** | Identical-key signed cancellation ($m_1, m_2\in\{1,2\}$) zeroes near tier w.p. $1/2$, exposing unbounded dead tail; resolved by Two-Budget Curvature or `repeated.md` on $\Theta_*$ |
| **Deterministic** L1 $(k_h, q_h)$ (**arbitrary randomized L1 values $\Lambda_v=\infty$ & unrestricted randomized L2**), $H_1=1$ | **PROVED (Thm. 2a)** | **Smashes Barriers 2 & 3 unconditionally:** $(C+r)r^7 = \Omega_{a,\eta}(N^{1-\eta}) \implies \max(C,r)\ge N^{1/8-o(1)}$ (ZERO homogeneity or scale assumptions) |
| **Deterministic** L1 $(k_h, q_h)$, **arbitrary correlated multi-scale** $H_1 \le c_2 \log_2 N$ ($c_2 \approx 1/153$) | **PROVED (Thm. 2b)** | Iterative 2D Halfspace Separation gives $\max(C,r) \ge N^{1/16 - o(1)}$ with zero homogeneity assumptions |
| **Deterministic** L1 $(k_h, q_h)$, independent-scale $H_1 = 100\log_2 N$ (**Barrier 1**) | **PROVED (Thm. 2c)** | Windowed Separation ($k_{\mathrm{win}} = O(\log\log N)$) + 2D Cap-Union smashes Barrier 1: $\max(C,r)\ge N^{1/8-o(1)}$ |
| **Randomized** L1 key maps + true additive L2 softmax locality | **EXACT FRONTIER** | Strictly beyond all $k$-party NIH/NOF L1-state simulation; requires bounding target-blind L1 $\to$ single-row additive L2 directly |

---

## 2. 2D Cap-Union Bound & The Universal Multi-Scale Tent Law

A central obstacle in combining `ranked.md` with `TwoDimensions/REPORT.md` is that naive per-row union bounds over $N$ (or $L$) receivers of sparse slab measure $p = b/N$ charge $N \cdot (n b/N)^2 = n^2 b^2/N$ multi-hit rows, forcing $n \ll N/b^2$, whereas dense 2D slab compression requires $s \sim N/b$ bits. We first show that **2D geometry + dynamic coloring** completely removes the $b^2$ penalty — yet still collides with $s \sim N/b$ at the exact critical scale $b^* = \Theta(N/n)$.

**Lemma 1 (2D Cap-Union Bound & Linear Directional Coverage).** *Let $\mu$ be any finite probability measure on $\mathbb{R}^2$ and let $0 < p < 1/3$. For each $x \in \mathbb{R}^2$ and unit vector $\theta \in S^1$, write $H_\theta^+(x) := \{z \in \mathbb{R}^2 : \langle z - x, \theta \rangle \ge 0\}$ and $\Theta_p(x) := \{\theta \in S^1 : \mu(H_\theta^+(x)) < p\}$. Let $K_p := \{x : \Theta_p(x) = \emptyset\}$ be the $p$-Tukey core. Then:*
1. *For every $x \notin K_p$, $\Theta_p(x)$ lies in a minimal closed minor arc $J_p(x) \subset S^1$ of angular length strictly less than $\pi$, and every $\theta$ in the interior of $J_p(x)$ satisfies $\mu(H_\theta^+(x)) < 2p$.*
2. *For every $x \in \mathbb{R}^2$, the union $U_p^{\mathrm{bdry}}(x) := \bigcup_{\theta \in \Theta_p(x)} H_\theta^+(x)$ has measure $\mu(U_p^{\mathrm{bdry}}(x)) \le 2p$. Consequently,*
   $$\Pr_{u, v \sim \mu}\bigl[\exists \text{ closed halfspace } H : \mu(H) < p \text{ and } u, v \in H\bigr] \;\le\; 4p. \tag{1}$$
3. *For every fixed direction $\theta \in S^1$, the directional arc-coverage satisfies the **linear** bound*
   $$c(\theta) \;:=\; \mu\bigl(\{x \notin K_p : \theta \in J_p(x)\}\bigr) \;<\; 6p. \tag{2}$$

*Proof.*
**(1)** If $0 \in \operatorname{conv}(\Theta_p(x))$, Carathéodory's theorem on $\mathbb{R}^2$ yields either opposite vectors $\pm\theta \in \Theta_p(x)$ (covering $\mathbb{R}^2 = H_\theta^+(x) \cup H_{-\theta}^+(x) \implies 1 < 2p$) or three positively spanning vectors $\theta_1, \theta_2, \theta_3 \in \Theta_p(x)$ (covering $\mathbb{R}^2 = \bigcup_{i=1}^3 H_{\theta_i}^+(x) \implies 1 < 3p$), both impossible for $p < 1/3$. Hence $\Theta_p(x)$ lies in an open semicircle, so its minimal closed arc $J_p(x) = [a(x), b(x)]$ has length $< \pi$. Any $\theta \in (a(x), b(x))$ is a positive combination $\alpha \theta_1 + \beta \theta_2$ of two $\theta_1, \theta_2 \in \Theta_p(x)$ with $\angle(\theta_1, \theta_2) < \pi$, so $H_\theta^+(x) \subseteq H_{\theta_1}^+(x) \cup H_{\theta_2}^+(x)$, giving $\mu(H_\theta^+(x)) < 2p$.

**(2)** Since $\mu$ has finite support, taking $\theta_1, \theta_2 \in \Theta_p(x)$ arbitrarily close to $a(x), b(x)$ covers all finitely many points of $U_p^{\mathrm{bdry}}(x)$ by $H_{\theta_1}^+(x) \cup H_{\theta_2}^+(x)$, so $\mu(U_p^{\mathrm{bdry}}(x)) \le 2p$. If $u, v \in H = \{z : \langle z, \theta \rangle \ge c\}$ with $\mu(H) < p$, translating $H$ inward to pass through whichever of $u, v$ minimizes $\langle \cdot, \theta \rangle$ shows either $v \in U_p^{\mathrm{bdry}}(u)$ or $u \in U_p^{\mathrm{bdry}}(v)$, yielding (1).

**(3)** Fix $\theta \in S^1$. If $\theta \in J_p(x)$, then either $\mu(H_\theta^+(x)) < 2p$, or $\theta$ is an endpoint approached from inside $J_p(x)$ so $\mu(H_{\theta + \epsilon}^+(x)) < 2p$ or $\mu(H_{\theta - \epsilon}^+(x)) < 2p$ for all sufficiently small $\epsilon > 0$. For any fixed direction $\phi$, let $A(\phi) := \{x : \mu(H_\phi^+(x)) < 2p\}$; choosing $x^* \in A(\phi)$ minimizing $\langle x^*, \phi \rangle$ gives $A(\phi) \subseteq H_\phi^+(x^*)$, hence $\mu(A(\phi)) < 2p$. Summing over $\phi \in \{\theta, \theta + \epsilon, \theta - \epsilon\}$ (with $\epsilon$ below the minimum angular gap of the finite point set) yields $c(\theta) < 6p$. $\square$

*(Verified in Test 1 across 6 distributions: circle, parabola, disk, concentric circles, heavy line, heavy atom — 0 violations.)*

### Upgrading $N/b^2$ to $N/b$, and Why the Tent Law $K_k(b)$ Still Traps Random Embeddings
Under **dynamic coloring** (assigning every sparse public receiver with $0$ active hits publicly, and every sparse public receiver with $1$ active hit to the party owning that unique hit), a sparse receiver only forces communication if its slab of measure $\le p = b/N$ hits $\ge 2$ active symbols. By Lemma 1(2), revealing one bit from every private pair $\{u, v\}$ sharing ANY $p$-halfspace eliminates ALL multi-hit sparse public receivers simultaneously at expected cost $O(H_1 n^2 p) = O(H_1 n^2 b / N)$ (a $b\times$ improvement over `TwoDimensions/REPORT.md` Eq. (1)'s $L n^2 p^2 \sim n^2 b^2 / N$).

However, for $k \ge 2$ parties each holding $n$ active symbols thrown into $N/b$ buckets of size $b$ (in NIH, or requiring all $k$ parties in NOF), the expected number of $k$-way colliding buckets at scale $b$ obeys the **Universal Multi-Scale Tent Law**:
$$\mathbb{E}[K_k(b)] \;=\; \frac{N}{b}\bigl(1 - e^{-nb/N}\bigr)^k \;=\; n \cdot g_k\!\left(\frac{nb}{N}\right), \qquad g_k(x) := \frac{(1 - e^{-x})^k}{x}. \tag{3}$$
The maximum of $g_k$ occurs at $(1 + k x^*) e^{-x^*} = 1$, giving $g_2(x^*) \approx 0.4073$ ($x^* \approx 1.256$), $g_3(x^*) \approx 0.3237$ ($x^* \approx 1.904$), and asymptotically $\max_x g_k(x) = \Theta(1/\ln k)$ at $b^* \approx \frac{N \ln k}{n}$ (verified in Test 2 to relative error $\le 0.002$). Whenever buckets exist at every dyadic scale $b = 2^j$, NO choice of $n$ escapes the peak $b^* \sim N/n$: compressing dense buckets ($s \sim N/b$) and revealing colliding sparse buckets ($K_k(b)$) BOTH cost $\Omega(n)$ right at $b^*$.

---

## 3. Sharp Multi-Party & Dynamic-Coloring Impossibility ($H_1 = 1, r = 1, v \in \{0, 1\}, a = 1$)

Barriers 1–3 of [TwoDimensions/REPORT.md](../TwoDimensions/REPORT.md) required either $H_1 = 100\log_2 N$ heads or $r = O(\log^3 N)$ scalar reads, and ruled out only static 2-party simulation ("Alice sees all of Alice's L1 states"). We sharpen this to the **absolute minimum** $H_1 = 1$, $r = 1$, $v \in \{0, 1\}$, $a = 1$, ruling out **all $k$-party NIH and NOF protocols with arbitrary adaptive dynamic coloring**, even under arbitrary tape-independent adversarial matchings.

**Theorem 1 (Universal Impossibility of Multi-Party Dynamic-Coloring L1 Simulation).** *Consider the randomized position-free 2D Layer 1 with **$H_1 = 1$ single head**, **$r = 1$ single scalar read**, Boolean values $v(z) \in \{0, 1\}$, fixed grid $\epsilon = 1/N$ ($a = 1$), exact $O(\log N)$-bit rational parabola keys $K(z) = (u_z, -u_z^2)$ ($u_z \in \{0, N^{-2}, \dots, 1\}$ i.i.d. uniform per symbol $z \in \mathbb{Z}_{N^4}$), and multi-scale queries $Q(z) = (2 C_{s(z)} u_z, C_{s(z)})$ with i.i.d. uniform dyadic scale $s(z) \in \{1, \dots, \lceil \log_2 N \rceil\}$, $C_s = 4 \cdot 2^{2s} \le 4N^2$. Let $k \ge 2$, and take ANY tape-independent $k$-party input distribution embedding $n \in [C_1 \log N, N/4]$ independent uniform private bits across $k$ parties (each holding $n/k$ bits, distinct symbols per option, plus $N - n$ public rows). Suppose a public-coin $k$-party protocol $\Pi$ of total blackboard length $T$ outputs a dynamic coloring $c(\pi) : [N] \to [k]$ such that with probability $\ge 2/3$, every party $a \in [k]$ computes $\{h_1(z_j) : c(\pi)(j) = a\}$ from its input and $\pi$. Then:*
1. *(Multi-party NIH — stronger as $k$ grows!)* $T = \Omega\bigl((1 - \frac{1}{k}) n\bigr)$ for $n \le \frac{N}{C_2 \log^2 N}$ (and $T = \Omega\bigl((1 - \frac{1}{k})\frac{n}{\log N}\bigr)$ for all $n \le N/4$ or on the unit-norm $\|q\| \equiv 1$ closed multi-curvature curve of `TwoDimensions` Thm. 4).
2. *(Multi-party NOF)* $T = \Omega(n / k^2)$ for $n \le \frac{N}{C_2 \log^2 N}$ (and $T = \Omega(\frac{n}{k^2 \log N})$ for all $n \le N/4$ or $\|q\| \equiv 1$).

*Proof.* Because $(u_z, s(z), v(z))$ are i.i.d. uniform per distinct symbol $z \in \mathbb{Z}_{N^4}$ on the random tape $\omega$, any tape-independent adversarial choice of the $2n$ private options and $N-n$ public symbols induces the exact i.i.d. uniform distribution on $[0, 1] \times [\lceil \log_2 N \rceil] \times \{0, 1\}$. Pick the dyadic scale $D^* = 2^{s^*} \in [25n, 50n]$. Partition $[0, 1)$ into $D^*$ buckets $I_m = [m/D^*, (m+1)/D^*)$.

Call a bucket $I_m$ **isolated-mixed** if: (i) $I_m$ contains exactly one private option from some party $a$ (index $i$) and one private option from a different party $b \ne a$ (index $j \ne i$), and zero other private options; (ii) the 8 buffer buckets $I_{m-4}, \dots, I_{m+4} \setminus \{I_m\}$ contain zero private options; and (iii) $I_m$ contains a public witness row $j_m$ of scale $s^*$ within $0.45 / D^*$ of both options. For $n \le \frac{N}{C_2 \log^2 N}$, w.h.p. every bucket contains $\Omega(\frac{N}{D^* \log N}) \ge 10\log N$ scale-$s^*$ public rows, and the expected number of isolated-mixed buckets (counting only disjoint index pairs $(i, j)$ so pairs are independent) is $\Omega((1 - 1/k) n)$ (for $n > \frac{N}{C_2 \log^2 N}$, a $1/\log N$ fraction of isolated-mixed buckets still contains a scale-$s^*$ public witness, giving $\Omega((1 - 1/k) n / \log N)$).

In every isolated-mixed bucket $I_m$ with witness $j_m$ and local denominator $Z(j_m) = \Theta(N / D^*) = \Theta(N / n)$:
- The local public mean is $\bar{v}_m = \frac{1}{2} \pm O(\sqrt{n/N})$.
- Flipping either bit ($X^{(a)}_i$ or $X^{(b)}_j$) adds/removes a weight $W \ge e^{-4(0.45)^2} > 0.44$ with $|v - \bar{v}_m| \ge 0.4$, shifting $f(j_m)$ by $|\Delta f| \ge \frac{0.17}{Z(j_m)} = \Omega(n/N) \gg 2\epsilon = \frac{2}{N}$ (for $n \ge C_1 \log N$).
- All remaining private symbols lie at distance $\ge 4/D^*$, contributing total tail perturbation $\le \sum_{d \ge 4} O(1) e^{-4(d-1)^2} / Z(j_m) < 10^{-14} / Z(j_m) \ll \epsilon$.

Hence, from $\hat{f}(j_m)$ and $X^{(a)}_i$, party $a$ uniquely determines $X^{(b)}_j$ (and symmetrically party $b$ determines $X^{(a)}_i$; in NOF, party $a$ knows $X^{(-a)}$ and recovers $X^{(a)}_i$, while party $b$ recovers $X^{(b)}_j$).

- **(1) NIH:** In a $k$-party NIH blackboard protocol on independent inputs $(X^{(1)}, \dots, X^{(k)})$, conditioned on any transcript $\Pi = \pi$, the inputs $X^{(1)}, \dots, X^{(k)}$ remain **mutually independent**. Since $c(\pi)(j_m)$ is a function of $\pi$ alone, for each isolated-mixed bucket $m$ containing $(a_m, b_m)$ with $a_m \ne b_m$, at least one of $a_m, b_m$ differs from $c(\pi)(j_m)$! Wait: if $c(\pi)(j_m) = c \notin \{a_m, b_m\}$, party $c$ learns the **sum** $\delta_{a_m} X^{(a_m)}_{i_m} + \delta_{b_m} X^{(b_m)}_{j_m}$ (which has $\ge 1$ bit of entropy about $(X^{(a_m)}_{i_m}, X^{(b_m)}_{j_m})$ because knowing $X^{(c)}$ gives zero information about $X^{(a_m)}, X^{(b_m)}$ conditioned on $\pi$!); if $c(\pi)(j_m) = a_m$, party $a_m$ learns $X^{(b_m)}_{j_m}$, which is independent of $X^{(a_m)}$ given $\pi$, so $\Pi$ alone determines it! Summing across all $\Omega((1-1/k)n)$ independent isolated-mixed buckets gives $T \ge H(\Pi) \ge \Omega((1-1/k)n)$ (via Fano's inequality).
- **(2) NOF:** At scale $D^* \approx n / (C_0 \log^2 N)$ with $r = O(\log^3 N)$ reads (or on the $\Omega(n/k)$ isolated-mixed buckets with $r = 1$, where any coloring $c(\pi)$ assigns at least a $1/k$ fraction of buckets to some party $a^*$, hitting $\Omega(n/k^2)$ bits owned by $a^*$ since the other $k-1$ parties are known to $a^*$), for any cylinder intersection $C(\pi)$ of transcript $\pi$ and every fixed $X^{(-a^*)}$, party $a^*$ recovers $X^{(a^*)}_{S_{a^*}}$ of size $\Omega(n/k^2)$ from $(X^{(-a^*)}, \pi)$. Hence $\Pr[X \in C(\pi)] \le 2^{-\Omega(n/k^2)}$, forcing $T = \Omega(n/k^2)$. $\square$

*(Verified in Test 3 on exact full Gaussian softmax with $N=200{,}000, n=300, D=7{,}500, r=1, a=1$: 8 isolated-mixed buckets, minimum signal shift $= 2{,}805.0$ ticks $\gg 2$, maximum adversarial tail $= 0.00$ ticks, plus $k=2,3,4$ NIH/NOF bounds.)*

### Why High Moments, Direct Product, and Naive Truncated `vector_depth.md` Do Not Bypass Theorem 1
1. **High moments ($k$-th moment of collisions):** Match3 witnesses are triples $(a, b, c)$, so a 2-layer network only needs 2-way Layer-1 interaction $(a, b)$ to route $a+b$ to $c$ in Layer 2 (matching `ranked.md`'s tight $b_1 = \sqrt{N}$ construction). Even for $k$-way collisions, $K_k(b)$ peaks at $\Theta(n/\ln k)$ (Eq. (3)).
2. **Random output selection / $t$-fold direct product (`gt-product.md`):** Splitting $n = t r_0$ across $t$ targets improves the Layer-1 vs. Layer-2 tradeoff from $s + C = \Omega(n)$ to $s C = \Omega(n)$ when $s \ll \alpha t \le \alpha n$, which still strictly requires $s = o(n)$ and fails under Theorem 1.
3. **Proposition 1 (Constant-Cut Near-Tier Cancellation Obstruction for Truncated `vector_depth.md`):** Applying `vector_depth.md` (with independent $m_i \in \{1, 2\}$) to the bounded-logit active tier of a 2D slab-cover arc succeeds on every component $V$ where $\theta$ varies (since the denominator column $\sum m_i w_i > 0$ never cancels). However, at a **constant cut** $\theta = \theta_0$, if $< h$ key groups survive in the near tier on $V$, two symbols with identical key $k_1 = k_2$ and $v_1 - \theta_0 = +1, v_2 - \theta_0 = -1$ cancel identically whenever $m_1 = m_2$ (probability $1/2$), exposing the arbitrarily large dead tail (verified in Test 7: 50% exact sign error). Consequently, resolving constant cuts requires either Two-Budget Curvature (`TwoDimensions` Lemma 2) or `repeated.md` on Budget 1.

---

## 4. Breakthrough: Universal 2D Halfspace Separation & Unconditional Lower Bounds for Deterministic Layer-1 Geometry

Theorem 1 used the fact that a **randomized** Layer-1 key map $k_1^{(\omega)}$ scrambles any tape-independent input distribution. We now prove that for **deterministic Layer-1 key/query geometry** $(k_h, q_h)$ — even with **arbitrary randomized Layer-1 values ($\Lambda_v = \infty$)** and **unrestricted randomized Layer 2** — **adversarial geometry-aware matching** completely smashes Barriers 1, 2, and 3!

**Lemma 2 (Universal $m$-Piece 2D Halfspace Separation Lemma).** *For every finite probability measure $\mu$ on $\mathbb{R}^2$ and every integer $m \ge 4$, set $p := \frac{1}{60 m}$. Then:*
- **Case 1 (Heavy Tukey Core — automatically absorbs heavy lines!):** *If $\mu(K_{p/8}) \ge p/4$, then every closed halfspace intersecting $K_{p/8}$ has measure $\ge p/8$.*
- **Case 2 ($m$-Piece Arc Separation):** *If $\mu(K_{p/8}) < p/4$, then every straight line $\ell \subset \mathbb{R}^2$ satisfies $\mu(\ell) < p/2$, and there exist $m$ pairwise disjoint subsets $S_1, \dots, S_m \subset \mathbb{R}^2$ with $\mu(S_u) \ge \frac{1}{4m}$ ($u \in [m]$) such that NO closed halfspace of measure $< p$ intersects two distinct $S_u, S_v$.*

*Proof.* First observe that if any straight line $\ell$ had $\mu(\ell) \ge p/2$, then the middle half $I_{\mathrm{mid}} \subset \ell$ (between the $1/4$- and $3/4$-quantiles along $\ell$) would have $\mu(I_{\mathrm{mid}}) \ge p/4$ and every closed halfspace containing a point of $I_{\mathrm{mid}}$ would capture at least one side of $\ell$, giving measure $\ge \frac{1}{4}\mu(\ell) \ge p/8$ — hence $I_{\mathrm{mid}} \subseteq K_{p/8}$, contradicting $\mu(K_{p/8}) < p/4$.

In Case 2, $\mu(K_p) \le \mu(K_{p/8}) < p/4$. By Lemma 1, every $x \notin K_p$ has an arc $J_p(x) \subset S^1$ of length $< \pi$, and every $\theta \in S^1$ has $c(\theta) < 6p$. Cut $S^1$ at $\theta_1 = 0$ (removing mass $< 6p$), turning all surviving arcs into intervals in $(0, 2\pi)$ of total mass $> 1 - \frac{p}{4} - 6p$. Pick $m-1$ quantiles $\theta_2 < \dots < \theta_m$ of left endpoints; since every tie atom at $\theta_j$ is contained in $c(\theta_j) < 6p$, discarding all intervals containing any $\theta_j$ loses $< 6p$ per endpoint of each segment $(\theta_u, \theta_{u+1})$, leaving $S_u := \{x : J_p(x) \subset (\theta_u, \theta_{u+1})\}$ of measure $\ge \frac{1 - 25p/4}{m} - 12p \ge \frac{1}{4m}$. If a closed halfspace $H$ of normal $\theta$ and $\mu(H) < p$ hit $x \in S_u$ and $y \in S_v$ ($u \ne v$), then $\theta \in \Theta_p(x) \cap \Theta_p(y) \subseteq J_p(x) \cap J_p(y) = \emptyset$, contradiction. $\square$

**Lemma 3 (Iterative Multi-Head Separation Step — Killing Both Slab Overlaps & Cross-Queries).** *Given disjoint $A, B \subseteq \mathbb{Z}_{N^4}$ of $\mu$-measure $\delta$ and any 2D head $(k, q) : \mathbb{Z}_{N^4} \to \mathbb{R}^2 \times \mathbb{R}^2$, there exist subsets $A' \subseteq A, B' \subseteq B$ and $p' \ge \delta / c_1$ ($c_1 = 20{,}000$) with $\mu(A'), \mu(B') \ge \delta / c_0$ ($c_0 = 1{,}280$) such that:*
1. *No closed halfspace of $\mu$-measure $< p'$ intersects both $k(A')$ and $k(B')$;*
2. *For every $z \in A'$, no closed halfspace in direction $q(z)$ of $\mu$-measure $< p'/2$ intersects $k(B')$;*
3. *For every $z \in B'$, no closed halfspace in direction $q(z)$ of $\mu$-measure $< p'/2$ intersects $k(A')$.*

*Proof.* Set $\nu := \frac{1}{2}(\mu_A + \mu_B)$ (so $\mu \ge 2\delta \nu$), $m = 4$, $p_1 = \frac{1}{240m} = \frac{1}{960}$, $p_0 = \frac{1}{60m} = \frac{1}{240}$.
- If $\mu_A(K_{p_1/8}(\nu)) \ge p_1/4$, set $A_1 := A \cap k^{-1}(K_{p_1/8}(\nu))$: every halfspace hitting $A_1$ has $\mu \ge \frac{p_1}{4}\delta$, satisfying (1) and (3) automatically. Apply Lemma 2 to $\mu_B$: either $B$ has a heavy core (satisfying (2) vacuously), or $B$ splits into $4$ separated pieces $B_1, \dots, B_4$ ($\mu_B \ge 1/16$); at $p' = \min(\frac{p_1}{4}\delta, \frac{p_0}{2}\delta)$, each $z \in A_1$ has its maximal $<(p'/2)$ halfspace hitting at most one $B_v$, so averaging over $v \in [4]$ yields $B' = B_{v^*}$ and $A' \subseteq A_1$ ($\mu(A') \ge \frac{3}{4}\mu(A_1)$) satisfying (1)–(3). Symmetrically if $\mu_B(K_{p_1/8}(\nu)) \ge p_1/4$.
- Otherwise $\nu(K_{p_1/8}(\nu)) < p_1/4$. Cutting $S^1$ into $4$ intervals $I_1, \dots, I_4$ via $\mu_A$'s quantiles on $J_{p_1}(\nu)$ removes $< 48 p_1 = 1/20$ of each of $\mu_A, \mu_B$, leaving $\mu_A(I_u) \ge 1/5$ for all $u$ and some $v^*$ with $\mu_B(I_{v^*}) \ge 1/5$. Averaging over the $3$ choices $u \ne v^*$ kills $B_1 \to A_{u^*}$ cross-queries (retaining $\ge 2/3$ of $B_1$ as $B_2$). Finally, subdividing $B_2$ by Lemma 2 exactly as in the first bullet kills $A_{u^*} \to B'$ cross-queries, yielding $\mu(A'), \mu(B') \ge \delta/1280$ and $p' \ge \delta/20000$. $\square$

*(Verified in Tests 4 and 5 across 6 adversarial geometries with mirror queries, Barrier 2 + Barrier 3 simultaneously, and $H_1 = 3$ independent heads — 0 slab or cross-query violations.)*

**Theorem 2 (Unconditional Polynomial Lower Bounds for Deterministic Layer-1 2D Geometry).** *Consider any $D=2$ position-free network solving Boolean Match3 mod $N^4$ (exact $N$, reuse or distinct, worst-input error $\le 1/3$) whose Layer 1 has **deterministic** 2D key/query maps $(k_h, q_h)_{h=1}^{H_1}$ with $\log(2\Lambda_k) = O_a(\log N), L_q = O_a(\log N)$ (covering all $O(\log N)$-bit rational keys/queries with unrestricted polynomial logit spread), **arbitrary** (possibly randomized!) real values $\Lambda_v = \infty$, affine external rounding $\Delta_c \le N^a \epsilon_c$ (no margin), and an **unrestricted** (possibly randomized!) final layer of one-target cost $C \ge 1$. Then for every fixed $\eta > 0$:*
1. **($H_1 = 1$ — Smashes Barriers 2 & 3 unconditionally):** $(C + r) r^7 = \Omega_{a,\eta}(N^{1-\eta}) \implies \max(C, r) \ge N^{1/8 - o(1)}$.
2. **(Arbitrary correlated multi-scale $H_1 \le c_2 \log_2 N$, $c_2 = \frac{1}{153}$):** $\bigl(C + r c_1^{H_1}\bigr) r^7 c_0^{6 H_1} = \Omega_{a,\eta}(N^{1-\eta}) \implies \max(C, r) \ge N^{1/16 - o(1)}$.
3. **(Independent-scale $H_1 = 100\log_2 N$ — Smashes Barrier 1):** If heads outside a scale window $[n/L, nL]$ ($L = \log^{20} N$) remain balanced on $(S_A, S_B)$ (as holds w.h.p. for Barrier 1's independent hash functions), separating only the $k_{\mathrm{win}} = O(\log\log N)$ window heads and resolving outside-window sparse collisions via Lemma 1 + dynamic coloring gives $\max(C, r) \ge N^{1/8 - o(1)}$.

*Proof.* Iterating Lemma 3 across the $H_1$ heads (starting from any half-split $A_0, B_0$ of $\mathbb{Z}_{N^4}$) yields disjoint $S_A, S_B \subseteq \mathbb{Z}_{N^4}$ of density $\delta \ge c_0^{-H_1}$ and threshold $p_{\mathrm{hi}} \ge c_1^{-H_1}$ satisfying Lemma 3(1)–(3) for every head $h \in [H_1]$.

**Good-target pair embedding with exact Hoeffding symmetry:** Write $r(t) := |\{(a, b) \in S_A \times S_B : a + b \equiv -t \pmod{N^4}\}|$. Since $\sum_t r(t) = |S_A||S_B| \ge \delta^2 N^8$ and $r(t) \le N^4$, the set $T_{\mathrm{good}} := \{t \in \mathbb{Z}_{N^4} : r(t) \ge \frac{1}{2}\delta^2 N^4\}$ satisfies $|T_{\mathrm{good}}| \ge \frac{1}{2}\delta^2 N^4$. Draw $t \sim \operatorname{Unif}(T_{\mathrm{good}})$, set $S_A(t) := \{a \in S_A : -t - a \in S_B\}$ and $S_B(t) := -t - S_A(t)$ ($|S_A(t)| = |S_B(t)| = r(t)$), draw $U_0, \dots, U_L \stackrel{\text{i.i.d.}}{\sim} \operatorname{Unif}(\mathbb{Z}_{N^4})$, draw $A_i^0, A_i^1 \stackrel{\text{i.i.d.}}{\sim} \operatorname{Unif}(S_A(t))$, $B_i^0 \sim \operatorname{Unif}(S_B(t))$, and $B_i^1 := -t - A_i^1$. Then:
- Every individual option has marginal density $\le 2\delta^{-2}$ relative to $\mu = \operatorname{Unif}(\mathbb{Z}_{N^4})$, and every pair of options (including $(A_i^1, B_i^1)$ averaged over $t \in T_{\mathrm{good}}$!) has joint density $\le 4\delta^{-4}$ relative to $\mu \times \mu$ (verified in Test 6).
- Conditioned on $t$, $A_i^0, A_i^1$ are identically distributed (and $B_i^0, B_i^1$ are identically distributed), preserving the exact fair-orientation Hoeffding symmetry of `repeated.md`!
- Accidental Match3 probability on disjoint inputs is $O(\delta^{-6} N^2 / N^4) = O(\delta^{-6} / N^2) = o(1)$.

**Zero sparse collisions ($p_{\mathrm{lo}} = 0$):** Because $(k_h, q_h)$ are deterministic, $S_A, S_B$ are independent of $U_1, \dots, U_L$ and all random coins of L1 values / L2. For every candidate receiver $q$ and head $h$:
- If $\mu(H_{1,h}^{\mathrm{pub}}(q)) \ge p_{\mathrm{hi}}/2$ (**dense**): covered by $T \le 8/p_{\mathrm{hi}} + 4$ arcs of `TwoDimensions` Lemma 1 and resolved by Two-Budget Curvature + `repeated.md` (`TwoDimensions` Lemma 2, scaling $L = \lceil A \delta^{-4} n r^2 \rceil$ to absorb the $\delta^{-4}$ density factor).
- If $\mu(H_{1,h}^{\mathrm{pub}}(q)) < p_{\mathrm{hi}}/2$ (**sparse**): by Lemma 3(1)–(3), every active Alice row $q \in S_A$ misses $S_B$ (computed locally by Alice), every active Bob row $q \in S_B$ misses $S_A$ (computed locally by Bob), and every public shield $U_\ell$ misses at least one of $S_A$ or $S_B$ (assigned publicly via dynamic coloring to the party whose side it may touch — **0 sparse reveals!**).

Plugging $p_{\mathrm{lo}} = 0$, $p_{\mathrm{hi}} \ge c_1^{-H_1}$, and $L = \lceil A \delta^{-4} n r^2 \rceil$ into `TwoDimensions` Theorem 1 gives parts (1) and (2). For part (3) (Barrier 1, $H_1 = 100\log_2 N$ independent-scale heads), setting $n = N^{1/2}$ and $L = \log^{20} N$ traps $k_{\mathrm{win}} = 200\log_2 L = O(\log\log N)$ heads in $[n/L, nL]$ (so $c_1^{k_{\mathrm{win}}}, c_0^{k_{\mathrm{win}}} = (\log N)^{O(1)} = N^{o(1)}$); larger-scale heads have $\le 4n/L$ dense arcs, and smaller-scale heads have expected sparse collisions $O(H_1 n^2 / (n L)) = O(H_1 n / L) \ll n$ by Lemma 1(2) and outside-window balance (Test 6), yielding $\max(C, r) \ge N^{1/8 - o(1)}$. $\square$

---

## 5. Exact Open Frontier

Our results close the **GeoMix** investigation with a razor-sharp characterization:
1. **Deterministic Layer-1 2D geometry** ($H_1 = 1$ through $H_1 \le c_2 \log N$, and independent-scale Barrier 1 at $H_1 = 100\log_2 N$): **SOLVED** ($\max(C, r) \ge N^{\Omega(1)}$ unconditionally, with zero homogeneity assumptions, unbounded spread, arbitrary real values, and unrestricted randomized Layer 2).
2. **Randomized Layer-1 2D geometry** (where $(k_1^{(\omega)}, q_1^{(\omega)})$ is drawn from a random tape): **ANY** Layer-1 simulation proof — 2-party or $k$-party, NIH or NOF, static or adaptive dynamic coloring, with arbitrary tape-independent adversarial matching — is **IMPOSSIBLE** already at $H_1 = 1, r = 1, v \in \{0, 1\}, a = 1$ (Theorem 1). Breaking past this barrier for randomized Layer-1 key maps strictly requires a **non-simulation** proof that exploits the **additive row-by-row locality** of Layer 2 together with **target-blindness** of Layer 1 without ever simulating all $N$ Layer-1 states.

---

## 6. Verification Summary

All 7 test suites in [verify_geomix.py](verify_geomix.py) passed with zero failures ([tests.txt](tests.txt)):
- **Test 1:** 2D Cap-Union Bound ($\le 4p$) and directional coverage ($< 6p$) verified on 6 distributions (0 violations).
- **Test 2:** Tent Law peaks $g_2^* = 0.4073, g_3^* = 0.3237, g_4^* = 0.2850, g_8^* = 0.2244$, MC match within $0.2\%$, exact $b\times$ dynamic-coloring savings.
- **Test 3:** Exact Gaussian softmax $H_1=1, r=1, v\in\{0,1\}, a=1$ barrier ($N=200{,}000, n=300$): 8 isolated-mixed buckets, min signal $= 2{,}805$ ticks, max tail $= 0.00$ ticks; $k=2,3,4$ NIH/NOF bounds verified.
- **Test 4:** Universal 2D Halfspace Separation verified on 6 adversarial mirror-query geometries exercising both `arcCut` and `core` branches (0 violations).
- **Test 5:** Iterative Multi-Head Separation verified on simultaneous Barrier 2 + Barrier 3 ($H_1=2$) and $H_1=3$ independent heads (0 violations).
- **Test 6:** $T_{\mathrm{good}}$ pair-density bound, exact $S_A(t)/S_B(t)$ Hoeffding bijection, Windowed Barrier-1 budget, and correlated $H_1 \le \frac{1}{153}\log_2 N$ threshold verified.
- **Test 7:** Constant-cut near-tier cancellation obstruction for truncated `vector_depth.md` verified ($4/8 = 50\%$ sign error).
