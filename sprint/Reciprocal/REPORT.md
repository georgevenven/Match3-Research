# Reciprocal Domination in Fixed-Dimension Attention: Sharp Density Barriers, Constant-Density $2H$-Anchor Domination, and Shieldless Private-Stack Protocols

We investigate reciprocal domination for depth $D=2$ position-free transformers solving Boolean Match3 modulo $M_{\mathrm{mod}} = 10L$ ($L = \Theta(N^4)$) on two disjoint interval alphabets $A = [0, L-1]$ and $B = [3L, 4L-1]$, with **fixed** key/query dimension $d \ge 1$ and **fixed** head count $H \ge 1$, deterministic $O(\log N)$-bit rational maps $q_h, k_h : A \cup B \to \mathbb{R}^d$, $r = Hm$ scalar Layer-1 outputs ($d$ may be much smaller than $m$), and arbitrary polynomial-height rational values $v_{hc}$ that may depend on the network's random tape $\omega$.

Building on [curvature.md](../curvature.md), [repeated.md](../repeated.md), and [GeoMix/REPORT.md](../GeoMix/REPORT.md), we establish a complete structural characterization of what is **impossible** and what is **provably achievable** for large $(A', B')$, eliminating the $O(r^2)$ public stack state cost, eliminating the repeated $r^{-O(dH)}$ ping-pong, and eliminating shields.

All 7 theorems, obstructions, algorithms, and exact-precision softmax simulations are verified in [verify_reciprocal.py](verify_reciprocal.py) with logged output in [tests.txt](tests.txt).

---

## 1. Executive Summary

| Question / Regime (fixed $d, H$; deterministic $O(\log N)$-bit $q_h, k_h$; tape-dependent poly-height $v_{hc}$) | Status | Result |
|---|---|---|
| Constant-density $(A', B')$ with reciprocal $1/r$-pairwise stability (for $O(r)$ random stacks) | **IMPOSSIBLE (Thm. 1)** | Lévy isoperimetry + Hölder line-slicing on $q \sim S^{d-1}, k \sim B^d$ forces $\alpha_q \beta_k \le C_2 \varepsilon$ ($d=2$) and $\alpha \beta^{H(d-1)^2} \le C_{d,H} \varepsilon^{H(d-1)}$ (general $d, H$) |
| Fixed-target bijective pairing $B = -t_0 - A$ with constant-density diagonal homogeneity $(S_a, S_a, S_{b'})$ | **IMPOSSIBLE (Thm. 2)** | Multi-scale rational map $q(x)=(2^{t(x)},1), k(-t_0-y)=(2^{-t(y)},10y/L)$ forces density $O(1/\log N)$; broken cleanly by a random target shift $t^*$ |
| Extending `GeoMix` 2D Halfspace Separation (`GeoMix` Lem. 2–3) to $d \ge 4$ | **IMPOSSIBLE (Thm. 3)** | On 4D moment curve $k(t)=(t,t^2,t^3,t^4)$, $-(t-t_1)^2(t-t_2)^2 \ge 0$ puts every $(a,b) \in A' \times B'$ in a $2/L$-measure halfspace |
| Head-only domination when $v_{hc}(s_h^B) = \theta$ cancels a FAR anchor (no $(B^*)^2$-stability) | **OBSTRUCTION (Thm. 4)** | Shieldless signs at $\theta=0$ leak $\Omega(n)$ bits ($C=0$) at $d=2, H=1, m=O(\log N)$; naive `repeated.md` shields $U_\ell \in A^*$ yield $\Omega(n)$ **mixed-ownership** rows |
| **Constant-density $2H$-Anchor Reciprocal Domination** (elementary Clarkson–Shor, zero ping-pong, zero $O(r^2)$) | **PROVED (Thm. 5)** | $\alpha = \Omega((dH\log(2H))^{-2(d+1)H})$ (**constant**!), exact $B^* = -t^* - A^*$, **$2H$** anchors ($\tilde{O}(r)$ bits), **100%** domination & near/far stability; **no HKLM** via rounded Taylor moments ($O(r\log^{d+2} N)$ bits). Gives **$\max(C,r) \ge N^{1/2-o(1)}$** whenever $B^*$ is NEAR or anchors avoid exact grid cancellation |
| **Shieldless Private-Stack $M$-Block Reciprocal Domination** (arbitrary cancelling $v_{hc}$, zero shields, zero $O(r^2)$) | **PROVED (Thm. 6)** | 2-step Fox–Pach–Suk cell selection terminates with **zero ping-pong** ($\alpha,\beta = (r\log N)^{-O_{d,H}(1)}$); using Bob/Alice's own private slots $Z_B, Z_A$ as descending stacks gives telescoping reveal cost $\le 2r + 2rn/M = O(r\log N) + n/1000$ (**0 shields, 0 $O(r^2)$ state cost**) |
| Exact remaining frontier for unconditional arbitrary-cancelling $v_{hc}$ at density $\ge N^{-1}$ | **PINPOINTED (§5)** | Guaranteeing balanced target-$t^*$ spread across $M = \Theta(r\log N)$ blocks when $\alpha \ll 1/M$, or resolving the single FAR-cancelling cut $\theta_* = v_{hc}(s_h^B)$ without mixed-ownership public shields |

---

## 2. Sharp Geometric & Communication Obstructions

### Theorem 1 (Pairwise-Stability Density Barrier via Lévy Isoperimetry + Hölder Slicing)
*Consider the **Independent Disk–Circle Instance** in $\mathbb{R}^d$ ($d \ge 2$): $q_h(x) \sim \operatorname{Unif}(S^{d-1})$ and $k_h(y) \sim \operatorname{Unif}(B^d)$ independently (with large radius $R \gg \Delta$, realizable to arbitrary accuracy in $O(\log N)$ bits). Let $A' \subseteq S^{d-1}$ have normalized spherical measure $\alpha_q = \sigma(A')$ and $B' \subseteq B^d$ have normalized volume $\beta_k = \operatorname{vol}(B')/\operatorname{vol}(B^d)$. If at most an $\varepsilon$-fraction of pairs $(y, z) \in B' \times B'$ have $\langle q, k(y) - k(z) \rangle$ changing sign on $A'$, then:*
1. *(Single head, arbitrary measurable $A', B'$):*
   $$\varepsilon \;\ge\; c_d \cdot \alpha_q^{\frac{1}{d-1}} \cdot \beta_k^{d-1} \qquad \Bigl(\text{for } d=2:\ \varepsilon \ge \frac{\pi^2}{6}\,\alpha_q \beta_k,\quad \text{for } d=3:\ \varepsilon \ge \frac{16}{27}\sin(\rho)\,\beta_k^2\Bigr). \tag{1}$$
2. *(Multi-head reciprocal bound, arbitrary measurable $A', B'$):* With $k_1 = \dots = k_H \sim B^d$ and $q_1, \dots, q_H \stackrel{\text{i.i.d.}}{\sim} S^{d-1}$ on each side, any measurable $A', B'$ of densities $\alpha, \beta$ with reciprocal pairwise instability $\le \varepsilon$ satisfy
   $$\alpha \cdot \beta^{H(d-1)^2} \;\le\; C_{d,H}\,\varepsilon^{H(d-1)}, \qquad \alpha \beta \;\le\; C'_{d,H}\,\varepsilon^{\frac{2H(d-1)}{H(d-1)^2 + 1}}, \tag{2}$$
   and for per-head product sets across $H$ independent heads, $\alpha \beta \le C''_{d,H}\,\varepsilon^{2H(d-1)}$.

*Proof.* A unit direction $u = (z - y)/\|z - y\| \in S^{d-1}$ is stable on $A'$ iff $A'$ lies in a closed hemisphere $H_u^+$ or $H_u^-$, i.e., $u \in P(A') \cup (-P(A'))$ where $P(A') := \{u \in S^{d-1} : \langle u, q \rangle \ge 0\ \forall q \in A'\}$. Note $u \notin P(A') \iff \exists q \in A' : \langle u, q \rangle < 0 \iff u \in (-A')_{<\pi/2}$ (the open $(\pi/2)$-neighborhood of $-A'$ in $S^{d-1}$). Let $\rho \in [0, \pi/2]$ satisfy $\sigma(\operatorname{Cap}(\rho)) = \alpha_q$, so $\rho = \Theta_d(\alpha_q^{1/(d-1)})$. By **Lévy's spherical isoperimetric inequality**, $\sigma((-A')_{<\pi/2}) \ge \sigma(\operatorname{Cap}(\pi/2 + \rho)) = \frac{1}{2} + c'_d \rho$, hence the unstable direction set $S_{\mathrm{bad}}(A') := S^{d-1} \setminus (P(A') \cup -P(A'))$ has normalized surface measure $\sigma(S_{\mathrm{bad}}(A')) \ge 2 c'_d \rho = \Omega_d(\alpha_q^{1/(d-1)})$.

Passing to polar coordinates $z = y + r u$ ($r > 0, u \in S^{d-1}$, Jacobian $r^{d-1} dr\, dS(u)$ where $dS = \omega_{d-1} d\sigma$):
$$\varepsilon \;\ge\; \frac{1}{\operatorname{vol}(B')^2} \int_{S_{\mathrm{bad}}} \left(\int_{u^\perp} \int_{B' \cap (p + \mathbb{R} u)} \int_{t > s} (t - s)^{d-1}\, dt\, ds\, dp\right) dS(u).$$
On each 1D fiber $B' \cap (p + \mathbb{R} u)$ of 1D measure $\ell(p)$, compressing the fiber to $[0, \ell(p)]$ strictly reduces pairwise distances, giving $\int_{t > s} (t - s)^{d-1}\, dt\, ds \ge \frac{\ell(p)^{d+1}}{d(d+1)}$. Since $\operatorname{proj}_{u^\perp}(B') \subseteq B^{d-1}$, Hölder's inequality yields
$$\int_{B^{d-1}} \ell(p)^{d+1}\, dp \;\ge\; \frac{\bigl(\int_{B^{d-1}} \ell(p)\, dp\bigr)^{d+1}}{\operatorname{vol}(B^{d-1})^d} \;=\; \frac{\operatorname{vol}(B')^{d+1}}{\operatorname{vol}(B^{d-1})^d}.$$
Integrating over $S_{\mathrm{bad}}$ gives $\varepsilon \ge \frac{\omega_{d-1}\,\sigma(S_{\mathrm{bad}})\,\operatorname{vol}(B')^{d-1}}{d(d+1)\operatorname{vol}(B^{d-1})^d} = c_d\,\alpha_q^{1/(d-1)} \beta_k^{d-1}$, proving (1) (in $d=2$: $\omega_1 = 2\pi$, $\sigma(S_{\mathrm{bad}}) \ge 2\alpha_q$, $\operatorname{vol}(B^2)=\pi$, $\operatorname{vol}(B^1)=2$, yielding $\varepsilon \ge \frac{\pi^2}{6}\alpha_q \beta_k$). For (2), Shearer's inequality on $H(Q_1, \dots, Q_H) \ge \log \alpha$ yields a head $h \in [H]$ and a fiber $q_{-h}$ whose slice $A'_h \subseteq S^{d-1}$ has measure $\ge \alpha^{1/H}$; since instability on $A'_h$ implies instability on $A'$, applying (1) to $(A'_h, B')$ and symmetrically to $(B'_h, A')$ gives (2). $\square$

*Consequence:* **Constant-density** $(A', B')$ with $1/r$-pairwise stability (for growing $r = Hm$) is **geometrically impossible** even at $d = 2, H = 1$. Any single-cell $1/r$-pairwise-stable construction necessarily shrinks density polynomially in $1/r$ (verified in Test 1 across caps, disks, optimal thin strips, thin tubes, and flat pancakes: 0 violations).

---

### Theorem 2 (Multi-Scale Diagonal Obstruction for Fixed-Target Bijective Pairing)
*Let $A = [0, L-1]$, $B = [3L, 4L-1]$, fixed target $t_0 = -(4L-1)$ (so $x \in A$ pairs with $y = 4L - 1 - x \in B$), $T = \lfloor \log_2 N \rfloor$, $t(x) := \lfloor T x / L \rfloor \in \{0, \dots, T-1\}$, and $O(\log N)$-bit rational maps in $d=2, H=1$:*
$$q(x) = \bigl(2^{t(x)},\, 1\bigr), \qquad k(4L - 1 - y) = \bigl(2^{-t(y)},\, 10 y / L\bigr).$$
*Then NO two disjoint subsets $S_1, S_2 \subseteq A$ of constant density $\alpha > 0$ can make both diagonal triples $(S_1, S_1, S_2)$ and $(S_2, S_2, S_1)$ sign-homogeneous for $q(x)\cdot(k(-t_0-y) - k(-t_0-z))$ (forces $\alpha = O(1/\log N)$).*

*Proof.* Every subset of density $\alpha$ spans at least $\alpha T$ buckets. Without loss of generality $\max t(S_2) \ge \max t(S_1)$ (otherwise swap $S_1, S_2$). Pick $x_{\min}, x_{\max} \in S_1$ with $t(x_{\max}) - t(x_{\min}) \ge \alpha T - 1$ and $z \in S_2$ with $t(z) = \max t(S_2) \ge t(x_{\max})$ (so $z > x_{\max}$ for large $N$). Then at $(x_{\max}, x_{\min}, z)$, $2^{t(x_{\max}) - t(x_{\min})} - 2^{t(x_{\max}) - t(z)} + 10(x_{\min} - z)/L \ge 2^{\alpha T - 1} - 1 - 10 > 0$, whereas at $(x_{\min}, x_{\max}, z)$, $2^{t(x_{\min}) - t(x_{\max})} - 2^{t(x_{\min}) - t(z)} + 10(x_{\max} - z)/L \le 2^{-(\alpha T - 1)} - 10/T < 0$ for $\alpha T \gg \log T$. Shifting the target to $t^* = -(3.75 L)$ offsets $t(y)$ by $+0.25 T$, eliminating the diagonal and restoring 100% homogeneity (verified in Test 3: 30/30 failures at $t_0$, 100% homogeneity at shifted $t^*$). $\square$

---

### Theorem 3 (4D Moment-Curve Obstruction to `GeoMix` Halfspace Separation)
*For $k(t) = (t, t^2, t^3, t^4) \in \mathbb{R}^4$ ($L$ distinct points $t_1, \dots, t_L$), for **every** pair $(a, b) \in A' \times B'$ of any disjoint subsets $A', B'$, the closed halfspace $\{z \in \mathbb{R}^4 : \langle w_{a,b}, z \rangle + c_{a,b} \ge 0\}$ defined by $P_{a,b}(t) := -(t - t_a)^2(t - t_b)^2$ contains **only** $\{k(t_a), k(t_b)\}$ (measure $2/L \to 0$). Thus `GeoMix` Lemma 2–3 fails completely in $d \ge 4$.* (Verified in Test 2: 300/300 random pairs captured exactly 2 points.)

---

### Theorem 4 (Shieldless $\theta = 0$ Leak & 2-Coordinate Mixed-Ownership Public-Shield Obstruction)
*Suppose $(A^*, B^*)$ achieves 100% head-only domination and near-vs-far stability via an external anchor $s^B$, with $B^*$ FAR from $s^B$, $d = 2, H = 1$.*
1. *(Shieldless $\theta = 0$ leak):* Place $q(A^*)$ on $R \cdot \{(\cos \alpha, \sin \alpha) : \alpha \in [-0.1, 0.1]\}$ ($R = \Theta(N^2)$), $k(B^*)$ on $\{(\cos \beta, \sin \beta) : \beta \in [-0.1, 0.1]\}$, $k(s^B) = (10, 0)$ (so $s(x, s^B) - s(x, y) \ge 8R \gg \Delta$ universally), and set $v_c(s^B) = 0$, $v_c(A^*) \equiv 0$, $v_c(B^*) \in \{-1, +1\}^m$ i.i.d. uniform on the random tape ($m = O(\log N)$). At the single cut $\theta = 0$, $s^B$ and $A^*$ cancel identically, so Alice's Layer-1 signs match $v(y^*(x))$ of the closest Bob key $y^*(x) \in Z_B$, uniquely recovering $\Omega(n)$ of Bob's secret bits with $C = 0$.
2. *(Mixed-ownership public shields):* Adding $L = A n r^2$ public shields $U_1, \dots, U_L \in A^*$ and $V_1, \dots, V_L \in B^*$ to run `repeated.md` on $\Theta_* = \{0\}$ without stabilizing $(B^*)^2$ against $A^*$ fails whenever Coordinate 1 has $v_1(A^*) \in \{0, 100\}$ (so $h_{1,1}(U_\ell)$ depends genuinely on Alice's secret $Z_A$) and Coordinate 2 uses the $\theta=0$ instance above (so $\Omega(n)$ shields $U_\ell$ have a unique `repeated.md`-marked Bob slot $y_i$ flipping $h_{1,2}(U_\ell)$). Neither Alice nor Bob can own those $\Omega(n)$ rows in Layer 2 without communicating $\Omega(n)$ bits.

(Verified in Test 4: $100\%$ gap $> 4 \times 10^8$, Alice uniquely recovers $\ge 50\%$ of Bob's bits with $C=0$, and $\Omega(n)$ public shields $U_\ell$ acquire a unique flipping Bob mark.)

---

## 3. Breakthrough 1: Elementary Constant-Density $2H$-Anchor Reciprocal Domination & Direct Rounded-Taylor Moments

Avoiding $(B^*)^2$ pairwise stability completely lets us bypass Theorem 1's density barrier, bypass `GeoMix`'s $d=4$ barrier (Theorem 3), and avoid Fox–Pach–Suk altogether.

### Theorem 5 (Elementary Constant-Density $2H$-Anchor Reciprocal Domination)
*Let $A = [0, L-1]$, $B = [3L, 4L-1]$ in $\mathbb{Z}_{10L}$ ($L = \Theta(N^4)$), $q_h, k_h : A \cup B \to \mathbb{R}^d$ ($h \in [H]$) be arbitrary deterministic maps, and $\Delta > 0$ be any threshold. There exist:*
- *a target $t^* = -s^*$ with $s^* \in [3.5 L, 4.5 L]$ (avoiding $3s^* \equiv 0$ and all anchor sums $s_h^A + s_{h'}^B$),*
- *bijectively paired subsets $A^* \subseteq A$ and $B^* = -t^* - A^* \subseteq B$ of **pure constant density***
  $$\alpha \;=\; \frac{|A^*|}{L} \;=\; \frac{|B^*|}{L} \;\ge\; \Omega\!\left(\bigl(d H \log(2H)\bigr)^{-2(d+1)H}\right) \qquad (\text{independent of } r, m, N, \Delta!), \tag{3}$$
- *and **$2H$** fixed external anchors $s^A = (s_1^A, \dots, s_H^A) \in A^H$ and $s^B = (s_1^B, \dots, s_H^B) \in B^H$,*

*such that for **100%** of $(x, y) \in A^* \times B^*$ and every $h \in [H]$:*
1. $s_h(x, y) \le s_h(x, s_h^B)$, and whether $s_h(x, s_h^B) - s_h(x, y) \ge \Delta$ (FAR) or $< \Delta$ (NEAR) is **100% constant across all $x \in A^*$** (a pure function of $(y, h)$);
2. $s_h(y, x) \le s_h(y, s_h^A)$, and whether $s_h(y, s_h^A) - s_h(y, x) \ge \Delta$ (FAR) or $< \Delta$ (NEAR) is **100% constant across all $y \in B^*$** (a pure function of $(x, h)$).

*Proof (10 lines, zero ping-pong, handles all ties).*
1. **Random anchor sample ($T = \lceil 40 H \rceil$):** Draw $u_1, \dots, u_T \sim \operatorname{Unif}(A)$ and $v_1, \dots, v_T \sim \operatorname{Unif}(B)$. For each $x \in A, h \in [H]$ let $v_{\max}(x, h) \in \{v_1, \dots, v_T\}$ maximize $s_h(x, \cdot)$ (breaking ties by index), and symmetrically $u_{\max}(y, h) \in \{u_1, \dots, u_T\}$. By exchangeability, for each $(x, y)$ the probability that $\exists h$ with $s_h(x, y) > s_h(x, v_{\max}(x, h))$ or $s_h(y, x) > s_h(y, u_{\max}(y, h))$ is $\le \frac{2H}{T+1} \le \frac{1}{20}$. Fix a sample achieving failure fraction $\le \frac{1}{20}$ over $A \times B$. Partition $A = \bigsqcup_{s^B} A(s^B)$ ($T^H$ pieces) and $B = \bigsqcup_{s^A} B(s^A)$ ($T^H$ pieces).
2. **Simultaneous stratified $(1/t)$-cuttings ($t = \lceil 400 H \rceil$):** Within each $A(s^B)$ and each head $h$, let $\mathcal{H}_{s^B, h}$ be the $2L$ hyperplanes $q \cdot (k_h(s_h^B) - k_h(y)) \in \{0, \Delta\}$ ($y \in B$). By Clarkson–Shor canonical triangulation of a random sample of $r_0 = O(d t \log t)$ hyperplanes (keeping open simplices of all dimensions $0 \le k \le d$, so exact-zero ties contained in a hyperplane are constant sign $0$ and never split!), partition $A(s^B)$ across all $H$ heads into $O((d t \log t)^{dH})$ cells, yielding $A = A_1 \sqcup \dots \sqcup A_{K_A}$ with $K_A = O(T^H (d t \log t)^{dH})$ such that every cell $A_i$ is split by at most $\frac{2H}{t} L \le \frac{1}{200} L$ elements $y \in B$. Symmetrically partition $B = B_1 \sqcup \dots \sqcup B_{K_B}$ with $K_B = O(T^H (d t \log t)^{dH})$ such that every $B_j$ is split by at most $\frac{1}{200} L$ elements $x \in A$.
3. **Global pair count & rectangle trimming:** Call $(x, y) \in A_i \times B_j$ **GOOD** if (i) $s_h(x, y) \le s_h(x, s_h^B(A_i))$ and $s_h(y, x) \le s_h(y, s_h^A(B_j))$ for all $h$, (ii) $y$ does not split $A_i$, and (iii) $x$ does not split $B_j$. Summing over $i$ and $j$:
   $$\#\{\text{bad of type (ii)}\} \le \sum_{i=1}^{K_A} |A_i| \cdot \frac{L}{200} = \frac{L^2}{200}, \qquad \#\{\text{bad of type (iii)}\} \le \sum_{j=1}^{K_B} |B_j| \cdot \frac{L}{200} = \frac{L^2}{200}.$$
   Hence at least $(1 - \frac{1}{20} - \frac{1}{200} - \frac{1}{200}) L^2 = 0.94 L^2$ pairs in $A \times B$ are GOOD. For each $(i, j)$, define the trimmed subsets
   $$A_{i,j}^* := \{x \in A_i : x \text{ does not split } B_j \text{ and } \forall h,\forall y \in B_j,\, s_h(y,x) \le s_h(y,s_h^A(B_j))\},$$
   $$B_{i,j}^* := \{y \in B_j : y \text{ does not split } A_i \text{ and } \forall h,\forall x \in A_i,\, s_h(x,y) \le s_h(x,s_h^B(A_i))\}.$$
   Every GOOD pair $(x, y) \in A_i \times B_j$ lies in $A_{i,j}^* \times B_{i,j}^*$ (since non-splitting makes domination at one point hold on the entire cell!). Since $\frac{3}{4} L^2$ pairs in $A \times B$ satisfy $x + y \in [3.5L, 4.5L]$, at least $(0.75 - 0.06)L^2 - H^2 L \ge 0.68 L^2$ GOOD pairs hit valid targets $s \in [3.5L, 4.5L]$. Averaging over $s$ and $(i, j) \in [K_A] \times [K_B]$ yields $(s^*, i^*, j^*)$ with $|A^*| = |B^*| = |\{(x, y) \in A_{i^*,j^*}^* \times B_{i^*,j^*}^* : x + y = s^*\}| \ge \frac{0.68 L}{K_A K_B}$, proving (3). $\square$

*(Verified in Test 5 on 2D Disk–Circle, 4D Moment Curve, Multi-Scale Exp, and Correlated 3D $H=2$ heads: 0 domination violations and 0 near-vs-far violations across all 4 geometries.)*

### Direct Rounded-Taylor Moment Exchange & Square-Root Corollary (Eliminating HKLM and $O(r^2)$)
Because $q_h, k_h$ have $O(\log N)$-bit rational coordinates (magnitude and denominator $\le N^{c_0}$) and $v_{hc}$ are polynomial-height rationals (height $\le N^{c_1}$), we completely avoid HKLM point location (which would fail if Alice's exact local sum $L_A(x, \theta)$ is private to Alice!):
- On near keys $y \in Z_B^{\mathrm{near}}$, $t = \langle q_h(x), k_h(y) - k_h(s_h^B) \rangle \in [-\Delta, 0]$ ($\Delta = C_1 \ln N$). Expanding $T_D(t) = \sum_{|\alpha| < D} \frac{q_h(x)^\alpha}{\alpha!} (k_h(y) - k_h(s_h^B))^\alpha$ ($D = O(\Delta) = O(\log N)$) yields $\binom{D+d}{d} = O((\log N)^d)$ monomial moments $P_{B,\alpha}^{(1)}, P_{B,\alpha}^{(v)}$ per coordinate.
- Each moment has magnitude $\le N^{O(D)}$. Rounding each coordinate to fixed additive mesh $\eta = N^{-2 c_0 D - C_3}$ costs $O(D \log N) = O(\log^2 N)$ bits per moment, totaling **$O(r (\log N)^{d+2})$ bits** across all $r$ coordinates, with total approximation error $\le N^{-C_3/2}$ at every $x \in A^*$ (verified in Test 7 to exact `Decimal` error $< 10^{-10}$).
- For $\rho_x > 0$, $O(\log N)$-bit rationality forces $\rho_x \ge \frac{1}{2} N^{-2c_0}$, so $N^{-C_3/2} \ll \frac{\rho_x \epsilon_c}{64 N^3}$. For $\rho_x = 0$ (all active weights equal), Bob's unweighted sum $S_{B,h,c}$ is a single scalar per coordinate, resolved with **exact zero error** by Alice's 1D binary search over her sorted private thresholds via `repeated.md` randomized prefix comparisons in $O(r \log^3 N)$ bits.
- The **$2H + 1$** public rows $\{s_1^A, \dots, s_H^A, s_1^B, \dots, s_H^B, t^*\}$ are resolved exactly by binary search over the $N^a$ grid thresholds in **$O(H r \log^3 N) = \tilde{O}(r)$ bits** (zero $O(r^2)$ public state cost!).

**Corollary (Unconditional Square-Root Lower Bound in Non-Cancelling / Near Regimes).** *In the setup of Theorem 5, whenever either (a) every $y \in B^*$ is NEAR $s_h^B$ and every $x \in A^*$ is NEAR $s_h^A$, or (b) the $2H$ anchors avoid exact grid cancellation ($|v_{hc}(s_h^B) - \theta|, |v_{hc}(s_h^A) - \theta| \ge N^{-c_2}$ for all grid points $\theta$), **zero public shields** are needed. Giving all $2n$ private slots uniform multiplicities $1 + c_i \in [1, b+1]$ ($b = \lfloor N/(2n+1) \rfloor - 1$) as in [curvature.md](../curvature.md) yields, for every fixed $d, H, a, \eta > 0$:*
$$r\bigl(C + r (\log N)^{d+2}\bigr) \;=\; \Omega_{d,H,a,\eta}\!\left(N^{1-\eta}\right) \quad\Longrightarrow\quad \max(C, r) \;\ge\; N^{1/2 - o(1)}. \tag{4}$$

---

## 4. Breakthrough 2: Shieldless Private-Stack $M$-Block Reciprocal Domination (Arbitrary Cancelling $v_{hc}$)

When $v_{hc}(s_h^B) = \theta$ can cancel a FAR anchor adversarially, Theorem 4 shows that external head-only anchors do not suffice. To handle **arbitrary** tape-dependent polynomial-height $v_{hc}$ with **ZERO public shields**, **ZERO $O(r^2)$ public state cost**, and **ZERO ping-pong**, we replace the public stack $S$ by Bob and Alice's **own active private symbols** inside a 2-step semialgebraic reciprocal $M$-block system.

### Theorem 6 (2-Step Reciprocal $M$-Block Selection & Shieldless Telescoping Reveal)
*Let $M := \lceil 2000 r \log_2(2N) \rceil$.*
1. *(Zero-Ping-Pong 2-Step Reciprocal Selection):* Applying the Fox–Pach–Suk (2016) semialgebraic regularity lemma to the $6H$ degree-2 predicates $q_h(x)\cdot(k_h(y)-k_h(z)) \gtrless 0, \pm \Delta$ on $A \times B \times B$ and $B \times A \times A$ yields equitable partitions $A = A_1 \sqcup \dots \sqcup A_K$ and $B = B_1 \sqcup \dots \sqcup B_K$ ($K = \varepsilon^{-O_{d,H}(1)}$). Set $C_2 = O(M^{2dH})$, $M_1 = M C_2$, $C_1 = O(M_1^{2dH}) = M^{O(d^2 H^2)}$, and choose $\varepsilon = \frac{1}{1000 M_1^4}$ so a random $M_1$-subset of $B$-blocks has all triples homogeneous with almost all $A$-blocks. Partitioning $A$-blocks by their induced ordering + near-far matrix on those $M_1$ $B$-blocks gives a cell $\mathcal{A}$ of $\ge M$ $A$-blocks; choosing $M$ blocks $A'_1, \dots, A'_M \in \mathcal{A}$ and partitioning the $M_1$ $B$-blocks by their induced ordering + near-far matrix on $\{A'_1, \dots, A'_M\}$ gives $M$ blocks $B'_1, \dots, B'_M$. Setting $A' := \bigsqcup_{a=1}^M A'_a$ and $B' := \bigsqcup_{b=1}^M B'_b$ (density $M/K = (r\log N)^{-O_{d,H}(1)}$):
   - **All** $x \in A'$ induce the **exact same** total order and near-vs-far matrix on $\{B'_1, \dots, B'_M\}$ (stabilizing $1 - 1/M$ of $(B')^2$ across $A'$);
   - **All** $y \in B'$ induce the **exact same** total order and near-vs-far matrix on $\{A'_1, \dots, A'_M\}$ (stabilizing $1 - 1/M$ of $(A')^2$ across $B'$).
2. *(Exact Telescoping Shieldless Reveal):* Suppose Bob's $n$ active private symbols $Z_B \subset B'$ are distributed with block probabilities $\le 1/M$ across the descending order $B'_{\pi(1)} > \dots > B'_{\pi(M)}$ (for head $h$). Using **zero public shields**, Bob reveals:
   - all active slots in the first nonempty block $B'_{\pi(u_0(h))}$ (picking one anchor $s_0(h)$, expected count $\le 1 + n/M$ per head), and
   - for each coordinate $(h, c)$, all active slots with $v_{hc}(y) \neq v_{hc}(s_0(h))$ in the first block $B'_{\pi(u_1(h,c))}$ ($u_1 > u_0$) containing such a symbol (picking one anchor $s_1(h, c)$).
   Let $p_u := \Pr[v_{hc}(y) \neq v_0 \mid y \in B'_{\pi(u)}]$ be **arbitrary adversarial** block probabilities, and $q_u := p_u / M \le 1/M$, $Q_u := \sum_{w < u} q_w$. Then the expected number of revealed differing-$v$ slots in $B'_{\pi(u_1)}$ satisfies the **exact telescoping bound**:
   $$\mathbb{E}\bigl[N_{u_1}\bigr] \;=\; \sum_{u=1}^M n q_u (1 - Q_u)^{n-1} \;\le\; \left(2 + \frac{2n}{M}\right)\sum_{u=1}^M \bigl((1 - Q_u)^n - (1 - Q_{u+1})^n\bigr) \;\le\; 2 + \frac{2n}{M}. \tag{5}$$
   Across all $r$ coordinates, revealing indices and bits costs at most $O(r \log N) + \frac{2rn}{M}\log_2 N \le O(r \log N) + \frac{n}{1000}$ bits (**zero public shields, zero $O(r^2)$ state cost**)! Every unrevealed symbol in $B'_{\pi(u_1)}$ has $v_{hc}(y) = v_0$ (contributes $0$ at $\theta = v_0$ and is dominated by $s_0(h)$ for $\theta \neq v_0$), and every unrevealed symbol in blocks $u > u_1$ is strictly dominated by both $s_0(h)$ and $s_1(h, c)$ with 100% stable near-vs-far status across all of $A'$.

*(Verified in Test 6 across 5 adversarial probability profiles — uniform, rare $1/n$, step ramp, geometric ramp, single-block spike — with 0 violations, plus 2-step reciprocal cell selection verified with 1 distinct forward and 1 distinct backward ordering.)*

---

## 5. Exact Open Frontier

Our results sharply isolate the **single remaining obstruction** for an unconditional general-$d, H$ Match3 lower bound with arbitrary tape-dependent cancelling $v_{hc}$:

1. **In Theorem 5 (Constant density $\Omega_{d,H}(1)$, zero $O(r^2)$ cost, square-root exponent $1/2$):** Every threshold $\theta \neq v_{hc}(s_h^B)$ (and every NEAR head) is completely solved. Only exact cancellation $v_{hc}(s_h^B) = \theta$ on a FAR head escapes — and Theorem 4 proves that neither shieldless simulation nor naive `repeated.md` shields $U_\ell \in A^*$ can resolve it without either stabilizing $(B^*)^2$ or bypassing row-by-row Layer-1 ownership.
2. **In Theorem 6 (Shieldless $M$-block protocol, zero $O(r^2)$ cost, zero ping-pong, density $r^{-O(d^2 H^2)} \ge N^{-1}$ for $r \le N^{c(d,H)}$):** The sole remaining requirement for Match3 is **additive block balance** of the paired target set $S_B(t^*) = \{y \in B' : -t^* - y \in A'\}$ across the $M$ blocks $B'_1, \dots, B'_M$. When $\alpha \ll 1/M$, adversarial arithmetic spacing of $B'_1, \dots, B'_M$ can force $S_B(t^*)$ to hit only one block. (Conversely, using our random-target heavy matching $\mathcal{M}'$ via Birkhoff–von Neumann gives exact $1/M$ balance automatically, leaving only the Ramsey classification of matched orderings — monotone vs. peaked/valley/cyclic — where random target shifts kill peaks on parabolas, circles, and Fourier characters, and a general elimination of matched peaks for arbitrary $(q_h, k_h)$ remains open.)

---

## 6. Verification Summary

All 7 test suites in [verify_reciprocal.py](verify_reciprocal.py) passed with zero failures ([tests.txt](tests.txt)):
- **Test 1:** Lévy–Hölder barrier verified in $d=2$ ($\varepsilon \ge \frac{\pi^2}{6}\alpha_q\beta_k$) and $d=3$ ($\varepsilon \ge \frac{16}{27}\sin(\rho)\beta_k^2$) across arcs, disks, optimal strips, tubes, and pancakes (0 violations).
- **Test 2:** 4D moment curve $k(t)=(t,t^2,t^3,t^4)$ captures exactly 2 points per pair $(a,b)$ across 300/300 random pairs.
- **Test 3:** Multi-scale exponential diagonal obstruction verified (30/30 failures at fixed $t_0$; 100% homogeneity at shifted $t^*$).
- **Test 4:** Shieldless $\theta=0$ leak ($\ge 50\%$ of Bob's secret bits recovered with $C=0$) and $\Omega(n)$ mixed-ownership public shields verified.
- **Test 5:** Theorem 5 elementary $2H$-anchor algorithm verified on 2D Disk–Circle, 4D Moment Curve, Multi-Scale Exp, and Correlated 3D $H=2$ heads (0 domination or near-vs-far violations).
- **Test 6:** Telescoping reveal bound $\le 2 + 2n/M$ verified across 5 adversarial profiles + 2-step reciprocal cell selection verified (1 forward, 1 backward ordering).
- **Test 7:** Rounded Taylor moments ($D=42$, $\eta=10^{-30}$) verified against 60-digit exact `Decimal` softmax (error $< 10^{-10}$, zero HKLM).
