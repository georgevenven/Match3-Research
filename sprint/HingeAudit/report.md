# Independent Audit of `sprint/shifted_groups.md`

Target: [`sprint/shifted_groups.md`](../shifted_groups.md) and its cross-references [`sender_groups.md`](../sender_groups.md), [`opposite.md`](../opposite.md), and [`curvature.md`](../curvature.md).
Independent verification script and log: [`audit_tests.py`](audit_tests.py), [`audit_tests.txt`](audit_tests.txt).

---

## 1. Overall Validity & Model Scope

**Verdict:** The core proof of `shifted_groups.md` is **mathematically sound** under its stated hypotheses, modulo a minor citation imprecision on Anderson's Theorem 4.1 (exact exponent vs. distal density) and two tiny technical cleanups (padding degenerate $|S|<2$ samples; noting $c_1 \ge d+3$).

**Scope check — "fixed embedding with arbitrary randomized queries and keys and growing heads":**
- **Valid** when the sender embedding $u:[M]\to\mathbb R^d$ is **fixed (tape-independent)**, queries $q_x$ and biases $c_x$ are arbitrary randomized functions of $(x, \text{tape}, \text{head})$, key maps are **randomized affine maps** of $u(y)$, i.e. $k_h(y) = W_K^{(h)} u(y) + b_K^{(h)}$ (absorbed into $q_x, c_x$ as in `sender_groups.md`), values are tape-dependent affine maps $v_y = b + w\cdot u(y)$ (sender-only, no $x$-dependence), and the number of heads **grows** ($H \le r$).
- **Not valid** if keys $k_h(y)$ are *arbitrary* (nonlinear/non-affine in fixed $u(y)$) randomized functions of $(y, \text{tape})$, or if randomized sender-only score biases vary non-affinely across $y$, or if $v_y$ depends on $x$: Section 1 partitions $u(y)$ before sampling the tape, Section 3 requires $\operatorname{rank}(q_x\cdot(u(y)-u(y_0)))\le d$, and Section 4 expands in fixed monomials of $u(y)$.

---

## 2. Detailed Critique

### 2.1 Rank / Hinge Interlacing (Section 3)
- **Correctness:** Verified in full (and tested in `audit_tests.py` Test 2).
  - From $e^{-\Delta} D_s \le D_y, D_{y_0} \le D_s$ we get $|q_x\cdot(u(y)-u(y_0)) + \log(1+e^{A_y-B_x})|\le \Delta$, and $0 < \log(1+e^t)-(t)_+ \le \log 2$ gives uniform approximation of $(A_y-B_x)_+$ within $E=\Delta+\log 2$ by a rank-$\le d$ matrix.
  - The tent combination $F(t) = \frac{b_3-b_2}{b_3-b_1}(t-b_1)_+ + \frac{b_2-b_1}{b_3-b_1}(t-b_3)_+ - (t-b_2)_+$ vanishes outside $[b_1,b_3]$, has $\ell_1$ weight sum $2$, and satisfies $\max(F(a_1), F(a_2))\ge K/2$. Thus column-combining the rank-$\le d$ approximant has entrywise error $\le 2E$, and $K=8(d+1)E$ yields strict diagonal dominance ($K/2-2E = (4d+2)E > 2dE$), contradicting rank $\le d$.
  - Counting the greedy sequence: $d+1$ disjoint strings separated by 1 skipped element require $6d+5$ elements starting from $B$, or $6d+6$ with an initial skip of $A$; thus the greedy sequence has $\le 6d+5$ elements.
  - The block dichotomy ($A_i \le B_j + K$ or $A_i \ge B_j - K$ for all $A_i$ in a block) holds for all three positions of $B_j$, including exact ties $A_i = B_j$.
  - Both score types $s_x(y)$ and $s_x(y)+\log r_y$ have range $\le \Delta+K+\log 2$ on their respective blocks, and both partitions ($v_z < \min_G v_y$ and $v_z > \max_G v_y$) are purely public.
- **Sharpenings:**
  1. **Overlapping string endpoints ($6d+5 \to 4d+5$):** Since $F^{(r)}(t)=0$ for all $t\ge b_3^{(r)}$ and $F^{(r+1)}(t)=0$ for all $t\le b_1^{(r+1)}$, setting $b_1^{(r+1)}=b_3^{(r)}$ (no skipped element between strings) keeps the $(d+1)\times(d+1)$ matrix **strictly diagonal**! Then $d+1$ strings require $4d+5$ elements starting at $B$ (or $4d+6$ with an initial $A$-skip), tightening the block bound from $6d+5$ to **$4d+5$**.
  2. **Tighter gap constant ($8(d+1)E \to 4(d+1)E + \varepsilon$):** Strict diagonal dominance only needs $K/2 - 2E > 2dE \iff K > 4(d+1)E$. Centering $\log(1+e^t) - \frac{1}{2}\log 2$ also lowers $E$ from $\Delta+\log 2$ to $\Delta+\frac{1}{2}\log 2$.
  3. **Separate score/value embeddings:** If $u=(u_{\text{score}}, u_{\text{val}})\in\mathbb R^{d_s+d_v}$, the rank matrix only uses $u_{\text{score}}$, so Section 3 needs only $4d_s+5$ blocks (while Section 1 still lives in $\mathbb R^{d_s+d_v}$).

### 2.2 Secondary Draw Adaptivity (Section 2)
- **Correctness:** Valid (verified in `audit_tests.py` Test 1 across heavy ties, duplicates, single outliers, and $10^{-150}$ value gaps).
  - For a fixed opposite receiver $x$, tape, and read, $(z,s)$ are chosen solely from the $T$ reference representatives and their fixed continuous tie priorities $\pi_1,\dots,\pi_T$. Hence the five tests ($W_y \lessgtr W_z, e^{-\Delta}W_z$; $D_y \lessgtr D_s, e^{-\Delta}D_s$; $v_y \lessgtr v_z$) are fixed **independently of $G$**.
  - On all $T+1$ i.i.d. draws $(I_0,\pi_0),\dots,(I_T,\pi_T)$, the two record indices $j_1, j_2$ are $S_{T+1}$-equivariant, so $\Pr[0\in\{j_1,j_2\}]\le 2/(T+1)$. Crucially, using the **same** tie priorities $\pi_1,\dots,\pi_T$ when selecting $(z,s)$ from $\{1,\dots,T\}$ ensures that deleting $0\notin\{j_1,j_2\}$ leaves $z$ (hence $v_z$, $D_y$, and $s$) **identically unchanged**, even under with-replacement collisions or ties in $W$ with unequal $v$.
  - $D_s = W_s|v_s-v_z| \le W_s|v_s-\theta| + W_z|v_z-\theta| \le 2R_\theta$ holds universally without any spacing lower bound.
  - Because Alice's and Bob's draws (including their tie priorities $\pi^{(1)}, \pi^{(2)}$) are mutually independent, the two-sided averaging in `sender_groups.md` Section 2 carries over cleanly.

### 2.3 Cuts, Conditioning, Precision & Cross-References (Section 4)
- **No hidden spacing dependence:** Verified across `sender_groups.md`, `opposite.md`, and `curvature.md`:
  - `shifted_groups.md` eliminates `opposite.md` (2) (which needed $N^{-a}\epsilon$ value spacing) via $D_s \le 2R_\theta$. Since no $N^{2a}$ factor appears in the basis evaluation bound ($4R_\theta$), $\xi = N^{-4a-16}$ already suffices (vs. $N^{-8a-35}$).
  - The max-volume basis of shifted features $\{u^\alpha(\log r_y)^\beta / r_y,\ u^\alpha(\log r_y)^\beta v_y / r_y\}$ is purely linear-algebraic over $\mathbb R$: expansion coefficients lie in $[-1,1]$ and sum coordinates in $[-N,N]$ regardless of how large $1/r_y$ is, and $|\Lambda_x(\phi(y_j))| = |e^{a_*}P_l(a_x(y_j)-a_*)(v_{y_j}-v_z)/r_{y_j}| \le 4R_\theta$ (verified at $r_y = 10^{-50}$ in Test 3).
  - For the first part $W_y(v_z-\theta)$, $(v_z-\theta)$ is $y$-independent, so only monomials in $u(y)$ (no products with $v_y$) are needed.
  - **Small-spread branch (`opposite.md` §3 + `curvature.md`):** A single max-volume basis of occupied $u(y)-u(\text{target})$ per side ($O(d\ell)$ bits total) serves all growing heads simultaneously. Occupied symbols depend only on $(X,Y)$, not counts $c$. `curvature.md` scales $\lambda = \rho \Delta_{\text{val}} e^{-2B} N^{-2a-4}$ linearly with $\Delta_{\text{val}}$ and uses only the **upper** bound $\Delta_{\text{val}} \le N^a\epsilon$.
  - **Count-cube conditioning & repairs (`opposite.md` §4 + `curvature.md`):** Because $|\widehat S(c,\theta) - S(c,\theta)| \le N^{-4a-14}R_\theta$ holds deterministically for all $c$, the event "cut $\theta$ unresolved" implies the transcript-independent event $|f(c)-\theta|\le G N^{-2a-6}$. Thus the count-cube bound $N^{o(1)}/(b+1)$ is never conditioned on rounded messages or unresolved cut lists. Adaptive repair queries use fresh public coins on the public universe of $\le 2^n$ subtotals per side, capped at $cn/3$ bits.
  - **Zero-radius & exact ties:** When $R_\theta = 0$, $v_z=v_s=\theta \implies D_s = 0 \implies v_y=\theta$ on $G$ (non-exceptional), so Bob's contribution is identically $0$ and the zero-radius interval settles equality exactly.
  - **Polylog constant:** Shifted features have dimension $2\binom{d+1+l}{d+1} = O_{a,d}(\ell^{d+1})$, costing $O_{a,d}(\ell^{d+2})$ bits per read; hence $c_1$ in `sender_groups.md` must satisfy $c_1 \ge \max(11, d+3)$.

### 2.4 External Geometric Input from Anderson (Section 1)
- **Citation imprecision (distal density vs. exact exponent):** Anderson (`arXiv:2104.07769`) Theorem 4.1 for an o-minimal expansion of a *group* only asserts **distal density $\le 2|x|-2$**, i.e., the infimum of exponents is $\le 2d-2$. By Anderson's own Problem 2.12, distal density $t$ is not known in general to be attained at exact exponent $t$ (only $t+\varepsilon$ for all $\varepsilon>0$).
  - *Impact:* Even exponent $2d-2+\varepsilon$ suffices for `shifted_groups.md` (1) and `sender_groups.md` (1) (taking $\varepsilon = \eta/10$ for any fixed $\eta>0$).
  - *Exact fix:* Invoke that $\mathbb R_{\exp}$ is an o-minimal expansion of a **real closed field** (Wilkie), where Chernikov–Galvin–Starchenko (2020, Selecta Math., Theorem 4.1) gives an **exact** exponent-$2$ distal cell decomposition at $d_0=2$; feeding $d_0=2, r=2, k=2$ into Anderson Theorem 3.1 gives exact exponent $2(d-2)+2 = 2d-2$ for all $d\ge 2$.
- **Minor details:**
  - Pad any degenerate with-replacement sample $|S|<2$ with one dummy representative from $\mathcal H$ to meet $|S|\ge 2$.
  - At $d=1$, $e^{qu}|b+wu|-a_0=0$ has $\le 3$ real roots (Rolle's theorem; Test 5), so sorting the $L$ points into $J$ contiguous blocks gives crossing fraction $O(1/J)$ directly without Wilkie, Anderson, or any $\ell$ factor.
  - At $d=2$, 2D vertical decomposition of $m$ curves $b+w\cdot u = \pm a_0 e^{-q\cdot u}$ directly gives $O(m^2)$ trapezoids ($\kappa=2$) without Anderson.

---

## 3. Achieving Exponent $\kappa = 3$ in $d = 3$ (Restoring $N^{1/2-o(1)}$ without Value Spacing)

### 3.1 Why Simpler Approaches Fail (Test 4)
1. **Affine-only partitions fail:** Putting $L/2$ points on $y=e^{-x}$ and $L/2$ on $y=1.01e^{-x}$ forces an affine partition to pair them, so $\exp(x)y - 1.005$ crosses **all $J/J$ groups**.
2. **Polynomial partitioning fails:** For any degree $D$, $\{x^a e^{-bx} : a+b\le D\}$ is a Chebyshev system of size $\binom{D+2}{2}$, so a degree-$D$ polynomial $P(x,y)$ can have $\binom{D+2}{2}-1 = \Theta(D^2)$ sign changes along a single curve $y=e^{-x}$ (matching the $O(D^2)$ cells of $\mathbb R^2\setminus Z(P)$).

### 3.2 Optimal $\kappa = 3$ in $d = 3$ via 3D Vertical Decomposition
We replace Anderson's $2d-2 = 4$ in $d=3$ with a self-contained **3D vertical decomposition** of the family $\mathcal F = \{\exp(q\cdot u)|b+w\cdot u|-a_0,\ b'+w'\cdot u\}$ in $\mathbb R^3$:

1. **Finite-pattern reduction & strict general position:** By Wilkie's theorem ($\mathbb R_{\exp}$ is o-minimal, hence NIP/finite VC-dimension $V$), Sauer–Shelah gives $|\mathcal H|\le O(L^{2V}) = N^{O(1)}$ representative tests. Split each ternary sign into two strict shifts $f\pm\delta_0$ avoiding all $L$ points (for $a_0\pm\delta_0 \le 0$ this reduces to the affine test $b+w\cdot u \lessgtr 0$; for $a_0'>0$ its zero set is the disjoint union of two smooth surfaces $b+w\cdot u = \pm a_0' e^{-q\cdot u}$). Generically perturb parameters in $\mathcal H$ preserving strict signs on all $L$ points so all intersections are transverse and no 4 surfaces meet.
2. **Sheet decomposition (verified in Test 5):** For each surface $b+w\cdot u = a_0' e^{-q\cdot u}$ with $w_3, q_3 \ne 0$, the vertical derivative $\phi'(z) = w_3 + a_0' q_3 e^{-q\cdot u}$ vanishes at most once:
   - If $w_3 q_3 > 0$, it is a single global smooth graph $z = f(x,y)$ over $\mathbb R^2$.
   - If $w_3 q_3 < 0$, the critical locus $\phi'(z)=0, \phi(z)=0$ projects to a **single straight fold line** $\beta \subset \mathbb R^2$, dividing $\mathbb R^2$ into an empty half-plane and a half-plane carrying exactly **two** smooth $xy$-monotone sheets $z = f_\pm(x,y)$.
3. **3D Vertical Decomposition of any $m$-sample $S \subseteq \mathcal H$:**
   - **Step 1 ($z$-walls):** Erect $+z$ and $-z$ vertical walls from every pairwise intersection curve $\gamma_{ij} = f_i \cap f_j$ ($O(m^2)$ curves) and fold line $\beta_i$ ($O(m)$ lines) until hitting the immediately adjacent sheet above/below. Each resulting 3D cell $C = \{(x,y,z): (x,y)\in R_C,\ f_{\text{bot}}(x,y) < z < f_{\text{top}}(x,y)\}$ has its 2D base boundary $\partial R_C$ formed by projections of walls going UP from floor curves $\gamma_{\text{bot},b}$ (or $\beta_{\text{bot}}$) and DOWN from ceiling curves $\gamma_{\text{top},c}$ (or $\beta_{\text{top}}$).
   - **Vertex count across all base regions $R_C$:**
     - *Floor-floor / ceiling-ceiling vertices:* Triple points $f_a=f_b=f_c$. By o-minimality of $\mathbb R_{\exp}$ (or Khovanskii's Pfaffian theorem), any 3 sheets meet in $\le s_0 = O(1)$ points, giving $O(m^3)$ vertices.
     - *$x$-extrema of $\partial R_C$:* Each $\pi(\gamma_{ij})$ has $O(1)$ $x$-extrema, each incident to $\le 4$ cells, giving $O(m^2)$ points.
     - *Floor-ceiling crossings (vertical visibility pairs):* At an intersection of $\pi(\gamma_{\text{bot},b})$ and $\pi(\gamma_{\text{top},c})$ on $\partial R_C$, the open vertical segment $((x,y,z_1),(x,y,z_2))$ is empty of all other sheets, so $((x,y), z_2)$ is a **breakpoint of the lower envelope** of the $O(m)$ partial curves $\{f_k|_{\pi(\gamma_{\text{bot},b})}\cap\{z>z_1\}\}$ on the 2D vertical wall $W_{\text{bot},b}$ above $\gamma_{\text{bot},b}$. Any two partial curves intersect in $\le s_0 = O(1)$ points (4 Pfaffian/o-minimal equations in $(x,y,z_1,z_2)$), so by Davenport–Schinzel each wall has $\le \lambda_{s_0+2}(O(m))$ breakpoints. Summing over $O(m^2)$ walls gives at most $O(m^2 \lambda_{s_0+2}(m))$ floor-ceiling crossings (and $O(m\lambda_{s_0+2}(m))$ from fold walls $\beta_i$).
   - **Step 2 ($y$-walls in each $R_C$):** Shooting $+y$ and $-y$ rays from all vertices and $x$-extrema of $\partial R_C$ partitions all $R_C$ (handling holes since every bounded hole has an $x$-extremum) into
     $$M(m) = O\!\left(m^2 \lambda_{s_0+2}(m)\right) = O\!\left(m^3 \beta(m)\right), \qquad \beta(m) = 2^{O(\alpha(m)^{s_0/2})} = o(\ell)$$
     open 3D pseudo-prisms on each of which every test in $S$ has constant strict sign.
   - **Bounded defining parameters:** Each open 3D pseudo-prism is specified by at most **8** surfaces from $S$ (ceiling, floor, top/bottom wall curves adding $\le 2$, left/right vertex boundaries adding $\le 4$) plus $O(1)$ discrete indices, giving a universe of at most $O(|\mathcal H|^8) = N^{O(1)}$ candidate prisms.
4. **Crossing fraction & lower bound in $d=3$:**
   - Sampling $m = \lfloor c(J/\beta(J))^{1/3}\rfloor$ tests makes $M(m)\le J$ and yields crossing fraction
     $$O\!\left(\frac{\ell}{m}\right) = O\!\left(\ell\,\beta(J)^{1/3} J^{-1/3}\right) \le O\!\left(\ell^2 J^{-1/3}\right).$$
   - Setting $T = \lceil r\ell^8\rceil$ and $J = \lceil (r\ell^{11})^3\rceil$ gives failure probability $O(1/(r\ell^8))$ with **$\kappa = 3$**!
   - By Loomis–Whitney on an $L^{1/3}\times L^{1/3}\times L^{1/3}$ grid, $\kappa = 3$ is **optimal** even for affine tests in $\mathbb R^3$.
   - **Result for $d=3$ without value-spacing lower bound:** $r(C+r)\le N^{1-\eta}$ and $r^6(C+r)\le N^{4-\eta}$ are incompatible for every fixed $\eta>0$, yielding the **full square-root bound**:
     $$C + r \ \ge\ N^{\min(1/2,\, 4/7)-o(1)} \ =\ N^{1/2 - o(1)}$$
     (improving `shifted_groups.md`'s $N^{4/9-o(1)}$ to $N^{1/2-o(1)}$).
5. **Improvement for all $d \ge 4$:** Feeding $d_0 = 3$ (distal cell decomposition of exponent $3+\varepsilon$ for all $\varepsilon>0$) into Anderson Theorem 3.1 ($k=2$ parameters in 1D) lowers the exponent for all $d\ge 4$ from $2d-2$ to **distal density $\le 2d-3$**, giving $r^{4d-6}(C+r) \le N^{4-\eta}$ incompatible with $r(C+r)\le N^{1-\eta}$ and
   $$C + r \ \ge\ N^{\min(1/2,\, 4/(4d-5)) - o(1)} \qquad (d \ge 3).$$

---

## 4. Summary Table: Original vs. Sharpest Version

| Dimension $d$ | Original $\kappa$ (`shifted_groups.md`) | Original $C+r$ exponent | Sharpest $\kappa$ (no spacing LB) | Sharpest $C+r$ exponent | Geometric tool |
|---|---|---|---|---|---|
| $d=1$ | $1$ | $1/2$ | **$1$** (crossing $O(1/J)$) | **$1/2$** | 1D sorting + Rolle ($\le 3$ roots) |
| $d=2$ | $2$ | $1/2$ | **$2$** | **$1/2$** | 2D vertical decomposition |
| $d=3$ | $4$ | $4/9$ | **$3$** (with $\beta(J)^{1/3}\ll\ell$) | **$1/2$** | 3D vertical decomposition + DS |
| $d\ge 4$ | $2d-2$ | $\frac{4}{4d-3}$ | **$2d-3+\varepsilon$** | **$\frac{4}{4d-5}$** | $d=3$ VD + Anderson Thm 3.1 |
