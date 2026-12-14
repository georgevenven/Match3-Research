# Adversarial Audit of `sprint/vertical.md`

## Verdict

The proof in [`sprint/vertical.md`](../vertical.md) is **sound in structure and conclusion**: for $d=3$, it improves the distal-decomposition exponent of [`sprint/shifted_groups.md`](../shifted_groups.md) from $\kappa=4$ ($C+r \ge N^{4/9-o(1)}$) to $3$ ($C+r \ge N^{1/2-o(1)}$) with no lower bound on nonzero value differences.

We found **one concrete, easily fixable technical hole** (vertical asymptotes under the "or allow unbounded intervals" option), plus a few minor rigor tightenings and simplifications. No fatal gap was found in the perturbation, o-minimality, Davenport-Schinzel, gap-boundary, chart-complexity, or model-transfer arguments. All claims and the asymptote counterexample were independently tested in [`audit_tests.py`](audit_tests.py) (output in [`test_output.txt`](test_output.txt)).

---

## 1. Concrete Hole Found (Fixable)

### Vertical asymptotes break the unbounded-interval option (lines 35, 37, 39, 59, 61)
`vertical.md` line 37 allows: *"Use only a box strictly enclosing the finitely many labelled points, with generic edges, **or allow unbounded intervals**."* Line 59 then states: *"Extend vertical lines in the base plane from vertices up and down to the next boundary... Equivalently, sweep the first coordinate, continuing each strip between consecutive bounding arcs until one of those arcs ends or a vertex is met inside the strip."*

**Counterexample from the actual Section 1 family:**
Take the $A>0$ exponential test $e^z(z+y)=1$ and the affine plane $z = x - y$, with generic vertical offsets $u_1, u_2$:
\[
F_1(x,y) = W_0(e^y) - y + u_1, \qquad F_2(x,y) = x - y + u_2.
\]
Their tie curve $T_{12}$ is
\[
y = \phi(x) = (x+\Delta u) + \log(x+\Delta u), \qquad x \in (-\Delta u, +\infty), \quad \Delta u = u_2 - u_1.
\]
- $T_{12}$ has **zero finite vertices**, **zero $x$-extrema** ($\phi'(x) = 1 + (x+\Delta u)^{-1} > 1$), and **zero vertical line segments** (so line 37's rotation rule does not trigger).
- Yet $D_{2,1} = \{F_2 < F_1\}$ equals $(-\infty,-\Delta u]\times\mathbb{R} \;\cup\; \{(x,y): x > -\Delta u,\, y > \phi(x)\}$.
- Without a vertical wall at the vertical asymptote $x = -\Delta u$: (i) extending vertical lines from *finite* vertices draws **no walls**, leaving $D_{2,1}$ **not** a pseudo-trapezoid $\{x_L<x<x_R,\; \phi_{\text{bot}}(x)<y<\phi_{\text{top}}(x)\}$; (ii) the two descriptions in line 59 are **not equivalent**; (iii) lines 39 and 61 must also include finite $x$-domain endpoints of unbounded arcs in the wall/proxy-avoidance list $\mathcal{X}$.

**Cleanest fix:** Require a fixed generic open bounding box $B = (X_-,X_+)\times(Y_-,Y_+)$ strictly enclosing the base projections of all $L$ labelled points, and drop *"or allow unbounded intervals"* (or explicitly exclude the finitely many asymptotic directions when rotating and include finite $x$-domain endpoints in $\mathcal{X}$). Inside $B$, every tie arc meets $\partial B$ transversely in $O(1)$ finite endpoints ($O(n^2)$ total), eliminating asymptotes and unbounded strips completely.

---

## 2. Detailed Point-by-Point Audit

### A. Section 1: Graph reduction & $\varepsilon$-shrinking
- **Threshold splitting ($c_0 \ge 0$)**: Exact. Splitting $c_0 > 0$ into $c_0 \pm \delta/2 > 0$ and taking the union over $\pm(w\cdot p+c)$ keeps every label strictly off every boundary; $c_0=0$ reduces cleanly to affine $w\cdot p+c$ vs $0$; $a=0$ or $w=0$ reduces to affine or constant.
- **Explicit ridge structure**: For $A = (w\cdot v)/(a\cdot v) \neq 0$, setting $t_*(\xi) = -B(\xi)/A - 1$ gives $e^t(At+B) = E(\xi)(1-u)e^u$ with $u = t - t_*$. Every sheet is a continuous ridge function of $B(\xi)/A$ plus an affine function of $\xi$, globally definable in $\mathbb{R}_{\exp}$ (note: $C^0$ with a square-root cusp along $E(\xi)=c_0$ for $A<0$, and affine on the half-plane $E(\xi) \le c_0$).
- **Necessity of $\varepsilon$-shrinking (line 26)**: Verified both analytically and numerically. Without shrinking, a label at $t_k = t_*(\xi_k)$ when $E(\xi_k) \le c_0$ produces false positives $\sim 25\%$ of the time under independent vertical perturbations ($252/1000$ in `audit_tests.py`). Minor omission: to keep *every* comparison strict at *every* label, $\varepsilon > 0$ must satisfy three finite upper bounds: $\varepsilon < \min(t_k - t_-, t_+ - t_k)$ on true labels, $\varepsilon < (t_+ - t_-)/2$ where $E > c_0$, and $\varepsilon < |t_k - t_*|$ where $E \le c_0$ and $t_k \neq t_*$. All three minima are positive, so small $\varepsilon > 0$ always works ($2246/2246$ checks exact, $0/1000$ false positives).

### B. Section 2: Generic finite perturbation & uniform o-minimality
- **Measurability & Fubini**: In $\mathbb{R}_{\exp}$ (Wilkie), the bad offset sets $B_1 \subset \mathbb{R}$, $B_2 \subset \mathbb{R}^2$, $B_3 \subset \mathbb{R}^3$ are definable (hence Borel) with $O(1)$-size fibers, so $\lambda_1(B_1)=\lambda_2(B_2)=\lambda_3(B_3)=0$. Linearly independent offset differences have a Lebesgue density, so a finite union over the $N^{O(1)}$ family has measure $0$.
- **Independent ties**: Treating tie pairs as edges in $K_M$, three offset differences $u_a - u_b$ are linearly independent iff they form a forest; the only dependent triple is a triangle ($F_i=F_j=F_k$). Hence everywhere in $\mathbb{R}^2$, ties are at most: one pair, one triple, or two disjoint pairs. Quadruple ties, triple+pair, and three disjoint pairs never occur.
- **Uniform o-minimality**: Ordinary cell decomposition of $\mathbb{R}^{P+1}$ and $\mathbb{R}^{P+2}$ with parameters first gives uniform bounds on 1D intervals/points, planar empty-interior $0$- and $1$-cells (graphs and vertical segments), and finite intersection counts, each defined by finitely many formulas in $O(1)$ parameters.
- **Quantifier-order wrinkle on rotation (line 37)**: Rotating the base axes *after* choosing offsets $u_i$ can create new $x$-extrema landing on tie intersections (only at finitely many angles $\theta$ since kinks are already in the pre-offset vertex list). Line 37 handles this safely by counting new endpoints directly, **or** one can skip rotation completely and keep fixed base coordinates $(x,y)$ with vertical $1$-cells acting as vertical walls (already noted as an alternative in line 37).
- **Optional simplification**: Avoiding the finitely many critical values of $f_i - f_j$ (via definable $C^1$ cell decomposition + definable Sard) eliminates isolated tie points and non-sign-changing tie slits completely. Without this, `vertical.md` still handles both validly (verified in Test 5b).

### C. Section 3: Davenport-Schinzel bound
- **Partial-function order**: Two interval pieces $I_\alpha, I_\beta$ intersecting at most $s_0$ times can alternate at most $s_0+3$ times (at most 2 occurrences outside $I_\alpha \cap I_\beta$), giving order $s = s_0 + 2$. Empty-envelope intervals add $O(n)$ breaks (in fact disjoint components of $\bigcup I_\alpha$ have disjoint alphabets).
- **Active-envelope tangent-contact trap closed**: Section 2 bullet 2 (strict order change at independent ties along $\gamma$) ensures no sheet can touch the active lower/upper envelope and bounce back without switching strict winners.
- **Elementary proof (lines 47-51)**: Verified completely.
  - Subset incidences $I_s(n,b) \le O_s((n+b)\log^s(2b))$: base $s=0$ gives $\le \max(n,b) \le n+b$; bisection splits shared symbols to order $s-1$ on both halves and one-sided symbols to disjoint subproblems with $\sum n_{d,k} \le n$, $\sum b_{d,k} = b$ per level.
  - Sequence bound $\lambda_s(n) = O_s(n \log^{O(s^2)}(2n))$: deleting first/last occurrences gives $\le 2n+1$ blocks of order $s-2$ (empty blocks $n_j=0$ contribute $0$), with block symbol-sets obeying $I_s(n, 2n+1)$. Empirically verified on DS2, DS3, and DS4 envelopes.

### D. Section 4: Gap boundaries, wall count, hidden labels, chart complexity
- **Gap boundaries**: Continuity forces $\partial D_{ij} \subseteq T_{ij} \cup \bigcup_{k\notin\{i,j\}}(T_{ik}\cup T_{jk})$. On any Section-3 open piece $\gamma^* \subset T_{pq}$, $L$ and $U$ are constant and no third sheet ties with $L$ or $U$ (by Section 2 bullet 2), so $\gamma^*$ borders at most **6** gaps: $(p,q),(q,p),(L,p),(L,q),(p,U),(q,U)$.
- **Disjoint vertically adjacent ties**: If $T_{ik}$ and $T_{jl}$ both bound $D_{ij}$ at $\xi_0$, no sheet lies strictly between $F_i(\xi_0)=F_k(\xi_0)$ and $F_j(\xi_0)=F_l(\xi_0)$, so $\{j,l\}$ are immediate upper neighbors of $T_{ik}$ (and $\{i,k\}$ immediate lower neighbors of $T_{jl}$); Section 2 bullet 2 records $\xi_0$ as a neighbor change on **both** curves. Thus open pieces of $\partial D_{ij}$ are pairwise disjoint.
- **No uncounted isolated boundary points**: Any isolated point of $\partial D_{ij}$ must be an isolated point of its defining $T_{pq}$ (any $1$-cell through it would exclude points arbitrarily close to it from $D_{ij}$).
- **Trapezoid/wall count**: Each vertex $v \in V_{ij}$ has at most $d^+(v)+1$ trapezoids on its right, giving $\le 2E_{ij} + V_{ij} + 1$ open trapezoids for $D_{ij}$ (even with shared $x$-coordinates), summing over all $O(n^2)$ pairs $(i,j)$ to $O(n^3 \log^{c_0}(2n))$.
- **Zero hidden labels**: Proxy labels avoid $\bigcup T_{ij} \cup \bigcup_{x_0 \in \mathcal{X}} \{x = x_0\}$ (closed, nowhere dense) while preserving every strict side of every graph in the full $N^{O(1)}$ family; coincident original labels $p_a = p_b$ are handled cleanly by pulling back group selections on the labelled multiset.
- **Chart complexity ($N^{O(1)}$)**: Every cell $V = \{(\xi,z) : \xi \in T,\, F_i(\xi) < z < F_j(\xi)\}$ is completely specified by $(F_i, F_j, \phi_{\text{bot}}, \phi_{\text{top}}, x_L, x_R)$ (at most 14 graphs from the full family + $O(1)$ branch/point indices), giving $N^{O(1)}$ possible cells.
- **Minor tightening (line 63)**: $m \asymp J^{1/3} / (\log(2J))^{c_0/3}$ already yields $\le J$ cells and crossing fraction $O(\ell^{1+c_0/3} J^{-1/3})$ (the paper's $m \asymp J^{1/3}/\log^{c_0+1}(2J)$ is more conservative and equally valid).

### E. Model Interpretation & Transfer to `shifted_groups.md` / `sender_groups.md`
- Setting $J = \lceil (r \ell^c)^3 \rceil$ with $c \ge c_0 + 10$ gives crossing fraction $O(\ell^{c_0+2} J^{-1/3}) = O(1/(r\ell^8))$, matching `shifted_groups.md` Section 2.
- Under `sender_groups.md` eq. (1) with exponent $3$: $r(C+r) \le N^{1-\eta}$ and $r^6(C+r) \le N^{4-\eta}$ give $J^2 n = O(\ell^{6c+c_1} r^6(C+r)) = o(N^4)$ and $J T^2 = O(\ell^{3c+16} r^5) = o(N^4)$, yielding $C+r \ge N^{\min(1/2, 4/7)-o(1)} = N^{1/2-o(1)}$.
- Applies to the exact two-layer position-free model of `shifted_groups.md` at $d=3$ (shared 3D sender embedding or combined key+value dimension $\le 3$; growing heads; value range $\le N^a\epsilon$; no minimum spacing between unequal values; same last-layer protocol cost $C$ and same caveat against per-weight flooring).

---

## 3. Literature Check & Simplification Assessment

We checked whether a single theorem from the literature replaces Sections 2–4 directly:
1. **O-minimal distal cell decomposition** (Chernikov–Galvin–Starchenko, *Selecta Math.* 2020; Anderson, `arXiv:2104.07769`, *JSL* 2023): applies to $\mathbb{R}_{\exp}$, but gives exponent $2d-2 = 4$ in $\mathbb{R}^3$ (too weak: $4/9 < 1/2$).
2. **O-minimal arrangement complexity** (Basu, *PLMS* 2010, `arXiv:math/0612050`): gives $O(m^3)$ cells/Betti numbers in $\mathbb{R}^3$, but does **not** refine arrangement cells into constant-description-complexity cells (missing the $N^{O(1)}$ cell-pool bound needed for the sampling union bound).
3. **Polynomial partitioning** (Guth 2015; Matoušek–Patáková 2015): **fails** for exponential surfaces $e^{a\cdot p+b}(w\cdot p+c)=c_0$. In coordinates $X=a\cdot p+b,\, Y=w\cdot p+c$, the surface is the cylinder $Y = c_0 e^{-X}$; a degree-$D$ polynomial $P(X,Y)$ can cross $Y=c_0 e^{-X}$ at $\binom{D+2}{2}-1 = \Omega(D^2)$ points (verified explicitly in `audit_tests.py` for $D=2..5$), so $P(X,Y)\prod_{j=1}^D(Z-j)=0$ cuts the surface into $\Omega(D^3)$ components rather than $O(D^2)$.
4. **Computational-geometry 3D vertical decomposition** (Chazelle–Edelsbrunner–Guibas–Sharir 1991; Sharir–Agarwal 1995, Ch. 8; Agarwal–Efrat–Sharir 2000; Agarwal–Ezra–Sharir 2023, `arXiv:2311.01597`): give $O(m^3 \beta(m))$ or $O^*(m^3)$, but are stated for semi-algebraic surfaces/patches (or bivariate functions under axioms (A1)–(A3) that still require o-minimal/perturbation verification).

**Conclusion on simplification:** Because Section 1 reduces to *entire* continuous graphs (eliminating surface-patch boundary curtains), `vertical.md`'s 1.5-page self-contained proof—once restricted to a generic bounding box $B$—is already simpler and cleaner than forcing a semi-algebraic black-box citation onto $\mathbb{R}_{\exp}$.

---

## 4. Independent Test Summary

Run via `python3 sprint/VerticalAudit/audit_tests.py` (full log in [`test_output.txt`](test_output.txt)):
- **Test 0**: Halley/Newton Lambert $W_0, W_{-1}$ verified to $< 10^{-12}$.
- **Test 1 (Section 1 reduction)**: 2,246 checks across 80 adversarial/random tests (exact boundary hits, $t=t_*$, cusps, $c_0=0$, $a\parallel w$, $\alpha<0$, coincident labels) — 100% exact; confirmed $252/1000$ false positives without $\varepsilon$-shrinking vs. $0/1000$ with shrinking.
- **Test 2 (Vertical asymptote)**: Confirmed $F_1 = W_0(e^y)-y+u_1$ vs $F_2 = x-y+u_2$ has tie $y=(x+\Delta u)+\log(x+\Delta u)$ with 0 finite vertices and vertical asymptote at $x=0.10$, cleanly capped inside $B=[-1,2]\times[-5,5]$.
- **Test 3 (Polynomial partitioning obstruction)**: Confirmed exact $\binom{D+2}{2}-1$ transverse crossings on $Y=e^{-X}$ for $D=2,3,4,5$ ($5,9,14,20$ crossings; $18,40,75,126$ 3D components).
- **Test 4 (DS elementary proof)**: Verified order drop by 2 per block and bisection $s\to s-1$ property across 7 extremal/envelope DS2, DS3, DS4 sequences.
- **Test 5 (End-to-end 3D vertical decomposition)**: On $n=8$ mixed perturbed exponential+affine sheets in $B=[-1.5,1.5]^2$: 49 triple ties, 50 neighbor changes, 51 disjoint vertically adjacent swaps, 287 vertically adjacent boundary crossings, max incident gaps $= 6$, **0 boundary violations**; slit test (Test 5b) verified; explicit $n=6$ sweep produced 258 trapezoids with 300/300 proxy cells verified constant (Test 5c).
- **Test 6 (Exponents)**: Verified $4/9 \to 1/2$ transition and $J^2 n + J T^2 = o(N^4)$ parameter balance.
