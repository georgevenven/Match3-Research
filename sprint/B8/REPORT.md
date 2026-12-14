# Sprint B8: Max/Min-Plus Geometry, Lifted Minkowski Sums, Distance Transforms, and Normalized Softmax for N-Row All-Target Boolean Match3 mod $N^4$

## 1. Problem & Model Specification
- **Task**: Given $x : \mathrm{Fin}\, N \to \{0, \dots, M-1\}$ with $M = N^4$, output at every row $i$ the Boolean $y_i = \mathbf{1}[\exists j, k \in \mathrm{Fin}\, N,\; x_i + x_j + x_k \equiv 0 \pmod M]$ (reuse convention; equivalently $t_i \in X + X$ for $t_i \in \{-x_i, M - x_i, 2M - x_i\}$).
- **Models**: `work/PosFree.lean` (`outputGrid R` = `RealHead.head`, `fixed R` = `FullHead.head`) with finite stored scalar alphabet $|S| \le 2^p$ (`work/TraceWords.lean`, `Fits S P T n B`), arbitrary shared token-local nonlinear maps `act`, and cost $W = m p H D$.
- **Target**: $W = O(N^{0.5 - \varepsilon} \operatorname{polylog} N)$, analyzing deterministic and randomized regimes separately.

---

## 2. Main Theorems & Proofs

### Theorem 1A (Symmetric Minkowski Collapse & Distance-Transform Non-Convexity)
1. **Symmetric Minkowski collapse**: For any nonlinear token-local lift $\phi : \mathbb{R} \to \mathbb{R}^d$, let $P = \{(x_j, \phi(x_j)) : j \in [N]\} \subset \mathbb{R}^{1+d}$. The support function factorizes without pair assembly:
   $$h_{P+P}(u, w) = \max_{j,k} \big(u(x_j+x_k) + \langle w, \phi(x_j)+\phi(x_k)\rangle\big) = 2 h_P(u, w).$$
   Consequently $\operatorname{conv}(P + P) = 2 \operatorname{conv}(P)$. No distinct pair $p_j + p_k$ ($x_j \ne x_k$) is ever an extreme point of $\operatorname{conv}(P + P)$, since $p_j + p_k = \frac{1}{2}(2p_j) + \frac{1}{2}(2p_k)$ with $2p_j, 2p_k \in P + P$ distinct. For 1D convex envelopes $f_P(s) = \inf\{y : (s,y) \in \operatorname{conv}(P)\}$, infimal convolution collapses to $(f_P \square f_P)(t) = 2 f_P(t/2)$, which is identically equal on YES and NO instances sharing the same bracket around $t/2$.
2. **Distance-transform biconjugate collapse**: For $D_X(a) = \min_j (a - x_j)^2$, the exact identity
   $$\tfrac{1}{2} D_{X+X}(t) = \min_{a \in \mathbb{R}} \big[D_X(a) + D_X(t-a)\big] = (D_X \square D_X)(t)$$
   holds (attained at $a^* = (t + x_j - x_k)/2$). However, $D_X(a) = a^2 - h_P(2a, -1)$ has downward cusps with derivative jump $-2(x_{r+1}-x_r) < 0$ at every Voronoi midpoint $(x_r+x_{r+1})/2$, so no $C^1$ shift can convexify $D_X$, and $(D_X \square D_X)^{**}(t) \equiv 0$ on $[2\min X, 2\max X]$ for both YES and NO instances.

### Theorem 1B (Asymmetric Lifted Minkowski Sum & Concave-Boundary Obstruction)
Lift $X \subset (0, M)$ asymmetrically to $A = \{(x_j, x_j^2, 0)\}$ and $B = \{(x_k, 0, x_k^2)\} \subset \mathbb{R}^3$.
1. Every pair $(x_j+x_k, x_j^2, x_k^2)$ is a strict extreme vertex of $\operatorname{conv}(A+B)$ (exposed uniquely by normal $(1, -\frac{1}{2x_j}, -\frac{1}{2x_k})$), while $h_{A+B}(u, w_1, w_2) = h_A(u, w_1) + h_B(u, w_2)$ remains 1-layer factorizable.
2. On the slice $K(t) = \{(y_1, y_2) : (t, y_1, y_2) \in \operatorname{conv}(A+B)\}$, Cauchy-Schwarz gives $\sqrt{y_1} + \sqrt{y_2} \ge \mathbb{E}[x_j] + \mathbb{E}[x_k] = t$ everywhere on $K(t)$, with equality iff $t \in X + X$. Testing $t \in X + X$ is minimizing the **concave** function $\sqrt{y_1} + \sqrt{y_2}$ over the convex polygon $K(t)$ (equivalently minimizing the DC function $g_t(a) = (f_X(a)-a^2)+(f_X(t-a)-(t-a)^2)$ with $\Theta(N)$ local minima).
3. **Adversarial oracle lower bound**: Placing $x_r = r\Delta$ and $y_r = t - x_r + 1$ ($r \in [N/2]$) and shifting one $y_{r^*} \mapsto t - x_{r^*}$ alters only the single vertex $y_{r^*}$; any non-cooperative support-function / extreme-point oracle algorithm requires $\Omega(N)$ adaptive queries.

### Theorem 2A (Tropical Min-Plus Zero-Detection Rank = $\Omega(N^2)$)
Let $G(x,y,z) = \min_{r=1}^R (a_r(x) + b_r(y) + c_r(z)) \ge 0$ on $X^3$ with $G(x,y,z) = 0 \iff x+y+z \equiv 0 \pmod M$ (arbitrary nonlinear $a_r, b_r, c_r$). Then every term $r$ covers at most one zero triple: $|Z_r| \le 1$.
*Proof*: Since $G \ge 0$, $a_r(x)+b_r(y)+c_r(z) \ge 0$ on all of $X^3$. If $(x_1,y_1,z_1), (x_2,y_2,z_2) \in Z_r$, then
$$0 = \big(a_r(x_1)+b_r(y_2)+c_r(z_1)\big) + \big(a_r(x_2)+b_r(y_1)+c_r(z_2)\big).$$
Nonnegativity forces $(x_1, y_2, z_1) \in Z_r$, whence $y_1 = y_2$; symmetrically $x_1 = x_2$ and $z_1 = z_2$. Thus $R \ge \Omega(N^2)$ on $X^3$ with $\Theta(N^2)$ zero triples (and $R \ge M^2 = N^8$ globally).

### Theorem 2B (Max-Plus Convex-Dual / Separating-Hyperplane Lifting = $\Omega(N)$, Deterministic & Randomized)
Suppose $H(x,y,z) = \max_{r=1}^R (a_r(x)+b_r(y)+c_r(z)) \ge 0$ vanishes on all zero-sum triples, and we use its factorizable minimax dual
$$\Phi(t; X) = \max_{\lambda \in \Delta([R])} \Big(\langle \lambda, a(t)\rangle + \min_{y \in X} \langle \lambda, b(y)\rangle + \min_{z \in X} \langle \lambda, c(z)\rangle\Big)$$
(which tests $-a(t) \in \operatorname{conv}(b(X)+c(X)) + \mathbb{R}_{\ge 0}^R$) to detect $t \in X + X$ on $N$-element sets $X \subset \mathbb{Z}_{N^4}$.
*Proof*: Fix $k = N/2$, $t = N^3$, $u_r = r$, $v_r = t - r$ ($1 \le r \le k$). For every $S \subseteq [k]$, let $X_S = \{u_r : r \in S\} \cup \{v_r : r \notin S\}$ padded with $0$'s; then $t \notin X_S + X_S$ for all $2^k$ choices of $S$. Hence each $S$ has $\lambda_S \in \Delta([R])$ with $\langle \lambda_S, a(t)\rangle + \alpha_S + \beta_S > 0$, where $\alpha_S = \min_{y \in X_S} \langle \lambda_S, b(y)\rangle$, $\beta_S = \min_{z \in X_S} \langle \lambda_S, c(z)\rangle$. Since $u_r + v_r = t$ implies $\langle \lambda_S, a(t)+b(u_r)+c(v_r)\rangle \le 0$, we obtain
$$r \in S \implies \langle \lambda_S, c(v_r)\rangle < \beta_S, \qquad r \notin S \implies \langle \lambda_S, c(v_r)\rangle \ge \beta_S.$$
Thus $\{c(v_1), \dots, c(v_k)\} \subset \mathbb{R}^R$ is shattered by affine halfspaces with normals in $\Delta([R])$ (VC-dimension $\le R$), forcing **$R \ge N/2$ deterministically**.
*Randomized*: By Yao's minimax principle and Markov's inequality, a randomized lift with error $\le 1/3$ yields a fixed lift sound on $k' \ge k/2$ pairs that separates $\ge \frac{1}{3} 2^{k'}$ subsets $S' \subseteq [k']$. By Sauer-Shelah, $\sum_{j=0}^R \binom{k'}{j} \ge \frac{1}{3} 2^{k'} \implies R = \Omega(N)$.

### Theorem 2C (Newman Rational / Cauchy Factorization & Real Gaussian Softmax Decoupling)
1. **Newman rational approximation**: $\mathbf{1}[u=0]$ on $[-3M, 3M] \cap \mathbb{Z}$ admits an $O(\log^2 N)$-pole rational approximation $\sum_{r=1}^d \frac{w_r}{u - \zeta_r}$ (vs polynomial degree $\Omega(\sqrt{M} \log N) = \Omega(N^2 \log N)$), but separating $u=0$ from $|u|=1$ forces $|\operatorname{Im}(\zeta_r)| = O(1)$ (Cauchy derivative bound). For overlapping intervals, the $N \times N$ Cauchy slice $C_{j,k} = (x_j + x_k - t - i\gamma)^{-1}$ has $\Theta(N)$ large singular values (Toeplitz symbol $\pi e^{-|\theta|}$), unlike well-separated FMM blocks ($O(\log N)$ rank); near-field FMM blocks coincide with the $\Theta(K^2)$ active block triples.
2. **Real Gaussian convolution**: $\exp(-\beta(t-x_j-x_k)^2) = \sqrt{4\beta/\pi}\int e^{-2\beta(a-x_j)^2} e^{-2\beta(t-a-x_k)^2} da$ avoids complex phases, but requires $\Omega(M)$ quadrature nodes or data-adaptive evaluation at $a = x_j$. Evaluating at $a = x_j$ via 1D parabolic Voronoi attention (`Q(t-x_j) = (-\beta, 2\beta(t-x_j), -\beta(t-x_j)^2)`) gives a 2-layer $W = O(\log N)$ solver for **single-target** Match3 (both `RealHead` and `FullHead`), but requires $N^2$ evaluations for $N$ targets.

### Theorem 3 (Adaptive Hull Refinement, Brunn-Minkowski, and Explicit Pair-Assembly Floor)
1. **Positive (lacunary regime)**: Coarse-to-fine binary hull refinement solves all-target Match3 in $W = \operatorname{polylog}(N)$ whenever the active hull-triple count satisfies $\mathcal{A}(K) \le N$ across scales (e.g., geometric sets $x_r = 2^r$, where $\mathcal{A}(K) = O(K)$).
2. **Worst-case Conv-3SUM adversary** ($x_r = r\Delta + \epsilon_r$ in $\mathbb{Z}_{N^4}$, $\Delta = \lfloor M/(N+1)\rfloor$): There are $\binom{N+1}{2} = \Theta(N^2)$ coarse-indistinguishable candidate triples $(r_1, r_2, N-1-r_1-r_2)$. Any explicit pair/triple-assembly scheme (deterministic or randomized, any Voronoi/hull/non-contiguous partition into subsets $U_i$ of size $S$) covers $\le S^2$ candidate triples per row, forcing $N S^2 \ge \Omega(N^2) \implies S = \Omega(\sqrt{N})$ (and randomized hit probability $\le O(S^2/N) = o(1)$ for $S = o(\sqrt{N})$).
3. **Depth & dimension penalties**: Multi-pass block/Fredman-Chan schemes with depth $D$ satisfy $S \ge \sqrt{N/D} \implies W = m p H D \ge \sqrt{N D} \ge \sqrt{N}$ (depth hurts $W$). Lifting to $\mathbb{T}^d$ Voronoi/grid cells increases active triples to $\ge 2^d K^2$ by Brunn-Minkowski. Dense randomized kernel sketches suffer $\operatorname{Var} = \Omega(N^2/R)$ ($R = \Omega(N^2)$); homomorphic sparse sketches lock at $S = \Omega(\sqrt{N})$.

---

## 3. Prior Literature Mapping
- **Felzenszwalb-Huttenlocher (2012)**: 1D parabolic lower envelope = single-head Voronoi attention in `PosFree.lean` ($W = O(\log N)$ for 1-target Match3).
- **Grønlund-Pettie (2014) / Chan (2018) / Fredman's trick**: Sorting $N S$ within-block differences fits in $S$ width per row, yet target-to-block-pair contacts remain $N \cdot (N/S)$, forcing $S D \ge \sqrt{N D}$.
- **Kane-Lovett-Moran (2018)**: $O(N \log^2 N)$ sparse linear decision tree implies $O(\log^2 N)$ total queries/row, blocked in `PosFree.lean` by sequential adaptivity depth $D = \Omega(N)$.
- **Beckermann-Townsend (2019)**: Zolotarev/Cauchy $\varepsilon$-rank explains the exact far-field ($O(\log N)$) vs near-field ($\Theta(N)$) dichotomy.
- **Sanford-Hsu-Telgarsky (2023, 2024)**: 1-layer softmax solves pairwise OV in $O(\log^2 N)$ (strictly stronger than $S = o(\sqrt{N})$ MPC on pairwise tasks), explaining why standard communication/MPC arguments do not trivially extend to multilayer `PosFree.lean`.

---

## 4. Honest Gaps
1. **Unconstrained multilayer ($D \ge 2$) lower bound remains open**: Our proofs rule out all symmetric/asymmetric convex-hull, distance-transform biconjugate, min-plus zero-detection, max-plus convex-dual (det. & rand.), Newman-Cauchy low-rank, and explicit pair-assembly strategies below $N^{0.5}$. They do **not** rule out an arbitrary $D \ge 2$ `PosFree.lean` + `TraceWords.lean` network with $W = N^{0.5 - \varepsilon}$ using non-assembly, non-convex-dual smooth softmax + nonlinear `act`.
2. **Information-theoretic obstacle to proving $W = \Omega(\sqrt{N})$ for $D \ge 2$**: Total cross-row bandwidth at $W = N^{0.5-\varepsilon}$ is $N W = N^{1.5-\varepsilon} \gg 4 N \log N$ (the full input entropy). Any general $D \ge 2$ lower bound would need to separate multilayer finite-precision attention from $O(1)$-round sublinear-memory MPC + OV oracle, which is open even for standard MPC on 3SUM.
3. **Structured inputs**: Adaptive hull refinement (lacunary) and small-sumset/BSG regimes beat $N^{0.5}$, so any general lower bound must use worst-case low-energy, smooth-rank-surface inputs (e.g., Conv-3SUM).
