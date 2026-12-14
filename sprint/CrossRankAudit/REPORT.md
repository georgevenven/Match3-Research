# Independent Referee Report: `sprint/cross_rank.md` and Invoked Lemmas

## Executive Verdict

**No fatal counterexample was found to [`sprint/cross_rank.md`](../cross_rank.md) as stated.** All core steps of `cross_rank.md` and its invoked arguments from [`sprint/piecewise.md`](../piecewise.md), [`sprint/opposite.md`](../opposite.md), [`sprint/curvature.md`](../curvature.md), and [`sprint/interactive_depth.md`](../interactive_depth.md) withstand adversarial scrutiny across arbitrarily tiny score/value gaps ($10^{-100}$), huge value offsets ($10^{80}$), mixed-scale weights, exact ties, occupancy-dependent basis selection, and random tapes.

However, our audit establishes three sharp findings:
1. **Strict impossibility of dropping or additively approximating score rank $d$ — and impossibility of using polynomial features in $P$ alone**: An explicit 2-layer, $r=2$, $a=1$, $C=O(\log^2 N)$ network (compatible with `PosFree.outputGrid` semantics) solves fixed-target Match3 / Non-Disjointness with zero error on all inputs and all count vectors while having $P \equiv 1$ ($R=1$, $E=\emptyset$, $\omega=0$, relative error $\le 2\eta \ll \delta$) and $\eta$-approximate score rank $0$ for arbitrarily small $\eta > 0$.
2. **Two genuine strengthenings**: Exact score rank $d$ *can* be weakened to (A) **relative-error rank-$d$ approximation of score differences** $U_{xy} = S_{xy} - S_{xz}$ (at tolerance $\delta_S = N^{-4a-20}$), or (B) **eliminated entirely** ($F = C + r(1+R)$) whenever nonzero score differences satisfy a lower bound $|S_{xy} - S_{xz}| \ge \rho_{\min}$ with $\delta \le \rho_{\min} N^{-4a-25}$.
3. **Scope caveats for true `PosFree.outputGrid R`**: Matching [`work/PosFree.lean`](../../work/PosFree.lean) and [`work/TraceWords.lean`](../../work/TraceWords.lean) requires explicit additional hypotheses beyond `TraceWords.Fits` (value range $\le N^a R^{-192}$ and layer-2 outcome/range control), matching the caveat in `piecewise.md`.

All numerical claims, edge cases, strengthenings, and sharp examples are reproducibly verified in [`adversarial_tests.py`](adversarial_tests.py) (transcript in [`tests.txt`](tests.txt)).

---

## 1. Line-by-Line Audit of `cross_rank.md` and Invoked Lemmas

### 1.1 Model, Parameters, Random Tapes, and Measurable Selection (Section 1)
* **Compatibility of (1) $\Rightarrow$ (2)**: Under $(r + N\omega) F \le N^{1-\eta}$ with $r \ge 1$ and $L = \Theta(N^4)$, we immediately get $rF \le N^{1-\eta}$, $\omega F \le N^{-\eta}$, and $F \le rF \le N^{1-\eta} \ll L N^{-\eta}$ for large $N$. Equation (2) follows cleanly from (1).
* **Random tapes and measurable choice of $(P, E)$**: For fixed $L, R, \delta$, the feasibility of a candidate exception pattern $E$ (via vanishing $(R+1)\times(R+1)$ minors of $P$ and closed linear inequalities $|P_{xy} - W_{xy}| \le \delta W_{xy}$ off $E$) is a semialgebraic condition in the entries of $W$. By Tarski–Seidenberg and semialgebraic selection (cylindrical algebraic decomposition), choosing the minimum-cardinality feasible pattern lexicographically yields a Borel-measurable selector $(E(W), P(W))$.
  * *Minor exposition nit 1*: Because $\omega$ measures the **union** over heads and both directions, the canonical enumeration must range over the **joint** union pattern $E$ across all heads and both directions simultaneously (minimizing $|E_h|$ per head independently does not necessarily minimize $|\bigcup_h E_h|$).
  * *Minor exposition nit 2*: Whether $E$ is unioned in $A \times B$ (identifying $(b,a)$ with $(a,b)$, max $L^2$) or disjointly in $(A \times B) \sqcup (B \times A)$ (max $2L^2$) changes $\omega$ by at most a factor of $2$, which is absorbed into $O(\cdot)$.

### 1.2 Tag Arithmetic, Pair Sampling, and Disclosures (Section 2 & `opposite.md` Sec. 2)
* **Tag arithmetic (`opposite.md` Sec. 2)**: For any $100L \le M = N^4$, $A = 4L + [0, L)$, $B = 12L + [0, L)$, $t \in [3L/4, 5L/4] \subset [0, 2L)$, and target $T \equiv -16L - t \pmod M$, checking all six triple types $(T,T,T)$, $(T,T,A)$, $(T,T,B)$, $(T,A,A)$, $(T,B,B)$, $(T,A,B)$ confirms no wraparound occurs ($54L < 100L \le M$), and a match at $T$ occurs iff $x \in A, y \in B$ with $(x - 4L) + (y - 12L) = t$. Both index-reuse conventions behave identically.
* **Sampling atom bound**: For each $t \in [3L/4, 5L/4]$, $|P_t| = |\{(u,v) \in [0,L)^2 : u+v=t\}| \ge \frac{3}{4}L - 1 \ge L/2$. Sampling $3n$ pairs without replacement ($n = \lceil c_0 F \ell^8 \rceil = o(L)$ since $F \le L N^{-\eta}$):
  * Same position ($i = j$): $(u_i, v_i) = (a, b)$ forces $t = a + b$ (prob $\le 2/L$) and $(u_i, v_i) = (a,b)$ given $t$ (prob $\le 2/L$), giving $\le 4/L^2$.
  * Different positions ($i \ne j$): conditioning on $t$ forces $(u_i, v_i) = (a, t-a)$ and $(u_j, v_j) = (t-b, b)$ (distinct pairs, prob $\le \frac{1}{|P_t|(|P_t|-1)} \le 5/L^2$).
  * Exact enumeration at $L=40$ in Test 1 confirms $\le 2.627/L^2$ (same) and $\le 1.402/L^2$ (diff).
* **Expected disclosures & privacy**: Summing over $O(n^2)$ left/right endpoint pairs gives $\mathbb{E}[\text{exceptional pairs}] = O(n^2 \omega)$. Since $\omega F \le N^{-\eta}$ and $n = O(F \ell^8)$, $\omega n = O(N^{-\eta}\ell^8) = o(1)$, so $O(n^2\omega) = o(n)$. Fixing labels and $t$ attaining this expectation over the tape before inputs ensures that every slot whose sender alternatives touch $E$ at an opposite candidate receiver is identified publicly from the tape alone. Disclosing those bits removes **every** exceptional entry from the undisclosed cross blocks $\Phi$, while disclosed senders' own states remain privately computed by their owners.

### 1.3 Single Basis, Two-Branch Radii, and Tiny Score/Value Gaps (Section 3)
* **Basis & rank**: For Bob's undisclosed occupied senders $y$, $\phi(y) = (1, v_y, P_{\cdot y}, P_{\cdot y} v_y, U_{\cdot y}, U_{\cdot y} v_y)$ indexed over Alice's candidate receivers has rank $\le b_1 = 2 + 2R + 2(d+1)$ (in fact $2 + 2R + 2d$ since $S_{\cdot z} \in \operatorname{col}(S)$). Choosing a max-$|\det|$ column basis on any maximal independent row subset $I$ yields $|c_j(y)| \le 1$ and $|\alpha_j| \le N$ on all rows (Alice never needs to know $I$). Rounding $\alpha_j \in [-N, N]$ to error $\delta = N^{-40a-240}$ costs $O_a(b_1 \ell)$ bits per read.
* **Branch 1 ($U_0 > \tau$, $\tau = N^{-10a-55}$)**: Since $z$ and the basis columns are occupied, $\rho \ge 1 - e^{-\tau} \ge \tau/2$. On undisclosed columns $(x,y) \notin E$, $|P_{xy} - W_{xy}| \le \delta W_{xy} \le 2\delta |P_{xy}|$, so basis rounding ($b_1 \delta B_1$) plus matrix error ($2 N b_1 \delta B_1$) is bounded by $4 N b_1 \delta B_1$ (`piecewise.md` eq. (3)). With $B_1 \le 2 R_\theta^*$ and $b_1 \le 4F \le 4N$, this is $\le 32 N^2 \delta R_\theta^* \ll N^{-4a-14} \rho R_\theta^*$ (spare factor $> N^{26a+169}$).
* **Branch 2 ($U_0 \le \tau$)**: Every occupied undisclosed $y$ satisfies $|U_{xy}| \le b_1 U_0 \le 4 N \tau = o(1)$, so $|e^u - 1 - u| \le 2|u|^2$. Both $y \mapsto U_{xy}$ and $y \mapsto U_{xy}(v_y - \theta)$ are linear forms on $\phi(y)$, bounding the dropped remainder by $2 N (b_1 U_0)(b_1 B_2) = 2 N b_1^2 U_0 B_2$ and basis rounding by $b_1 \delta B_2$. In original units, the computable radius is $W_{xz}(b_1\delta + 2 N b_1^2 U_0)B_2$.
  * For every named basis column $y$, $|u| = |U_{xy}| \le \tau \ll 1$, so $W_{xz} \le 2 W_{xy}$. If $\rho \le 1/2$, $1 - e^{-|u|} \le \rho \implies |u| \le 2\rho$; if $\rho > 1/2$, $|u| \le \tau < 2\rho$. Either way, $W_{xz}|U_{xy}| \le 4 \rho W_{xy}$, so $W_{xz} B_2 \le 4 \rho R_\theta^*$, giving radius $\le 130 N^{-10a-52} \rho R_\theta^* \ll N^{-4a-14} \rho R_\theta^*$ (spare factor $> N^{6a+37}$).
  * **Exact ties / zero spread**: If $U_0 = 0$ or $B_2 = 0$, the remainder vanishes identically (every occupied undisclosed $y$ has $U_{xy}(v_y - \theta) = 0$) and the radius is $0$.
  * **Offset invariance**: Subtracting $\theta$ inside $\Lambda_1(\phi(y)) = P_{xy}(v_y - \theta)$ and $\Lambda_2(\phi(y)) = U_{xy}(v_y - \theta)$ cancels arbitrary constant shifts $M_0$ of $v_y$ identically; Test 2 verifies this at $M_0 = 10^{80}$ with $10^{-100}$ score/value gaps.

### 1.4 Occupancy-Dependent Conditioning, Ranked Binary Search, and Curvature (Sections 3–4, `piecewise.md` Secs. 4–5, `curvature.md`, `interactive_depth.md`)
* **No occupancy-conditioning bug**: Because every active slot has multiplicity $1 + c_i \ge 1$, the set of occupied senders, the anchor $z$, the max-volume basis, $U_0$, the branch choice ($U_0 > \tau$ vs $U_0 \le \tau$), and the error radius $E_\theta$ depend **solely** on $(X, Y, \omega_{\text{tape}})$ and are **completely independent of the random counts $c$**. Although the rounded coordinates $\tilde{\alpha}_j(c)$ depend on $c$, an unresolved cut at count vector $c$ necessarily satisfies $|A_\theta(c)| \le 2 E_\theta \le 2 N^{-4a-14} \rho R_\theta^*(c)$, hence $|f(c) - \theta| \le \rho G N^{-2a-6}$ (`piecewise.md` eq. (5)). This hit event is bounded directly on the unconditioned uniform count cube $\{0, \dots, b\}^{S_0}$.
* **Ranked binary search (`piecewise.md` Sec. 4)**: Given the transcript $\pi_q$ (which fixes $z$, the basis, $\tilde{\alpha}_j$, and the set of Alice's nearby candidate receivers, hence the list size $K \le 4n(N^a + 2)$ publicly), each midpoint $t_{m_k}(X)$ depends only on $X$ and $V_B(Y)$ depends only on $Y$ (since Bob's undisclosed slot set is public before inputs). Mapping the union of ranges (size $\le 2^{n+1}$) to $(n+2)$-bit integer ranks and running prefix-equality binary search costs $O_c(\ell^2)$ bits per comparison at error $N^{-c}$, hence $O_a(\ell^3)$ bits per read for two searches (recovering all ternary signs including exact ties).
* **5-direction curvature & integer rigidity (`curvature.md` eqs. (6)–(7))**: For arbitrarily small $\rho > 0$ and $G > 0$, the five count-preserving directions (including the variable target slot, keeping filler constant) yield $|D| \ge G/8$, $|f[i,j]| \ge G/(8N^2)$, and $|f[i,j,k]| \ge \rho G/(16N^3)$. Because $\lambda = \rho G N^{-2a-6}$ scales linearly in $\rho G$, both $\rho$ and $G$ cancel from distinctness and noncollinearity of snapped grid hits, while $G \le N^a \epsilon$ bounds the $4 \times 4$ determinant perturbation by $O(N^{-2}) < 1$, forcing $\det M(z) = 0$ and the divisor bound $N^{o(1)}/(b+1)$ per receiver and read. Test 3 verifies this explicitly at $\rho = G = 10^{-80}$.
* **Communication accounting & capping**:
  * Deterministic layer-1 cost: $O_a(r(1+d+R)\ell)$ (basis messages) $+ O_a(r\ell^3)$ (binary searches + target state) $\le O_a(r(1+d+R)\ell^3) \ll n = \lceil c_0 F \ell^8 \rceil$.
  * Expected disclosures: $O(n^2\omega) = o(n)$.
  * Expected repairs (ideal path): $O(n) \cdot r \cdot \frac{N^{o(1)} S_0}{N} \cdot O_a(\ell^2) = N^{o(1)} r n S_0 / N = n \cdot O(N^{-\eta + o(1)}) = o(n)$.
  * Unconditional bit-cost cap (aborting on overflow, even after a comparison error) + Markov on the no-comparison-error path + `interactive_depth.md` final-layer cap $C$ (error $\le 1/100$) gives total error $< 1/3 + 1/100 + o(1) < 2/5$ at cost $< c_{\text{DISJ}} n$, contradicting Razborov's disjointness lower bound.

### 1.5 Claims for True `PosFree.outputGrid` ([`work/PosFree.lean`](../../work/PosFree.lean), [`work/TraceWords.lean`](../../work/TraceWords.lean))
* **What matches automatically**:
  * `PosFree.score` is a dot product of dimension $m = |F|$, so exact score rank $d \le m$ holds automatically.
  * Sender values `project (X j) (A.V h o)` depend only on the sender row.
  * `PosFree.outputGrid R_grid` applies `Grid.q R_grid` $= \lfloor \cdot R_{\text{grid}}^{192} \rfloor / R_{\text{grid}}^{192}$, an exact external affine-grid floor with $\epsilon = R_{\text{grid}}^{-192}$ and offset $0$, with $r = H m$ first-layer scalar reads before head summation.
  * Under `TraceWords.Fits S` with $|S| \le 2^p$, `BlockOK.head` restricts each second-layer head coordinate to $\le 2^p$ monotone grid outcomes, yielding $C = O(1 + H_2 m_2 p \log^2(2N))$.
* **What requires additional hypotheses (not implied by `TraceWords.Fits` alone)**:
  1. **Value range bound $\text{range}(v) \le N^a R_{\text{grid}}^{-192}$**: `TraceWords.Fits S` only bounds $|S| \le 2^p$, not $\max |S|$ or $R_{\text{grid}}$; superpolynomial $R_{\text{grid}}$ or values in $S$ violate this hypothesis (and Test 7c confirms dropping the value range bound allows a 1-layer uniform solver with $d=0, R=1, \omega=0, r=1, C=1$).
  2. **Layer-2 simulation cost $C$**: Without `TraceWords.Fits` (or a layer-2 value range bound), `PosFree.outputGrid` alone does not bound $C$.
  3. **Notation note**: `R` denotes approximate weight rank in `cross_rank.md`, whereas `R` denotes the grid base in `PosFree.outputGrid R`.

---

## 2. Strengthening Analysis: Approximate Score Rank, Polynomial Features in $P$, and Sketches

### 2.1 Fatal Obstruction to Dropping/Approximating Score Rank $d$ and to Any Sketch of $P$

**Theorem (Sharp Obstruction).** *For any tolerance $\eta > 0$ (even $\eta = 2^{-2^N} \ll \delta$), there is a deterministic 2-layer network with `PosFree.outputGrid` semantics ($\epsilon = R_{\text{grid}}^{-192}$, offset $0$), $r = 2$, $a = 1$, $C = O(\log^2 N)$ that solves fixed-target Match3 / Non-Disjointness on the exact tagged count-cube instance of `cross_rank.md` with **zero error** on every input $(X, Y)$ and every positive multiplicity vector $m_i = 1 + c_i$, while satisfying:*
1. *$P \equiv 1$ has **exact rank $R = 1$**, **$E = \emptyset$ ($\omega = 0$)**, and $|P_{xy} - W_{xy}| \le 2\eta W_{xy} \ll \delta W_{xy}$ everywhere;*
2. *$\tilde{S} \equiv 0$ has **$\eta$-approximate score rank $0$** ($\|S - \tilde{S}\|_\infty = \eta$).*

**Construction** (verified exhaustively on all $256 \times 5 = 1280$ runs in Test 5):
* Set $v_y = N \epsilon \cdot \mathbf{1}_{y \in B}$ (range $= N \epsilon$, so $a = 1$).
* **Read 1**: $S^{(1)}_{xy} = -\eta \cdot \mathbf{1}_{x \in A,\, y \in B,\, x + y + T \equiv 0 \pmod M}$ (so $W_{xy} = e^{-\eta}$ on matching pairs and $1$ elsewhere).
* **Read 2**: $S^{(2)}_{xy} \equiv 0$ (uniform mean $f^{(2)}(x) = N_B \epsilon$, floor $= N_B$).
* For $x \in A$: if $x$'s unique partner $y^* \in B$ is absent, $f^{(1)}(x) = N_B \epsilon$ sits **exactly on the grid cut** (floor $= N_B$, $\rho = 0$). If $y^*$ is present with any multiplicity $m_{y^*} \ge 1$, then
  $$f^{(1)}(x) = N \epsilon \cdot \frac{N_B - m_{y^*}(1 - e^{-\eta})}{N - m_{y^*}(1 - e^{-\eta})} = N_B \epsilon - \Theta(m_{y^*} \eta \epsilon) \in ((N_B - 1)\epsilon,\, N_B\epsilon),$$
  so its floor drops to $N_B - 1 < N_B$ on **100% of count vectors**, regardless of how tiny $\eta > 0$ is!
* Layer 2 takes one uniform read of the indicator $\mathbf{1}_{\lfloor f^{(1)}/\epsilon \rfloor < \lfloor f^{(2)}/\epsilon \rfloor}$ ($C = O(\log^2 N)$).

**Consequence for polynomial features in $P$ and sketches of $P$**:
Because $P \equiv 1$ is a valid $\delta$-relative approximation to **both** the matching matrix $W$ and the constant all-ones matrix $J$, **every** polynomial feature of $P$ (Hadamard powers $P^{\odot k}$, Taylor expansions of $\log(P_{xy}/P_{xz})$, or any arbitrary function of $P$) is identically constant and carries **zero bits** of information about the match. Thus **no polynomial feature or sketch derived solely from $P$** can replace the exact score-rank parameter $d$ in the regime $\rho \lesssim \delta$.

### 2.2 Genuine Strengthenings That Succeed

1. **Strengthening A — Relative-Error Rank-$d$ Score-Difference Sketch**:
   Exact score rank $d$ can be weakened to requiring, for each column $z$ (or via a single rank-$d$ matrix $\tilde{S}$ with difference-relative error), a rank-$d$ matrix $\tilde{U}$ satisfying
   $$|\tilde{U}_{xy} - (S_{xy} - S_{xz})| \le \delta_S |S_{xy} - S_{xz}| \qquad \forall (x, y) \notin E, \qquad \delta_S = N^{-4a-20}.$$
   Putting $\tilde{U}_{xy}, \tilde{U}_{xy} v_y$ into $\Phi$ replaces the Branch 2 radius by
   $$W_{xz}\big(b_1 \delta + 2 N b_1 \delta_S + 8 N b_1^2 \tilde{U}_0\big)\tilde{B}_2 \le N^{-4a-14} \rho R_\theta^*,$$
   preserving (1)–(2) unchanged (verified in Test 6A at $\eta = 10^{-100}, \delta_S = 10^{-35}$).

2. **Strengthening B — Eliminating $d$ Completely Under a Minimum Nonzero Score Gap**:
   If every nonzero score difference satisfies $|S_{xy} - S_{xz}| \ge \rho_{\min}$ and $\delta \le \rho_{\min} N^{-4a-25}$, drop $U_{xy}, U_{xy} v_y$ completely ($b_1 = 2 + 2R$, $F = C + r(1+R)$). Define $Q_{xy} = P_{xy}/P_{xz} - 1$ (a linear form on $\{1, P_{xy}\}$) and threshold $\tau_Q = \rho_{\min}/(10 b_1)$:
   * If $Q_0 > \tau_Q$: then $\rho \ge \tau_Q / 8$, and Branch 1 ($P_{xy}(v_y - \theta)$) satisfies (4).
   * If $Q_0 \le \tau_Q$: then $|Q_{xy}| \le b_1 \tau_Q = \rho_{\min}/10$ on all occupied undisclosed $y$, forcing $|U_{xy}| < \rho_{\min} \implies U_{xy} \equiv 0$, so the contribution is exact ($E_\theta = 0$).
   This yields $(r + N\omega)[C + r(1+R)] \ge N^{1-o(1)}$ with **no $d$ dependence** (verified in Test 6B).

3. **Why Naive Uncentered $W_{xy} - W_{xz}$ Cannot Merge the Two Branches**:
   Replacing $P_{xy}$ everywhere by a relative approximation to $W_{xy} - W_{xz}$ fails at large spread: at $W_{xz} = e^{100}, W_{xy} = 1, v_z = \theta, v_y = \theta + 1$, we have $R_\theta^* = 1$ while $|W_{xy} - W_{xz}||v_y - \theta| = e^{100} - 1 \approx 2.69 \times 10^{43} R_\theta^*$ (Test 6C). This proves why `cross_rank.md`'s split into Branch 1 ($P_{xy}$ uncentered) and Branch 2 (centered only when $|U_{xy}| = o(1)$ so $W_{xz} \le 2 W_{xy}$) is structurally necessary.

---

## 3. Sharp Examples Matrix

| Hypothesis / Boundary Tested | Explicit Construction | Parameters Achieved | Confirmed Behavior |
| :--- | :--- | :--- | :--- |
| **Necessity of weight rank $R$** (`cross_rank.md` line 30) | $S_{xy} = -A(x+y+T)^2$ ($y \ne T$), $S_{xT} = -A/2$, $A = 100\ln(2N)$ | Exact score rank $d \le 4$, $r=1, a=1, C=O(\log^2 N)$ | Solves fixed-target Match3 exactly (Test 7a); $W = e^S$ has high relative rank / $\omega = \Omega(1)$. |
| **Necessity of exact/relative score rank $d$** | $S_{xy} = -\eta \mathbf{1}_{x+y+T \equiv 0}$, $\eta = 10^{-120}$, $v_y = N\epsilon \mathbf{1}_{y \in B}$ | $R=1$ ($P\equiv 1$), $\omega=0$, $\eta$-approx score rank $0$, $r=2, a=1$ | Solves fixed-target Match3 on 100% of count vectors (Test 5); defeats curvature without $d$. |
| **Aligned variants require $E = \emptyset$** (line 83) | $W_{xy} = 1$ on $x+y+T \equiv 0$, $e^{-A}$ elsewhere | $R=1$, $\omega = 1/L$, $r=1, a=1$ | Solves fixed-target Match3 (Test 7b); main theorem avoids it via random $t$. |
| **Necessity of value range $\le N^a \epsilon$** | Uniform $S \equiv 0$, $v(A_i^1)=(N+1)^{2i}$, $v(B_i^1)=(N+1)^{2i+1}$ | $d=0, R=1, \omega=0, r=1, C=1$ | Solves Match3 in 1 layer (Test 7c). |
| **Sharpness of $F \le L N^{-\eta}$** (eq. (1)) | Uniform $S \equiv 0$, $r = L$ indicator reads $v^{(j)}_y = \mathbf{1}_{y=12L+j}$ | $d=0, R=1, \omega=0, F=\Theta(L)$ | Solves Match3 for **all** targets $t$. |

---

## 4. Reproducible Verification Log

Run: `python3 sprint/CrossRankAudit/adversarial_tests.py` (600-digit `Decimal` + exact `Fraction` integer determinants; transcript saved to [`tests.txt`](tests.txt)).
* **Test 1**: Exhaustive tag verification (both reuse modes), exact pair-sampling atom constants ($\le 2.627/L^2$ same, $\le 1.402/L^2$ diff), random-tape adversarial $E$ disclosure bound.
* **Test 2**: Section 3 max-volume basis & two-branch error radii across huge spread ($\pm 80$), tiny score/value gaps ($10^{-100}$) with $10^{80}$ offset, mixed scale ($\rho \approx 1, U_0 = 10^{-100}$), exact ties, and $U_0 = \tau(1 \pm 10^{-30})$ handoff.
* **Test 3**: 5-direction lemma, divided differences, and exact Möbius integer rigidity ($\det M(z) = 0$ + divisor eq. (6)) at $\rho = G = 10^{-80}$.
* **Test 4**: Ranked two-binary-search protocol with $10^{-120}$ gaps, $10^{90}$ offset, and exact ties.
* **Test 5**: Exhaustive 1280-run verification of the $\eta = 10^{-120}, R=1, E=\emptyset$ counterexample to dropping/approximating $d$ or sketching $P$.
* **Test 6**: Strengthenings A (relative score-diff rank) and B (min score gap eliminating $d$), plus uncentered blowup trap ($2.69 \times 10^{43}\times$).
* **Test 7**: Sharp examples (Gaussian $d \le 4$, single anti-diagonal $\omega = 1/L$, unbounded value range).
