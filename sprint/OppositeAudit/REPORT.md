# Independent Referee Audit of `sprint/opposite.md`

**Verdict: SOUND (no fatal bugs found), with one major provable exponent sharpening ($E = Hd(d+1) \to E = Hd$) and explicit `PosFree.outputGrid` scope gaps.**

All claims, boundary cases, adversarial witnesses, and sharpenings below are independently verified in [`audit_opposite.py`](audit_opposite.py) (transcript in [`tests.txt`](tests.txt)).

---

## 1. Line-by-Line Attack Summary

### 1.1 Tapes and public references across heads (Sections 1–2)
- **Quantifier order & exchangeability:** Sound. Fixing deterministic $q_h, k_h$, the private sets $A, B$, reference lists $R_A, R_B$, and target $t$ are fixed *before* sampling the network tape $\omega$. For fixed $(\omega, c)$ and $x_* \in X'$, independent random tie-breakers on $T+1$ i.i.d. uniform draws (with replacement) make draw $T+1$ fail Property 2 at $x_*$ with probability $\le 2/(T+1)$ even under heavy score ties and duplicate draws. Union-bounding over $r$ coordinates (compatible with arbitrary head-specific orderings), adding Property 1's tape-independent failure $\le T \cdot \delta^2/(100T) = \delta^2/100$, averaging over $(S, y, \omega)$, and applying Markov over $y$ yields $|Y'| \ge |Y|/2$. Because Property 1 is tape-independent and $\delta < 1$, every $y \in Y'$ satisfies Property 1 *deterministically* on all tapes.
- **Persistence across Pass 1 / Pass 2 & revelation cost:** Since $X_2 \subseteq X_1$ and $Y_2 \subseteq Y_1$, both directions hold on $(A, B)$. Disclosing every private slot where either alternative fails costs $\le 4\delta n$ bits in expectation by linearity of expectation (no independence across slots or passes needed; slot indices are public from $\omega$, so only 1 bit per failed slot is sent).
- **Tag arithmetic:** Verified exhaustively for all 6 triple types (allowing reuse) and both index conventions; exact for all $N \ge 4$ ($N \le 3$ has $L = \lfloor N^4/100 \rfloor = 0$).

### 1.2 Adaptive value rounding communication (Section 3)
- **Max-volume basis & huge keys:** Sound. Each group's feature vector $u_y$ begins with constant $1 \neq 0$, so every nonempty group has positive rank $k \le t_0$. By Cramer's rule, every occupied $u_y$ has expansion coefficients $|\alpha_{y,j}| \le 1$, so multiplicity-weighted basis coordinates satisfy $|\beta_j| \le N$, transmitted to accuracy $\xi = N^{-8a-35}$ in $O_a(\ell)$ bits with zero sensitivity to key magnitude or cancellation.
- **Why *relative* Taylor error is essential (adversarial witness):** When a group's anchor $s$ has $v_s = \theta$ and $s_h(x,s) - s_h(x,y) = \Delta$ while another dominating reference $s'$ has $v_{s'} \neq \theta$ at $s_h(x,s') = s_h(x,y)$, $W_s = e^\Delta W_y \gg W_{s'}$. An *absolute*-error-only Taylor bound on $[-\Delta, 0]$ blows up by $e^\Delta$ (`err/R_theta = 5.79e+2` in Test 4). Because `opposite.md` uses $e^z \ge e^{-\Delta}$ to get *relative* error $\xi$, $W_s P_l(z) = W_y(1 \pm \xi)$, canceling $e^\Delta$ completely and keeping total error $\le N^{-4a-14} R_\theta$ (eq. (4)).
- **Revealed-slot domination & adaptivity:** If a revealed or local slot dominates $R_B$ by $e^{500}$, it is computed locally with zero error, while dividing by $\max W$ only shrinks $R_\theta / \max W$. Alice's unresolved cuts $(x, c, \theta)$ depend adaptively on $(X, Y, c, \omega)$, but: (i) naming each triple costs $O_a(\log N)$ bits ($\le 4n$ candidates, $r$ coords, $\le N^a+2$ thresholds), (ii) fresh-coin rank comparisons have conditional error $\le N^{-12}$ given the prior transcript (martingale union bound over $\le N$ capped repairs), and (iii) by deterministic eq. (4), the unresolved event is contained in the purely geometric hit event $|f(c) - \theta| \le G N^{-2a-6}$ (eq. (5)), independent of basis choices and rounding errors.

### 1.3 Exact boundary cases and denominator (Sections 3–4)
- **Ternary signs at $0$ and $\Delta$:** Sound. Imposing exact equalities on zero signs in $P_q$ and taking the *relative interior* of a minimal-support simplex preserves all ternary signs (`+`, `0`, `-`), preventing ties at $x_*$ from flipping across $X'$ and making $0 \le s_h(x,s)-s_h(x,y) \le \Delta$ constant over $A$.
- **Exact floor ties, $R_\theta = 0$, $G = 0$:** Sound. When $R_\theta = 0$, Property 2 forces $v_y = \theta$ for all unrevealed $y \in B$, making every basis form identically $0$ and error radius $E = 0$ (exact). When $G = 0$, $\theta = f = v_0 \implies R_\theta = 0$, so no cut is ever unresolved. For the floor convention $f \ge \theta$, a nonnegative lower endpoint $\widehat{\text{Num}} - E \ge 0$ validly settles weak equality.
- **Small-spread test ($1/(2d)$) & denominator $Z \in [1, N]$:** Sound, including rank-deficient key spans ($k < d$). Occupied key bases depend only on $(X, Y)$, not on the random multiplicities $c$, so HKLM point location on the small-spread subset introduces no conditioning on $c$. In the remaining-receivers regime, $w_0 = 1$ with $m_0 \ge 1$ ensures $Z(j) \in [1, N]$ uniformly along every progression even with $\min w = e^{-1000}$. Duplicate reference slots remain valid because formal slot counts are independent and $\sum u'_i = 0$ keeps the target filler constant along all 5 curvature directions.
- **Minor slips (non-fatal):**
  - Line 74 writes $r \ell^{O_{d,a}(1)}$ for the $B=1$ small-spread cost; the $\ell$-exponent depends only on $d$ ($O_{d,a}(r \ell^{d+5})$), and similarly line 95's public-receiver cost is $O_{a,\delta}(r^2 \ell^3)$.
  - Line 120 requires $N \ge 4$ for $L \ge 1$ (automatic asymptotically).

---

## 2. Provable Sharper Regimes

1. **Geometric exponent $E = Hd(d+1) \longrightarrow \mathbf{E = Hd}$ (major sharpening):**
   In Section 1 (line 35), keep the identical $\epsilon$-net union bound over all $\le (d+1)(2M^2+2d)^{d(d+1)}$ potential simplices (still $m = O_{d,H,\delta}(T\ell)$), *but* after sampling, instead of listing all $(d+1)(2m+2d)^{d(d+1)}$ candidate simplices, partition every $j$-cell ($0 \le j \le d$) of the arrangement $\mathcal{A}$ of $M_h \le 2m + 2d$ planes via its **canonical bottom-vertex triangulation** (coning from the lexicographically smallest vertex of each cell to the inductively triangulated facets not containing it).
   - Every facet $F$ of a $j$-cell in a $j$-flat $L$ is a single $(j-1)$-cell of the deduplicated induced arrangement on $L \cap H$ and borders at most two $j$-cells of $\mathcal{A}|_L$ (even for arbitrarily degenerate arrangements). Hence $N_j(M_h) \le 2 M_h N_{j-1}(M_h-1) \le 2^j M_h^j$.
   - Summing over all $\le \binom{M_h}{d-j}$ $j$-flats and $\le 2^{j+1}$ faces of each $j$-simplex yields $\le \sum_{j=0}^d \binom{M_h}{d-j} 2^j M_h^j 2^{j+1} = O_d(m^d)$ simplex relative interiors per head, giving $J \le (K_{d,H,\delta} r\ell)^{Hd}$.
   - **Result:** $W_* \ge N^{\min(1/3,\, 2/(1+Hd)) - o(1)}$ — hitting the full **$1/3$** cap for **all $Hd \le 5$** (e.g., $H=1, d=2$: $2/7 \to \mathbf{1/3}$; $H=1, d=3$: $2/13 \to \mathbf{1/3}$; $H=2, d=2$: $2/13 \to \mathbf{1/3}$).
2. **Additive sender bias $b_h(y)$ keeps $E = Hd$:** Because $q_h(x)\cdot(k_h(s)-k_h(y)) + (b_h(s)-b_h(y)) = 0,\Delta$ are already affine hyperplanes in $\mathbb{R}^d$, $E$ does *not* grow to $H(d+1)$ (only the polylog Taylor dimension $t_0$ shifts $d \to d+1$).
3. **Slightly sharper (3) & slowly growing $(H, d)$:** Each forbidden reference-pair sum removes $\le \min(|A|,|B|) \le \sqrt{|A||B|}$ pairs, tightening $J^2 T^2 = o(N^4)$ to $J T^2 = o(N^4)$ (with $J^2 n = o(N^4)$ unchanged). With $E = Hd$, even slowly growing $H, d$ with $Hd = o(\log N / \log\log N)$ and $r = \operatorname{polylog}(N)$ still imply $C \ge N^{1-o(1)}$.

---

## 3. Coverage of `PosFree.outputGrid` and Complete Inventory of Extra Assumptions

`opposite.md` **matches** `PosFree.outputGrid R` (`work/PosFree.lean`, `work/Grid.lean`) on:
- external floor `Grid.q R` ($\epsilon = R^{-192}, a_0 = 0$) applied *per head coordinate before head summation* (`coord` before `raw`),
- sender-only values $v_{h,o}(y) = \text{project}(\text{embed}(y), A.V\,h\,o)$,
- layer-2 cost $C = O(1 + H_2 m_2 p_2 \log^2(2N))$ under `TraceWords.Fits` with **no** extra layer-2 numerical assumptions (via `repeated.md`).

However, it does **not** cover general `PosFree.outputGrid` + `TraceWords.Fits`; it requires **all** of the following extra assumptions:
1. **Depth $D = 2$** (first layer + one-target simulated last layer).
2. **Fixed $H$ and fixed first-layer score rank/dimension $d$** (in `PosFree.Block`, `score` has dimension $m = |F|$, so growing width $m$ is covered *only* if `A.Q`/`A.K` have fixed rank $d$, or if $m, H$ are fixed so $r = O(1)$ and $C \ge N^{1-o(1)}$ forces $p_2 \ge N^{1-o(1)}$).
3. **Deterministic first-layer queries and keys** ($q_h, k_h$ independent of the network tape; rules out randomized `embed`/`Q`/`K`, though deterministic `PosFree.Model` satisfies this automatically).
4. **Value range bound $\max v - \min v \le N^a \epsilon$** (requires $R = \operatorname{poly}(N)$ and poly-bounded values in $R^{-192}$-units; not implied by `TraceWords.Fits` $|S| \le 2^p$).
5. **Distinct-value separation $\min_{v \neq v'} |v - v'| \ge N^{-a} \epsilon$** (essential for eq. (2); violated by a 3-element $S = \{0, 2^{-1000}, 2^{1000}\}$ satisfying `TraceWords.Fits`, and breaks eq. (2) by $2.5 \times 10^{97}$ in Test 3).
6. **Arbitrary symbol repetitions** (uses random multiplicities $1+c_i$ + target fill; does not cover distinct-input Match3) and **worst-input $\ge 2/3$ correctness at a designated target row**.
