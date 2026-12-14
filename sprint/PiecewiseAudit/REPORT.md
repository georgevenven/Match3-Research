# Independent Skeptical Referee Report: `sprint/piecewise.md`

**Targets audited:**
- [piecewise.md](../piecewise.md) (lines 1–133)
- Cited arguments in [curvature.md](../curvature.md) (lines 114–148, 205–220), [interactive_depth.md](../interactive_depth.md) (line 7), [opposite.md](../opposite.md) (Section 2), and [repeated.md](../repeated.md) (lines 57, 97–99)
- Transfer to [PosFree.lean](../../work/PosFree.lean) (lines 14–72)

**Executable verification & counterexample suite:**
- [audit_tests.py](audit_tests.py)
- [test_output.txt](test_output.txt)

---

## 1. Executive Verdict

**Verdict: Mathematically sound under its stated hypotheses; no fatal proof gap found.** Every core step—exchangeability with ties, $O(Pk)$ exclusion, near/far polynomial approximation under zero value spacing, single Vandermonde basis message, exact real comparison via sorted binary search, 5-direction curvature without minimum weight, and integer determinant/divisor rigidity—survives adversarial stress testing.

However, **four scope/transfer boundaries and two minor expository gaps** must be made explicit before citing or formalizing this result:

1. **Transfer to [PosFree.lean](../../work/PosFree.lean) is NOT automatic**: it applies only to `PosFree.outputGrid R` (not `PosFree.fixed R`) and requires **three external side-hypotheses** absent from `PosFree.Model`: (a) Layer-1 value range $\le N^a R^{-192}$, (b) Layer-2 per-coordinate outcome cardinality $\le 2^p$ (since `Block.act` is unrestricted), and (c) the Sender Hypothesis on `Model.embed` (not an arbitrary table `ℕ → Row F`).
2. **Sharpness of 2 layers and varying target**: unrestricted logits with $P=1, k=2$ **do** solve Match3 in **3 layers** with $m=3, H=1$ on the exact hard instance (Test 6B), and in 1 layer for any single hardcoded target $t_0$. Both the 2-layer restriction and worst-case-over-inputs (varying target) requirement are essential.
3. **Rational vs. polynomial embeddings (line 18)**: linear score products over a degree-$O(W)$ **polynomial** embedding keep degree $k = O(W)$ at arbitrary width, but linear combinations of $d_{QK}$ **rational** features with distinct denominators blow $k$ up to $d_{QK} k_0$. Line 18 correctly says "polynomial," and this restriction is necessary.
4. **Minor citation/exposition nits**:
   - Line 128 cites `curvature.md, equations (5)–(7)`: eq. (5) there is the 3-direction bounded-spread slope bound; the integer determinant/divisor argument is lines 125–148 and eqs. (6)–(7), combined with the 5-direction section (lines 205–220).
   - Line 112 / Layer-2 handoff should explicitly note that conditional on the Layer-1 public transcript $\Pi_1$, Alice's Layer-1 states are functions of $X$ alone and Bob's of $Y$ alone, which is why the Layer-2 rank comparison over $2^n$ strings per side remains valid.

---

## 2. Exact Transfer to `work/PosFree.lean`

Mapping [piecewise.md](../piecewise.md) to [PosFree.lean:14-70](../../work/PosFree.lean#L14-L70):

| `PosFree.lean` object | Match with `piecewise.md` | Status / Required extra hypothesis |
|---|---|---|
| `PosFree.outputGrid R` (line 22, via `Grid.q R`) | Exact softmax mean followed by floor $\lfloor t R^{192}\rfloor / R^{192}$ (mesh $\epsilon = R^{-192}$, offset $0$) | **Matches** (`boundary_eq`, line 68). |
| `PosFree.fixed R` (line 24, via `FullHead.head R`) | Internal floors on `exp`, `e/Z`, and `p*v` | **OUTSIDE SCOPE** (lines 22, 132). |
| `coord` before `raw` sum (lines 46–50) | $r = \|H\| \cdot \|F\| = H m$ scalar reads before summing heads; value `project (X j) (A.V h o)` is sender-only, shared across receivers | **Matches** (line 5, 9). |
| `Model.embed : ℕ → Row F` (line 37) | Sender Hypothesis ($P$ common intervals, degree $\le k$) | **NOT enforced by `PosFree.Model`**: must restrict `embed` (e.g., polynomial or $L_0$-layer ReLU MLP of scalar $y$). Arbitrary `embed` breaks Section 1. |
| Layer-1 value range | $\max_y v_y - \min_y v_y \le N^a \epsilon = N^a R^{-192}$ | **NOT enforced by `PosFree.Model`**: requires both $R \le \operatorname{poly}(N)$ and $\|v_y\| \le \operatorname{poly}(N)$. Word-count alone does not imply this. |
| `Block.act : Row F → Row F` (line 34) & Layer-2 cost $C$ | $C = O(1 + H_2 m_2 p \log^2(2N))$ for monotone $p$-bit head coordinates | **NOT automatic**: arbitrary `act` can feed unbounded values into Layer-2 `outputGrid R`, yielding $>2^p$ outcomes unless Layer-2 head outputs are bounded to $\le 2^p$ values (e.g., `TraceWords.Fits` or range $\le 2^p R^{-192}$). |
| `cost T p = \|F\| * p * \|H\| * blocks.length` (line 62) | $W = m p H D$ ($D=2$), $r \le mH \le W$, $C = O(W \log^2(2N))$ | **Matches** up to $\log^2(2N) = N^{o(1)}$ absorbed in $-o(1)$, assuming positive $m,p,H$. |
| Deterministic `Model` (line 36) | Randomized network with error $\le 1/3$ | **Matches** (deterministic $\subset$ randomized). |

---

## 3. Audit of the ReLU Layer Count and Unrestricted Logit Claims

1. **Piece count for $L_0$ ReLU / leaky-ReLU layers (lines 18–22)**:
   - On a 1D affine interval $I$, $w$ neurons compute $\sigma(\alpha_j y + \beta_j)$, producing at most $w$ interior breakpoints and subdividing $I$ into at most $w + 1$ affine intervals.
   - By induction over $L_0$ fixed layers of width $w_t = O(W)$ plus a final linear map (even with arbitrary skip connections): $P \le \prod_{t=1}^{L_0} (w_t + 1) = O_{L_0}(W^{L_0})$ and $k = 1$ (affine on each piece, denominator $1$).
   - Plugging $r \le W$, $F = C + r + k = O(W \log^2(2N))$, $k = 1$, $P = O_{L_0}(W^{L_0})$ into eq. (1):
     - $r F > N^{1-\eta} \implies W \ge N^{1/2 - o(1)}$,
     - $r P k F > N^{4-\eta} \implies W^{L_0 + 2} \ge N^{4 - o(1)} \implies W \ge N^{4/(L_0+2) - o(1)}$.
   - Combining gives eq. (2): $W \ge N^{\min(1/2,\, 4/(L_0+2)) - o(1)}$. Since $4/(L_0+2) \ge 1/2 \iff L_0 \le 6$, the **square-root exponent holds through $L_0 = 6$**, regardless of query-key dimension (including $d_{QK} = \Theta(\log N)$ or even $d_{QK} \gg W$).
   - **Tightness (Test 6A)**: Telgarsky's sawtooth achieves $\Omega((w/2)^{L_0})$ pieces; exact bit-extraction of all $y \in [0, M)$ takes $L_0$ ReLU layers of width $O(M^{1/L_0}) = O(N^{4/L_0})$. When $r, C = \operatorname{polylog}(N)$, eq. (1) forces $P \ge N^{4-o(1)} \implies w_{\text{emb}} \ge N^{4/L_0 - o(1)}$, matching bit extraction up to $N^{o(1)}$.
   - **Boundary**: LayerNorm/RMSNorm inside the embedding MLP introduces square roots (non-rational) and is outside the theorem.

2. **Unrestricted logits (lines 11, 18, 22)**:
   - No upper bound on $\|s_x(y)\|$, score spread, or coefficient height is used anywhere in Sections 1–5.
   - **Why it does not contradict known quadratic-lookup upper bounds (Test 6B)**: $s_x(y) = -A(x+y+t_0)^2$ ($P=1, k=2$) only solves a *fixed* target $t_0$; Section 1 chooses $G_A, G_B$ avoiding $-t_0$ (a single peak excludes $O(1)$ groups out of $J$). With **3 layers**, Layer 1 reads the varying target $\tau = \max_j x_j$, Layer 2 performs exact quadratic lookup for $-\tau - x \bmod M$, and Layer 3 aggregates to $\tau$ — confirmed executable in Test 6B. Thus 2 layers is sharp.

---

## 4. Line-by-Line Skeptical Audit of `sprint/piecewise.md`

### Result and Scope (lines 5–23)
- **Lines 5–11**: Exact mean + external affine-grid floor; mesh $\epsilon > 0$ may depend on `(tape, receiver, read)` while `v_y` is shared across receivers and has range $\le N^a \epsilon$. Checked: every use of $\epsilon$ (cut count $N^a+2$ at line 110, $G \le N^a \epsilon$ at lines 126, 128) is per fixed receiver $x$, so receiver-dependent $\epsilon$ causes no inconsistency.
- **Lines 13–17**: Eq. (1) incompatibility of $r F \le N^{1-\eta}$ and $r P k F \le N^{4-\eta}$ with $F = C + r + k$. Verified across all parameter constraints below.

### Section 1: Finding intervals that work for both parties (lines 24–58)
- **Lines 26–33 (Parameters & asymptotics)**:
  - $r n \le O(c_0 r F \ell^{20}) = O(N^{1-\eta}\ell^{20})$, so $r n N^{o(1)} = o(N)$.
  - $J n \le O(c_0(rPk + r^2) F \ell^{40})$. Since $r^2 F \le (r F)^{3/2} \le N^{3(1-\eta)/2} \ll N^{4-\eta}$, $J n = o(N^4)$ and $b_0 / n \to \infty$.
  - $T^2 / J = O(r^2 \ell^{16} / (r^2 \ell^{20})) = O(\ell^{-4}) = o(1)$.
  - $T / n = O(\ell^{-12}) = o(1)$ and $T = o(b_0)$. All checked.
- **Lines 35–40 (Exchangeability with ties)**:
  - Subtlety checked: $D_y = W_y |v_y - v_z|$ depends on the *first* maximizer $z$, so one might worry deleting the private draw $u$ could change $z$ and therefore change $D_y$.
  - Proof is valid: in the combined exchangeable list of $T+1$ draws with independent continuous priorities, let $i^*$ maximize $(W, \pi)$ and $j^*$ maximize $(D^{(+)}, \pi)$ relative to $Y_{i^*}$. Deleting $I_{\text{priv}}$ leaves $i^*$ (hence $z$, hence the function $D$) and $j^*$ (hence $s$) completely unchanged unless $I_{\text{priv}} \in \{i^*, j^*\}$, which has probability $\le 2/(T+1)$. Verified in Test 1A (heavy ties and tight distinct worst-case).
- **Lines 41–50 (Pruning & $O(Pk)$ exclusion)**:
  - Bullet 1 (poles/roots within $4b_0$ of midpoint $c$): on each piece $I_p$, the denominators of $s_x, v$ and (if nonzero) numerator of $v_y - v_z$ have $\le 3k$ complex roots total. Because groups have **equal width $b_0$**, $|\alpha - c| \le 4b_0 \implies |\operatorname{Re}(\alpha) - c| \le 4b_0$, excluding $\le 9$ groups per root ($\le 27 k$ per piece; verified Test 1C). Straddling piece boundaries excludes $\le P-1$ groups.
  - Bullet 2 (ternary comparison variation): on $I_p$, $s_x' = (A'B - AB')/B^2$ has numerator degree $\le 2k-1$; away from poles and zeros of $v-v_z$, $(\log D_y)' = s_x' + v'/(v-v_z)$ has numerator degree $\le 4k-1$. Cutting at $\le 3k$ poles/zeros and $\le 6k-2$ critical points leaves $\le 9k+1$ monotone/constant open subintervals, giving $\le 45k + 4$ groups where any of the 5 ternary comparisons varies. Total excluded groups $\le P(72k + 5) = O(Pk)$, explicit constant!
  - Zero-vs-constant edge case: on a nonexceptional $G$, $v_y = v_z$ at any $y \in G$ iff $C_p - v_z E_p \equiv 0$ on $G$'s piece (otherwise Bullet 1 would exclude $G$ since $G \subset [c - b_0/2, c + b_0/2]$).
  - Conditional on the $T$ references, $G$ is independent uniform over $J$ groups, so exclusion probability is $O(Pk)/J = O(\ell^{-20}/r) \ll 2/(T+1) = O(\ell^{-8}/r)$.
- **Line 52 (Public-sum avoidance)**: Consecutive integer intervals of length $b_0$ have sumset of size $2b_0 - 1 < 2b_0$. Conditioning on $G_A, G_B$ and one public slot, at most 3 choices of the opposite reference group land in the sum interval (2 if first-label representatives are used). Union over $T^2$ pairs gives failure $O(T^2/J) = o(1)$. Verified Test 1B.
- **Line 54 (Receiver averaging & Markov)**: Independence of $(G_A, \mathcal{R}_A)$ and $(G_B, \mathcal{R}_B)$ yields $\mathbb{E}[\text{avg}_{G_A} e_x + \text{avg}_{\mathcal{R}_A} e_x + \text{avg}_{G_B} e_x + \text{avg}_{\mathcal{R}_B} e_x] = O(\ell^{-8})$. Conditioning on an event of probability $1 - o(1)$ preserves $O(\ell^{-8})$. Note individual public reference slots can have $e_x$ larger than $O(\ell^{-8})$, which is harmless because only the **sum** $\sum_{x \in \mathcal{R}_A} e_x = O(T \ell^{-8})$ enters Section 5.
- **Line 56 (Pigeonhole & mod-$M$ tags)**: $|A|, |B| \ge b_0/2 - T = \Omega(b_0)$, so averaging over $< 2b_0$ sums yields $\ge \Omega(b_0) \ge 3n$ disjoint pairs forming a matching. All 6 pair-type tag sums modulo $M = N^4$ with $L = \lfloor M/100 \rfloor$ avoid $0 \bmod M$ except $(\text{Alph}_1, \text{Alph}_2)$ with offset sum $t$; the three symbols are always distinct, so both index conventions work. Verified Test 1B.
- **Line 58 (Variable slots)**: $S = 2n + 2T + 1$ formal slots, each with $1 + c_i$ copies ($c_i \sim \operatorname{Unif}\{0, \ldots, b\}$, $b = \lfloor N/S \rfloor - 1$), remainder filled by target $\tau$. Every slot (including duplicate reference slots and the target) has multiplicity $\ge 1$, so all $S$ slots are always occupied.

### Section 2: A single message for all the reads (lines 60–74)
- **Line 64 (Item 1 — Rational relative approximation)**: With $|\alpha| > 4$ in $u = (y-c)/b_0$, $g(u) = Q(c)/Q(c+b_0 u)$ satisfies $|g(u)| \le 2^k$ on $|u| \le 2$ and $|g(u)| \ge (4/5)^k$ on $|u| \le 1$. Cauchy's estimate gives tail $\le 2^{k - M_1}$, relative error $\le (5/2)^k 2^{-M_1} \le \xi^2$ for $M_1 = O_a(k + \ell)$. Multiplying by the exact shifted numerator $P_\theta(c+b_0 u)/Q(c)$ preserves exact zeros and is invariant to coefficient height. Verified at $10^{70}$ scale and $|\alpha|=4.001$ in Test 2A.
- **Line 65 (Item 2 — Log-difference approximation)**: Subtracting at $y_* \in G$ cancels the overall scale of $v_y - v_z$, so arbitrarily small nonzero spacing (tested at $10^{-80}$ in Test 2A) causes zero error blowup. Magnitude $\le 4k \ln(4/3) = O(k)$; tail $\le (4k/3) 4^{-M_2} \le \xi^2$ for $M_2 = O_a(\log k + \ell)$.
- **Lines 67–73 (Max-volume basis & Eq. (3))**: Choosing a maximal independent row subset first (for Vandermonde columns of distinct $u_y$, simply the first $\min(m, D_0+1)$ rows) and maximizing $|\det|$ over occupied columns yields $|\alpha_t(y)| \le 1$ by Cramer's rule, hence $|\gamma_t| \le N$, bit cost $O_a((k+\ell)\ell^2)$ for basis labels + rounded coordinates. For $|P_0 - U| \le \xi |U|$ with $\xi \le 1/2$, total error is $\le (2N+1)(D_0+1)\xi B_{P_0} \le 4N(D_0+1)\xi B_{P_0}$, exact with radius $0$ when $B_{P_0} = 0$. Verified in Test 2B.

### Section 3: Resolving a cut (lines 75–107)
- **Lines 87–97 (Nearby scores: $W_y \ge e^{-\Delta} W_z$)**:
  - Splitting $W_y(v_y - \theta)/W_z = (v_y - \theta) + U h(U)(v_y - \theta)$ isolates the shared scalar $V_B = \sum_{\text{priv } B} m_y v_y$.
  - $h(U) = \int_0^1 e^{tU}\,dt$ satisfies $h(U) \ge 1/(2\Delta)$ and $0 < h'(w) \le 1$ on $[-\Delta-1, 1]$; Taylor degree $d = O_a(\ell)$ gives relative error $\le 4\Delta(\Delta+1)\xi^2 \ll \xi$, composition degree $O_a((k+\ell)\ell) \le D_0$, exact at $U=0$ or $v_y = \theta$.
  - **Adversarial check ($\rho = 0$ on occupied, nonconstant $s_x$ on unoccupied)**: exactness at zeros forces $P_0(b_t) = 0$ on every occupied basis label, so $B_{P_0} = 0$ and $E_\theta = 0$ (Test 3A).
  - **Line 95 ($W_z |e^U - 1| \le 2 e^\Delta \rho W_y$)**: holds for $\rho < 1/2$ via $W_z - W_y \le \rho \max W \le 2\rho W_y$ and for $\rho \ge 1/2$ (including when Alice has a much larger weight $W_{\text{Alice}} \gg W_z$) via $W_z \le e^\Delta W_y \le 2\rho e^\Delta W_y$ (Test 3B).
  - **Exponent headroom for Eq. (4)**: $16 N(D_0+1)e^\Delta \xi = O_a(\ell^2) N^{-30a - 188} \ll N^{-4a-14}$.
- **Lines 99–106 (Distant scores: $W_y < e^{-\Delta} W_z$)**:
  - Guarantees $\rho > 1 - e^{-\Delta} \ge 1/2$, $D_s \le 2 R_\theta \le 2 R_\theta^*$ (since $W_s \le W_z$ and both $z, s$ are occupied public slots).
  - When $D_s = 0$ or $D_y < e^{-\Delta} D_s$, dropping both terms costs $\le 3 N e^{-\Delta} R_\theta \le O(N^{-10a-49}) R_\theta^* \ll N^{-4a-14} \rho R_\theta^*$ (exact radius $0$ when $R_\theta = 0$).
  - Remaining case ($D_s > 0$, $D_y \ge e^{-\Delta} D_s$): $g_y \in [-\Delta, 0]$ forces $|s_x(y) - s_x(y_*)| = O(k + \Delta)$ at all labels of $G_B$ (**self-censoring**: poles at $4.0001 b_0$ cannot produce huge score swings inside a surviving nonexceptional group!). Relative error of $E_d(\widetilde{g}(u))$ is $\le O_a(e^\Delta(k+\Delta+1)\xi^2) = O_a(N^{-70a-429}) \ll \xi$, degree $\le D_0$, total radius satisfies (4). Verified at logits $\sim 1000$ and $|v_y - v_z| \sim 10^{-60}$ in Test 3C.

### Section 4: Local offsets and exact comparisons (lines 108–115)
- **Line 110**: Exception/branch tests and cut lists ($\le N^a+2$ per candidate) depend only on public data and tape.
- **Lines 112–114**:
  - Two binary searches over Alice's privately sorted list of $K \le 2(2n+T)(N^a+2) = O(N^{a+1})$ negated endpoints find $(i_1, i_2)$ delimiting all equalities with $V_B$ in $O_a(\ell)$ comparisons per read.
  - Because $K$ and the search path are public and Bob's message $\Pi_B$ is already public, at each step $f_A(X) = a_{\text{mid}}(X)$ depends only on $X$ and $f_B(Y) = V_B(Y)$ only on $Y$. Union-of-ranges rank enumeration gives $(n+1)$-bit (within $n+2$) integers, compared with exact ties at $O_c(\ell^2)$ bits and error $\le N^{-c}$ via fresh $\mathbb{F}_2$ prefix fingerprints. Total comparisons across the entire capped protocol is $O(N)$, so fixed $c = 4$ gives error $O(N^{-3})$. Verified end-to-end in Test 4.
  - **Clarification for Layer-2 handoff**: once Layer 1 finishes with public transcript $\Pi_1$ (containing $\Pi_A, \Pi_B$, search outcomes $(i_1, i_2)$, exceptional read outputs, and repair signs), Alice's Layer-1 states depend only on $(X, \Pi_1)$ and Bob's only on $(Y, \Pi_1)$, so the `interactive_depth.md` / `repeated.md` Layer-2 comparison protocol validly enumerates $2^n$ subtotals per side.

### Section 5: Why the repairs are inexpensive (lines 116–133)
- **Lines 118–126 (Eq. (5))**: Unresolved cut implies $|A_\theta| \le 2 E_\theta$, so $|f - \theta| \le 2 N^{-4a-14}\rho((N+1)G + |f-\theta|)$. Both $\rho = 0$ and $G = 0$ yield $E_\theta = 0$ (resolved); otherwise $|f - \theta| \le 8 N^{-4a-13}\rho G \le \rho G N^{-2a-6}$. Since $G \le N^a \epsilon$, $\lambda = \rho G N^{-2a-6} \le N^{-a-6}\epsilon < \epsilon/3$, so at most one cut per `(candidate, read)` is unresolved.
- **Line 128 & `curvature.md` lines 114–148, 205–220**:
  - **5 directions**: max-volume basis of $\{(w_i-w_j, w_i v_i - w_j v_j)\}$ has $\le 2$ vectors (dim 0 impossible since $\rho > 0$; dim 1 handled by longest vector — Test 5A). Together with weight-extreme pair $p$, one of $\{p, p \pm q_1, p \pm q_2\}$ satisfies $|u \cdot w| \ge \rho$ (hence $\ge \rho/2$, guaranteeing $u \neq 0$) and $|u \cdot g| \ge G/8$. All directions have $\sum u_i = 0$ (keeping target filler constant!) and $\|u\|_1 \le 4$ ($\le 4(b+1)^{S-1}$ progressions).
  - **Necessity of $\rho$ in Eq. (5) (Counterexample 5B)**: without $\rho$, tiny $\rho = 10^{-20}$ allows three snapped hits to become collinear ($\hat{f}[i,j,k]=0$), breaking the divisor bound. With $\rho$, divided-difference perturbations are $\le 2\lambda \ll G/(8N^2), \rho G/(16N^3)$, preserving distinctness and noncollinearity.
  - **Necessity of the variable target slot (Counterexample 5C)**: if target were filler-only and the unique weight maximum, all count-preserving directions on non-target slots have $u \cdot w = 0 < \rho/2$. Including a dedicated variable slot $c_{\text{target}}$ fixes this.
  - **Integer rigidity**: $4 \times 4$ determinant perturbation is $\le 24 N^2 (2 N^a + 3) N^{-a-6} \le 120 N^{-4} < 1$ ($N \ge 4$), forcing $\det M(z) = 0$. Noncollinearity gives $\gamma \neq 0$ and distinctness gives $K_{\text{det}} = \gamma\beta - \alpha\delta \neq 0$ with $|K_{\text{det}}| = O(N^{4a+4})$, yielding $\le 2 d(|K_{\text{det}}|) = N^{o_a(1)}$ hits per line (Test 5B).
- **Line 130 (Cost accounting & constants)**:
  - Expected repair cost: $O(n+T) \cdot r \cdot \frac{N^{o(1)} S}{N} \cdot O_a(\ell^2) = N^{o(1)} r n S / N = o(n)$ since $S = O(n)$ and $r n = O(N^{1-\eta}\ell^{20})$.
  - Expected exceptional-read cost: $O((n+T)\ell^{-8}) \cdot O_a(\ell^3) = O_a((n+T)\ell^{-5}) = o(n)$.
  - Deterministic first-layer cost: $O_a((k+\ell)\ell^2 + r \ell^3) = O_a((r+k)\ell^3)$, swallowed by $(r+k)\ell^{20}$ in $n = \lceil c_0(C + (r+k)\ell^{20})\rceil$ for large $N$ (so $c_0$ only needs to exceed an absolute multiple of $1/c_{\text{DISJ}}$; $N$ is large depending on $a, \eta$).
  - Total error $\le 1/3 + 1/100 + o(1) + O(N^{-3}) < 2/5$, contradicting Razborov's non-disjointness lower bound.

---

## 5. What Is Usable and Concrete Strengthenings

### Precisely usable components
1. **The single-message Vandermonde Fekete-basis protocol** (Section 2): reusable for *any* setting where sender functions admit local degree-$D_0$ polynomial approximations in a shared coordinate $u(y)$ on a group $G$.
2. **Zero-spacing near/far split** (Sections 1 & 3): eliminates minimum value spacing whenever $\log|v_y - v_z|$ admits local additive polynomial approximation on nonexceptional groups.
3. **5-direction count-preserving curvature + integer divisor rigidity** (`curvature.md` + Section 5): completely independent of score architecture, works for arbitrary weight ratios, duplicate labels, and tiny $\rho, G > 0$.
4. **Two-binary-search real comparison** (Section 4): avoids HKLM point location whenever the residual is a single shared scalar $V_B$.

### Proven/viable strengthenings toward more general learned embeddings and lookup tables
1. **Arbitrary real-valued 1D lookup $\psi : [0, M) \to \mathbb{R}$ + $L_0$-layer ReLU/polynomial MLP (with value spacing $\ge N^{-a}\epsilon$)**:
   - *Obstruction without modification*: Test 1C shows unequal $\psi$-widths break the $O(Pk)$ pole/zero exclusion (a single root at $0$ hits all $J$ geometric intervals $[2^j, 2^{j+1}]$).
   - *Fix*: for piecewise **polynomial** $\Phi(\psi(y))$ (no denominators, e.g., ReLU/leaky-ReLU/polynomial MLP) with value spacing $\ge N^{-a}\epsilon$, sort each alphabet by $\psi(y)$ into $J$ groups of size $b_0$, use `opposite.md`'s 2-reference domination $(z_1, z_2)$ instead of $(z, s)$, and Taylor-expand $e^{s_x(\psi) - s_x(\psi_{z_2})}$ directly in $\psi$ (**no pole exclusion, no $\log|v_y-v_z|$**; verified Test 6C). Replacing consecutive-sumset pigeonhole by general pigeonhole ($J^2 n + J T^2 = o(N^4)$) yields incompatibility of
     $$r F \le N^{1-\eta}, \qquad (r P k)^2 F \le N^{4-\eta}.$$
     For $L_0$ ReLU layers of width $O(W)$ on top of an **arbitrary 1D lookup table $\psi$**, this gives
     $$W \ge N^{\min(1/2,\, 4/(2 L_0 + 3)) - o(1)}$$
     — preserving the **full square-root bound $N^{1/2-o(1)}$ through $L_0 = 2$** at arbitrary query-key dimension and unrestricted logits! (Without value spacing, if $\psi$ has $O(\log N)$-bit dynamic range, at most $O(\ell)$ intervals double distance from a root, recovering the same exponent with $J$ multiplied by $\ell$.)
2. **DAG / ResNet / generalized piecewise-linear embeddings**: skip connections, maxout-of-$s$, PReLU, abs, and hardtanh all keep $k = 1$ with $P \le \prod_{t=1}^{L_0} (s_t w_t + 1)$, immediately covered by eq. (1).
3. **Sparse arbitrary lookup override (hybrid parametric + memorized tokens)**: adding an arbitrary lookup override on $M_0$ tokens excludes at most $M_0$ groups (or deletes $M_0$ labels from $G_A, G_B$); the full theorem survives verbatim for $M_0 = o(b_0)$ (or $M_0 = o(J / (r \ell^8))$).
4. **Quantized / $P$-codebook arbitrary lookup table (arbitrary dimension $m$, unrestricted logits, no value spacing)**: if `embed : [0, M) → ℝ^m` takes $\le P$ distinct values on arbitrary sets (not intervals!), picking the largest constant set in each alphabet ($|S_A|, |S_B| \ge L/P$) makes Bob's private embeddings identical ($0$ bits for Layer 1), forcing $C \ge \Omega(N)$ whenever $P^2 C \le N^{4-\eta}$.
5. **Low-rank receiver-dependent values $v(x,y) = \sum_{j=1}^q \alpha_j(x)\beta_j(y)$**: replace 1D sorted search in Section 4 by HKLM point location on $q$ unknown scalars $V_{B,1},\ldots,V_{B,q}$ at cost $O_a(r q \log^2(2q)\ell^3)$.
6. **Hard barrier for unrestricted $\Theta(\log N)$-dim lookup**: an arbitrary lookup table with $m = \Theta(\log N)$ can encode binary bits / dyadic frequencies, oscillating on every adjacent integer ($P = \Theta(N^4)$) and defeating any interval-based smoothness argument; in fixed dimension $d$, `opposite.md` already gives $W_* \ge N^{\min(1/2, 4/(1+4Hd)) - o(1)}$ without smoothness.

---

## 6. Executable Test Summary

All tests in [audit_tests.py](audit_tests.py) passed (full log in [test_output.txt](test_output.txt)):

- **1A**: Exchangeability domination $\le 2/(T+1)$ with heavy ties & tight distinct worst-case (`0.1795 <= 0.1818` at $T=10$).
- **1B**: Exact mod-$M$ tag separation (all 6 pair types), sumset length $2b_0 - 1$, $\le 3$ colliding reference groups.
- **1C**: Equal-width pole exclusion $\le 9$ groups/root; **counterexample confirmed** on unequal geometric widths ($50/50$ groups hit by root at $0$).
- **2A–2B**: 140-digit Decimal verification of rational approximation ($10^{70}$ scale, $|\alpha|=4.001$, exact zero), log-difference ($10^{-80}$ zero spacing), exact `Fraction` max-volume Vandermonde basis ($|\alpha_t| \le 1$) and Eq. (3) radius.
- **3**: Near/Far branches including $\rho = 0$ on occupied with nonconstant unoccupied $s_x$, $\rho = 10^{-40}$, huge Alice weight $e^{200} W_z$, and distant logits $\sim 1000$ with $|v_y-v_z| \sim 10^{-60}$.
- **4**: Full 2-party two-binary-search + $(n+2)$-bit rank comparison with ties and $10^{-30}$ gaps (30/30 exact).
- **5A–5B**: 5-direction curvature under $\rho = G = 10^{-40}$, dim-1 degeneracy, duplicate references + target weight max; **counterexamples confirmed** for dropping $\rho$ in Eq. (5) (collinear snapped hits `[0,1,2]`) and dropping the variable target slot (weight slope $0$); exact $4\times 4$ determinant & signed divisor rigidity on 20 hits.
- **6A–6C**: Telgarsky ReLU sawtooth & $L_0$-layer exact bit-extraction ($w = O(M^{1/L_0})$); **3-layer** $P=1, k=2, m=3, H=1$ unrestricted-logit Match3 solver; strengthening to arbitrary scrambled/geometric 1D lookup $\psi(y)$ + ReLU MLP without pole exclusion.
