# Independent Audit Report: `sprint/binary.md` and Imports

## 1. Executive Verdict

**No fatal mathematical gaps were found** in [binary.md](../binary.md), [cross_rank.md](../cross_rank.md), [piecewise.md](../piecewise.md), or their cited dependencies ([curvature.md](../curvature.md), [opposite.md](../opposite.md), [interactive_depth.md](../interactive_depth.md), [repeated.md](../repeated.md)).

On the strengthening question (**\(p_0 < 1/2\) vs. \(p_0 < 1\)**): **`p_0 = 1/2` (and `β = 1/2` in §1) is a sharp barrier** when \(I_x\) varies with the receiver \(x\). We prove two complementary barriers in Section 4:
1. **Algorithmic barrier for all fixed-target reductions at \(p_0 = 1/2\) (and \(\beta = 1/2\))**: an explicit, deterministic, zero-error 2-layer `PosFree.outputGrid` transformer with \(|I_x| \le \lfloor l/2 \rfloor\), \(u_x \equiv 0\), linear literal bit keys of dimension \(l+2\), \(H=1\), \(r=l+1\), and \(W_* = O(\log^2 N)\) solves fixed-target Match3 on every length-\(N\) input from \(A \cup B \cup \{t\}\).
2. **Target-independent subcube-rank barrier at \(p_0 = 1/2\)**: even when scores are fixed before choosing \((J, c_A, c_B, t)\), there exist deterministic scores with \(|I_x| = \lfloor l/2 \rfloor\) and \(u_x \equiv 0\) whose relative-\(\delta\)-approximate weight rank on every \(m_0\)-bit subcube (\(C\log l \le m_0 \le 0.99l\)) is \(\Omega(2^{m_0}/\sqrt{m_0})\) (linear bit keys) or \(\Omega(2^{m_0})\) (bounded \(\pm 1\) parity, surviving deletion of any \(o(1)\) fraction of rows), refuting `F <= 2^{m_0} N^{-\eta}` in `binary.md` (2) / `cross_rank.md` (1).

*(Contrast: if \(I_x = I\) is fixed across receivers, `binary.md` §1 already covers all \(p_0 < 1\) by taking \(J = [l] \setminus I\), \(m_0 = (1-p_0)l\), \(s=0\), giving \(W_* \ge N^{\min(1/2, 4(1-p_0)) - o(1)}\).)*

---

## 2. Verification Against True `PosFree.outputGrid`

Inspected [PosFree.lean](../../work/PosFree.lean), [RealHead.lean](../../work/RealHead.lean), [TraceWords.lean](../../work/TraceWords.lean), and `PortAlphabet` in [AdditiveMatching.lean](../../work/standalone/AdditiveMatching.lean#L10320-L10580).

| Assumption in `binary.md` / `cross_rank.md` | Status on true `PosFree.outputGrid R` |
|---|---|
| External affine-grid floor after exact softmax mean | **Exact match**: `PosFree.outputGrid R = exactMean (Grid.q R)` where `Grid.q R u = ⌊u R^{192}⌋ / R^{192}` (`ε = R^{-192}`, offset `a_0 = 0`), applied to each head coordinate `coord` before head summation `raw = ∑ h, coord` (`r ≤ |F||H| = mH`). |
| Sender-only shared value table `v_y` | **Exact match**: `coord` uses `project (X j) (A.V h o)`, independent of receiver `X i`. |
| Position-free with repeated symbols | **Exact match**: `PosFree.step` depends only on the multiset of rows and the row's own vector. |
| Sender-value range `max v - min v ≤ N^a ε` | **Additional hypothesis (not implied by `PosFree.outputGrid R` + `TraceWords.Fits S`, `#S ≤ 2^p`)**: arbitrary finite `S` can have unbounded dynamic range, and `R` can be superpolynomial in `N`. On `PortAlphabet.words L`, `(max v - min v)/ε ≤ 2 R^{384}`, requiring `R = N^{O(1)}` (`L = O(\log N)`). Explicitly acknowledged in `piecewise.md` L22 and `binary.md` L3. |
| Last-layer budget `C = O(1 + mHp ℓ^2)` | **Requires `TraceWords.Fits S` with `#S ≤ 2^p`** (public monotone outcomes in layer 2) or `2^p` bounded layer-2 grid range; then `W_* = r + C ≤ O(mpHD ℓ^2)` for `D = 2`. |
| Score decomposition (1) (`|I_x| ≤ p_0 l`, `deg u_x ≤ b`, `osc(u_x) ≤ B_0`) | **Additional structural hypothesis**: `PosFree.Model` has arbitrary `embed : ℕ → Row F`, bounding only bilinear score rank by `|F| = m`. Explicitly noted in `binary.md` §3. |
| Internal rounding `PosFree.fixed R` | **Outside scope**: explicitly excluded in `binary.md` §3. |

---

## 3. Audit of High-Risk Proof Components

### 3.1 Conditional Distribution of Chosen Digits (`binary.md` §2)
- `J` is uniform on \(\binom{[l]}{m_0}\); `c_A, c_B` are independent uniform on \(\{0,1\}^{[l]\setminus J}\); `u_1,\dots,u_{3n}` is a uniform ordered sample of `3n` distinct vectors in \(\{0,1\}^J\).
- For any fixed index `k`, conditional on `J`, both `u_k` (and `1 - u_k`) on `J` and `c_A` (or `c_B`) outside `J` are independent uniform, so `a_k` (or `b_k`) is uniform on \(\{0,1\}^l\) independent of `J`. Hence **`J` is marginally independent of `a_k` (and `b_k`)**, and conditional on `(tape, a_k)`, `J` remains uniform on \(\binom{[l]}{m_0}\).
- Linearity of expectation over the `4nr` private `(candidate, read)` pairs requires **no** joint independence across candidates or reads.
- For `s = ⌊β m_0⌋`, `{|J ∩ I_x| > s} ⊆ {|J ∩ I_x| ≥ β m_0}` even when `β m_0 ∉ ℤ`. Maclaurin's elementary symmetric mean inequality `(e_{m_0}(a)/\binom{l}{m_0})^{1/m_0} ≤ e_1(a)/l` applied to positive `a_i ∈ {1, e^λ}` yields `E[e^{λ |J ∩ I_x|}] ≤ (1 - p_0 + p_0 e^λ)^{m_0}` and exact Chernoff tail `2^{-m_0 D_2(β ‖ p_0)}`.
- Measurable selection of `(I_x, g_x, u_x)` for continuous tapes is valid via fixed enumeration of subsets `I_x` of size `≤ ⌊p_0 l⌋` and canonical linear feasibility selection (e.g., minimum-norm solution in the closed polyhedron).

### 3.2 Entropy Exponents, Taylor Order, and Arithmetic Embedding (`binary.md` §§1–2)
- **Taylor order `t`**: On `[-B_0, 0]`, Lagrange remainder gives relative error `≤ e^{B_0} B_0^{t+1}/(t+1)! ≤ e^{B_0}(e B_0/(t+1))^{t+1}`. Taking `t = O_a(1 + B_0 + ℓ / ln(2 + ℓ/(1+B_0)))` makes relative error `≤ N^{-40a-240} = δ`, and `t = o(\log N)` whenever `B_0 = o(\log N)`.
- **Multilinear rank**: Reducing `e^{g_x + max u_x} P_t(u_x - max u_x)` modulo `y_i^2 = y_i` uses only the `R = T_{m_0}(s + bt)` common monomials regardless of how `I_x` varies. Taking `t ≥ 1` ensures `max(s, b) ≤ s + bt`, so both exact score rank `d` and approximate weight rank are `≤ R`, and `C + r(1 + d + R) ≤ 3(C + rR) = 3F`.
- **Exponents (3) and (4)**: For `0 ≤ β < 1/2`, `b = O(1)`, `B_0 = o(\log N)`, `R ≤ N^{c H_2(β) + o(1)}`. A fixed power saving over (4) yields:
  - `rF ≤ 2 W_*^2 R ≤ N^{1 - η}` from `(1 - c H_2(β))/2`;
  - `F ≤ 2 W_* R ≤ 2^{m_0} N^{-η}` from `c(1 - H_2(β))`;
  - Expected exception simulation cost `O_a(nr ℓ^3 2^{-m_0 D_2(β ‖ p_0)}) = o(n)` from `c D_2(β ‖ p_0)`.
  - For any `0 < p_0 < 1/2`, `β = (p_0 + 1/2)/2` and `c = 1/2` give strictly positive exponent; for `sup_x |I_x| = o(\log N)`, fixing small `β > 0` then small `p_0` with `D_2(β ‖ p_0) ≥ 1` yields `1/2 - o(1)`.
- **Arithmetic embedding**: `100 L ≤ M < 200 L` puts `S_* = 16L + c_A + c_B + D_0 ∈ [16L, 18L - 2]`, ruling out all five unwanted pair types (`A+A`, `B+B`, `A+T`, `B+T`, `T+T`) mod `M`. Lowest-bit-upward induction proves `∑_{i∈J}(x_i+y_i)2^i = ∑_{i∈J}2^i ⟺ ∀ i∈J, x_i+y_i = 1` with zero carries, unaffected by `c_A, c_B` and valid for both index-reuse conventions.

### 3.3 Tiny Spreads, Max-Volume Basis, and Exact Ties (`cross_rank.md` §3)
- Stacked column features `(1, v_y, P_{xy}, P_{xy} v_y, U_{xy}, U_{xy} v_y)` over non-exceptional candidate rows `x ∈ X_{\rm good}` have rank `≤ b_1 = 2 + 2R + 2(d+1) ≤ 4F = o(N)`.
- Max-volume basis coordinates satisfy `|c_j(y)| ≤ 1`, so `|α_j| ≤ N` regardless of score/value magnitudes, costing `O_a(b_1 ℓ)` bits per read.
- **Branch 1 (`U_0 > τ`)**: `ρ ≥ 1 - e^{-τ} ≥ τ/2`, total error `≤ (2N+1) b_1 δ B_1 ≤ 4 N b_1 δ B_1 ≤ N^{-4a-14} ρ R_θ^*` (`B_1 ≤ 2 R_θ^*`). Exact zero radius if `B_1 = 0`.
- **Branch 2 (`U_0 ≤ τ`)**: Both `U_{xy}` and `U_{xy}(v_y - θ)` are linear forms on the basis features, so `|U_{xy}| ≤ b_1 U_0 = o(1)` and `|U_{xy}(v_y - θ)| ≤ b_1 B_2`. Thus `|e^{U_{xy}} - 1 - U_{xy}| |v_y - θ| ≤ 2 |U_{xy}| \cdot |U_{xy}(v_y - θ)| ≤ 2 b_1^2 U_0 B_2`, giving total error `≤ W_{xz}(b_1 δ + 2 N b_1^2 U_0) B_2`.
- **Inequality `W_{xz}|U_{xy}| ≤ 4 ρ W_{xy}`**: Holds for all `ρ ∈ [0, 1]` and `|u| ≤ τ ≤ 1/2`: if `ρ ≤ 1/2`, `e^{-u}|u| ≤ 2|u| ≤ 4(1 - e^{-|u|}) ≤ 4ρ`; if `ρ > 1/2`, `e^{-u}|u| < 1 < 2 < 4ρ`.
- **Degenerate cases (`ρ = 0`, `G = 0`, `U_0 = 0`, `B_2 = 0`)**: All yield exact error radius `0` and exact tie resolution without repair.

### 3.4 Counts, Filler Invariance, and Five-Direction Curvature (`cross_rank.md` §4, `piecewise.md` §5, `curvature.md`)
- `S_0 = 2n + 1 = o(N)` slots with independent uniform `c_i ∈ {0, …, b}`, `b = ⌊N/S_0⌋ - 1`, filler target copies `N - ∑(1+c_i) ≥ 0`.
- Along every count-preserving direction `u` (`∑ u_i = 0`), the filler count is constant, contributing only to `Z_0, P_0` and not `Z_1, P_1`, while `1 ≤ Z(j) ≤ N` and `∑ m_i g_i = 0` hold across all `S_0` slots (including the variable target slot).
- The ≤ 5 count-independent directions satisfy `‖u‖_1 ≤ 4`, yielding `≤ 4(b+1)^{S_0 - 1}` maximal progressions per direction, divided differences `|f[i,j]| ≥ G/(8N^2)` and `|f[i,j,k]| ≥ ρ G/(16 N^3)`, which survive snapping within `λ = ρ G N^{-2a-6}` (perturbation `≤ 2λ`).
- Under `G ≤ N^a ε`, the 4×4 integer determinant perturbation is `O(N^2 (N^a + 2) λ/ε) = O(N^{-4}) < 1`, giving `N^{o(1)}` hits per line and expected repair cost `N^{o(1)} r n^2 / N = o(n)`.
- Both exceptional-row selection (`binary.md` §2) and slot disclosure (`cross_rank.md` §2) are independent of the count cube.

### 3.5 Arbitrary Real Comparison and Adaptive Transcripts (`piecewise.md` §4, `cross_rank.md` §3)
- For fixed prior transcript `Π` (including Bob's basis message `M_B`), Alice's list length `M_list` of `U_0 ≤ τ` endpoints is public, her sorted list `L_A(X, Π)` depends only on `(X, Π)`, and Bob's scalar `V_B(Y)` depends only on `Y`.
- Along any deterministic binary-search path, Alice's midpoint `a(X)` and Bob's `b(Y)` map to exact `(n+2)`-bit integer ranks in the publicly enumerated union `U = a(\{0,1\}^n) ∪ b(\{0,1\}^n)` (`|U| ≤ 2^{n+1}`), handling arbitrary real values and exact ties with zero truncation.
- Two binary searches find `i_1 = min\{j : t_j ≥ V_B\}` and `i_2 = max\{j : t_j ≤ V_B\}`, determining all ternary signs (`+`, `0`, `-`) across `≤ 4n(N^a + 2)` endpoints in `O_a(ℓ^3)` bits per read.
- Capping variable costs (exceptions and repairs) at a small constant times `n` ensures rare comparison errors never inflate communication and add only `o(1)` to error probability.

---

## 4. Sharp Barrier at `p_0 = 1/2` (and `β = 1/2`)

### Barrier 1: Exact 2-Layer `PosFree.outputGrid` Match3 Solver for Any Fixed Target at `p_0 = 1/2`
Fix any target `t = -(16L + t_0) mod M` (`t_0 ∈ [0, 2L)`) on `A = 4L + [0, L)`, `B = 12L + [0, L)` (`L = 2^l`, `100L ≤ M`), or equivalently on any `m_0`-bit subcube (`binary.md` §1 at `s = ⌊m_0/2⌋`). For each `x ∈ A` with partner offset `\hat x = t_0 - (x - 4L) ∈ [0, L)` (binary vector `\hat x ∈ \{0,1\}^l`):
- If `|\hat x| ≤ ⌊l/2⌋`: set `I_x = supp(\hat x)` (`|I_x| ≤ ⌊l/2⌋`) and linear score `S_{xy} = Λ(1 - |\hat x| + ∑_{i ∈ I_x} y_i)` for `y ∈ B`.
- If `|\hat x| > ⌊l/2⌋`: set `I_x = [l] \setminus supp(\hat x)` (`|I_x| = l - |\hat x| ≤ ⌊l/2⌋`, valid for both odd and even `l`) and linear score `S_{xy} = Λ(1 - ∑_{i ∈ I_x} y_i)` for `y ∈ B`.
- Set `S_{xt} = Λ/2`, `S_{xy} = 0` for `y ∈ A`, and `S_{yx} = 0` on `B × A`. Take `Λ = ⌈10 \ln(2N)⌉`, `u_x ≡ 0` (`b = 0, B_0 = 0`).

Use **1 head** (`H = 1`) with linear literal bit keys of dimension `l + 2 = O(\log N)` and `r = l + 1 = O(\log N)` shared sender value coordinates `v_y^{(k)} = \mathbf{1}[y ∈ B \text{ and } |y - 12L| = k] ∈ \{0, 1\}` (`k = 0, …, l`), with `PosFree.outputGrid` mesh `ε = R^{-192} ≤ 1/(2N)` (`a = 1`).
- At receiver `x ∈ A`, every sender `y ∈ B` achieving score `Λ` satisfies `supp(\hat x) ⊆ supp(y)` (when `|\hat x| ≤ ⌊l/2⌋`) or `supp(y) ⊆ supp(\hat x)` (when `|\hat x| > ⌊l/2⌋`). Among all such `y`, **`\hat x` is the unique sender with Hamming weight `k = |\hat x|`**; all other `y ∈ B` have either score `≤ 0` or `v_y^{(k)} = 0`.
- Hence in read `k = |\hat x|`: if `\hat x` is present, `f^{(k)}(x) ≥ e^Λ / (N e^Λ) = 1/N ≥ 2ε`; if `\hat x` is absent, since `t` contributes `≥ e^{Λ/2}` to the denominator, `f^{(k)}(x) ≤ N e^{-Λ/2} < ε`.
- Layer 1's local map outputs flag `\mathbf{1}[⌊f^{(|\hat x|)}(x)/ε⌋ ≥ 1] = \mathbf{1}[\hat x \text{ present}]`. Layer 2 runs one uniform head at `t` to OR these flags with mesh `ε ≤ 1/(2N)`.
- **Total cost**: `r = O(\log N)`, `C = O(\log^2 N)`, `W_* = O(\log^2 N)`, zero error on every length-`N` input from `A ∪ B ∪ \{t\}` (arbitrary repetitions, counts, either index convention). Thus **no fixed-target reduction can extend `binary.md` to `p_0 = 1/2` or `β = 1/2`**.

### Barrier 2: Target-Independent Subcube-Rank Barrier at `p_0 = 1/2`
Even when `S_{xy}` is fixed **before** selecting `(J, c_A, c_B, t)` (so `t` is unknown to the network), draw `I_x` i.i.d. uniformly from \(\binom{[l]}{\lfloor l/2\rfloor}\) for every `x ∈ A` (`u_x ≡ 0`). On any `m_0`-bit subcube `(J, c_A, c_B)` (`2 \log_2 l + C ≤ m_0 ≤ 0.99 l`), each `S ⊆ J` of size `k = ⌊m_0/2⌋` satisfies `Pr[I_x ∩ J = S] = Θ(2^{-m_0} \sqrt{l/(l-m_0)}) ≥ c_1 2^{-m_0}`. Across `2^{m_0}` independent rows `x`, McDiarmid's inequality + union bound over all `\binom{l}{m_0} 2^{2(l-m_0)} ≤ 2^{3l}` subcubes yields a single deterministic assignment `x ↦ I_x` such that on **every** subcube `(J, c_A, c_B)`:
1. **Linear literal bit keys** `S_{xy} = Λ ∑_{i ∈ I_x} y_i` (`Λ = l + 10`, score rank `≤ l`): `K = Ω(2^{m_0}/\sqrt{m_0})` distinct `k`-subsets appear as `S_x = I_x ∩ J`. On these `K` rows and columns `v = 1_S`, dividing row `x` by `C(x, c_B) e^{Λ k}` yields `1` on the diagonal and `≤ e^{-Λ} ≪ 1/(10 K)` off-diagonal. Every relative-`δ` approximation `P` (`δ ≤ 1/3`) stays strictly diagonally dominant, so **`rank(P) ≥ K = Ω(2^{m_0}/\sqrt{m_0})`**.
2. **Bounded `±1` parity** `S_{xy} = \chi_{I_x}(y)` (score spread `2`): `K = c_0 2^{m_0}` distinct nonempty Walsh characters appear as `±\chi_{S_x}(v)`, forming an orthogonal matrix `A` (`A A^T = 2^{m_0} I_K`). Even after deleting any `o(1)` fraction of rows, for any relative-`δ` approximation `P` to `W = \cosh(1) + \sinh(1) A`, Eckart–Young gives `(K' - rank(P) - 1) 2^{m_0} ≤ (e δ / \sinh(1))^2 K' 2^{m_0}`, so **`rank(P) ≥ Ω(2^{m_0})`** for `δ < \sinh(1)/(2e)`.

Both constructions immediately extend to all `p_0 ≥ 1/2` (simply ignore `|I_x| - ⌊l/2⌋` bits), proving `F ≤ 2^{m_0} N^{-η}` in `binary.md` (2) / `cross_rank.md` (1) is impossible at `p_0 ≥ 1/2`.

---

## 5. Adversarial Tests

All claims above (9 test suites covering arithmetic carry-freeness, exact joint uniformity `(J, a_k)` & Maclaurin hypergeometric tail, Taylor rank & exponents, tiny spreads `U_0 ≤ τ` & exact ties, 5-direction curvature & 4×4 integer rigidity, ranked GF(2) binary searches, Barrier 1 exact 2-layer `PosFree.outputGrid` solver on odd/even `l`, Barrier 2 linear-key & parity subcube rank, and `PosFree.outputGrid` value-range sensitivity) were implemented and passed in [adversarial_tests.py](adversarial_tests.py).
