# Adversarial Audit of `sprint/DeepUpper/polynomial.md` (Sections 1–6)

## Executive Verdict

**Conditionally SOUND — requires two concrete repairs (one critical, one moderate) plus three minor model/expositional fixes.**

Once repaired, the core mathematical construction in [polynomial.md](../../DeepUpper/polynomial.md) is **rigorous, deterministic, position-free, and exact** for all $N \ge 3, M = N^4$, all multiplicities, both reuse and three-distinct-index Boolean Match3, simultaneously at every physical row, under [PosFree.fixed](../../../work/PosFree.lean) and [FullHead.head](../../../work/FullHead.lean), with nonpositive scores, $m, H = O(\log N)$, $|\mathcal A| = N^{O(1)}$ in [TraceWords.Fits](../../../work/TraceWords.lean), and $\log_2 S = O(N \log N)$ bits (genuine word cost $O(N \log^3 N)$ vs alphabet-index cost $O(\log^3 N)$).

---

## 1. Refutations & Exact Minimal Repairs

### Bug 1 (CRITICAL — Section 4 L110, L116–119 & Section 5 L150): Input-dependent $D = 54N + d$ breaks constant-value projections

- **Claim in paper**: Section 4 sets $D = 54N + d$ (L110) and specifies "the following constant-value projections on this head: $C_\pm = 2N^3(G^D/p + G^{D_\pm}/(8pN^2)),\; V_\pm = C_\pm / S$" (L116–119; echoed at L150 "the resulting constant-value slots").
- **Refutation**: $d = |U| \in \{1, \dots, N\}$ is **input-dependent**, whereas `A.V h o` in `PosFree.Block` is a **fixed** matrix independent of the input. Thus $V_\pm = C_\pm(d)/S$ cannot be realized as a constant-value projection from the `1` coordinate. Fixing any single $D_0 = 54N + d_0$ shifts $C_\pm$ by $G^{d - d_0}$ and extracts the wrong polynomial coefficient $[X^{d_0}]$ instead of $[X^d] = P(s-y)$.
  - **Explicit counterexample** ($N=4, M=256, p=1031, x=[1,2,253,10], d=4$, witness $1+2+253=256$): at $t=1, w=1, y=2$, the true coefficient $[X^4]$ is $P(253) \equiv 0 \pmod{1031}$, whereas a fixed $D_0 = 54N + 3$ projection extracts $[X^3] \equiv 88 \not\equiv 0 \pmod{1031}$, missing the partner!
- **Minimal Repair B (Recommended — restores true constant-value projections)**:
  Replace $X^{d-j}$ by $X^{N-j}$ in the holder polynomial (L80):
  $$h_z(X) = \frac{1}{c_z} \sum_{j \text{ assigned to } z} j!\, a_j X^{N-j}.$$
  Because $0 \le N - d \le N - j \le N$:
  1. $X^{18N} h_z(X)$ still lies in depths $[18N, 19N]$, and $u_y$'s $h$-part still lies in $[30N, 32N]$.
  2. The target depth becomes the **input-independent constant** $D = 55N$.
  3. At $X^{55N}$, the mixed $g, h$ product extracts $[X^N]\big(Q_t(X)^2 E_{-y}(X) \sum_{j=0}^d j! a_j X^{N-j}\big) = \sum_{j=0}^d ([X^j] E_{s-y}) j! a_j = P(s-y)$ because $k + (N-j) = N \iff k = j \le d$, so no $k > d$ terms contribute.
  4. No linear ($\le 40N$), $g+g$ ($\le 52N$), or $g+(+)/h+h$ ($\ge 60N$) term hits $55N$.
  5. Section 6 (L160) already bounds $G^D \le G^{55N}$, so every error inequality remains valid verbatim, and $C_\pm, V_\pm$ become genuine input-independent constants (improving Layer 6's output alphabet from $O(N^2)$ to $N+1$ ticks per slot).
- **Alternative Repair A (Dynamic value coordinates)**: Keep $D = 54N + d$ and emit $V_+(d), V_-(d)$ as two dynamic coordinates of `X_5` from Layer 5's `act` (identical on all rows since every row knows $d$), selected with weight $1$ by `A.V`. Valid in `PosFree.fixed` with $|\mathcal A| = N^{O(1)}$ ($O(N^2)$ outputs per slot), though no longer constant-value matrix projections.

### Bug 2 (MODERATE — Section 5 Step 4 L148): Missing Layer 4 self-copy of $P(r_j)$ and incomplete sender-key sufficiency

- **Claim in paper**: L148 states *"All requests, data keys and copies are prepared by the third row map. In particular $P(r_i)$ and $i$ suffice at a sender to form its keys for every coefficient request."*
- **Refutation (a — missing copy slot)**: In Layer 4's application of Section 2 (L52), whenever a bit sum satisfies $a_{j, b} \equiv 0 \pmod N$, the 3-slot majority cannot distinguish $a_{j, b} = 0$ from $a_{j, b} = N$; the local map `act4` must read the receiver's own bit $F_b(j, s_t)$, which depends on **$(d, j, c_t, P(r_j))$**. Because `PosFree.step` passes only `raw4` to `act4`, omitting $P(r_j)$ from Layer 4's self-copy head makes `0`-vs-`N` ties undecidable.
  - **Explicit counterexample** ($N=3, M=81, p=331$, distinct-index Match3, $x=[1,2,78]$, ground truth `[1,1,1]`): omitting $P(r_j)$ from Layer 4's self-copy flips the network output to `[0,0,0]`.
- **Refutation (b — sufficiency inaccuracy)**: Forming Layer 4's sender key $\hat k^{(4)}_b$ requires **$(d, i, c_y, P(r_i))$**, not just $(P(r_i), i)$: the Lagrange interpolation coefficients $\Lambda_{d,i,j}$ depend on $d$, and the distinct-sum scaling $g(j, s_y) = \lfloor (N+1) f(j, s_y)/c_y \rfloor$ depends on $c_y$.
- **Minimal Repair**: Copy $P(r_j) \in [0, p-1]$ through Layer 4's self-copy head (1 extra integer slot; error $< Np/S \ll 1/2$; alphabet impact $O(Np) = O(N^5)$), and note that Layer 3's `act` already has $(d, i, c_y, P(r_i))$ available to build all keys and copies.

### Finding 3 (MINOR / Model Edge — Section 1 L20 & Section 5 Steps 1, 5): Lean `0 / 0 = 0` reliance & Layer 5 dummy queries

- **Layer 1 empty matches**: The 6 repeated-label equality probes ($2t+y-wM=0$ and $t+2y-wM=0$) yield $Z = \sum_j E_j = 0$ whenever the probed partner is absent (e.g. 18 `Z=0` evaluations on $N=3, x=[1,4,76]$). This is valid in [FullHead.lean](../../../work/FullHead.lean) (Lean's totalized real division $0/0 = 0$, explicitly noted at L20), but fails under strict non-zero-denominator hardware semantics.
  - **Clean `0/0`-free repair (optional)**: Embed $(1, y, y^2, y^3, y^4)$ plus the 5 polynomial coefficients of $(y - t)^2(y - z(t))^2$ for each candidate $z(t) \ne t$ (using $z_{\text{eff}} = t$ if $z(t) \notin [0, M)$ or $z(t) = t$). Using 5-dim score $-(1+\log_2 S)(y-t)^2(y-z_{\text{eff}})^2 \le 0$ guarantees $t$ always matches ($Z \ge c_t \ge 1$), returning $N! - (c_t + c_z)$; subtracting $c_t$ recovers $c_z$ with **zero** `0/0` divisions across all 6 layers (word size $O(N^{17}\log N) = O(\log N)$ integer bits, alphabet $O(M^2)$).
- **Layer 5 inactive queries**: L149 leaves unspecified the rank address queried by non-companions, non-holders, unused coefficient slots, inactive phases $\phi \ge P(d)$, and $d \le 2$. Setting all inactive query ranks to `0` (always present since $d \ge 1$) guarantees $Z \ge c_{y_0} \ge 1$ and avoids empty matches in Layer 5.

### Finding 4 (MINOR / Expositional — Section 6 L162): Floor numbering slip

- L162 asserts *"in the final partner head each returned tick differs from its own $C_\pm$ by at most $N$. This also follows directly by summing the first two flooring errors and using $C_\pm N/S < 1$."*
- The bound $C_\pm - N \le Y_\pm \le C_\pm$ is **TRUE**, but it comes from the **second and third** floors (normalization floor $A_y = \lfloor S E_y / Z \rfloor$ and product floor $\lfloor A_y C_\pm / S \rfloor$), not the "first two" (the first/exponential floor cancels completely inside $\sum_y c_y E_y / Z = 1$). Explicitly: $\sum c_y A_y \in (S-N, S] \implies \sum c_y A_y C_\pm / S \in (C_\pm - N C_\pm / S, C_\pm] \subset (C_\pm - 1, C_\pm]$, and subtracting $< N$ across the $N$ product floors gives $C_\pm - N - 1 < Y_\pm \le C_\pm$, hence $C_\pm - N \le Y_\pm \le C_\pm$ by integrality.

---

## 2. Detailed Audit of Sections 1–6

### 2.1 Identities, Quantifiers, Field Bounds & Multiplicity Invariance
- **Parameters & Field Bounds (Sec 1, 3, 4)**: For $N \ge 3, M = N^4 \ge 81$, Bertrand's postulate yields prime $p \in (4M, 8M)$. Hence $p > 4M > d$, $p > 2$, $\gcd(2N, p) = 1$, and $\gcd(c_y, p) = 1$ for all $1 \le c_y \le N$. For $r_i = M + i$ ($0 \le i < N$) and $y \in [0, M-1]$, $r_i - y \in [1, M+N-1] \subset [1, p-1]$, so discrete logs are well-defined for all $j \in [0, N)$ without needing $d$. For $w \in \{0,1,2\}$ and $t, y, z \in [0, M-1]$, $(wM - t - y) - z \in (-3M, 2M] \subset (-p, p)$, so $P(wM-t-y) \equiv 0 \pmod p \iff \exists z \in U,\; wM - t - y = z$ in $\mathbb Z$. The three wrap intervals $t + y \in \{0\}, [1, M], [M+1, 2M]$ are disjoint, so each $y \in U$ hits at most one wrap.
- **Exact Physical Count (Sec 1 L22–27)**: For $c=1$, $\{S/1\}=0 \implies N!-1$. For $2 \le c \le N$, $c \mid N!$ and $S > 2N!$ give $0 < 1/c + \{S/c\}(N!-1)/S < 1/2 + 1/2 = 1 \implies \lfloor \lfloor S/c \rfloor (N!-1)/S \rfloor = N!/c - 1$, summing to $N!-c$. For $N \ge 3$, $N! - N \ge 3 > 0$, separating all $c \in [1, N]$ from empty code $0$. (Note: $N \ge 3$ is also strictly necessary for Section 2's 3-slot majority!)
- **Packed Sum & Distinct-Sum Ceiling Trick (Sec 2)**:
  - $u_y = q_i k_y = \sum_{j=0}^{N-1} F(j, s_y) X^{5N+i-j}$ has depths in $[4N+1, 6N-1]$, with $[X^{5N}] u_y = F(i, s_y)$.
  - Positive $G$-powers in $C \pi_y^{\text{lin}}$ ($C = N G^{5N}$) are integers since $N \mid G$, and $\sum_y c_y I_y = C$ identically.
  - Because $N \ge 3$, at least two of $h \in \{0,1,2\}$ satisfy $a_i + h \not\equiv 0 \pmod N$, giving $Y_h - C = N \lfloor (a_i+h)/N \rfloor - a_i$ and exact majority $(C - Y_h) \bmod N = a_i \bmod N$. Since receiver $t \in U$ ($c_t \ge 1$), $a_i \in \{0, N\}$ is uniquely resolved by $F(i, s_t)$.
  - For $g(i, s_y) = \lfloor (N+1) f(i, s_y) / c_y \rfloor$, the total deficit is $\sum_{y \in U} r_y \le \sum_{y \in U} (c_y - 1) = N - d < N + 1$, so $\lceil (\sum c_y g) / (N+1) \rceil = \sum_{y \in U} f(i, s_y)$ holds for all multiplicities (including $d=1, c_y=N$).
- **Two-Role Asymmetry & Companions (Sec 4)**:
  - $Q_t(X)^2 E_{-y}(X) \equiv E_{s-y}(X) \pmod{X^{d+1}}$ by binomial theorem in $\mathbb F_p[X]/(X^{d+1})$.
  - Pairing each probe $u$ ($g_u = E_{-u}/c_u$) with a distinct companion $z$ ($g_z = -E_{-u}/c_z$) enforces $\sum_w c_w g_w \equiv 0 \pmod p$ (without requiring $z$ to know $c_u$!). This is **structurally essential**: without companions, both $[X^D] F_1^2 \equiv 2 \sum_{u \in \mathcal P} P(s-u) \not\equiv 0 \pmod p$ (corrupting every probe's zero test) and holder terms $h_y \sum c_w g_w \not\equiv 0 \pmod p$ would survive.
  - Because probes, companions, and holders are pairwise disjoint and nonempty for $d \ge 3$, $[X^D] u_y^2 = [X^D] F_2 = 0$ identically, $v_y = [X^D] P_y \equiv -2N r_y \pmod p$, and $\sum c_y v_y = 0$ in $\mathbb Z$.
  - Requiring non-constant $b^+, b^- \in \{0,1\}$ (so $0 < m_\pm < N$ gives strict tie-breaking margin $\pm [1/(4pN), 1/(4p))$) with $b^- - b^+ = \mathbf{1}_{\text{probe}}$ **uniquely forces** $(b^+, b^-) = (0,1)$ on probes and opposite constant pairs $(0,0)$ vs $(1,1)$ on companions vs holders.
  - Because $c_z$ multiplies $f_z^+ - f_z^- = 0$ on companions and holders, companion/holder multiplicities cancel identically, leaving $(Y_+ - C_+) - (Y_- - C_-) = \sum_{y \text{ probe}} c_y [P(wM-t-y) = 0]$.
  - Inactive phases ($\phi \ge P(d)$) with zero features yield $Y_\pm^{\text{inactive}} = C_\pm$ (if $N \mid S$) or $C_\pm - N$ (if $N \nmid S$, using $N \mid C_\pm$), so $(Y_+ - C_+) - (Y_- - C_-) = 0$ automatically!

### 2.2 Initial / Middle / Final Floors
- **All three floors of `FullHead.head` are essential**: under `PosFree.outputGrid` (exact mean with output rounding only), constant-value projections $(N!-1)/S$, $(C+h)/S$, and $V_\pm$ all return identical constants independent of the input, erasing Sections 1, 2, and 4 completely.
- **Sign-insensitivity of the third floor**: Unlike `hashes.md` and `windows.md` (which use $\sigma \in \{-1, +1\}$ and depend on mathematical floor toward $-\infty$), **every** value projection $v_y \ge 0$ and weight $A_y \ge 0$ across all 6 layers here is nonnegative! Even when the integer coefficient $v_y = [X^D] P_y$ in Section 4 is negative, the positive leading integer $I_y^\pm \approx 2N^2 G^D/p \gg |v_y|/p$ keeps $I_y^\pm + v_y/p + \Delta_y^\pm + e_y^\pm > 0$, so mathematical floor and truncation toward $0$ agree everywhere, while $I_y^\pm + \lfloor v_y/p + \Delta_y^\pm + e_y^\pm \rfloor$ still handles negative $v_y$ exactly.

### 2.3 Section 6 Error Bounds
All four bounds in (1) (sum $< 1/(4N)$) and all three bounds in (3) (sum $< 1/(8pN)$) hold with huge margin ($\ge 10^{10}\times$ at $N=3$):
- Cauchy estimate on $|z| = 1/(2u_*)$: $\frac{2e^{1/2}}{2-e^{1/2}} \approx 9.387 < 10$, giving $|2N^3 \pi_y - P_y^{(j)}| \le 10N^2(2u_*)^{j+1}/(1-2u_*)$.
- Normalized weight perturbation: $|\widehat\pi_y - \pi_y| \le 12/(NT) + 1/S < 20/(NT) < 20/T$.
- Coefficient norms: $\|u_y\|_1 \le 4N^2p^2 \le 8N^2p^2 = U_0$, $\|P_y\|_1 \le 6N^2(1+U_0)^2 \le 14N^2(1+U_0)^2$. (Note: L160 drops a factor $1/p$ in the negative-power bound $28N^2(1+U_0)^2/G$, which still holds since $G = 2^{40} N^{12} p^8 \gg 8pN \cdot 28N^2(1+U_0)^2$.)

### 2.4 Six-Layer Schedule, Zero Hidden State, and `TraceWords.Fits` vs True Hardware Words

| Layer | Input Row `X_{l-1}` (coords) | Heads $H_l$ | Output `raw_l` (disjoint slots) | `act_l` computes (local only) | Max Alphabet $|\mathcal A_l|$ |
|---|---|---|---|---|---|
| **1** | $1, t, t^2, \{\text{pref}_\ell, \text{pref}_\ell^2\}_{\ell=1}^{B-1}$ ($O(\log N)$) | $7 + (B-1)$ | self count/label (2), 6 rep counts, $B-1$ prefix counts | $c_t, t, B_t, L_t, \{P_\ell\}, \lfloor\frac{N+1}{c_t}\rfloor$ | $O(N^8 \log N)$ (scores) |
| **2** | above + $\{P_\ell\}, c_t, B_t, L_t, w_y, \{w_y \mathbf 1_{b_\ell=0}\}$ ($O(\log N)$) | $B + 1$ | $2B$ prefix means + $(4+B-1)$ self-copy slots | $d$, sorted distinct rank $i$, $\hat q_i, \{\hat k^{(3)}_b\}$ | $O(N^5 \log N)$ |
| **3** | $1, i, i^2, t, c_t, d, B_t, L_t, \hat q_i, \{\hat k^{(3)}_b\}$ ($O(\log N)$) | $K_3 + 1$ | $3K_3$ packed slots + 6 self-copy slots | $P(r_i) \in \mathbb F_p$, $\{\hat k^{(4)}_b\}$ from $(d, i, c_t, P(r_i))$ | $O(N^6 \log N)$ |
| **4** | $1, i, i^2, t, c_t, d, B_t, L_t, P(r_i), \hat q_i, \{\hat k^{(4)}_b\}$ ($O(\log N)$) | $K_4 + 1$ | $3K_4$ packed slots + **7** self-copy slots (incl. **$P(r_i)$**) | $a_i \in \mathbb F_p$, phase fetch ranks ($0$ when inactive) | $O(N^8 \log N)$ |
| **5** | $1, i, i^2, t, c_t, d, B_t, L_t, a_i$, 20 rank-query pairs ($49$) | $21$ | $20$ fetched words + 6 self-copy slots | $\{\hat q_{t,d,w}\}_{w=0}^2, \{\hat k_\phi\}_{\phi=0}^4$ | $O(N^5)$ |
| **6** | $1, i, i^2, d, B_t, L_t, 3$ queries, $5$ keys ($14$) | $16$ | $30$ partner slots ($V_\pm$ fixed, $D=55N$) + 3 self-copy | $B_t \lor [A_t > L_t]$ (or $B_t$ if $d \le 2$) $\in \{0,1\}$ | $O(N^{20})$ ($\hat q \cdot \hat k$ with $\le 3$ coeffs) |

- **No hidden state**: Every block's `act_l` is a pure function of `raw_l[i]` alone (verified directly in our strict simulator). Crucially, Layer 2 keeps the $O(\log N)$ ancestor populations $P_1, \dots, P_{B-1}$ in **separate** coordinates so no single coordinate or projection combines them (which would create $N^{O(\log N)}$ symbols and break `TraceWords.Fits`).
- **True hardware words vs `TraceWords.Fits`**:
  - Overall alphabet: $|\mathcal A| = O(N^{20}) = N^{O(1)}$ (peaking at Layer 6 scores $-\hat q_{t,d,w} \hat k_\phi$, where a holder key encodes at most $3$ non-public coefficients $a_j \in \mathbb F_p$ plus $(d, \text{rank}, \phi, c_y)$, giving $O(N^3 p^3) = O(N^{15})$ keys $\times O(MN) = O(N^5)$ queries).
  - Genuine hardware word length: Every fractional entry lies on $S^{-1}\mathbb Z$ ($\log_2 S = 192L = O(N \log N)$ bits), and every integer magnitude is $\le O(N^9 \log N)$ ($O(\log N)$ bits). Thus charging real word length gives `PosFree.cost` $= m \cdot H \cdot (\log_2 S) \cdot 6 = O(N \log^3 N)$, whereas charging only alphabet-index length $\log_2 |\mathcal A| = O(\log N)$ gives $O(\log^3 N)$. As the theorem honestly notes, this does **not** yield a sub-$\sqrt{N}$ (or even sub-linear) short-word algorithm.

---

## 3. How Close Can This Proof Get to Real $O(\log N)$ Bits?

1. **Barrier 1 (Section 1 exact counts) IS removable — drops from $\Theta(N\log N)$ to $O(\log N)$ bits**:
   The paper's $(N!-1)/S$ count code requires $S > 2N!$, i.e. $\Omega(N\log N)$ bits. Replacing it with **two value slots** $v_1 = 1$ and $v_2 = (S-1)/S$ on any equality head yields, for **every** $S > N$ and **every** $c \in \{0, 1, \dots, N\}$:
   $$Y_1 = c \lfloor S/c \rfloor, \qquad Y_2 = c \left\lfloor \lfloor S/c \rfloor - \frac{\lfloor S/c \rfloor}{S} \right\rfloor = c(\lfloor S/c \rfloor - 1) \quad (c \ge 2), \qquad Y_1 - Y_2 = c.$$
   (For $c=0$: $0-0=0$; for $c=1$: $S-(S-1)=1$.) Thus **Layers 1 and 2 already work at real $O(\log N)$ bits**!
   - **Empirical confirmation**: [verify_logN_layers12.py](verify_logN_layers12.py) executes Layers 1 and 2 (self-label recovery, exact physical counts, $d$, and sorted distinct rank) under exact `FullHead.head` across 140 histograms for $N \in \{3, 4, 5, 6, 8, 12, 16\}$ at $S_{\text{bits}} = 9, 12, 13, 14, 17, 19, 22$ bits respectively ($S > \max(2NM, 4N^2(N+1)) = \Theta(N^5)$, i.e. $\approx 5\log_2 N + 2$ bits) with 0 errors.
2. **Constant-factor tightening at fixed depth 6 and $m, H = O(\log N)$**:
   - Literal `polynomial.md`: $G \approx N^{44}$, $T \ge G^{80N} \implies \log_2 S \approx 7040\, N \log_2 N$ bits (e.g., $60{,}480$ bits at $N=3$; $79{,}119{,}168$ bits at $N=1000$).
   - Tightening $G$ (retaining $1/p$ in L160: $G = \Theta(N^7 p^4) \approx N^{23}$) and minimizing non-colliding Repair-B depth offsets ($a=6, b=4, c=8, d_+=11, d_-=13 \implies D = 25N, S \approx G^{52N}$) reduces $\log_2 S$ to $\approx 1196\, N \log_2 N$ bits — still $\Theta(N \log N)$ bits.
3. **Degree-blocking trade-off ($B$ rank-blocks of size $R = \lceil N/B \rceil$, $P(Z) = \prod_{b=1}^B P_b(Z)$)**:
   Factoring $P(Z)$ into $B$ disjoint rank-block polynomials $P_b(Z)$ of degree $\le R$ (computed in Layers 3–4 using block-equality-gated packed sums of depth $O(R)$, and queried in Layer 6 at depth $D = 55R$) cuts precision linearly by $B$:
   - **Parallel blocks (depth $6$–$7$)**: $\log_2 S = \Theta\!\left(\frac{N}{B}\log N\right)$ bits, $H = m = \Theta(B + \log N)$, $|\mathcal A| = N^{O(1)}$, `PosFree.cost` $= \Theta(B N \log N)$ (worse than $B=1$).
   - **Sequential blocks ($m, H = O(\log N)$)**: $\log_2 S = \Theta\!\left(\frac{N}{B}\log N\right)$ bits, depth $= 5 + \Theta(B)$, $|\mathcal A| = N^{O(1)}$, `PosFree.cost` $= \Theta(N \log^3 N)$ (**asymptotically invariant** across all $B \in [1, N]$, with up to $\sim 6\times$ constant-factor gain as Layer 1–5 fixed depth amortizes).
   - Reaching **real $O(\log N)$ bits** forces $R = O(1)$, hence $B = \Theta(N)$, requiring either $H, m = \Theta(N)$ or depth $= \Theta(N)$ — degenerating to trivial $O(N)$-head or $O(N)$-round elementwise lookup.
4. **Why the $\Omega(N \log N)$ barrier is structural to this proof**:
   - Any deterministic zero-error membership test over $[0, M)$ ($M = N^4$) via polynomials $P_1, \dots, P_B \in \mathbb F_p[Z]$ requires $p \ge M = N^4$ and $\sum_{b=1}^B \deg P_b \ge |U| = d$ (up to $N$).
   - Radix-packing a degree-$R$ polynomial evaluation into a single scalar score $u_y = q_t k_y$ without carry overlap requires radix $G = \Omega(N^2 p^2)$ ($\log_2 G = \Omega(\log N)$) and target depth $D = \Omega(R)$, forcing $\log_2 S = \Omega(R \log N)$ bits per block (and similarly $\Omega(R \log N)$ bits for Section 2's $R$-request packed sum).
   - Executing $B \ge N/R$ blocks requires $(\text{depth} \cdot H) \ge B$, yielding the hard conservation law
     $$(\text{depth} \cdot H) \cdot \log_2 S = \Omega(N \log N).$$
   - Consequently, this proof mechanism cannot get closer than $\log_2 S = \Theta((N / (\text{depth} \cdot H)) \log N)$ bits — i.e., **no sub-linear improvement in true bit cost**, and reaching $O(\log N)$ bits is impossible at sub-linear $(\text{depth} \cdot H)$.

---

## 4. Independent Exact Verification Summary

All scripts and logs live exclusively in `sprint/AB/PolyAudit/`:
- [audit_test.py](audit_test.py) ([audit_results.txt](audit_results.txt)): Exact big-integer `PosFree.fixed` 6-layer simulator with provably sound alternating-series enclosures for $\lfloor S e^{-u} \rfloor$ (zero floating-point ops, zero hidden state, live `TraceWords.Fits` audit):
  - **Refutation 1**: Confirmed $D = 54N + d$ varies $C_\pm$ by factor $G$ ($74$ bits at $N=4$); fixed $D = 54N+3$ yields coeff $88 \ne 0$ at root $P(253)=0$, whereas Repair B ($D = 55N$) yields exact $0$.
  - **Refutation 2**: Confirmed on $N=3, x=[1,2,78]$ (distinct-index, GT `[1,1,1]`) that omitting Layer 4's $P(r_j)$ self-copy outputs `[0,0,0]`, while copying $P(r_j)$ restores exact `[1,1,1]`.
  - **Refutation 3**: Confirmed on $N=3, x=[1,4,76]$ that original Layer 1 triggers $18$ `Z=0` (`0/0=0`) events, while the 5-dim repair triggers $0$ `Z=0` events with identical exact output `[1,1,1]`.
  - **Exact algebraic & Section 6 error verification**: Verified Sec 1 counts ($N \in [3,17]$), 2-slot $O(\log N)$-bit count ($N \in [3,64]$), Sec 4 Laurent/polynomial identities & negative-$v_y$ floors ($N \in \{3,4,5,6\}$ for both $D=54N+d$ and $D=55N$), and all Sec 6 inequalities ($N \in \{3..100\}$).
  - **End-to-end 6-layer exact runs (both reuse & distinct-index, every row simultaneously)**:
    - $N=3$ **literal** params ($M=81, p=331, S_{\text{bits}}=60{,}480$): 12 adversarial cases $\times 2$ variants (Repair B) + 5 cases $\times 2$ variants (Repair A) — 100% PASS. Live `TraceWords.Fits`: $|\mathcal A|=703$ (`[227, 125, 64, 88, 41, 405, 2]` per layer), max score $= 0 \le 0$, max word $= 60{,}512$ bits vs $S_{\text{bits}}=60{,}480$.
    - $N=4$ **literal** params (even $M=256, p=1031, S_{\text{bits}}=92{,}352$): 7 cases $\times 2$ variants (dual $2y \equiv -t$ solutions, all multiplicity shapes) — 100% PASS.
    - $N=5$ valid params ($M=625, p=2503, S_{\text{bits}}=48{,}576$, $d=5$ max 5-phase): 5 cases $\times 2$ variants + 1 **literal**-param spot check ($S_{\text{bits}}=126{,}720$) — 100% PASS.
    - $N=6$ valid params ($M=1296$ div by $2$ and $3$, $p=5189, S_{\text{bits}}=62{,}592$, $t=432/y_2=1080$ deduplication & $d=6$ max 4 coeffs/holder): 5 cases $\times 2$ variants — 100% PASS.
    - $N=7$ valid params ($M=2401, p=9613, S_{\text{bits}}=77{,}376$, partial last phase $b=1<a=2$): 2 cases $\times 2$ variants — 100% PASS.
    - **Blocking trade-off** ($N=6, B=2, R=3$): $S_{\text{bits}}$ halved from $57{,}408$ to $28{,}800$ ($0.50\times$) with 100% exact partner counts.
- [verify_structural.py](verify_structural.py) ([structural_results.txt](structural_results.txt)): Exhaustive Layer 5 partition/holder check for $d = 3..500$ ($\le 5$ phases, $\le 4$ total / $\le 3$ non-public coeffs); $14{,}400$ row evaluations of Layer 1 $B_t/L_t$ deduplication across $N=3,4,5,6$ (0 errors); optimal Repair-B offset schedule ($D=25N$, $\sim 1196 N \log_2 N$ bits).
- [verify_counterfactuals.py](verify_counterfactuals.py) ([counterfactual_results.txt](counterfactual_results.txt)): Verified `PosFree.outputGrid` collapse, companionless $F_1^2$ corruption ($v_2=730 \not\equiv 0 \pmod{1031}$), uniqueness of the $(b^+, b^-)$ role asymmetry (2 of 64 assignments), and sharpness of $N \ge 3$.
- [verify_exhaustive_small.py](verify_exhaustive_small.py) ([exhaustive_results.txt](exhaustive_results.txt)): Exhaustive critical $N=3$ suite (910 input-variant tests, 2,730 row outputs, 0 errors); direct degree-12 Cauchy tail verification; programmatic zero-mixing matrix audit for $N=3..6$.
- [verify_logN_layers12.py](verify_logN_layers12.py) ([logN_layers12_results.txt](logN_layers12_results.txt)): Exact `FullHead.head` verification of Layers 1 & 2 at true $O(\log N)$ bits ($9..22$ bits for $N=3..16$, 140 histograms, 0 errors).
- [verify_equivariance.py](verify_equivariance.py) ([equivariance_results.txt](equivariance_results.txt)): Exact permutation-equivariance check over all 6 permutations of 3 $N=3$ inputs $\times 2$ variants (36 exact runs).
- [verify_tracewords_scaling.py](verify_tracewords_scaling.py) ([scaling_results.txt](scaling_results.txt)): Exact literal parameters, hardware vs index `PosFree.cost`, and $B$-block trade-off tables up to $N=1000$.
