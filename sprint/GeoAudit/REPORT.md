# Independent Referee Audit of `sprint/GeoMix/REPORT.md` Theorem 2 and Prerequisites

**Verdict:** **REJECT as proved (Theorem 2(1) fails as proved for $r \ge 2$; Theorem 2(2) and Theorem 2(3) fail as proved for all $H_1 \ge 2$).** No actual $D=2$ solver counterexample for variable-target Match3 mod $N^4$ is found, but **two fatal, unfixable dynamic-coloring / exposure counterexamples** refute the proof's Layer-1 state simulation for $H_1 = 1, r \ge 2$ and $H_1 \ge 2$, alongside **five repairable bugs** in geometry, large-weights rounding, and communication accounting. After applying our five repairs, **`H_1 = 1, r = 1` survives unconditionally and sharpens to $C = \Omega_{a,\eta}(N^{1-\eta})$**, as does the **heavy-Tukey-core regime** (arbitrary $r \ge 1$ when $S_A, S_B \subseteq K_{p/8}$).

All counterexamples, repairs, and numerical stress tests are verified in [audit_geomix.py](audit_geomix.py) with full output logged in [tests.txt](tests.txt).

---

## 1. Summary Verdict by Regime

| Claimed Result in [GeoMix/REPORT.md](../GeoMix/REPORT.md) | Audit Status | Root Cause / Repaired Result |
|---|---|---|
| **Thm. 2(1), $H_1 = 1, r = 1$** | **REPAIRABLE & SHARPENED** | Survives with 5 repairs (§4) + public $M_v$-dichotomy dynamic coloring; sharpens from $N^{1/8-o(1)}$ to **$C \ge N^{1-o(1)}$** (Test 5: 300/300, 0 conflicts) |
| **Thm. 2(1), $H_1 = 1, r \ge 2$** | **PROOF REFUTED** | **Fatal Exposure Crash** (§2.1): Parabola-Pair geometry ($v \in \{-1,0,+1\}, L_q=1$) passes Lemma 3 (both heavy-core and pure-`arcCut`), yet $\Omega(n)$ public shields $U_\ell$ depend on Bob's $S_B$ in Coord 1 and Alice's unique unrevealed marked slot in Coord 2 (Test 3a–3b) |
| **Thm. 2(1), Heavy-Core $\mu(K_{p/8}) \ge p/4$, all $r \ge 1$** | **REPAIRED** | Splitting $K_{p/8}$ itself into $(S_A, S_B)$ yields $H_1^{\mathrm{pub}}(q) \cap (S_A \cup S_B) = \emptyset$ for all sparse $q$ ($p_{\mathrm{lo}}=0$, 0 dynamic coloring), giving $(C+r)r^7 \ge N^{1-o(1)}$ |
| **Thm. 2(2), $2 \le H_1 \le c_2 \log_2 N$** | **PROOF REFUTED** | **Fatal Multi-Head Dynamic-Coloring Crash** (§2.2): Two independent circles pass Lemma 3, yet $\Theta(\delta^2 L) \gg n$ bi-sided shields $U_\ell$ hit $S_A$ (Head 1) & $S_B$ (Head 2) with bipartite min vertex cover $\Omega(n)$ (100/100, Test 4b); plus $c_0^{11 H_1}$ vs $c_0^{6 H_1}$ accounting error ($c_2 \le 1/310$, Test 4c) |
| **Thm. 2(3), Barrier 1 ($H_1 = 100\log_2 N$)** | **PROOF REFUTED** | Same multi-head dynamic-coloring crash across $k_{\mathrm{win}}$ window heads; plus $n = N^{1/2}$ violates $n r^7 \ll N$ at $r = N^{1/8}$ (Test 4c) |
| **Prerequisites** ([TwoDimensions/REPORT.md](../TwoDimensions/REPORT.md) Thm. 1, Cor. 1–2) | **REPAIRABLE** | Requires fixing $K_{\mathrm{pub}}$ empirical measure $\hat{\mu}_U$ (Test 1c), $m_t = 1+c_t$ & $U_0$-shifted Möbius directions (Test 2), and $\Theta_*$ completeness (§3.3) |

---

## 2. Two Fatal Counterexamples Refuting `GeoMix` Theorem 2's Proof

### 2.1 Fatal Exposure Counterexample at $H_1 = 1, r = 2$ (Disproves Theorem 2(1) Proof for $r \ge 2$)
`GeoMix` Theorem 2(1) (line 122) claims every sparse public shield $U_\ell$ misses at least one of $S_A, S_B$ and can be "assigned publicly via dynamic coloring to the party whose side it may touch — 0 sparse reveals!" This ignores **dead-tail exposure** at $\theta_* \in \Theta_*(U_\ell, c)$ on a second coordinate of the **same head** ($H_1 = 1, r = 2$):

- **Heavy-Core Parabola-Pair (Test 3a):** Split $\mathbb{Z}_{N^4}$ equally into Parabola 1 ($k(z) = (1-y^2, y)$, $y \in [-0.1, 0.1]$) and Parabola 2 ($k(z) = (-M_A - M_A y^2, M_A y)$, $M_A = \Theta(L^2) = O(N^2)$), with constant-norm queries $q(z) = C(1, 2y)$ ($L_q = 1$).
  - `GeoMix`'s `iterative_step` (Lemma 3) succeeds with **0 violations**, putting $S_A \subseteq \text{Parabola 2}$ (heavy core) and $S_B \subseteq \text{Parabola 1}$.
  - Set $v_1 \in \{0, 1\}$ on Parabola 1 ($0$ on Parabola 2) and $v_2 = 0$ on Parabola 1 ($\{\pm 1\}$ on Parabola 2). Choose $C$ so Parabola 1's top slab has width $w_1 \sim 40/n$ (sparse!), while Parabola 2's peak width is $1/\sqrt{M_A C} \ll 1/L$.
  - At every public shield $U_\ell$ on Parabola 1 inside $S_B$:
    - **Coord 1** depends on Bob's $\sim 40$ unrevealed slots in $S_B \cap H_1^{\mathrm{pub}}(U_\ell)$ (forcing assignment to **Bob**).
    - **Coord 2** vanishes identically on Parabola 1 at $\theta_* = 0 \in \Theta_*(U_\ell, 2)$, exposing Parabola 2 ($S_A$)! Because $1/\sqrt{M_A C} \ll 1/L$, whenever an Alice slot $A_i^{x_i} \in S_A$ is closer to $y(U_\ell)$ than all $U_{\ell'} \in S_A$, $A_i^{x_i}$ is the **unique** marked slot by `repeated.md` Eq. (2) (hence **not revealed**!) and dominates $B_1 \|d\|_2$ (forcing assignment to **Alice**).
  - **Empirical verification (Test 3a, $n=400, L=4000$):** $81$ conflicted public shields $U_\ell$ hit **$56$ distinct Alice slots** (out of $\sim 160$ in the $S_B$ band) AND an average of **$39.3$ Bob slots** each. Increasing $L$ does not help: $L \cdot (n/L) = \Theta(n)$ conflicts independent of $L$.
- **Pure-`arcCut` Zero-Core Variant (Test 3b):** Even if Lemma 3 is modified to split $K_{p/8}$ whenever $\mu(K_{p/8}) \ge p/4$, placing a right-facing convex bump $C_0$ of mass $\mu(C_0) \ll p/8$ inside `A_main` keeps $\mu(K_{p/8}) = 0.001 \ll p/4 = 0.02$ (forcing `arcCut`), retains $6/6$ points of $C_0$ **inside $S_A$** with 0 Lemma-3 violations, and reproduces the exact same $\Omega(n)$ exposure conflict.
- **Why public shields cannot simply be dropped (Test 3c):** Dropping the $L = \Theta(n r^2)$ public shields (to avoid public-shield conflicts) fails immediately: on the same Parabola-Pair with $H_1 = 1, r = 1, K = 2, v \in \{-1, 0, +1\}$, Bob's active rows $B_j^{y_j} \in S_B$ recover $59/59$ ($100\%$) of nearest Alice bits with $C = 0$.

### 2.2 Fatal Multi-Head Dynamic-Coloring Crash at $H_1 \ge 2$ (Disproves Theorem 2(2) and 2(3))
For any $H_1 \ge 2$, a single public shield $U_\ell$ outputs one combined Layer-1 state $h_1(U_\ell) = \mathrm{act}(U_\ell, \hat{f}_1(U_\ell), \dots, \hat{f}_{H_1}(U_\ell))$.
- On two independent deterministic circles ($H_1 = 2, r = 2, v \in \{0, 1\}, a = 1$), `GeoMix` Lemma 3 passes with **0 violations** on both heads (Test 4a).
- Yet a $\Theta(\delta^2)$ fraction of all $L = \Theta(\delta^{-4} n r^2)$ public shields $U_\ell \sim \operatorname{Unif}(\mathbb{Z}_{N^4})$ have Head 1 sparse hitting $S_A$ (Alice's window $u \in [W]$) AND Head 2 sparse hitting $S_B$ (Bob's window $v \in [W]$).
- Assigning $U_\ell$ to Alice requires Bob's window $v$, and assigning $U_\ell$ to Bob requires Alice's window $u$, so the minimum communication equals the **minimum vertex cover** of this dense random bipartite graph: in Test 4b ($W = 100, \delta = 0.2, L = 50{,}000$), $1{,}956$ bi-sided shields force exact minimum vertex cover $= \mathbf{100/100}$ ($\Omega(n)$ bits).
- Restricting $U_\ell \sim \operatorname{Unif}(S_A \cup S_B)$ fails because Step 2 throws away $1 - c_0^{-1}$ of $A_1 \cup B_1$, allowing a Head-1 halfspace $H$ with $\mu(H) \ge p_1/2$ (dense in $\mu$, permitted by Lemma 3(2)) to have $\tilde{\mu}_{S_A \cup S_B}(H) \approx 0$ (sparse in $\tilde{\mu}$) while still hitting $S_B$.
- The exact same bi-sided conflict hits the $k_{\mathrm{win}} = O(\log\log N)$ window heads of Theorem 2(3) (Barrier 1).

---

## 3. Five Additional Bugs Found Across Geometry, Random Target, Large-Weights Rounding & Communication

1. **Geometry — Lemma 1(1) arc length $< \pi$ is false (Test 1a):** Putting mass $0.02$ at $(0, 0)$ and $0.49$ each at $(0, -1), (0, -2)$ ($p = 0.05$) gives $\Theta_p((0, 0)) = (0, \pi)$, so $J_p = [0, \pi]$ has length **exactly $\pi$**. *(Repairable: change "$< \pi$" to "$\le \pi$"; Lemma 1(2)–(3) and Lemma 2 survive.)*
2. **Geometry — Lemma 3 density constant $c_0 = 1{,}280$ is false (Test 1b):** In `coreA + subdivB`, $\mu(A')$ can drop to $\frac{3}{4}\frac{p_1}{4}\delta = \delta / 5{,}120$; in `arcCut + coreB2`, $\mu(B')$ can drop to $\frac{p_0}{4}\cdot\frac{2}{3}\cdot\frac{1}{5}\delta = \delta / 7{,}200$ ($5.625\times$ worse than $1{,}280$). *(Repairable: $c_0 = 7{,}200$.)*
3. **Geometry — `TwoDimensions` Step 2 applies Lemma 1 to $(K_{\mathrm{pub}}, \mu)$ with $\operatorname{supp}(\mu) \not\subseteq K_{\mathrm{pub}}$ (Test 1c) & $B = \infty$ shells (Test 1d):** On a circle, $\mu(K_{\mathrm{pub}}) = L/N^4 \to 0$, so $\mu(H_1 \cap K_{\mathrm{pub}})$ vanishes. *(Repairable: apply Lemma 1 to empirical measure $\hat{\mu}_U$ on $K_{\mathrm{pub}}$ via VC-3 relative approximation.)* Also, `TwoDimensions` Lemma 1's formula $\Lambda_k = \max\|x-y\|/\Delta$ (after rescaling by $R_{h,\ell}$) blows up at $B = \infty$; for $Q \times Q$ integer/rational grids, our collinearity bound proves $\le 3\log_2 Q + 5$ non-empty dyadic shells even at $B = \infty$ (Test 1d), whereas non-grid keys require $B = \operatorname{poly}(N)$.
4. **Large-Weights Rounding — `TwoDimensions` Lemma 2(2) fails for $t$ and $U_0$ (Test 2a–2c) & HKLM hypothetical subtraction:**
   - Because $t$ has fixed multiplicity $m_t = 1$ and $v(t) \notin \Theta_*$, at $q = t$ on a parabola ($w(t, t) = 1$, other weights $10^{-50}$), near-hit probability for $\theta_0 \notin \Theta_*$ is **$200/200 = 100\%$** (Test 2a).
   - When $w(q, t) = w(q, U_0) = 1$ and all other weights are $10^{-60}$, every direction $u$ with $\sum u_i = 0$ keeps $m_{U_0}$ constant, yielding **$0.00$ variation** (Test 2b).
   - Also, bottom-tail marking $\langle q, k(z)\rangle < \min_\ell \langle q, k(U_\ell)\rangle$ must be omitted when $B_{\mathrm{pub}}(q) > 1/4$, and for dense receivers with an unrevealed marked slot $z_{\mathrm{mark}}$, the wrong hypothetical bit $b = 1 - y_j$ cannot cancel $\phi(z_{\mathrm{mark}}^{y_j})$ in $P_B(y)$, so only the owner of $z_{\mathrm{mark}}$ may request repairs on the actual bit.
   - *(Repairable: give $t$ multiplicity $1 + c_t$ ($c_t \in [0, b_3)$ — accidental $3t = 0$ prob $\le 3/|T_{\mathrm{good}}|$ even for distinct Match3), allow $U_0$-shifted directions $\sum u_i \in [-2, 2]$, include $v(t), v(U_0), v(z_{\mathrm{mark}}^{0,1})$ in $\Theta_*$; verified in Test 2c: $5/5000 = 0.10\%$ near-hits.)*
5. **Random Target & Communication Accounting (Test 4c):**
   - The $T_{\mathrm{good}}$ pair-density bound ($\le 4\delta^{-4}$), accidental Match3 bound ($O(\delta^{-2}/N^2)$, sharper than claimed $O(\delta^{-6}/N^2)$), and conditional exchangeability in `repeated.md` Eq. (4) (via nonnegative upper bound $\le 2\delta^{-2}\cdot 5/(L-2)$) are **SOUND**.
   - However, `GeoMix` Theorem 2(2) miscomputed the repair-balancing exponent: Part 1 has $\delta^{-1}$ from $\sqrt{\mathbb{E}[\mathcal{R}/\|d\|_2^2]}$, balancing against $Lr/b_3$ gives $\delta^{-1/2} L^{5/4} n^{1/4} r / N^{1/2} = \delta^{-11/2} n^{3/2} r^{7/2} / N^{1/2} \ll n \iff \delta^{-11} n r^7 \ll N$, i.e. **$c_0^{11 H_1}$** (not $c_0^{6 H_1}$!). With $c_0 = 7{,}200$, $c_2 \le 1/310.5$ (not $1/153$).
   - In Theorem 2(3) (Barrier 1, line 124), setting $n = N^{1/2}$ violates $n r^7 \ll N$ (giving $N^{11/8} \gg N$ at $r = N^{1/8}$) and conflates the window parameter $L = \log^{20} N$ with the shield count $L = A\delta^{-4} n r^2$.

---

## 4. Repaired & Sharpened Positive Theorem ($H_1 = 1, r = 1$)

**Theorem (Repaired Single-Scalar Deterministic 2D Bound).** *Under the hypotheses of `GeoMix` Theorem 2 with **$H_1 = 1, r = 1$** (deterministic 2D $(k_1, q_1)$ on an $O_a(\log N)$-bit rational grid — or arbitrary keys with $B = \operatorname{poly}(N)$ — $L_q = O_a(\log N)$, arbitrary randomized real $v_1$ ($\Lambda_v = \infty$), $\Delta_1 \le N^a \epsilon_1$, no margin, and unrestricted randomized Layer 2 of cost $C \ge 1$), for every fixed $\eta > 0$:*
$$C \;=\; \Omega_{a, \eta}(N^{1 - \eta}).$$

*Proof (Key Repair — Public $M_v$ Dichotomy for Sparse Public Shields).* Apply the five repairs from §3 (and send $h_1(t), h_1(U_0)$ directly in $O(\log N)$ bits; active private rows $q \in S_A, S_B$ always mark their own slot, so any opposite-side mark triggers $\ge 2$ marks and is revealed). For any sparse public shield $U_\ell$ ($B_{\mathrm{pub}}(U_\ell) > 1/4$, $\mu(H_1^{\mathrm{pub}}(U_\ell)) < p_{\mathrm{hi}}/2$, WLOG hitting $S_B$ and missing $S_A$), shift $v_1$ by $-v_1(U_{\ell_{\max}})$ and normalize $w(U_{\ell_{\max}}) = 1$ (so $w(U_{\ell_{\min}}) \le e^{-\Delta}$ by sparsity). Compute the public quantity
$$M_v \;:=\; \max\!\Bigl(\max_{\ell' \in [L]} w(U_\ell, U_{\ell'})|v_1(U_{\ell'})|,\; w_0 |v_1(U_0)|\Bigr).$$
- **If $M_v > 20 e^{-\Delta} \Delta_1$:** For every $z \in S_A$ ($w_z \le e^{-\Delta}$), $D_1(z)$ lies in the linear span of $\{D_1(U_{\ell_{\min}}), D_1(U_{\ell_{\max}}), D_1(U_{\ell^*})\}$ with $\ell_1$-coefficient sum $\le 1 + \frac{10}{19} < 2$. Hence **zero Alice slots can trigger `repeated.md` Eq. (2)**, so assigning $U_\ell$ to **Bob** has zero conflicts (Bob computes $f_1^{\mathrm{Bob}}(U_\ell)$ locally to error $N\Delta_1 e^{-\Delta} \ll \lambda$ and requests Budget-2 repairs only when within $\lambda$ of a cut).
- **If $M_v \le 20 e^{-\Delta} \Delta_1$:** Every light slot $z$ (Alice or Bob) satisfies $w_z |v_1(z)| \le 100 e^{-\Delta} \Delta_1$, so all light slots combined shift $f_1(U_\ell)$ by $\le 100 N e^{-\Delta}\Delta_1 \ll \lambda$. Assign $U_\ell$ to the owner of its at most $1$ unrevealed marked slot $z_{\mathrm{mark}}$ (zero conflict!).

Verified in Test 5 ($300/300$ trials across 6 adversarial profiles including $w_0 = 1$, $0$ conflicts). With $r = 1$, $\delta = \Omega(1)$, $n = \lceil c_0(C + R_{\mathrm{slab}}) \rceil$, $L = A\delta^{-4}n$, and $b_3 \sim \sqrt{N/n}$, repair cost is $N^{o(1)} n^{3/2}/N^{1/2} = o(n)$ whenever $n \le N^{1-\eta}$, yielding $C = \Omega_{a,\eta}(N^{1-\eta})$. $\square$
