# Sprint B14: Fixed-Grid `FullHead` Breaks `paired_cells.md` in $O(\log N)$ via Denominator Broadcast, Unrestricted $K$-Target Upper Bounds, and Interactive Pair-OR Barriers

## 1. Executive Summary & Honest Verdict

We investigate exact fixed-grid internal-floor softmax attention ([`work/FullHead.lean`](../../work/FullHead.lean), [`work/PosFree.lean`](../../work/PosFree.lean), [`work/TraceWords.lean`](../../work/TraceWords.lean), extending [`sprint/B7/verify_b7.py`](../B7/verify_b7.py)) against the new simultaneous-label lower bound [`sprint/paired_cells.md`](../paired_cells.md) ($H m (p + \log(2N)) = \Omega(\sqrt{N}/\log^2(2N))$ for output-rounded first-layer softmax `RealHead` followed by sound pair-OR $\bigvee_{z=1}^N g_{i,z}(Z_i, Z_z)$).

- **Transfer Verdict — NO (Exponential Separation):** `paired_cells.md` **does not transfer** to `FullHead` (`PosFree.fixed`). On `paired_cells.md`'s exact tagged input ($n$ binary $X_i$ in $\{1K+i, 7K+i\}$, $n$ binary $Y_j$ in $\{3K+j, 10K+j\}$, single query $(-4K-t)\bmod N^4$, $K = 10N$, $0 \le t \le 2n-2$, exact $N = 2n+1$ without pad or $2n+2$ with pad $13K$), we construct **three** position-free, zero-cross-row-preprocessing `PosFree.fixed` Layer-1 models where **every** $X_i$ learns $Y_{t-i}$ (and computes $X_i \land Y_{t-i}$) in **one pass** ($H = 2, m \le 8, D = 2$, exact `TraceWords.BlockOK` audit, $W = m p H D = O(\log N)$), followed by a trivial 1-bit OR:
  1. **Construction 1 (Rank-2 Floor #2, no pad):** $H = 2, m = 5$, $\log_2 S = 2\log_2 N + O(1)$, global `TraceWords` alphabet $p_{\mathrm{tw}} = \log_2 N + O(1)$ bits, $\log_2 K_{\max} = 4\log_2 N + O(1)$. Also solves **all-target** on the tagged input (every $X_i$, every $Y_j$, and query $q$) in $H = 2, m = 8, D = 2, W = O(\log N)$.
  2. **Construction 2 (Rank-2 Floor #3, strictly non-positive logits $s \le 0$ and values $v \in [0, 1]$, no pad):** $H = 2, m = 6$, $\log_2 S = 3\log_2 N + O(1)$, every $e_j \in [0, 1]$ ($K_{\max} \le S$), verified on Lean's exact `Grid.q (2^1)` ($S = 2^{192}$).
  3. **Construction 3 (Rank-3 Near-Integer Step, $O(1)$-bounded logits $s \in [0, 3]$, near-uniform weights $p_j = \Theta(1/N)$):** Passive masses cancel all $(X, Y)$ denominator variation exactly ($Z_0 = 2^{\lceil\log_2(8n)\rceil}$); a Rank-3 2nd-order Taylor query score achieves exact $\lfloor S e_Y(j)/Z \rfloor = m_0 - \mathbf{1}[j < t-i]$ at $\log_2 S = 2.5\log_2 N + O(1)$ (sharp: at $n=8, S=2^{10}$, Rank-3 passes while Rank-2 fails; at $S=2^9$, Rank-3 fails).
- **Beyond Tagged Inputs (Unrestricted $M = N^4$ Upper Bounds):** Dropping passive masses and tags on $x_1,\dots,x_{N-1} \in \mathbb{Z}_{N^4}$ completely, swamping the uncontrolled sum $C = \sum_j e_j$ by $e_q \gg C/\varepsilon$ solves **completely unrestricted** designated-target Match3 mod $N^4$ (strict & reuse) in **2 layers** of `PosFree.fixed` ($H = 6, m = 4, \log_2 S = 5\log_2 N + O(1), W = O(\log N)$), and **$K$ unrestricted targets simultaneously** in **2 layers** at constant width $m = 7, H = 6K, W = O(K\log N)$ (improving `B13` Thm 9(2) from 3 layers to 2). For **all-target tagged Boolean convolution** ($3n$ tagged tokens $X_i, Y_j, T_t$, no positions), compiling `FixedMatch.lean`'s DFT on tags gives $D = 2, W = O(\log^2 N)$. We do **not** break $\widetilde{O}(\sqrt{N})$ for unrestricted all-target Match3 mod $N^4$.
- **Mathematical Barrier to a General `FullHead` Lower Bound:** Every row's tick-bounded 1-layer `FullHead` state simulates bit-exactly in a **2-round interactive** 3-party NIH protocol of cost $C_{\mathrm{row}} = O(H(m+1)(p + \log K_{\max} + \log N))$ bits (Round 1 exchanges denominators $Z_{i,h}$; Round 2 evaluates internal floors and sums). Consequently:
  1. **1-row sound Global OR** ($\bigvee_{z=1}^N g_z(Z_z)$) **still** obeys $H(m+1)(p + \log K_{\max} + \log N) = \Omega(\sqrt{N})$ on unrestricted 3-party Match3 mod $N^4$ via `one_hit.md` / `B13` Thm 6.
  2. **All-target pair-OR** ($\bigvee_{z=1}^N g_{i,z}(Z_i, Z_z)$ for every target $i$) **cannot** be lower-bounded above $O(\log N)$ by *any* per-pair interactive NIH reduction (since any pair $(i, z)$ interactively tests $\exists k: x_i+x_z+x_k \equiv 0$ in $2\lceil\log_2 M\rceil + 3 = O(\log N)$ bits), nor by simultaneous 0-round compression (`paired_cells.md` fails for `FullHead`). Any general lower bound for `[1-layer FullHead + All-Target Pair-OR]` must directly bound **shared 1-round-broadcast + 1-round-aggregate** joint states $(Z_1,\dots,Z_N)$.
- All constructions, exact floors (`Decimal` prec=240), `TraceWords.BlockOK` audits, `RealHead` contrasts, and barrier checks pass in [`sprint/B14/verify_b14.py`](verify_b14.py) (output in [`sprint/B14/tests.txt`](tests.txt)).

---

## 2. Mechanism: Why Internal Floors Defeat Simultaneous Labels

In [`work/FullHead.lean`](../../work/FullHead.lean#L14-L17), on grid step $1/S$ ($S = R^{192}$ in `Grid.q R`):
$$\operatorname{FullHead}(S, s, v) = \sum_{j=1}^N q_S\!\left(q_S\!\left(\frac{e_j}{Z}\right) v_j\right), \qquad e_j = q_S(\exp(s_j)), \qquad Z = \sum_{k=1}^N e_k.$$
In `RealHead` (`PosFree.outputGrid`), $1/Z$ factors out of $\sum_j (e_j/Z) v_j$, giving $\frac{A_1(X)+B_1(Y)+c_1(t)}{A_2(X)+B_2(Y)+c_2(t)}$ ([`paired_cells.md`](../paired_cells.md#L116-L119)); Alice and Bob compress $(A_1,A_2)$ and $(B_1,B_2)$ **simultaneously before $t$ is known**. In `FullHead`, $Z$ enters **inside** every source's internal floor $q_S(e_j / Z)$: the receiver's denominator $Z(i, t)$ broadcasts $t$ to every source $Y_j$ **before** the nonlinear threshold $\lfloor S e_j / Z \rfloor$ is applied, turning 1 layer of `FullHead` into a 2-round interactive mechanism.

---

## 3. Three Exact `PosFree.fixed` Constructions on `paired_cells.md`'s Tagged Input

For each token $x \in \mathbb{Z}_{N^4}$, `embed(x)` locally decodes its tag and bit in $O(1)$ arithmetic (zero cross-row preprocessing):
- $X_i$: $1K+i \mapsto (\text{X}, i, 1)$, $7K+i \mapsto (\text{X}, i, 0)$;
- $Y_j$: $3K+j \mapsto (\text{Y}, j, 1)$, $10K+j \mapsto (\text{Y}, j, 0)$;
- query: $(-4K-t)\bmod N^4 \mapsto (\text{Q}, t, 1)$; optional pad $13K \mapsto (\text{PAD}, 0, 0)$.

**Passive-mass cancellation:** In all three constructions, inactive $Y_j=0$ ($10K+j$) receives the **identical key** (hence identical mass $e_Y(j)$) as active $Y_j=1$ ($3K+j$), and inactive $X_k=0$ ($7K+k$) receives the identical key as active $X_k=1$ ($1K+k$), while only the value $v_j$ carries the bit $Y_j$. Thus the non-query denominator sum $C = \sum_k e_X(k) + \sum_j e_Y(j) (+ e_{\text{pad}})$ is **strictly independent** of $(X, Y, i, t)$. Setting $Q = 0$ for inactive $X_i$, all $Y_j$, and $q$ forces their Layer-1 output to be identically $0$ without needing residual connections (`PosFree.step` applies `act` solely to `raw`).

### Theorem 1 (Construction 1 — Rank-2 Floor #2 Exponential Step, No Pad)
*Set dyadic $\varepsilon = 2^{-\lceil \log_2(10n)\rceil}$, $S = 2^{\lceil \log_2(64n/\varepsilon)\rceil} = O(n^2)$, $G = 16/\varepsilon = O(n)$, and $c_{q,1} = \mathrm{round}_G(\ln S - \varepsilon/2)$, $c_{q,2} = \mathrm{round}_G(\ln S + \varepsilon/2)$. With $F = 5$, $H = 2$, rank-2 scores:*
- *Active $X_i$: $Q_h(X_i) = (1, -\varepsilon i)$; all other rows: $Q_h = (0, 0)$.*
- *Keys: $K_h(Y_j) = (\varepsilon j, 0)$, $K_h(X_k) = (0, 0)$, $K_h(q(t)) = (c_{q,h} + \varepsilon t, 1)$.*
- *Values: $v_j^{(1)} = +Y_j$, $v_j^{(2)} = -Y_j$ ($v = 0$ on $X_k, q$).*

*Then for every $(X, Y) \in \{0,1\}^{2n}$ and $0 \le t \le 2n-2$, Layer 1 produces $\operatorname{raw}_i^{(0)} = \frac{1}{S} X_i Y_{t-i}$ for every $X_i$ (and $0$ elsewhere), Layer 2 ($H=1$ uniform head) decides $\bigvee_{i+j=t} X_i Y_j$ exactly at every row, and `TraceWords.Fits` holds with global alphabet $|S_{\mathrm{alph}}| = O(n)$ ($p_{\mathrm{tw}} = \log_2 N + O(1)$), $\log_2 S = 2\log_2 N + O(1)$, and $W = O(\log N)$.*

*Proof.* For active $X_i$, $e_X(k) = 1$, $e_Y(j) = q_S(e^{\varepsilon j}) \in [1, e^{0.1}]$, so $C = n + \sum_j e_Y(j) \le 2.11n$ while $e_{q,h} \ge 0.75 S$, giving $C/e_{q,h} < 3n/S < \varepsilon/8$. With $|\delta_q| \le \varepsilon/32$,
$$\frac{S e_Y(j)}{Z_1} = \frac{S e_Y(j)}{e_{q,1} + C} \in \begin{cases} (1 + \frac{\varepsilon}{4},\; 1.3) & \text{if } j \ge t - i, \\ (0,\; 1 - \frac{\varepsilon}{4}) & \text{if } j \le t - i - 1. \end{cases}$$
Hence Floor #2 yields $\lfloor S e_Y(j)/Z_1 \rfloor = \mathbf{1}[j \ge t - i]$ and $\lfloor S e_Y(j)/Z_2 \rfloor = \mathbf{1}[j \ge t - i + 1]$. Since $v_j^{(h)} \in \{0, \pm 1\}$, Floor #3 is exact, and summing Heads 1 and 2 telescopes to $\frac{1}{S} Y_{t-i}$ (for $0 \le t-i < n$, else $0$). For non-active-$X$ rows, $Q_1 = Q_2 = 0 \implies p_j^{(1)} = p_j^{(2)} = q_S(1/N) \in \frac{1}{S}\mathbb{Z}$, so $q_S(p_j \cdot 1) + q_S(p_j \cdot (-1)) = 0$ identically. Note that all dot products multiply by $0$ or $1$, causing **zero denominator doubling** in `TraceWords.BlockOK`. Block-diagonalizing $(X \to Y)$ and $(Y \to X)$ at $F = 8, H = 2$ (rank 4) solves **all $N$ targets** on the tagged input in $D = 2, W = O(\log N)$. $\square$

### Theorem 2 (Construction 2 — Rank-2 Floor #3, Strictly Non-Positive Logits & $[0,1]$ Values)
*Take $\varepsilon = 2^{-\lceil \log_2(10n)\rceil}$, $K_0 = 2^{\lceil \log_2(32/\varepsilon)\rceil} = O(n)$, $M_0 = 2^{\lceil \log_2(64n/\varepsilon)\rceil} = O(n^2)$, and $S = M_0 K_0 = O(n^3)$. Shift all logits by $-0.5 - \ln M_0$ on $X, Y$ and $-0.5$ on $q$: $s_{i,Y_j} = -0.5 - \ln M_0 + \varepsilon j$, $s_{i,X_k} = -0.5 - \ln M_0$, $s_{i,q}^{(h)} = -0.5 + \varepsilon(t - i \mp \tfrac{1}{2})$. Route Head $h \in \{0,1\}$ to output coordinate $h$ with nonnegative value $v_j = Y_j / K_0 \in \{0, 1/K_0\} \subset [0, 1]$. Then every logit satisfies $s \le 0$, every $e_s \in [0, 1]$ ($K_{\max} \le S$), Floor #2 gives $m_j \ge K_0 \iff j \ge t - i$, Floor #3 computes $\lfloor m_j Y_j / K_0 \rfloor = \mathbf{1}[j \ge t-i] Y_j$, and $\operatorname{raw}_i^{(0)} - \operatorname{raw}_i^{(1)} = \frac{1}{S} X_i Y_{t-i}$ at $H = 2, F = 6, D = 2, \log_2 S = 3\log_2 N + O(1)$.* $\square$

### Theorem 3 (Construction 3 — Rank-3 Near-Integer Step with $O(1)$-Bounded Logits & Near-Uniform Attention)
*Let $Z_0 = 2^{\lceil \log_2(8n)\rceil} \in [8n, 16n)$, $S = 2^b \ge 256 n^{2.5}$ (divisible by $Z_0$), $m_0 = S / Z_0 \in \mathbb{Z}$. Set $s_{i, Y_j} = (j + \tfrac{1}{2})/S \implies e_Y(j) = 1 + j/S$ exactly. Choose integer $X$-masses $e_X(k) \in \{q_X, q_X+1\} \subset [6, 15]$ (or uniform $q_X$ plus optional pad $13K$) so $n + \sum_k e_X(k) (+ e_{\mathrm{pad}}) = Z_0 - 2$ exactly. For query $q(t)$, let $\Delta_h(i,t) = \frac{Z_0(t - i \mp 1/2) - n(n-1)/2 + 1/2}{S}$ and use the **Rank-3** 2nd-order Taylor score*
$$s_{i, q}^{(h)} = \ln 2 + \frac{\Delta_h(i,t)}{2} - \frac{\Delta_h(i,t)^2}{8} \qquad \big(Q(i) = (1, i, i^2),\; K_h(q(t)) \text{ linear in } (1, t, t^2)\big).$$
*Then every logit lies in $[0, 3]$ (every weight $p_j = \Theta(1/N)$ is near-uniform), $Z_h(i, t) = Z_0 + \frac{Z_0(t - i \mp 1/2)}{S} + O(\frac{|\Delta|^3}{12})$, and since $|\Delta|^3/12 < Z_0/(4S)$ whenever $S = \Omega(n^{2.5})$,*
$$\frac{S e_Y(j)}{Z_1(i,t)} = m_0 + \frac{j - (t - i) + \frac{1}{2} + O(n^3/S)}{Z_0(1 + O(n/S))} \implies \left\lfloor \frac{S e_Y(j)}{Z_1(i,t)} \right\rfloor = m_0 - \mathbf{1}[j < t - i].$$
*Subtracting Head 2 cancels $m_0$ identically and extracts $\frac{1}{S} X_i Y_{t-i}$ at $H = 2, F = 8, D = 2, \log_2 S = 2.5\log_2 N + O(1)$ (Rank-2 linear Taylor requires $S = \Omega(n^3)$).* $\square$

---

## 4. Beyond Tagged Inputs: Unrestricted Match3 mod $N^4$ & All-Target Landscape

### Theorem 4 (Unrestricted Designated-Target & $K$-Target Match3 mod $N^4$ in 2 Layers of `PosFree.fixed`)
1. **Single unrestricted target (zero passive masses, zero tags on $x_1,\dots,x_{N-1} \in \mathbb{Z}_{N^4}$):** Set $\varepsilon = 2^{-\lceil \log_2(10 N^4)\rceil}$ and $S = 2^{\lceil \log_2(64 N/\varepsilon)\rceil} = O(N^5)$. With $s_{i, x_j} = \varepsilon x_j$ and $s_{i, q}^{(w, h)} = c_{q, h} + \varepsilon(w M - a - x_i)$ for wrap cases $w \in \{0, 1, 2\}$, the uncontrolled sum $C = \sum_{j=1}^{N-1} e_j \le 1.12 N$ satisfies $C/e_q < \varepsilon/8$ identically for **all** inputs. Summing the 3 head pairs ($H = 6, m = 4$) gives each row $i$ the **exact multiplicity** $|\{j : x_j \equiv -a - x_i \pmod{N^4}\}|$ in 1 pass, deciding both strict and reuse Match3 in $D = 2, \log_2 S = 5\log_2 N + O(1), W = O(\log N)$ (or $s \le 0$ Floor #3 at $\log_2 S = 9\log_2 N + O(1)$).
2. **$K$ unrestricted targets simultaneously at constant width:** Tagging targets $r \in [K]$ with $(1, r, r^2, \varepsilon a_r)$ and subtracting $-B_{\mathrm{kill}}(r' - r)^2$ in head $(r, w, h)$ isolates target $r$ with **constant width $m = 7$**, $H = 6K$, $D = 2$, $W = O(K\log N)$ (improving `B13` Thm 9(2) from 3 layers to 2).
3. **All-target tagged Boolean convolution ($3n$ tagged tokens $X_i, Y_j, T_t$, no positions):** Input tags supply permutation-invariant frequency indices $[0, 2n-1]$, directly compiling `FixedMatch.lean`'s 2-layer DFT into `PosFree.fixed` at $D = 2, H = O(\log N), m = O(1), W = O(\log^2 N)$.

---

## 5. Mathematical Barrier to a General `FullHead` Lower Bound

### Theorem 5 (2-Round NIH Simulation, Preserved 1-Row Bound, and Pair-OR Barrier)
1. **Bit-exact 2-round NIH simulation:** For any 1-layer tick-bounded `FullHead` (`max_j floor(S exp(s_j)) <= K_max`), any row $z$'s state $Z_z$ is computed bit-exactly by a 2-round $k$-party NIH protocol in $C_{\mathrm{row}} = O(k H(m+1)(p + \log K_{\max} + \log N))$ bits (Round 1: exchange partial tick denominators; Round 2: compute floored numerators given exact $Z$).
2. **Preserved 1-row Global-OR lower bound:** For 1-layer tick-bounded `FullHead` followed by a sound 1-row Global OR $\bigvee_{z=1}^N g_z(Z_z)$ on unrestricted 3-party Match3 mod $N^4$, [`one_hit.md`](../one_hit.md) and [`B13` Thm 6](../B13/REPORT.md#L94-L100) still force $H(m+1)(p + \log K_{\max} + \log N) = \Omega(\sqrt{N})$. (Without a tick bound on logits, `TraceWords.BlockOK` alone permits arbitrarily huge $\exp(s_j)$.)
3. **Exact barrier for `[1-layer FullHead + All-Target Pair-OR]`:** Let every target $i \in [N]$ decide Match3 mod $N^4$ via $\bigvee_{z=1}^N g_{i, z}(Z_i, Z_z)$.
   - *Simultaneous 0-round reductions* (`paired_cells.md`) fail because `FullHead` executes 2 interactive rounds via $Z_i$.
   - *Per-pair interactive NIH reductions* (`one_hit.md`, `B13`, `C14`) fail because for every pair $(i, z)$, sending $(x_i, x_z)$ and checking $(-x_i-x_z) \in P_r$ solves all-target Match3 exactly in $2\lceil\log_2 M\rceil + 3 = O(\log N)$ interactive bits per pair.
   - *Fixing two parties $(A, B)$* fails because $Z_i(C)$ alone outputs $\bigvee_z C_{i,z}$ in 1 bit.
   - Hence any $\omega(\log N)$ lower bound for `[1-layer FullHead + All-Target Pair-OR]` must analyze **coupled 1-round-broadcast + 1-round-aggregate** protocols sharing only $N$ states $(Z_1,\dots,Z_N)$ across all $N^2$ pairs — an open barrier analogous to 2-round asymmetric/multiphase communication complexity (Pătrașcu 2010; Miltersen–Nisan–Safra–Wigderson 1998).

---

## 6. Resource Summary & Literature

| Construction / Bound ($M = N^4$) | Primitive | $D$ | $H$ | $m$ | $\log_2 S$ / $p$ | Logit Range | Total $W$ |
|---|---|---|---|---|---|---|---|
| `paired_cells.md` Lower Bound | `RealHead` + Pair-OR | $2$ | — | — | $Hm(p+\log N)$ | Arbitrary | $\Omega(\sqrt{N}/\log^2 N)$ |
| **C1**: Tagged Conv & All-Target (Thm 1) | `FullHead` Floor #2 | $2$ | $2$ | $5$ ($8$) | $2\lg N$ ($p_{\mathrm{tw}}\!\approx\!\lg N$) | $[0, 2\lg N]$ | **$O(\log N)$** |
| **C2**: Non-Positive Logits (Thm 2) | `FullHead` Floor #3 | $2$ | $2$ | $6$ | $3\lg N$ ($K_{\max}\!\le\! S$) | $[-\Theta(\lg N), 0]$ | **$O(\log N)$** |
| **C3**: Rank-3 Near-Integer Step (Thm 3) | `FullHead` Floor #2 | $2$ | $2$ | $8$ | $2.5\lg N$ (sharp!) | **$[0, 3] = O(1)$** | **$O(\log N)$** |
| **C4**: Unrestricted $1$/$K$-Target (Thm 4) | `FullHead` Floor #2 | $2$ | $6K$ | $4$ ($7$) | $5\lg N$ | $[0, 5\lg N]$ | **$O(K\log N)$** |
| All-Target Tagged Conv (Thm 4.3) | `FullHead` DFT | $2$ | $O(\lg N)$ | $O(1)$ | $O(\lg N)$ | $O(\lg N)$ | $O(\log^2 N)$ |
| 1-Row Global OR (Thm 5.2) | Tick-bdd `FullHead` | $2$ | — | — | $H(m+1)(p+\lg K_{\max})$ | Tick-bdd | $\Omega(\sqrt{N})$ |

**Primary Literature:** Sanford, Hsu & Telgarsky (NeurIPS 2023, `arXiv:2306.02896`, Match3 & 1-layer communication bottlenecks); Peng, Narayanan & Papadimitriou (2024, `arXiv:2402.08164`, composition & communication bounds); Pătrașcu (STOC 2010, 3SUM/Convolution-3SUM & multiphase 2-round communication barriers); Miltersen, Nisan, Safra & Wigderson (JCSS 1998, round elimination for simultaneous vs. 2-round communication); Brösamle & Härterich (ICML 2026, finite-precision softmax floors).
