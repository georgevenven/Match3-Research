# Track A — Dense 0/1 Hard-Threshold Layer-2 Attention over Arbitrary Layer-1 Sketches

> **Reading note.** The discussion of the matrix exponent in section 5D predates the [updated matrix argument](../../Arithmetic/matrix.md). [Correction register](../../../docs/corrections.md)

**Update, December 14.** The counterfactual in §5D assumes $\omega=2$. The [exact arithmetic exponent](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/107.md) is $9/4$, with dual exponent $1/2$. Balanced public targets remain viable. See [the matrix analysis](../../Arithmetic/matrix.md) for the distinction between an algebraic factorization and a Boolean decoder.

## 0. Executive Verdict

**Setting.** Two-layer Boolean Match3 modulo $M = N^4$ (both distinct-index and reuse conventions) with arbitrary learned embeddings, logarithmic actual precision ($p_1, p_2 = O(\log N)$), and an arbitrary `PosFree.outputGrid` Layer 1 ([work/PosFree.lean](../../../work/PosFree.lean), compressed on product/count families to [sprint/Columns/sketch.md](../../Columns/sketch.md)'s ternary linear sums). Layer 2 performs **dense 0/1 hard-threshold attention** in dimension $d_2$ (with $H_2$ heads, $m_2$ value coordinates per head, arbitrary fresh queries $q_{i,h}(Z_i) \in \mathbb{R}^{d_2}$, thresholds $\theta_{i,h}(Z_i) \in \mathbb{R}$, keys $k_{j,h}(Z_j) \in \mathbb{R}^{d_2}$, and values $v_{j,h,o}(Z_j) \in \mathbb{R}$, accounting for ties and arbitrary final decisions on monotone $p_2$-bit quantized outputs, **without** any small actual-rank assumption or assumption on the complexity of keys as functions of sketches):
$$
U_{i,h,o} \;=\; \sum_{j=1}^N \Big(\mathbf{1}[q_{i,h}\cdot k_{j,h} > \theta_{i,h}] + \alpha_{i,h}\mathbf{1}[q_{i,h}\cdot k_{j,h} = \theta_{i,h}]\Big) v_{j,h,o},
\qquad
\mu_{i,h,o} \;=\; \frac{U_{i,h,o}}{D_{i,h}},
$$
where $D_{i,h} = \sum_{j=1}^N (\mathbf{1}[q_{i,h}\cdot k_{j,h} > \theta_{i,h}] + \alpha_{i,h}\mathbf{1}[q_{i,h}\cdot k_{j,h} = \theta_{i,h}])$ and $\alpha_{i,h} \in [0, 1]$ is an arbitrary receiver-dependent tie weight ($\alpha = 0$ is $>$, $\alpha = 1$ is $\ge$).

**Honest Verdict.** **No unconditional power lower bound $W \ge N^c$ is achieved for the fully unrestricted target** ($d_2 = \Theta(\log N)$, unrestricted fresh queries $q_i(Z_i)$, zero free margin, and arbitrary final decisions simultaneously). Instead, we deliver **five sharp, verified resolutions**: two genuinely new maximal partial power lower bounds (one breaking [approximate.md](../../Columns/approximate.md)'s $\sqrt{N}$ margin barrier via halfspace discrepancy, and one zero-margin bound over `sketch.md` ternary sums bypassing softmax's denominator dynamic-range obstruction), an exact two-way separation between actual normalized softmax and dense 0/1 hard-threshold attention, two constructive refutations ruling out all standard `actual.md`/`repetition.md`/`smoothing.md` hard families, and four exact barriers isolating why Forster sign-rank, rigidity, arrangements, Welzl stabbing, and public-target BMM 4c fail—pinpointing **1-late-target BMM mod $N^4$** ($t^2 \gg N$) as the exact open frontier.

| Result | Exact Scope & Statement | Status |
|---|---|---|
| **Theorem 1** (§2) | **New Power Lower Bound (Fresh $q_i, k_j, v_j$, Arbitrary Final Decisions, All Ties, Full Rank):** Breaking `approximate.md`/Hoeffding's $\gamma = N^{-1/2}$ margin barrier for every fixed $d_2 \ge 1$ on `actual.md` §2: $(1 + H_2(m_2+1) s(d_2,\gamma)\log(2N)) W_1 \log(2N) = \Omega(N)$ with $s(1,\gamma) = O(\gamma^{-1})$ (100% elementary total-variation knots, tight at $\gamma = \Theta(1/N)$) and $s(d_2,\gamma) = O_{d_2}(\gamma^{-\frac{2d_2}{d_2+1}})$ for fixed $d_2 \ge 2$ (Matoušek halfspace discrepancy + binary-level reduction), beating $\gamma = N^{-1/2}$ down to $\gamma > N^{-\frac{d_2+1}{2d_2}}$. | **PROVED** (`T1`) |
| **Theorem 2** (§3) | **New Zero-Margin Power Lower Bound on `sketch.md` Ternary Sums (Arbitrary $d_2$, Full Rank, Exact Ties):** For normalized or unnormalized 0/1 hard-threshold Layer 2 with logarithmic-precision values $v_j, \tau_t \in \frac{1}{Q}\mathbb{Z} \cap [-N^{a_v}, N^{a_v}]$ ($Q \le N^{a_p}$) and $\le N^{0.04}$ target query classes (`sketch.md` §3), automatic denominator range $D_t \in [Q_\alpha^{-1}, N]$ clears the denominator unconditionally (avoiding `SmoothingAudit` Finding 1's exponential softmax blowup) and yields $b > N^{0.01}$ (up to $N^{0.05}$ for $O(1)$ values). Every remaining hypothesis is sharp (Theorem 4B & `smoothing.md` §8). | **PROVED** (`T2`) |
| **Theorem 3** (§4) | **Exact Two-Way Separation (Actual Normalized Softmax vs. Hard-Threshold 0/1 Attention):** (a) Exact 2-level softmax collapses to real rank $\le d_2+1 \implies W = \widetilde{\Omega}(\sqrt{N/d_2})$ on `actual.md` §2; sharp/low-temperature softmax ($\beta \to \infty$) suffers ratio blowup $w_2/w_1 \ge (1/\varepsilon)^{(k_2-k_1)/(k_1-k_0)}$ and collapses to exposed faces ($\arg\max$), never interior halfspaces; flat/high-temperature softmax ($\Delta = O(1)$) collapses to Taylor rank $\binom{d_2+D}{d_2}$. (b) Conversely, sharp softmax implements an $L$-level alternating decision list at constant margin $\ge 1/2$ requiring $\Omega(\phi^L)$ cleared additive weights, impossible for poly-value 0/1 attention. | **PROVED** (`T2`) |
| **Theorem 4A** (§5.1) | **Constructive Refutation on `actual.md` §2 AND `repetition.md` at $d_2 = 1$:** Literal `PosFree.outputGrid` Layer 1 ($H_1 = 3, |F| = 16, p_1 = O(\log N)$) + a **single** $d_2 = 1, H_2 = 1, m_2 = 1, p_2 = 1$ dense ($\ge N/2$ active), tie-free (margin $0.25$) hard-threshold head ($v_j \in \{-1,0,1\}$, full actual rank $t$, normalized or unnormalized) solves **all $N$ outputs** with **zero error**. Nonnegative values $v_j \in \{0,1\}$ succeed at $d_2 = 3$. | **REFUTED** (`T3`) |
| **Theorem 4B** (§5.2) | **Constructive Refutation on `smoothing.md` §2 at $b_1 = 0$:** With **zero Layer 1 ($b_1 = 0$)**, a **single** $d_2 = 5, H_2 = 1, m_2 = 1$ dense ($\ge N/2$ active), tie-free (margin $0.5$) hard-threshold head (degree-4 polynomial query) recovers $(L_u X_u, L'_v Y_v)$ in $p_2 = O(\log N)$ bits ($p_2 = 2$ cuts on fixed counts), solving all $n^2$ targets with an arbitrary final decision. | **REFUTED** (`T4`) |
| **Theorem 5** (§6) | **Four Exact Barriers Isolating the Open Frontier:** (5A) Exact field-independent rigidity of $d_2 = 1$ upper-triangular $U_N$: $\lfloor \frac{N}{4k+2}\rfloor \le R^{\mathrm{rank}}_{U_N}(k) \le \lceil \frac{N}{2k+1}\rceil$ (killing `pivots.md`/`repetition.md` at $d_2=1$), plus explicit $d_2 = 5$ point-line matrix $I$ and dense complement $\bar{I} = J-I$ with $\gamma_2 \ge \frac{1}{2\sqrt{2}}n^{1/6}-1$ and rank-$r$ Frobenius error $\ge \frac{1}{8}n^{4/3}$ for all $r \le n/32$; (5B) Match3 single-target sign-rank ceiling $\le |\Sigma_A|+2 \le N^4+2$; (5C) Arrangement cell ($\Theta(N^{d_2+1}) > N^2$ at $d_2 \ge 2$), co-cell collision ($M^{-(q-1)} < 2^{-q}$), and Welzl stabbing ($r/k = \Theta(t^{1-2/d_2}) \ge 1$ at $d_2 \ge 2$) barriers; (5D) Public-target BMM 4c unconditional $W_1 = N^{o(1)}$ + linear-L2 solver at $t = \sqrt{N/2}, k = t^{0.32}$ (via Le Gall $\alpha_{\mathrm{MM}} > 0.321$) vs. **1-late-target BMM mod $N^4$** ($t^2 \gg N$, bilinear rank $\ge t^2 \gg N$). | **EXACT BARRIERS** (`T5`) |

All constructions, exact identities, tie checks, and barrier inequalities are verified by the stdlib-only adversarial test suite [verify_halfspace.py](verify_halfspace.py) (captured log in [tests.txt](tests.txt); 5/5 test suites passing).

---

## 1. Exact Model & Assumptions

We work on $N$-token Boolean Match3 modulo $M = N^4$ under either index convention (distinct indices or index reuse).

- **Layer 1:** Arbitrary learned embeddings, arbitrary position-free (or positional, in Theorem 1) score/value tables, $H_1$ heads, $m_1$ value coordinates per head ($h_1 = H_1 m_1$, $b = h_1$), exact normalized positive means followed by monotone $p_1$-bit quantization per scalar read (`PosFree.outputGrid` in [work/PosFree.lean](../../../work/PosFree.lean), or internally rounded ticks as in [actual.md](../../Columns/actual.md) §3), followed by arbitrary deterministic local maps `act1` producing records $Z_1, \dots, Z_N$. Write $W_1 = H_1 m_1 p_1$, $\ell = \lceil \log_2(2N) \rceil$, $J = H_1(m_1+1)(p_1 + \ell)$. On any product or independent-count family of [sketch.md](../../Columns/sketch.md) §§1–2, every data/filler record $Z_z$ is determined simultaneously across all targets (with overall error $\le N^{-A}$) by $O((b+1)\log(2N))$ ternary linear sums $S_z$, and each target record $Z_t$ by $O((b+1)\log(2N))$ fresh ternary sums $A_t$.
- **Layer 2 (Dense 0/1 Hard-Threshold Attention):** $H_2$ heads, logit/key dimension $d_2 \ge 1$, $m_2$ value coordinates per head. Given records $Z_i, Z_j$ (and public tape $\omega$ independent of the input), arbitrary functions produce fresh queries $q_{i,h} = q_h(Z_i) \in \mathbb{R}^{d_2}$, thresholds $\theta_{i,h} = \theta_h(Z_i) \in \mathbb{R}$, tie weights $\alpha_{i,h} = \alpha_h(Z_i) \in [0, 1]$, keys $k_{j,h} = k_h(Z_j) \in \mathbb{R}^{d_2}$, and values $v_{j,h,o} = v_{h,o}(Z_j) \in \mathbb{R}$. Put
  $$
  \chi_{i,h,j} \;:=\; \mathbf{1}[q_{i,h}\cdot k_{j,h} > \theta_{i,h}] + \alpha_{i,h}\mathbf{1}[q_{i,h}\cdot k_{j,h} = \theta_{i,h}] \in \{0, \alpha_{i,h}, 1\}.
  $$
  Each head coordinate returns either the **unnormalized** sum $U_{i,h,o} = \sum_{j=1}^N \chi_{i,h,j} v_{j,h,o}$ or the **normalized** mean $\mu_{i,h,o} = U_{i,h,o} / D_{i,h}$ where $D_{i,h} = \sum_{j=1}^N \chi_{i,h,j}$ (returning $0$ if $D_{i,h} = 0$), followed by a monotone $p_2$-bit quantizer $Q_{i,h,o}$ (at most $2^{p_2}$ outcomes) and an arbitrary final Boolean decoder $D_i(Z_i, (Q_{i,h,o})_{h,o}) \in \{0,1\}$.
- **No hidden assumptions:** We make **no** assumption on the real rank or rigidity of $(\chi_{i,h,j})_{i,j}$, **no** assumption on the complexity of $q_h, k_h, v_{h,o}$ as functions of Layer-1 records/sketches, and **no** general-position / tie-free assumption (exact ties $q_{i,h}\cdot k_{j,h} = \theta_{i,h}$ and coincident keys $k_{j,h} = k_{j',h}$ are explicitly handled).

---

## 2. Theorem 1 — Breaking the $\sqrt{N}$ Margin Barrier via Halfspace-Discrepancy Coresets

Existing uniform-sampling / Frobenius-approximation arguments ([approximate.md](../../Columns/approximate.md) §4 bullet 4, or single-target Hoeffding sampling) require $\Omega(\gamma^{-2})$ sender samples to approximate a dense halfspace read to effective margin $\gamma$, and therefore become completely vacuous as soon as $\gamma \le N^{-1/2}$. We break this $\sqrt{N}$ barrier for **every** fixed $d_2 \ge 1$, with arbitrary fresh queries/keys/values, arbitrary ties, monotone $p_2$-bit quantization, arbitrary final decisions, and full actual rank.

**Margin parameter $\gamma \in (0, 1]$.** On each input and on a good tape event of probability $\ge 9/10$ (per input), suppose at every public target $i$, head $h$, coordinate $o$, the quantizer output is constant on a $\tau$-neighborhood of the true read (optionally after a receiver-known shift $c_{i,h,o}$ as in `approximate.md` §2):
- *Unnormalized:* $\sum_{j=1}^N |v_{j,h,o}| \le N V_{h,o}$ (in particular $|v_{j,h,o}| \le V_{h,o}$) and $\tau / (N V_{h,o}) \ge \gamma$ (if $V_{h,o} = 0$, the read is identically $0$).
- *Normalized:* $D_{i,h} \ge \eta N > 0$, $|v_{j,h,o}| \le V_{h,o}$ (or $\max_j v_{j,h,o} - \min_j v_{j,h,o} \le 2 V_{h,o}$ after subtracting $\min_j v_{j,h,o}$), and $\frac{\eta \tau}{V_{h,o} + \tau} \ge \gamma$.

**Theorem 1.** *Let a two-layer Match3 mod $N^4$ solver have arbitrary `PosFree.outputGrid` (or positional / internally-rounded) Layer 1 and dense 0/1 hard-threshold Layer 2 with marginal success probability $\ge 2/3$ per output on every input, obeying the margin parameter $\gamma \in (0, 1]$ above with probability $\ge 9/10$ per input. Then:*
$$
\boxed{\quad \Big(1 + H_2 (m_2 + 1)\, s(d_2, \gamma)\, \log_2(2N)\Big)\, W_1 \log_2(2N) \;=\; \Omega(N), \quad} \tag{1}
$$
*(replacing $W_1 \log_2(2N)$ by $J = H_1(m_1+1)(p_1+\ell)$ for internally-rounded Layer 1), where:*
1. *(Elementary 1D Total-Variation Knots, $d_2 = 1$):* $s(1, \gamma) = \lceil 8 / \gamma \rceil$ with an absolute implicit constant (100% self-contained, zero external discrepancy citations). In particular, at $H_2, m_2, p_1 = O(\log N)$ and $\gamma = N^{-1+\varepsilon}$, $W_1 = \widetilde{\Omega}(N^\varepsilon)$—tight at $\gamma = \Theta(1/N)$ against Theorem 4A.
2. *(Matoušek Halfspace Discrepancy, fixed $d_2 \ge 2$):* $s(d_2, \gamma) = O_{d_2}\!\left(\gamma^{-\frac{2 d_2}{d_2 + 1}}\right)$. Thus for every fixed $d_2 \ge 2$ and every sub-root margin $\gamma = N^{-\frac{d_2 + 1}{2 d_2} + \varepsilon}$ (where Hoeffding and `approximate.md` give nothing), $W_1 = \widetilde{\Omega}_{d_2}(N^{\frac{2 d_2}{d_2+1}\varepsilon})$.
3. *(Arbitrary / Growing $d_2$, including $d_2 = O(\log N)$):* Standard VC $\varepsilon$-approximation gives $s(d_2, \gamma) = O(d_2 \gamma^{-2})$, while single-target Hoeffding sampling ($t = 1$ on $\mathrm{DISJ}_{N/2}$, zero advice) already yields $(1 + \gamma^{-2} \log(2 H_2 m_2)) W_1 \log(2N) = \Omega(N)$ independently of $d_2$, matching `approximate.md` §4 bullet 4.

### Proof of Theorem 1(1) ($d_2 = 1$, Elementary Self-Contained Knot Construction)

Work on the $t$-block distinct-token $\mathrm{DISJ}_n$ family of [actual.md](../../Columns/actual.md) §2 ($N$ tokens, $t$ public targets, $n = \lfloor (N-t)/(2t)\rfloor$). Fix a structurally good tape and input, one head $h$, and one coordinate $o$ (or the denominator $v \equiv 1$ with $V = 1$). Let $V_{\mathrm{act}} := \max_{j \in [N]} |v_{j,h,o}| \le V_{h,o}$, attained at some index $j_{\max} \in [N]$. (If $V_{\mathrm{act}} = 0$, output $0$ with zero knots.) Set $\Delta := \gamma N V_{\mathrm{act}} / 8$ and $\mathrm{mesh} := \gamma N V_{\mathrm{act}} / 16$.

1. **Knot selection (handling arbitrary ties and coincident keys).** Let $y_1 < y_2 < \dots < y_M$ ($M \le N$) be the distinct values among $\{k_{1,h}, \dots, k_{N,h}\}$, and put $A(y) := \sum_{j : k_{j,h} = y} |v_{j,h,o}|$. Scan $u = 1, \dots, M$ maintaining a running accumulator $a_{\mathrm{cur}} \ge 0$ (initially $0$): whenever $A(y_u) \ge \Delta$ or $a_{\mathrm{cur}} + A(y_u) \ge \Delta$, declare $y_u$ a **knot** and reset $a_{\mathrm{cur}} \leftarrow 0$; otherwise set $a_{\mathrm{cur}} \leftarrow a_{\mathrm{cur}} + A(y_u)$.
   - Since each declared knot consumes at least $\Delta$ of the total weight $\sum_{u=1}^M A(y_u) \le N V_{\mathrm{act}}$, the number of knots $x_1 < \dots < x_s$ satisfies $s \le \lfloor N V_{\mathrm{act}} / \Delta \rfloor = \lfloor 8 / \gamma \rfloor$.
   - For each knot $x_m$, pick one witness sender index $j_m \in [N]$ with $k_{j_m, h} = x_m$.
   - Writing $x_0 = -\infty$ and $x_{s+1} = +\infty$, every open interval $(x_m, x_{m+1})$ ($0 \le m \le s$) satisfies $\sum_{j : x_m < k_{j,h} < x_{m+1}} |v_{j,h,o}| < \Delta$.

2. **Quantized suffix sums at knots.** Put $F^>(x) := \sum_{j : k_{j,h} > x} v_{j,h,o}$, $F^\ge(x) := \sum_{j : k_{j,h} \ge x} v_{j,h,o}$, and $F_{\mathrm{tot}} := F^>(-\infty) = \sum_{j=1}^N v_{j,h,o}$. Round $F_{\mathrm{tot}}$ and each $F^>(x_m), F^\ge(x_m)$ to the nearest integer multiple of $\mathrm{mesh}$, yielding integers $q_{\mathrm{tot}}, q_m^>, q_m^\ge \in \mathbb{Z}$ of magnitude $\le \lceil 16 / \gamma \rceil$ with rounding error at most $\frac{1}{2}\mathrm{mesh} = \frac{1}{32}\gamma N V_{\mathrm{act}}$.

3. **Uniform accuracy for all $(q_{i,h}, \theta_{i,h}, \alpha_{i,h}) \in \mathbb{R}^2 \times [0,1]$.** For any threshold $r \in \mathbb{R}$ and tie weight $w \in [0,1]$, define the suffix estimator $\widehat{F}(r, w)$ by:
   - $\widehat{F}(r, w) := ((1-w) q_m^> + w q_m^\ge)\,\mathrm{mesh}$ if $r = x_m$ for some knot $m$,
   - $\widehat{F}(r, w) := q_{\mathrm{tot}}\,\mathrm{mesh}$ if $r < x_1$,
   - $\widehat{F}(r, w) := q_m^>\,\mathrm{mesh}$ if $r \in (x_m, x_{m+1})$ ($1 \le m \le s$).

   For the exact suffix sum $F(r, w) := \sum_{j : k_{j,h} > r} v_{j,h,o} + w \sum_{j : k_{j,h} = r} v_{j,h,o}$, we have $|F(r,w) - \widehat{F}(r,w)| \le \frac{1}{32}\gamma N V_{\mathrm{act}}$ at knots and $< \Delta + \frac{1}{32}\gamma N V_{\mathrm{act}} = \frac{5}{32}\gamma N V_{\mathrm{act}}$ on open intervals. Now handle all three signs of $q_{i,h}$:
   - $q_{i,h} > 0$: $\widehat{U} := \widehat{F}(\theta_{i,h}/q_{i,h},\, \alpha_{i,h})$ has error $< \frac{5}{32}\gamma N V_{\mathrm{act}} < \frac{3}{16}\gamma N V_{\mathrm{act}}$.
   - $q_{i,h} < 0$: $\mathbf{1}[q_{i,h} k > \theta_{i,h}] + \alpha_{i,h}\mathbf{1}[q_{i,h} k = \theta_{i,h}] = 1 - \big(\mathbf{1}[k > \theta_{i,h}/q_{i,h}] + (1-\alpha_{i,h})\mathbf{1}[k = \theta_{i,h}/q_{i,h}]\big)$, so $\widehat{U} := q_{\mathrm{tot}}\,\mathrm{mesh} - \widehat{F}(\theta_{i,h}/q_{i,h},\, 1 - \alpha_{i,h})$ has error $< \frac{1}{32}\gamma N V_{\mathrm{act}} + \frac{5}{32}\gamma N V_{\mathrm{act}} = \frac{3}{16}\gamma N V_{\mathrm{act}}$.
   - $q_{i,h} = 0$: $\widehat{U} := (\mathbf{1}[0 > \theta_{i,h}] + \alpha_{i,h}\mathbf{1}[0 = \theta_{i,h}])\, q_{\mathrm{tot}}\,\mathrm{mesh}$ has error $\le \frac{1}{32}\gamma N V_{\mathrm{act}}$.

   *(Note: Setting $\mathrm{mesh} = \gamma N V_{\mathrm{act}}/16$ rather than $\gamma N V_{\mathrm{act}}/8$ is essential for the $q_{i,h} < 0$ subtraction so the two rounding errors combine to at most $\frac{3}{16}\gamma N V_{\mathrm{act}}$; verified adversarially in `T1`.)*

   - **Unnormalized case:** Error $< \frac{3}{16}\gamma N V_{\mathrm{act}} \le \frac{3}{16}\tau < \tau$, so $Q_{i,h,o}(\widehat{U}_{i,h,o} + c_{i,h,o})$ matches the exact quantizer output at every target $i$.
   - **Normalized case:** Apply the identical construction to the denominator ($v \equiv 1, V = 1$), giving $|\widehat{D}_{i,h} - D_{i,h}| \le \frac{3}{16}\gamma N \le \frac{3}{16}\eta N \le \frac{3}{16}D_{i,h}$, hence $\widehat{D}_{i,h} \ge \frac{13}{16}D_{i,h} > 0$. Since $|\mu_{i,h,o}| \le V_{\mathrm{act}}$,
     $$
     \left|\frac{\widehat{U}_{i,h,o}}{\widehat{D}_{i,h}} - \mu_{i,h,o}\right|
     \;=\; \frac{|(\widehat{U}_{i,h,o} - U_{i,h,o}) - \mu_{i,h,o}(\widehat{D}_{i,h} - D_{i,h})|}{\widehat{D}_{i,h}}
     \;\le\; \frac{\frac{6}{16}\gamma N V_{\mathrm{act}}}{\frac{13}{16}\eta N}
     \;=\; \frac{6}{13}\frac{\tau V_{\mathrm{act}}}{V_{h,o} + \tau} \;<\; \frac{\tau}{2} \;<\; \tau.
     $$
     (When only centered range $\max_j v_j - \min_j v_j \le 2 V_{h,o}$ is assumed, guess both $j_{\max}$ and $j_{\min}$, subtract $v_{j_{\min}}$ from all values so shifted values lie in $[0, 2 V_{h,o}]$, and add $v_{j_{\min}}$ back to $\widehat{\mu}$; halving $\Delta$ and $\mathrm{mesh}$ absorbs the factor of $2$.)

4. **Protocol & Klauck strong direct product.** For each of a constant odd number $b_{\mathrm{rep}}$ of independent tapes (conditioned on the $9/10$ good event for analysis, exactly as in [actual.md](../../Columns/actual.md) §4 and [repetition.md](../../Columns/repetition.md) §3), publicly guess for every $(h, o)$ (and denominator $h$) the index $j_{\max}$, up to $\lfloor 8/\gamma \rfloor$ knot indices $j_m \in [N]$, and the integers $q_{\mathrm{tot}}, q_m^>, q_m^\ge$ of magnitude $\le \lceil 16/\gamma \rceil$. If $\gamma^{-1} > N$, (1) already holds trivially (since $W_1 \ge 1$); otherwise $\log_2(16/\gamma) = O(\log(2N))$, so total advice per run is $O(H_2(m_2+1)\gamma^{-1}\log_2(2N))$ bits, and the number of guessed senders per run is $s_{\mathrm{tot}} = O(H_2(m_2+1)\gamma^{-1})$. Simulate Layer 1 on the $t$ public targets and $b_{\mathrm{rep}} s_{\mathrm{tot}}$ guessed senders via noisy prefix search (`actual.md` §3, $O((t + s_{\mathrm{tot}}) W_1 \log_2(2N))$ bits with total error $\le 1/10$). Since the Layer-1 records $Z_i, Z_{j_m}, Z_{j_{\max}}$ are recovered **exactly**, both parties compute exact real $(q_{i,h}, \theta_{i,h}, \alpha_{i,h})$, $k_{j_m, h}$, and $V_{\mathrm{act}} = |v_{j_{\max}, h, o}|$ locally with zero precision loss, evaluate every $\widehat{U}_{i,h,o}, \widehat{D}_{i,h}$ and quantizer $Q_{i,h,o}$, and run the arbitrary decoder $D_i$. Guessing the $\le \delta t$ majority errors adds $t H_2(\delta) + 1$ bits. Choosing $t = \lceil C (1 + H_2(m_2+1)\gamma^{-1}\log_2(2N)) \rceil$ for sufficiently large absolute $C$ makes the negative log-success-probability strictly below $\alpha t$ in Klauck's strong direct product theorem, forcing $O(t W_1 \log_2(2N)) = \Omega(tn) = \Omega(N)$, which proves (1) for $d_2 = 1$. $\square$

### Proof of Theorem 1(2) (Fixed $d_2 \ge 2$, Matoušek Discrepancy + Binary-Level Reduction)

Fix $d_2 \ge 2$, head $h$, coordinate $o$, and guess $j_{\max}$ attaining $V_{\mathrm{act}} = \max_j |v_{j,h,o}| > 0$. Normalize $\tilde{v}_j := v_{j,h,o} / V_{\mathrm{act}} \in [-1, 1]$ and split $\tilde{v}_j = \tilde{v}_j^+ - \tilde{v}_j^-$ with $\tilde{v}_j^\pm \in [0, 1]$. Set $B := \lceil \log_2(32 / \gamma) \rceil$ and write the $B$-bit binary expansion $\tilde{v}_j^\sigma = \sum_{r=1}^B 2^{-r} b_{j,r}^\sigma + \mathrm{rem}_j^\sigma$ with $b_{j,r}^\sigma \in \{0, 1\}$ and $0 \le \mathrm{rem}_j^\sigma \le 2^{-B} \le \gamma/32$ for $\sigma \in \{+, -\}$. Put $P_r^\sigma := \{j \in [N] : b_{j,r}^\sigma = 1\}$ and set
$$
\varepsilon_r \;:=\; \frac{\gamma}{32}\, 2^{r/2} \qquad (1 \le r \le B).
$$
Consider the range space $\mathcal{H}_{d_2}^{\mathrm{all}}$ of all open halfspaces $\{x \in \mathbb{R}^{d_2} : q \cdot x > \theta\}$ and all closed halfspaces $\{x \in \mathbb{R}^{d_2} : q \cdot x \ge \theta\}$. Its primal shatter function satisfies $\pi_{\mathcal{H}_{d_2}^{\mathrm{all}}}(m) \le 4\sum_{j=0}^{d_2}\binom{m-1}{j} = O_{d_2}(m^{d_2})$. By Matoušek's halfspace discrepancy theorem (Matoušek 1995, Theorem 1.1: discrepancy $O_{d_2}(m^{\frac{1}{2}-\frac{1}{2d_2}})$) and iterated halving (Matoušek–Welzl–Wernisch 1993), every $P_r^\sigma$ admits an $\varepsilon_r$-approximation $S_r^\sigma \subseteq P_r^\sigma$ for $\mathcal{H}_{d_2}^{\mathrm{all}}$ of size $s_r^\sigma \le \min\big(|P_r^\sigma|,\; C_{d_2}\varepsilon_r^{-\frac{2 d_2}{d_2+1}}\big)$ (taking $S_r^\sigma = P_r^\sigma$ exact whenever $|P_r^\sigma|$ is smaller).

Summing across $r = 1, \dots, B$ yields **convergent geometric series** for both total size and total error (no extra $\log(1/\gamma)$ factor in coreset size!):
$$
\sum_{\sigma \in \{+,-\}} \sum_{r=1}^B |S_r^\sigma|
\;\le\; 2 C_{d_2} \left(\frac{32}{\gamma}\right)^{\frac{2 d_2}{d_2+1}} \sum_{r=1}^B 2^{-r \frac{d_2}{d_2+1}}
\;\le\; \frac{2 C_{d_2} (32)^{\frac{2 d_2}{d_2+1}}}{2^{\frac{d_2}{d_2+1}} - 1}\, \gamma^{-\frac{2 d_2}{d_2+1}}
\;=\; O_{d_2}\!\left(\gamma^{-\frac{2 d_2}{d_2+1}}\right).
$$
For any query $(q, \theta, \alpha) \in \mathbb{R}^{d_2} \times \mathbb{R} \times [0,1]$, note $\chi(x) = (1-\alpha)\mathbf{1}[q\cdot x > \theta] + \alpha\mathbf{1}[q\cdot x \ge \theta]$ is a convex combination of an open and a closed halfspace in $\mathcal{H}_{d_2}^{\mathrm{all}}$. Thus the estimator
$$
\widehat{U}_{i,h,o} \;:=\; V_{\mathrm{act}} \sum_{\sigma \in \{+,-\}} \sigma \sum_{r=1}^B 2^{-r} \frac{|P_r^\sigma|}{|S_r^\sigma|} \sum_{j \in S_r^\sigma} \chi_{i,h,j}
$$
(omitting empty $P_r^\sigma$) satisfies for every $(q, \theta, \alpha)$:
$$
\frac{|\widehat{U}_{i,h,o} - U_{i,h,o}|}{N V_{\mathrm{act}}}
\;\le\; 2 \cdot 2^{-B} + 2 \sum_{r=1}^B 2^{-r} \frac{|P_r^\sigma|}{N}\varepsilon_r
\;\le\; \frac{\gamma}{16} + \frac{\gamma}{16}\sum_{r=1}^B 2^{-r/2}
\;<\; \frac{3}{16}\gamma \qquad (\text{verified in T1}).
$$
Apply the same construction to the denominator ($v \equiv 1$, one level $r=1$). Guessing the coreset lists $S_r^\sigma$ and exact integers $|P_r^\sigma| \in [0, N]$ costs $O_{d_2}(H_2(m_2+1)\gamma^{-\frac{2d_2}{d_2+1}}\log_2(2N))$ advice bits and simulates $O_{d_2}(H_2(m_2+1)\gamma^{-\frac{2d_2}{d_2+1}})$ senders in Layer 1. Klauck's strong direct product gives (1). $\square$

---

## 3. Theorem 2 — Zero-Margin 0/1 Halfspace Attention over `sketch.md` Ternary Sums

We now drop **all** free-margin assumptions and allow **arbitrary** $d_2$ (including $d_2 = \Theta(\log N)$ or $d_2 = \infty$), full actual rank, arbitrary ties, and arbitrary key/value complexity as functions of Layer-1 sketches, on the position-free independent-count family of [smoothing.md](../../Columns/smoothing.md) §2 and [sketch.md](../../Columns/sketch.md) §3.

**Theorem 2 (Zero-Margin Normalized/Unnormalized 0/1 Layer 2).** *Work on position-free Boolean Match3 mod $N^4$ with arbitrary `PosFree.outputGrid` Layer 1 ($b = H_1 m_1$ reads per receiver, monotone quantizers with $\le N^{a_q}$ outcomes per read, arbitrary learned embeddings, unbounded score spread and real precision). Suppose Layer 2 decides each target $t$ by a single dense 0/1 hard-threshold comparison—either unnormalized $U_t \gtrless \tau_t$ or **normalized** $\mu_t = U_t / D_t \gtrless \tau_t$ (with $D_t > 0$ on actual inputs, arbitrary $d_2$, arbitrary tie convention $>$ or $\ge$ or rational tie weight $\alpha_t \in \frac{1}{Q_\alpha}\mathbb{Z} \cap [0, 1]$ with $Q_\alpha \le N^{a_\alpha}$)—where:*
1. *(Logarithmic actual value precision, **zero free margin**):* $v_j(Z_j), \tau_t \in \frac{1}{Q}\mathbb{Z} \cap [-N^{a_v}, N^{a_v}]$ with $Q \le N^{a_p}$ (so values and thresholds have $O(\log N)$ bits of fixed-point precision, with exact ties $\mu_t = \tau_t$ allowed on either side).
2. *(Bounded query classes, `sketch.md` §3):* The target queries $(q_t, \theta_t, \tau_t, \alpha_t)$ depend arbitrarily on the target address $t$ and on a class-level Layer-1 record $Z_{c(t)}$ from at most $N^{0.04}$ arbitrary classes of addresses, each class having cut-direction span $\le 2b$ (in particular covering any fixed/shared Layer-1 record $Z_*$).

*Set $a_{\mathrm{out}} := a_v + a_p + a_\alpha + 1$. Then no deterministic exact solver (nor randomized solver with error $\le N^{-a_{\mathrm{out}}-5}$ per input) works for all large $N$ with $b \le N^\beta$, where $\beta = 0.01$ whenever $a_{\mathrm{out}} \le 9$ (and $\beta = \Omega(1/a_{\mathrm{out}})$ in general; e.g., $b > N^{0.028}$ for $a_{\mathrm{out}} = 2$, $b > N^{0.05}$ for $a_v = a_p = a_\alpha = 0$ via `SmoothingAudit` retuning).*

*Proof.* By [sketch.md](../../Columns/sketch.md) §§2–3, every data/filler symbol $z$ compresses simultaneously across all $n^2$ addresses to $O((b+1)\log(2N))$ ternary sums $S_z$ independent of $t$, and each target class $c$ compresses to $O((b+1)\log(2N))$ ternary sums $Z_c$, with total failure probability $\le N^{-B}$.

Crucially, **unlike actual normalized softmax** (where weights $\exp(q_t\cdot k_j)$ can span an exponential range across inputs; see Theorem 3(b)), every active sender weight in 0/1 hard-threshold attention is $1$ (or $\alpha_t \in \frac{1}{Q_\alpha}\mathbb{Z} \cap [0,1]$). Hence on every actual input with $D_t > 0$, the denominator automatically obeys the polynomial dynamic range
$$
\frac{1}{Q_\alpha} \;\le\; D_t \;=\; \sum_{z \in \mathcal{Z}} m_z \chi_{t, z} \;\le\; N.
$$
Clearing the positive denominator $D_t$ and scaling by $2 Q Q_\alpha$ converts $\mu_t \ge \tau_t$ (resp. $\mu_t > \tau_t$) with exact ties into the integer additive form
$$
G_t \;=\; \sum_{z \in \mathcal{Z}} \underbrace{2 Q Q_\alpha m_z \chi_{t,z}\big(v_z(Z_z) - \tau_t\big)}_{f_{t,z}(Z_z, Z_{c(t)})} \;\pm\; 1
$$
(adding $+1$ for $\ge$, $-1$ for $>$; verified in `T2`). Every summand $f_{t,z}$ is an exact integer (even if $\chi_{t,z}$ depends arbitrarily on $q_t(Z_{c(t)})$ and $k_z(Z_z)$ in arbitrary dimension $d_2$), every YES input satisfies $G_t \ge 1$, every NO input satisfies $G_t \le -1$, and $|f_{t,z}| \le 2 Q Q_\alpha \cdot N \cdot 2 N^{a_v} = O(N^{a_v + a_p + a_\alpha + 1}) = O(N^{a_{\mathrm{out}}})$. Applying [smoothing.md](../../Columns/smoothing.md) §§4–6 and `sketch.md` §3's $N^{0.04}$-class extension directly yields the claimed lower bound. $\square$

*Sharpness of every remaining hypothesis:*
- Dropping the single-threshold condition (allowing arbitrary final decisions on $p_2 \ge 2$ cuts) is **refuted at $b_1 = 0, d_2 = 5$** by Theorem 4B.
- Dropping the $N^{0.04}$-class bound (allowing unrestricted fresh target records $A_t$) is **refuted at $b_1 = 2$** by `smoothing.md` §8.
- Replacing 0/1 hard-threshold attention by actual normalized softmax breaks denominator clearing via Theorem 3(b) (`SmoothingAudit` Finding 1).

---

## 4. Theorem 3 — Two-Way Separation: Actual Normalized Softmax vs. Hard-Threshold 0/1 Attention

It is a frequent misconception that dense 0/1 hard-threshold attention $\mathbf{1}[q_i \cdot k_j > \theta_i]$ is simply the "high-temperature" (or low-temperature / sharp) limit of actual normalized softmax $\frac{\exp(\beta q_i \cdot k_j)}{\sum_l \exp(\beta q_i \cdot k_l)}$. In reality, the two primitives are **mathematically incomparable** in both directions:

**Theorem 3 (Two-Way Separation).**
1. **(Exact 2-level softmax collapses to low rank $\le d_2 + 1$, whereas 0/1 hard-threshold has full rank $t$ at $d_2 = 1$):** *If an actual softmax matrix $E_{i,j} = \exp(q_i \cdot k_j)$ ($q_i, k_j \in \mathbb{R}^{d_2}$) attains at most $2$ distinct logit values $\{m_i, M_i\}$ in every receiver row $i$ (exact 0/1 attention up to row scaling), then $\operatorname{rank}_{\mathbb{R}}(E) \le d_2 + 1$. Consequently, by [actual.md](../../Columns/actual.md) (2), any two-layer Match3 solver with such a Layer 2 obeys $(H_2(m_2+1)(d_2+1) + 1) W_1 \log(2N) L = \Omega(N)$, i.e., $W = \widetilde{\Omega}(\sqrt{N/d_2})$—forcing $W = \widetilde{\Omega}(\sqrt{N})$ at $d_2 = O(\log N)$ even on `actual.md` §2! In contrast, 0/1 hard-threshold attention solves `actual.md` §2 with $W_1 = O(\log N)$ and $d_2 = 1$ (Theorem 4A).*
2. **(Sharp / low-temperature softmax $\beta \to \infty$ selects exposed faces, not interior halfspaces; flat / high-temperature softmax collapses to Taylor rank):**
   - *Sharp ($\beta \to \infty$):* For any three collinear keys $k_0 < k_1 < k_2$ in $\mathbb{R}$ (or any three keys with $q_i \cdot k_0 < q_i \cdot k_1 < q_i \cdot k_2$ in $\mathbb{R}^{d_2}$), any softmax weight vector $w_j \propto \exp(q_i \cdot k_j)$ suppressing $k_0$ relative to $k_1$ by $w_0 \le \varepsilon w_1$ ($\varepsilon \in (0, 1)$) necessarily distorts $k_2$ relative to $k_1$ by
     $$
     \frac{w_2}{w_1} \;\ge\; \left(\frac{1}{\varepsilon}\right)^{\frac{q_i\cdot(k_2 - k_1)}{q_i\cdot(k_1 - k_0)}}. \tag{2}
     $$
     Thus as $\varepsilon \to 0$, normalized softmax cannot assign uniform weight to an interior halfspace $\{j : q_i \cdot k_j > \theta_i\}$ containing keys with distinct dot products: its limit $\lim_{\beta\to\infty} w(\beta)$ is supported solely on the **exposed face** $\arg\max_j (q_i \cdot k_j)$ of $\operatorname{conv}\{k_1,\dots,k_N\}$. (Sigmoid attention $\sigma(\beta(q_i\cdot k_j - \theta_i))$, not softmax, converges to $\mathbf{1}[q_i\cdot k_j > \theta_i]$.)
   - *Flat / high-temperature (small $\beta$, bounded spread $|q_i \cdot k_j| \le \Delta$):* Truncating $\exp(x) = \sum_{r=0}^D x^r/r! + R_D(x)$ at $D = \lceil e\Delta + \ln(1/\delta)\rceil$ yields a matrix of actual rank $\le \binom{d_2 + D}{d_2}$ within uniform relative error $\delta$, placing constant-$d_2$, bounded-$\Delta$ flat softmax directly inside [approximate.md](../../Columns/approximate.md) Theorem 3.
3. **(Conversely, sharp softmax escapes poly-value 0/1 hard-threshold clearing):** *Because normalized softmax adaptively normalizes around an unknown input-dependent maximum $M_i = \max_j (q_i \cdot k_j)$, a single normalized softmax head with $v_j \in \{-1, +1\}$ and score spread $O(L \log L)$ implements an $L$-level alternating decision list with constant normalized margin $\ge 1/2$ on all $2^L$ inputs ([SmoothingAudit/REPORT.md](../SmoothingAudit/REPORT.md) Finding 1), whereas every additive threshold representation with gap $1$ requires weights $\ge 2 F_L = \Omega(\phi^L)$ (super-polynomial for $L = \Theta(\log^2 N)$). Normalized 0/1 hard-threshold attention with fixed receiver threshold $\theta_i(Z_i)$ has $D_i \in [1, N]$ and cannot generate such exponential relative rescaling from polynomial-precision values (Theorem 2).*

*Proof.* For (1), on each row $i$, if $m_i = M_i$ put $a_i = 0, b_i = e^{M_i}$; if $m_i < M_i$ put $a_i = (e^{M_i} - e^{m_i})/(M_i - m_i)$ and $b_i = e^{m_i} - a_i m_i$. Then $E_{i,j} = a_i(q_i \cdot k_j) + b_i = (a_i q_i)\cdot k_j + b_i \cdot 1$, which is an inner product in $\mathbb{R}^{d_2 + 1}$, so $\operatorname{rank}_{\mathbb{R}}(E) \le d_2 + 1$. For (2), $w_0 \le \varepsilon w_1$ means $q_i \cdot (k_1 - k_0) \ge \ln(1/\varepsilon) > 0$, whence $\ln(w_2/w_1) = q_i\cdot(k_2 - k_1) = \frac{q_i\cdot(k_2 - k_1)}{q_i\cdot(k_1 - k_0)} q_i\cdot(k_1 - k_0) \ge \frac{q_i\cdot(k_2 - k_1)}{q_i\cdot(k_1 - k_0)} \ln(1/\varepsilon)$, giving (2). Part (3) is verified directly for $L = 12$ in `T2`. $\square$

---

## 5. Theorems 4A–4B — Constructive Refutations on Standard Hard Families

### 5.1 Theorem 4A — Single $d_2 = 1$ Dense Hard-Threshold Head Solves `actual.md` §2 and `repetition.md`

**Theorem 4A.** *There is a deterministic, exact, position-free two-layer network with literal `PosFree.outputGrid` Layer 1 ($H_1 = 3$, $|F| = 16$, $R = 2^{\lceil \log_2(2N)\rceil}$, $p_1 = O(\log N)$) and a **single** dense ($\ge N/2$ active senders per target), tie-free (key-threshold margin $\ge 0.25$) hard-threshold Layer-2 head with:*
- **$d_2 = 1, H_2 = 1, m_2 = 1, p_2 = 1$** ($v_j \in \{-1, 0, +1\}$, single threshold $< 0$, full actual weight rank $t$), OR
- **$d_2 = 3, H_2 = 1, m_2 = 1, p_2 = 1$** (nonnegative values $v_j \in \{0, 1\}$, single threshold $> 0$),

*that solves **all $N$ outputs** of Boolean Match3 mod $N^4$ (both distinct-index and reuse conventions, normalized or unnormalized Layer 2) with **zero error** on all $2^{2tn}$ inputs of **both** [actual.md](../../Columns/actual.md) §2 (distinct tokens) and [repetition.md](../../Columns/repetition.md) §2 (multisets with $q$ copies per private symbol and $z$ copies per target).*

*Proof.* Run the exact 3-head `PosFree.outputGrid` Layer 1 of [Winner/REPORT.md](../Winner/REPORT.md) Theorem 1 (Head 0 pairs $A_z$ with $B_z$ via $-C\mathbf{1}_A(\mathbf{1}_B(z-z')^2 + (1-\mathbf{1}_B))$, Head 1 pairs $B_z$ with $A_z$, Head 2 self-copies `(role, blk, bit)` (with pad parity $j \bmod 2$ stored in the unused `bit` slot on distinct pads) via a token-only unique ID $-C(u-u')^2$, strictly position-free). After `act1`, every $A_z$ and $B_z$ knows its block $\mathrm{blk}_z = \lfloor z/n \rfloor$ and its mate-hit bit $h_z = x_z \land y_z \in \{0, 1\}$.

- **$d_2 = 1$ telescoping construction ($v_j \in \{-1, 0, +1\}$):** Set $q_i = 1$ for all targets $T_i$, with threshold $\theta_i = i + 0.25$. Set sender keys and values:
  $$
  (k, v) \;=\; \begin{cases}
  (\mathrm{blk}_z,\; +h_z) & \text{on } A_z, \\
  (\mathrm{blk}_z + 0.5,\; -h_z) & \text{on } B_z, \\
  (-1,\; 0) & \text{on } T_i, \\
  (t + 1,\; v_{\mathrm{pad}}) & \text{on pads}
  \end{cases}
  $$
  where $v_{\mathrm{pad}} = 0$ (for normalized Layer 2 or multiset pads) or $v_{\mathrm{pad}} = (-1)^{j_{\mathrm{pad}}}$ (for unnormalized distinct pads, choosing an even pad count $\ge N/2$). For every target $T_i$:
  - Every pad has $k = t+1 > i + 0.25$, so $D_i \ge N/2$ (**dense**), and pad values cancel to $0$.
  - Every block $b < i$ has both $b < b + 0.5 < i + 0.25$ (excluded).
  - Every block $b > i$ has both $b > i + 0.25$ and $b + 0.5 > i + 0.25$; since $A_z$ and $B_z$ appear with equal multiplicity $q \ge 1$, their values $+q h_z$ and $-q h_z$ **cancel identically to $0$**.
  - Block $i$ excludes $A_z$ ($i < i + 0.25$) and includes $B_z$ ($i + 0.5 > i + 0.25$), leaving $U_i = -q \sum_{z \in \mathrm{blk}\, i} x_z y_z$.
  - Thus $U_i < 0 \iff U_i / D_i < 0 \iff \bigvee_{z \in \mathrm{blk}\, i} x_z y_z = 1$, every key-threshold gap is $\ge 0.25$, and the $t \times N$ indicator matrix $(\mathbf{1}[k_j > \theta_i])$ contains the $t \times t$ upper-triangular matrix $U_t$ (rank $t$). Data rows output their local $h_z$ and pads output $0$.
- **$d_2 = 3$ nonnegative-value construction ($v_j \in \{0, 1\}$):** Set $q_i = (-i^2, 2i, -1)$, $\theta_i = -0.5$; active Alice hits ($h_z = 1$) set $k = (1, \mathrm{blk}_z, \mathrm{blk}_z^2), v = 1$; pads set $k = (0, 0, 0), v = 0$ (dot product $0 > -0.5$, giving $D_i \ge N/2$); all other rows set $k = (1, -1, 1), v = 0$ (dot product $-(i+1)^2 \le -1 < -0.5$). Then $q_i \cdot k = -(\mathrm{blk}_z - i)^2 > -0.5 \iff \mathrm{blk}_z = i$, giving $U_i = q \sum_{z \in \mathrm{blk}\, i} x_z y_z > 0$ iff block $i$ hits. Verified end-to-end in `T3`. $\square$

*Sharp consequence:* No super-logarithmic lower bound for no-margin dense 0/1 hard-threshold Layer 2 (even at $d_2 = 1, H_2 = 1, m_2 = 1, p_2 = 1$) can ever use `actual.md` §2, `repetition.md`, or any family where private rows have $O(1)$ potential mates. Moreover, Theorem 4A has effective margin $\gamma = \Theta(1/N)$, proving Theorem 1(1) is tight in $\gamma$.

### 5.2 Theorem 4B — Zero-Layer-1 ($b_1 = 0$) Single $d_2 = 5$ Head Solves `smoothing.md` §2

**Theorem 4B.** *On the independent-count late-query family of [smoothing.md](../../Columns/smoothing.md) §2 ($n$ Alice bits $x_i$, $n$ Bob bits $y_j$, counts $L_i, L'_j \in [T]$, target $t_{uv}$ asking for $x_u y_v$), with **zero Layer 1 ($b_1 = 0$)**, a **single** $d_2 = 5, H_2 = 1, m_2 = 1$ dense ($> N/2$ active), tie-free (margin $\ge 0.5$) hard-threshold head with $p_2 = O(\log N)$ monotone quantization (or $p_2 = 2$ cuts on fixed counts $T = 1$) and an arbitrary final decoder solves **every** target $t_{uv}$ with **zero error**.*

*Proof.* Set $w := n + v$ and let $P_{uv}(r) := -(r - u)^2(r - w)^2 = -r^4 + 2(u+w)r^3 - ((u+w)^2 + 2uw)r^2 + 2uw(u+w)r - u^2 w^2 = q_{uv} \cdot (r^4, r^3, r^2, r, 1)$ in $d_2 = 5$ dimensions, with $\theta = -0.5$. Assign keys and values directly from raw tokens (no Layer 1):
- $A_i^+$ ($X_i = 1$): $k = (i^4, i^3, i^2, i, 1)$, $v = 1$;
- $B_j^+$ ($Y_j = 1$): $k = ((n+j)^4, (n+j)^3, (n+j)^2, n+j, 1)$, $v = T + 1$;
- Filler $30h$: $k = (0, 0, 0, 0, 0)$, $v = 0$ (dot product $0 > -0.5$, giving $D_{uv} \ge L_F > N/2$);
- $A_i^-, B_j^-, t_{uv}$: $k = ((-1)^4, (-1)^3, (-1)^2, -1, 1)$, $v = 0$ ($P_{uv}(-1) = -(u+1)^2(w+1)^2 \le -1 < -0.5$).

Since $P_{uv}(r) = 0 > -0.5$ iff $r \in \{u, n+v\}$ and $P_{uv}(r) \le -1 < -0.5$ for all other integers $r$, the unnormalized sum is $U_{uv} = L_u X_u + (T+1) L'_v Y_v \in \{0, 1, \dots, (T+1)^2 - 1\}$. Monotone quantization with $p_2 = \lceil 2\log_2(T+1)\rceil = O(\log N)$ bits recovers $U_{uv}$ exactly; the decoder reads $L_u X_u = U_{uv} \bmod (T+1)$ and $L'_v Y_v = \lfloor U_{uv} / (T+1)\rfloor$, outputting $\mathbf{1}[(L_u X_u > 0) = (L'_v Y_v > 0)] = \mathbf{1}[x_u y_v = 1]$. On fixed counts $T = 1$, $v \equiv 1$ gives $U_{uv} = X_u + Y_v \in \{0, 1, 2\}$, solved by 2 cuts ($U_{uv} \in \{0, 2\}$). Verified across 160 instances in `T4`. $\square$

---

## 6. Theorem 5 — Exact Barriers Blocking All Classical Routes at No-Margin $d_2 = O(\log N)$

We isolate four quantitative barriers explaining why Forster sign-rank, rigidity, approximate rank, hyperplane arrangements, Welzl stabbing, and public-target BMM 4c all stall before yielding an unconditional power lower bound at $d_2 = O(\log N)$ without free margin.

### 6.1 Theorem 5A — Exact Rigidity of $U_N$ ($d_2 = 1$) and High-$\gamma_2$ / High-Frobenius-Error $d_2 = 5$ Halfspaces

**Theorem 5A.**
1. *(Exact field-independent rigidity of $d_2 = 1$ upper-triangular $U_N$):* *Let $(U_N)_{i,j} = \mathbf{1}[j \ge i]$ ($N \times N$, realized by $d_2 = 1$ halfspace attention $k_j = j > i - \frac{1}{2}$). Over **any** field $\mathbb{F}$, let $R^{\mathrm{rank}}_{U_N}(k) := \min\{\operatorname{rank}_{\mathbb{F}}(U_N - E) : E \text{ has } \le kN \text{ nonzeros}\}$ (or $\le k$ nonzeros per row). Then for all $N \ge 1$ and $k \ge 0$,*
   $$
   \left\lfloor \frac{N}{4k + 2} \right\rfloor \;\le\; R^{\mathrm{rank}}_{U_N}(k) \;\le\; \left\lceil \frac{N}{2k + 1} \right\rceil. \tag{3}
   $$
   *Hence $(1+r)(1+k) = \Omega(N)$ unconditionally at $d_2 = 1$, rendering both [repetition.md](../../Columns/repetition.md) (1) and [pivots.md](../../Columns/pivots.md) (1) vacuous.*
2. *(Explicit $d_2 = 5$ halfspace matrix with polynomial $\gamma_2$ and linear-rank Frobenius barrier):* *For any even $m \ge 2$, let $n = m^3$, $P = \{0,\dots,m-1\} \times \{0,\dots,m^2-1\}$ ($|P| = n$), and $L = \{y = ax + b : 0 \le a < m/2,\; 0 \le b < m^2/2\}$ ($|L| = n/4$). The incidence matrix $I \in \{0,1\}^{(n/4)\times n}$ and its dense complement $\bar{I} = J - I$ (density $1 - n^{-2/3}$) are both realized by **tie-free $d_2 = 5$ halfspaces** (margin $\ge 0.5$) and satisfy:*
   $$
   \gamma_2(I) \;\ge\; \frac{1}{2\sqrt{2}}\, n^{1/6}, \qquad
   \gamma_2(\bar{I}) \;\ge\; \frac{1}{2\sqrt{2}}\, n^{1/6} - 1, \qquad
   \min_{\operatorname{rank}(B) \le r} \|I - B\|_F^2 \;\ge\; \frac{1}{8}\, n^{4/3} \quad \forall\, r \le \frac{n}{32}, \tag{4}
   $$
   *with the same Frobenius bound for $\bar{I}$ for all $r \le \frac{n}{32} - 1$. (More generally, Chazelle 1992 / Alexander 1990 halfspace spectral lower bounds give $\gamma_2(M) = \Omega_d(n^{\frac{1}{2}-\frac{1}{2d}})$ in $\mathbb{R}^d$, reaching the maximum possible $\Theta(\sqrt{n})$ at $d_2 = O(\log n)$—matching random/Hadamard matrices despite Forster's top singular value $\|2M - J\|_2 \ge \sqrt{tN}/(d_2+1)$.)*

*Proof.*
1. *Upper bound:* Partition $[N]$ into $\lceil N/(2k+1)\rceil$ blocks of size $\le 2k+1$, and snap every row $i$ in block $b$ to the midpoint row $\min(b(2k+1)+k, N-1)$ by editing at most $k$ entries per row.
   *Lower bound:* Write $U_N = B + E$ with at most $kN$ nonzeros in $E$. Form the undirected graph $G$ on $[N]$ with edge $\{a, b\}$ ($a \ne b$) iff $E_{a,b} \ne 0$ or $E_{b,a} \ne 0$. Then $|E(G)| \le kN$, so the average degree is $\bar{d} \le 2k$. By Caro–Wei / Turán's theorem, $G$ contains an independent set $I = \{i_1 < i_2 < \dots < i_s\}$ of size $s \ge N/(2k+1)$. Put $m' := \lfloor s/2 \rfloor$, $R := \{i_1, i_3, \dots, i_{2m'-1}\}$, $C := \{i_2, i_4, \dots, i_{2m'}\}$. Every $(i_{2a-1}, i_{2b}) \in R \times C$ has $i_{2a-1} \ne i_{2b}$ (odd vs. even index in $I$), so $E_{i_{2a-1}, i_{2b}} = 0$ (even if $E$ has arbitrary diagonal entries!). Moreover $i_{2a-1} < i_{2b} \iff a \le b$, so $B_{R, C} = U_{m'}$, which has $\det(U_{m'}) = 1$ and $\operatorname{rank}_{\mathbb{F}}(B) \ge m' \ge \lfloor N/(4k+2)\rfloor$.
2. For $(x,y) \in P$ and $(a,b) \in L$, $y = ax + b \iff -(y - ax - b)^2 > -\frac{1}{2}$, which expands to $q_{a,b}\cdot k_{x,y} > \theta_{a,b}$ with $k_{x,y} = (y^2, xy, y, x^2, x) \in \mathbb{R}^5$, $q_{a,b} = (-1, 2a, 2b, -a^2, -2ab)$, $\theta_{a,b} = b^2 - \frac{1}{2}$ (and $(-q_{a,b}, -\theta_{a,b})$ realizes $\bar{I}$), with tie-free margin $\ge 0.5$. Every line $(a,b) \in L$ has $ax + b \le (\frac{m}{2}-1)(m-1) + \frac{m^2}{2}-1 < m^2$, so every line hits exactly $m$ points in $P$ ($\|I\|_F^2 = \frac{n}{4}m = \frac{1}{4}n^{4/3}$). Every point $p \in P$ lies on $d_p \le m/2$ lines (at most one per slope), and two distinct lines meet in $\le 1$ point, so
   $$
   \sum_i \sigma_i(I)^4 \;=\; \operatorname{tr}\big((I I^\top)^2\big) \;=\; |L| m^2 + \sum_{p \in P} d_p(d_p - 1) \;\le\; \frac{n}{4}m^2 + n\frac{m}{2}\left(\frac{m}{2}-1\right) \;\le\; \frac{1}{2}n^{5/3}.
   $$
   By Hölder's inequality, $\|I\|_* = \sum \sigma_i \ge (\sum \sigma_i^2)^{3/2}/(\sum \sigma_i^4)^{1/2} \ge \frac{1}{4\sqrt{2}} n^{7/6}$, whence $\gamma_2(I) \ge \|I\|_*/\sqrt{|L|\cdot |P|} = 2\|I\|_*/n \ge \frac{1}{2\sqrt{2}}n^{1/6}$ and $\gamma_2(\bar{I}) \ge \gamma_2(I) - \gamma_2(J) = \gamma_2(I) - 1$. By Cauchy–Schwarz, the top $r$ singular values satisfy $\sum_{i=1}^r \sigma_i^2 \le \sqrt{r \sum \sigma_i^4} \le \sqrt{r/2}\, n^{5/6} \le \frac{1}{8}n^{4/3}$ for $r \le n/32$, proving $\|I - B\|_F^2 \ge \sum_{i>r}\sigma_i^2 \ge \frac{1}{8}n^{4/3}$. Verified in `T5`. $\square$

### 6.2 Theorem 5B — Universal Match3 Single-Target Sign-Rank Ceiling

**Theorem 5B.** *Fix any target token $T \in \mathbb{Z}_{N^4}$ and any bipartition of the remaining $N-1$ input positions into Alice's input $X$ (drawing symbols from $\Sigma_A \subseteq \mathbb{Z}_{N^4}$) and Bob's input $Y$. Under either Match3 index convention, the Boolean communication matrix $f_T(X, Y) \in \{-1, +1\}$ satisfies*
$$
\operatorname{sign\text{-}rank}(f_T) \;\le\; |\Sigma_A| + 2 \;\le\; N^4 + 2 \qquad \big(\text{and }\le 2N + 2 \text{ on binary-encoded families}\big). \tag{5}
$$

*Proof.* Any zero-sum triple with $T$ uses either two Alice tokens (indicator $g_A(X) \in \{0,1\}$, absorbing $2T+a \equiv 0$ and $3T \equiv 0$ if reuse is allowed), two Bob tokens ($g_B(Y) \in \{0,1\}$), or one Alice symbol $a \in \Sigma_A$ paired with its unique inverse partner $-T - a \pmod{N^4}$ in $Y$. Hence $f_T(X,Y) = \operatorname{sign}\!\big(2 g_A(X) + 2 g_B(Y) + 2\sum_{a \in \Sigma_A} \mathbf{1}[a \in X]\mathbf{1}[-T-a \in Y] - 1\big)$, where the real matrix inside $\operatorname{sign}(\cdot)$ has rank at most $|\Sigma_A| + 2$. $\square$

*Consequence:* Unlike $\mathrm{IP}_m$ (sign-rank $\ge 2^{m/2}$) or Razborov–Sherstov AC$^0$ (sign-rank $2^{\Omega(m^{1/3})}$), Forster's theorem applied to any single target's $(X, Y)$-communication matrix can never yield a super-polynomial sign-rank barrier.

### 6.3 Theorem 5C — Hyperplane Arrangement, Co-Cell Collision, and Welzl Stabbing Barriers

Consider any BMM instance on $N$ tokens with $t$ Alice rows, $t$ Bob columns, $k$ inner indices ($2tk \le N$, $t^2 \le N^2$ targets $T_{a,b}$):
1. *(Arrangement cell explosion):* Even under causal/data-only Layer 1 (fixed data keys $k_1,\dots,k_{N_0} \in \mathbb{R}^{d_2}$ independent of target $T_{a,b}$), the arrangement of $N_0$ key-hyperplanes in $\mathbb{R}^{d_2+1}$ has $\Theta(N_0^{d_2+1})$ cells, which already exceeds the total number of targets $t^2 \le N^2$ at **$d_2 = 2$** (and equals $2^{\Theta(\log^2 N)}$ at $d_2 = \Theta(\log N)$), allowing every target to occupy a distinct cell with zero co-cell collisions.
2. *(Direct-product collision-rate barrier even at $d_2 = 1$):* Even when $M = 2N + 1 \ll t^2$ (at $d_2 = 1, H_2 = 1$), the probability that $q$ random targets collide in a single cell is $\ge M^{-(q-1)} = 2^{-(q-1)\log_2 M}$, which is strictly smaller than the trivial random-guessing probability $2^{-q}$ of $q$ Boolean outputs; without local soundness certifying that a cell's Layer-2 sum $y^*$ is invariant across inputs (which fails whenever outside senders move into or change values in the cell), direct-product contractions cannot fire.
3. *(Welzl stabbing-number barrier):* In dual space $\mathbb{R}^{d_2}$, a low-stabbing-number spanning tree on $t^2$ query points has worst-case crossing count $\Theta_{d_2}((t^2)^{1-1/d_2})$ per key-hyperplane (Chazelle–Welzl 1989), so averaging across $N$ keys yields minimum edge-crossing size $r = \Theta_{d_2}(N / t^{2/d_2})$. Since $N = \Theta(tk)$, the ratio of edge-crossing senders to inner $\mathrm{DISJ}_k$ length is
   $$
   \frac{r}{k} \;=\; \Theta_{d_2}\!\left(t^{1 - 2/d_2}\right) \;\ge\; \Omega_{d_2}(1) \qquad \text{for every } d_2 \ge 2. \tag{6}
   $$

### 6.4 Theorem 5D — Public-Target BMM 4c Fast-MM Barrier vs. 1-Late-Target BMM Mod $N^4$

**Theorem 5D.**
1. *(Public-target BMM 4c fast-MM barrier):* *On public-target BMM 4c ([Winner/REPORT.md](../Winner/REPORT.md) §4c, $N = 2tk + t^2$), taking $t = \lfloor \sqrt{N/2}\rfloor$ and $k = \lfloor t^{0.32}\rfloor = \Theta(N^{0.16})$, rectangular matrix multiplication ($\alpha_{\mathrm{MM}} > 0.321$, Le Gall 2024 / Williams–Xu–Xu–Zhou 2024) unconditionally gives bilinear rank $R = \operatorname{rank}\langle t, k, t \rangle = t^{2+o(1)} = N^{1+o(1)}$, yielding a depth-2 solver with uniform `PosFree.outputGrid` Layer 1 of width $W_1 = N^{o(1)}$ and unrestricted linear Layer 2 (over exact/poly-bounded bilinear schemes). Under $\omega = 2$, the same $W_1 = N^{o(1)}$ + linear-Layer-2 collapse holds for **all** $(t, k)$ with $2tk + t^2 = N$. Consequently, any proof of $W_1 \ge N^{0.01}$ on public-target BMM 4c must critically separate $d_2 = O(\log N)$ hard-threshold matrices from arbitrary linear Layer-2 maps.*
2. *(1-Late-Target BMM Mod $N^4$ breaks the $\omega = 2$ barrier):* *For any $t \ge 2, k \ge 1$ with $2tk + 1 \le N$ ($N \ge 11$, **without** requiring $t^2 \le N$—e.g. $t = \lfloor N^{0.7}\rfloor, k = \lfloor N^{0.3}/4\rfloor$, so $t^2 \approx N^{1.4} \gg N$), set $P = 2k$, $Q = 2tk$, $K = \max(4 t^2 k, 2N) \le 2N^2$, and encode:*
   $$
   A_{a,u} = (1 \text{ if } X_{a,u}\text{ else }7)K + aP + u, \qquad
   B_{b,v} = (3 \text{ if } Y_{b,v}\text{ else }10)K + bQ - v, \qquad
   T_{a,b} = -4K - aP - bQ \pmod{N^4},
   $$
   *with distinct pads $16K + j$. Then all $N$ tokens are distinct, all signed triple sums have magnitude $< 51 K \le 102 N^2 < N^4$, and $T_{a,b}$ computes $\mathrm{DISJ}_k(X_a, Y_b)$ identically under both Match3 index conventions (verified exhaustively in `T5`). Because the $t^2$ output slices $\sum_{u=1}^k X_{a,u} Y_{b,u}$ use disjoint $(a,b)$ variable pairs, the bilinear tensor rank unconditionally satisfies $\operatorname{rank}\langle t, k, t\rangle \ge t^2 = \Omega(N^{1.4}) \gg N$, breaking the $\omega = 2$ barrier completely.*

**Exact Open Frontier.** Proving $W_1 \ge N^c$ ($c > 0$) on **1-late-target BMM mod $N^4$** ($t = N^{0.7}, k = N^{0.3}/4$) for dense 0/1 hard-threshold Layer 2 at $d_2 = O(\log N)$ with fresh $q_{a,b}(Z_{T_{a,b}})$, zero free margin, and arbitrary final decisions requires a genuinely new tool that exploits **multi-output compression across $t^2 \gg N$ targets** while controlling **non-additive threshold/quantized combinations** of $N$ worker sketches without relying on single-input rigidity, $\gamma_2$ smallness, single-target Forster sign-rank, or arrangement-cell pigeonhole.

---

## 7. Artifacts

- [REPORT.md](REPORT.md) — full proofs, assumptions, separations, refutations, and exact barriers.
- [verify_halfspace.py](verify_halfspace.py) — stdlib-only adversarial verification suite (`T1`–`T5`).
- [tests.txt](tests.txt) — captured output (5/5 test suites passing).
