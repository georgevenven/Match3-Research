# Track A — Information-Theoretic Analysis of Distinct-Token Bipartite Matrix-DISJ (BMM)

## 0. Executive Verdict

**Setting.** Two-layer position-free attention ([work/PosFree.lean](../../../work/PosFree.lean) `PosFree.outputGrid`, exact normalized softmax followed by monotone $p_i$-bit output quantization per head coordinate, $H_i$ heads, $m_i$ coordinates, arbitrary learned embeddings, arbitrary local `act1`/`act2`/`read`, public coins $\omega$ independent of the input) on the **distinct-token Bipartite Matrix-DISJ (BMM)** family modulo $M = N^4$ with $t^2$ simultaneous public targets $T_{a,b}$ and $t$ competing mates per worker ($2tn + t^2 \le N$, all $N$ rows strictly distinct, reuse = distinct-index).

**Honest Verdict.** **No unconditional positive-power lower bound is achieved for fully unrestricted Layer 2** (or unrestricted unbounded-priority Layer-2 winners with $R_+ = R_- = O(1)$ and $\ge 2$ switches on positives, or $u_1 \land u_2$). Instead, we establish **five sharp, fully rigorous results** that (i) **refute** all entrywise-independent product laws on BMM via an explicit literal `PosFree.outputGrid` $\mathrm{polylog}(N)$ solver and prove why conditioning destroys `sketch.md`, (ii) identify the **unique surviving block-coordinate hard laws** ($\mathcal{D}_{\mathrm{ind}}$ and $\mathcal{D}_{\mathrm{mask}}$) and their exact nontrivial parameter regimes, (iii) prove **two new positive-power two-layer lower bounds** strictly extending existing results (including multi-head non-monotone / mutual-collision-veto Layer-2 decoders with up to $K \le N^2$ heads and fresh target states $Z_{T_{a,b}}$, and dense signed decisions with fresh target self-terms on exact product law $\mathcal{D}_{\mathrm{ind}}$ with zero correlation loss and zero log loss on $b$), and (iv) pin down **three explicit adversarial barriers** isolating the exact missing step.

| Result | Scope, Quantifiers & Exact Statement | Status |
|---|---|---|
| **Lemma 1 & Thm 1A** (§1.1–1.2) | **Exact Distinct-Token BMM Mod $N^4$ ($N \ge 10$, $K = 8t^2 n + 4N$) & Universal Entrywise-Independent Collapse:** For **every** $(t, n)$ with $2tn + t^2 \le N$ and **every** homogeneous entrywise-independent law $X_{a,u} \sim \mathrm{Ber}(p), Y_{b,v} \sim \mathrm{Ber}(q)$ (and every heterogeneous law with $\max_{a,b}\sum_u p_{a,u} q_{b,u} \le 20\ln N$), a **literal 2-layer `PosFree.outputGrid` network** ($H_1, H_2, |F| = O(\log^2 N)$, $p_1, p_2 = O(\log N)$, `PosFree.cost` $= O(\log^5 N)$) solves **all $N$ Match3 outputs simultaneously** with probability $\ge 1 - N^{-10}$. | **REFUTED** (`T1`, `T2a`, `T2b`) |
| **Theorem 1B** (§1.3) | **`sketch.md` Regime & Conditioning Barrier on BMM:** Under any entrywise-independent law with $\lambda_{\min} = \Omega(1)$ (required for $O(b\log N)$ ternary sums), $n = O(\log N)$ collapses to a **1-layer** $2n$-head exact solver ($O(\log^3 N)$ cost), while $n = \omega(\log N)$ forces $\Pr[M_{a,b}=0] \le e^{-\Omega(n)}$ so conditioning on any nontrivial slice destroys `sketch.md`'s polynomial $N^{-A}$ error guarantee (explicit empty-sketch counterexample: error $4^{-n} \to 1$). | **EXACT BARRIER** (`T2c`) |
| **Theorem 2 & Lemmas 2–3** (§2) | **Block-Coordinate Hard Laws ($\mathcal{D}_{\mathrm{ind}}$, $\mathcal{D}_{\mathrm{mask}}$) & Exact Layer-1 Compression:** Exact product law $\mathcal{D}_{\mathrm{ind}}$ ($\alpha = 1$, optimal balanced regime $t \approx n \approx \sqrt{N/3}$, $\lambda = N^{-1/6}$, $k = N^{1/6}$, $p = \sqrt{\ln 2 / k} \approx N^{-1/12}$) and weakly-correlated law $\mathcal{D}_{\mathrm{mask}}$ ($q = k/n \le \lambda^2$, $\lambda = (80\ln(2N))^{-1}$, $\alpha = 1 - 8\lambda$, optimal regime $k = N^{1/4}$, $p \approx N^{-1/8}$): both escape Layer-1 3D global hashing, Layer-2 sparse recovery, and one-time-pad masking below $N^{1/12}$ (resp. $\widetilde{\Omega}(N^{1/8})$), obey exact 2D arrangement compression ($b = O_A(H_1 m_1(p_1 + \log(2N)))$, menu size $1$, error $\le N^{-A}$), and obey the per-target reverse inequality $P_-^{(a,b)}(R) \le 16 P_+^{(a,b)}(R) + e^{-\Omega(\sqrt{k})}$. | **PROVED** (`T3a`–`T3d`) |
| **Theorems 3A & 3B** (§3) | **New Power Lower Bounds — Multi-Head Non-Monotone / Mutual-Collision-Veto Layer 2 ($K \le N^2$ Heads, Fresh Target States $Z_{T_{a,b}}$):** Arbitrary `PosFree.outputGrid` Layer 1 + Layer 2 computing $K \le N^2$ pair-predicate ORs $u_h = \bigvee_r g_r^{(h)}(Z_T, Z_r)$ combined by **any** $Z_T$-dependent Boolean function $D(Z_T, u_1, \dots, u_K)$ vanishing on $|\mathbf{u}| \ge 2$ (covering **$u_1 \oplus u_2$**, **Exactly-1 of $K$ ORs**, NO-veto above OR/XOR, and arbitrary $Z_T$-dependent defaults $D(Z_T, \mathbf{0}) \in \{0,1\}$; strictly beyond `paired_cells.md` `(8)`'s single-sign priority tiers): forces $H_1 m_1(p_1 + \log(2N)) = \Omega(N^{1/8}/\log(2N))$ on distinct-token BMM ($\mathcal{D}_{\mathrm{mask}}$, $k = N^{1/4}$; $\Omega(N^{1/4}/\log(2N))$ for $K=1, k=3$) and $\Omega(\sqrt{N}/\log(2N))$ on private-shift Match3 (plus $\Omega(N/(r\log N))$ for NAND / At-Most-$(r-1)$ of $K$ ORs). | **PROVED** (`T4a`, `T4b`) |
| **Theorem 4** (§4) | **New Power Lower Bound — Distinct-Token BMM Dense Signed Decisions with Fresh Target Self-Term ($\alpha = 1$, Zero Log Loss on $b$):** Arbitrary `PosFree.outputGrid` Layer 1 + Layer 2 $G_{a,b} = h_{a,b}(Z_{T_{a,b}}) + \sum_{r=1}^N f_{a,b,r}(Z_r)$ with $|G_{a,b}| \le C_0$, average $L_2$ worker budget $\frac{1}{t^2}\sum_{a,b,r}\mathbb{E}[f_{a,b,r}^2] \le C_2^2$, average target self-term $\frac{1}{t^2}\sum_{a,b}\mathbb{E}[h_{a,b}^2] \le C_h^2$, and expected margin $\ge 1$ on YES / $\le -1$ on NO on $\mathcal{D}_{\mathrm{ind}}$: forces $H_1 m_1(p_1 + \log(2N)) = \Omega(\min\{N^{1/4}/C_h^2,\; N^{1/8}/(C_2 C_0)\})$ (and $\Omega(\min\{N^{1/4}/C_h^2,\; N^{1/12}/C_2\})$ at $k = N^{1/6}$). Uses distinct tokens, $t^2$ simultaneous public targets, fresh $Z_{T_{a,b}}$, and zero repeated counts. | **PROVED** (`T5`) |
| **Theorem 5** (§5) | **Explicit Adversarial Barriers:** (5A) **Triple-Masked One-Time-Pad Synergy** ($b=1$, exact $I(X_{*,u}; A_{T_{a,b}}) = I(X_{*,u}; A_r) = 0$, yet $A_{T_{a,b}} \oplus A_r = X_{a,u}$ for all $t$ rows simultaneously, plus $b = O(\lambda n)$ 2-level OR solver on $\mathcal{D}_{\mathrm{ind}}$); (5B) **1-Sided Packing Saturation on $\mathcal{D}_{\mathrm{ind}}$** ($a_0 = 1$, $D = \sqrt{n}$, $2t^2 \le N$ workers covering $100\%$ of $S_A \times [t]$); (5C) **Constant-Error OR / $u_1 \land u_2$ Curvature Barrier** ($M_1 = 2$ vs $\{0,4\}$, exact $\Delta_g < 6/g \ll 1/\sqrt{g}$) & persistence of Shifted-Rank Coupling on BMM. | **EXACT BARRIERS** (`T6a`–`T6c`) |

All embeddings, literal 220-digit `Decimal` `PosFree.outputGrid` executions, correlation/TV/rectangle bounds, exhaustive truth-table reductions, exact finite $\lambda$-Hölder enumerations, and adversarial barriers are independently verified in [verify_bmm_info.py](verify_bmm_info.py) (transcript in [tests.txt](tests.txt); 6/6 suites passing).

---

## 1. Distinct-Token BMM Mod $N^4$, Entrywise-Independent Collapse, and Sketch Barrier

### 1.1 Lemma 1 — Exact Distinct-Token BMM Embedding Mod $N^4$

Fix integers $N \ge 10$ and $t, n \ge 1$ with $2tn + t^2 \le N$. Put $P := 2n$, $Q := 2tn$, $K := 8 t^2 n + 4 N$, and $M := N^4$. Given $X \in \{0,1\}^{t \times n}$ and $Y \in \{0,1\}^{t \times n}$, form the $N$ tokens modulo $M$:
$$
A_{a,u} = (1\text{ if }X_{a,u}\text{ else }7)K + aP + u, \qquad
B_{b,v} = (3\text{ if }Y_{b,v}\text{ else }10)K + bQ - v,
$$
$$
T_{a,b} = -4K - aP - bQ, \qquad
\mathrm{Pad}_j = 16K + j \quad (0 \le j < N - 2tn - t^2).
$$

**Lemma 1.** *For every $N \ge 10$, every $t, n \ge 1$ with $2tn + t^2 \le N$, and every $(X, Y) \in \{0,1\}^{t\times n} \times \{0,1\}^{t\times n}$:*
1. *All $N$ tokens are strictly distinct modulo $N^4$, and each token integer mod $N^4$ uniquely determines its role, coordinates, input bit, and fixed row ID $\mathrm{uid} \in \{0, \dots, N-1\}$ (position-free).*
2. *The zero-sum triples modulo $N^4$ (with reuse allowed) are precisely $\{A_{a,u}, B_{b,u}, T_{a,b}\}$ with $X_{a,u} = Y_{b,u} = 1$; every valid triple uses three distinct indices.*
3. *Hence Boolean Match3 (both reuse and distinct-index conventions) outputs $M_{a,b} = \bigvee_{u=0}^{n-1} X_{a,u} Y_{b,u}$ at target $T_{a,b}$, $X_{a,u}\land\bigvee_b Y_{b,u}$ at $A_{a,u}$, $Y_{b,v}\land\bigvee_a X_{a,v}$ at $B_{b,v}$, and $0$ at $\mathrm{Pad}_j$.*

*Proof.* Every lower part has magnitude $< 2t^2 n$ (for $A, B, T$) or $< N$ (for $\mathrm{Pad}$), hence strictly $< K/4$, so any sum of three lower parts has magnitude $< \frac{3}{4}K < K$. Since $t \le \sqrt{N}$ and $tn \le N/2$, $t^2 n \le \frac{1}{2}N^{3/2}$, giving $3(16K + N) \le 192 N^{3/2} + 195 N < N^4$ for all $N \ge 10$ (no wraparound mod $N^4$). Tag-sum vanishing in $\{1, 7, 3, 10, -4, 16\}$ uniquely forces $\{-4, 1, 3\}$. On $\{A_{a,u}, B_{b,v}, T_{a',b'}\}$, the lower-part equation $(a-a')P + (b-b')Q + (u-v) = 0$ satisfies $|(a-a')P + (u-v)| \le 2tn - n - 1 < Q$ and $|u-v| \le n - 1 < P$, forcing $b = b'$, $a = a'$, and $u = v$ (exhaustively verified in `T1`). $\square$

### 1.2 Theorem 1A — Universal Collapse of Entrywise-Independent Product Laws on BMM

**Theorem 1A.** *Let $N \ge 10$ and $t, n \ge 1$ with $2tn + t^2 \le N$. Suppose $X_{a,u} \sim \mathrm{Ber}(p_{a,u})$ and $Y_{b,v} \sim \mathrm{Ber}(q_{b,v})$ are mutually independent across all $(a,u)$ and $(b,v)$, and either (i) the law is homogeneous ($p_{a,u} \equiv p$, $q_{b,v} \equiv q \in [0,1]$ arbitrary) or (ii) $\max_{a,b}\sum_{u=0}^{n-1} p_{a,u} q_{b,u} \le 20\ln N$. Then there exists a deterministic **literal 2-layer `PosFree.outputGrid` network** with $H_1, H_2, |F| = O(\log^2 N)$ and $p_1, p_2 = O(\log N)$ (`PosFree.cost` $= O(\log^5 N)$) that computes **all $N$ Boolean Match3 outputs simultaneously** with probability at least $1 - N^{-10}$.*

*Proof.*
- **Case 1 (Homogeneous $\mu := npq \ge 20\ln N$):** Every target $T_{a,b}$ has $\Pr[M_{a,b} = 0] = (1-pq)^n \le e^{-\mu} \le N^{-20}$, so outputting constant $1$ at all $t^2 \le N$ targets errs with probability $\le N^{-19}$. One quadratic-kernel head at $A_{a,u}$ checks $\sum_b Y_{b,u} \ge 1$ (sentinel $T_{0,0}$ at score $0$, value $0$; active $B_{b,u}$ at score $0$, value $1$), one symmetric head checks $B_{b,v}$, and one self-copy head preserves own role/bit: 1 layer, $H = 3$, $|F| = O(1)$, $p = O(\log N)$.
- **Case 2 ($\max_{a,b}\sum_{u=0}^{n-1} p_{a,u} q_{b,u} \le 20\ln N$, covering all homogeneous $\mu < 20\ln N$):** Put $S_u := \sum_{a=0}^{t-1} p_{a,u}$ and $R_u := \sum_{b=0}^{t-1} q_{b,u}$. Set
  $$
  L_A(u) := \max\!\left(1,\; \left\lfloor \frac{S_u}{\sqrt{80\ln N}} \right\rfloor\right), \qquad
  L_B(u) := \max\!\left(1,\; \left\lfloor \frac{R_u}{\sqrt{80\ln N}} \right\rfloor\right).
  $$
  Splitting coordinates $u \in [n]$ into the four cases of $(L_A(u) = 1 \text{ vs } >1,\, L_B(u) = 1 \text{ vs } >1)$ and using $n \le (N-1)/2$, $\sum_u S_u, \sum_u R_u \le tn \le N/2$, and $\sum_u S_u R_u = \sum_{a,b,u} p_{a,u} q_{b,u} \le 20 t^2 \ln N \le 20 N \ln N$ yields
  $$
  \sum_{u=0}^{n-1} L_A(u) L_B(u) \;\le\; \frac{N}{2} + \frac{N}{2\sqrt{80\ln N}} + \frac{N}{2\sqrt{80\ln N}} + \frac{N}{4} \;<\; 0.83 N \;<\; N \qquad (\forall N \ge 10).
  $$
  Assign each bucket triple $(u, i, j)$ ($0 \le i < L_A(u),\, 0 \le j < L_B(u)$) to a distinct fixed row ID $\mathrm{uid} \in \{0, \dots, N-1\}$ (independent of $X, Y$; decoded from the token mod $N^4$ alone). For each $u$, greedily partition $[t]$ into $L_A(u)$ buckets $h_{1,u} : [t] \to [L_A(u)]$ and $L_B(u)$ buckets $h_{2,u} : [t] \to [L_B(u)]$ so every bucket has expected active weight $\mu_{u,i} \le 2\sqrt{80\ln N} + 1$. Set $K_{\max} := \lceil\max\{2e(2\sqrt{80\ln N}+1),\, 22\ln N\}\rceil = O(\log N)$; by multiplicative Chernoff, every bucket has at most $K_{\max}$ active elements simultaneously with probability $\ge 1 - 2N \cdot 2^{-22\ln N} \ge 1 - 2N^{-14}$.
  
  Choose $R := \lceil 20\ln N\rceil$ independent hash functions $g_r : [t] \to [M_{\mathrm{sub}}]$ with $M_{\mathrm{sub}} := 4 K_{\max}$. Conditioned on bucket loads $\le K_{\max}$, each active element is isolated in at least one repetition except with probability $< 4^{-R} \le N^{-27}$; averaging over $(g_1, \dots, g_R)$ fixes one deterministic family succeeding with probability $\ge 1 - N^{-10}$.
  - **Layer 1 (`PosFree.outputGrid`, $H_1 = 2 R M_{\mathrm{sub}} + 3 = O(\log^2 N)$, $|F| = O(\log^2 N)$, $L = \lceil\log_2(16 N \max(t^2, 4))\rceil$):** Using sentinel $T_{0,0}$ at score $0$ (value $0$) and quadratic kernels $-C((u'-u_w)^2 + (h_{1,u}(a)-i_w)^2 + (g_r(a)-s)^2 + (1-\mathbf{1}_{A,\text{active}}))$ ($C = 40L$), each sub-bucket head reads count mean $\frac{k}{1+k} + O(Ne^{-C})$ (separating $k = 1$ at $1/2$ from $k = 0$ and $k \ge 2$) and ID mean $\frac{a + 1/2}{2} + O(Ne^{-C})$ (recovering $a$ exactly when $k = 1$). Three extra heads perform self-copy and $A/B$ neighbor checks. Then `act1` emits the $\le K_{\max}^2$ encoded pair IDs $a_\alpha t + b_\beta$ (padded by $-1$).
  - **Layer 2 (`PosFree.outputGrid`, $H_2 = K_{\max}^2 + 1 = O(\log^2 N)$, $|F| = O(\log^2 N)$, $p_2 = O(\log N)$):** One head per slot tests $(c_{\alpha,\beta}(w) - (at+b))^2$ against sentinel $T_{0,0}$ (mean $\ge 1/2$ iff matched), plus one self-copy head for $A/B/\mathrm{Pad}$. Total `PosFree.cost` $= |F| \cdot p \cdot |H| \cdot 2 = O(\log^5 N)$ (verified in 220-digit `Decimal` in `T2a`, `T2b`). $\square$

### 1.3 Theorem 1B — Exact `sketch.md` Regime & Conditioning Barrier on BMM

**Theorem 1B.** *On distinct-token BMM under any entrywise-independent product law with minimum bit probability $\lambda_{\min} = \min_{a,u}\min(p_{a,u}, 1-p_{a,u}) = \Omega(1)$ (the regime where [sketch.md](../../Columns/sketch.md) Eq. (1) compresses Layer 1 to $O(b\log N)$ ternary sums):*
1. *If $n = O(\log N)$, a **1-layer** `PosFree.outputGrid` network with $H = 2n = O(\log N)$, $|F| = O(\log N)$, $p = O(\log N)$ solves all $t^2$ targets with **zero error** on all $2^{2tn}$ inputs (head $(A,u)$ reads $X_{a,u}$, head $(B,u)$ reads $Y_{b,u}$, local `act` computes $\bigvee_u X_{a,u} Y_{b,u}$).*
2. *If $n = \omega(\log N)$, every target has $\Pr[M_{a,b}=0] \le (1-\lambda_{\min}^2)^n = e^{-\Omega(n)}$. Conditioning on any event $E$ of probability $e^{-\Omega(n)}$ (e.g. $M_{a,b}=0$, unique hits, or disjoint masks) destroys `sketch.md`'s polynomial $N^{-A}$ guarantee: specifically, for the exact first-layer comparison $\sum_{u=0}^{n-1}(X_{0,u} + Y_{0,u}) \ge 1/2$ under i.i.d. $\mathrm{Ber}(1/2)$, the empty ($d=0$) sketch outputting constant $1$ has unconditional error $4^{-n} \ll N^{-A}$, yet conditional error **$1$** given $E = \{X_0 = Y_0 = \mathbf{0}\}$ (verified in `T2c`).*
3. *Conversely, if $\lambda_{\min} = O(1/\sqrt{n})$, `sketch.md` Eq. (1) inflates by $\lambda_{\min}^{-1} = \Omega(\sqrt{n})$ **and** Theorem 1A already solves the law in $O(\log^5 N)$ cost.*

---

## 2. Correct Hard Laws on BMM ($\mathcal{D}_{\mathrm{ind}}$ and $\mathcal{D}_{\mathrm{mask}}$) & Exact Layer-1 Compression

To defeat Theorem 1A (2D per-coordinate worker hashing), 1-layer small-$n$ lookup, and Layer-2 direct sparse recovery simultaneously, active coordinates must be **coupled across the $t$ entries at each coordinate $u \in [n]$** via random coordinate masks $(M_A(u), M_B(u))$ while keeping the $n$ coordinates i.i.d.

### 2.1 Definition of $\mathcal{D}_{\mathrm{ind}}$ and $\mathcal{D}_{\mathrm{mask}}$

Fix $t, n \ge 1$ with $2tn + t^2 \le N$, coordinate density $\lambda \in (0, 1/10]$, overlap rate $q \in (0, \lambda^2]$, $k := nq \ge 4\ln 2$, and entry rate $p := \sqrt{\ln 2 / k} \le 1/2$. Independently across coordinates $u \in \{0, \dots, n-1\}$:
1. Draw coordinate masks $(M_A(u), M_B(u)) \in \{0,1\}^2$ with
   $$
   \Pr(1,1) = q, \qquad \Pr(1,0) = \lambda - q, \qquad \Pr(0,1) = \lambda - q, \qquad \Pr(0,0) = 1 - 2\lambda + q.
   $$
   (Marginals are $M_A(u) \sim \mathrm{Ber}(\lambda)$ and $M_B(u) \sim \mathrm{Ber}(\lambda)$ with **zero** conditioning cost on $U := \{u : M_A(u) = M_B(u) = 1\}$.)
2. Whenever $M_A(u) = 1$, draw entry masks $m_A(a,u) \sim \mathrm{Ber}(2p)$ i.i.d. for $a \in [t]$ and active bits $X_{a,u} \sim \mathrm{Ber}(1/2)$ i.i.d. on $S_A := \{(a,u) : M_A(u) m_A(a,u) = 1\}$ (set $X_{a,u} = 0$ otherwise). Draw $(m_B, Y)$ identically and independently on Bob's side given $M_B$.

Write $\sigma_{a,u} := (2X_{a,u}-1) M_A(u) m_A(a,u)$ and $\tau_{b,u} := (2Y_{b,u}-1) M_B(u) m_B(b,u)$. For each target $(a,b) \in [t]^2$, let $I_{a,b,u} := \mathbf{1}[M_A(u)m_A(a,u)M_B(u)m_B(b,u)=1 \land \forall v \ne u,\, M_A(v)m_A(a,v)M_B(v)m_B(b,v)=0]$, and $\mathcal{U}_{a,b} := \{\sum_u I_{a,b,u} = 1\}$. Notice $\Pr[\mathcal{U}_{a,b}] = \mathbb{E}[|U|(4p^2)(1-4p^2)^{|U|-1}] \to \frac{\ln 2}{4} \approx 0.1733$ (`T3c`), and conditioned on $(M_A, m_A, M_B, m_B)$ and $I_{a,b,u} = 1$, $M_{a,b} = X_{a,u} Y_{b,u}$ deterministically.

- **Exact Independent Product Law $\mathcal{D}_{\mathrm{ind}}(t, n, \lambda, p)$:** set $q = \lambda^2$, so $(M_A, m_A, X)$ and $(M_B, m_B, Y)$ are **100% statistically independent** ($\alpha = 1$). Optimal balanced nontrivial regime:
  $$
  t = n = \lfloor\sqrt{N/3}\rfloor, \qquad \lambda = N^{-1/6}, \qquad k = n\lambda^2 = \Theta(N^{1/6}), \qquad p = \sqrt{\ln 2/k} = \Theta(N^{-1/12}).
  $$
- **Weakly-Correlated Disjoint-Background Law $\mathcal{D}_{\mathrm{mask}}(t, n, k, \lambda, p)$:** set $\lambda = (80\ln(2N))^{-1}$, $\alpha = 1 - 8\lambda$, and $k \le \lambda^2 n$. Optimal balanced nontrivial regime (for large $N$):
  $$
  t = n = \lfloor\sqrt{N/3}\rfloor, \qquad k = \lfloor N^{1/4}\rfloor, \qquad q = k/n \ll \lambda^2, \qquad p = \sqrt{\ln 2/k} = \Theta(N^{-1/8}).
  $$

**Upper-Bound Phase Diagram (Why These Regimes Are Tightly Balanced):**
- *Layer-1 global 3D hashing* across $(u, a, b)$ into $(H_u, H_a, H_b)$ buckets needs bucket load $\frac{t\sqrt{n}}{\min(H_u, n\lambda) H_a} \le b_1$ (on $\mathcal{D}_{\mathrm{ind}}$) or $\frac{n\lambda t p}{\min(H_u, n\lambda) H_a} \le b_1$ (on $\mathcal{D}_{\mathrm{mask}}$), forcing $N \ge H_u H_a H_b \ge \frac{\lambda}{q} \frac{t^2}{b_1^2}$, i.e. $b_1 \ge \Omega(\sqrt{t/(n\lambda)}) = \Omega(N^{1/12})$ on $\mathcal{D}_{\mathrm{ind}}$ and $b_1 \ge \widetilde{\Omega}(\sqrt{t/k}) = \widetilde{\Omega}(N^{1/8})$ on $\mathcal{D}_{\mathrm{mask}}$.
- *Layer-2 direct sparse recovery* at target $T_{a,b}$ (after workers flag $u \in U$ via $|S_u|>0 \land |R_u|>0$) still faces $\mathrm{DISJ}_k$ at sparsity $kp = \sqrt{k\ln 2}$, forcing $b_2 \ge \Omega(\sqrt{k})$ ($N^{1/12}$ on $\mathcal{D}_{\mathrm{ind}}$, $N^{1/8}$ on $\mathcal{D}_{\mathrm{mask}}$).
- *One-time-pad masking* (§5.1) requires $b_1 \ge \Omega(\lambda n)$ ($N^{1/3}$ on $\mathcal{D}_{\mathrm{ind}}$, $\widetilde{\Omega}(N^{1/2})$ on $\mathcal{D}_{\mathrm{mask}}$).

### 2.2 Theorem 2 & Lemmas 2–3 — Correlation, Compression, TV Closeness, and Per-Target Reverse Inequality

**Lemma 2 (Exact Correlation Inequality & Simultaneous 2D Compression).**
1. *For any $0 \le q \le \lambda^2$ and $\lambda \le 1/10$, putting $\alpha = 1$ if $q = \lambda^2$ ($\mathcal{D}_{\mathrm{ind}}$) and $\alpha = 1 - 8\lambda$ otherwise ($\mathcal{D}_{\mathrm{mask}}$), every Alice event $E$ of $(M_A, m_A, X)$ and Bob event $F$ of $(M_B, m_B, Y)$ satisfy $P(E, F) \le (P(E)P(F))^\alpha$.*
2. *For any `PosFree.outputGrid` Layer 1 ($H_1$ heads, $m_1$ coordinates, monotone $p_1$-bit rounding, arbitrary learned embeddings and `act1`, fixed public coins $\omega$) and any constant $A \ge 20$, there exist deterministic encoders $A_r(X), B_r(Y) \in \{0,1\}^b$ for all $N$ rows (both workers and fresh targets $T_{a,b}$, absorbing each data worker's own bit) with $b = O_A(H_1 m_1(p_1 + \log(2N)))$ such that $(A_r(X), B_r(Y))$ determines $Z_r$ simultaneously for all $r \in [N]$ except with probability at most $N^{-A}$.*

*Proof.* (1) At one coordinate $u$, for $f, g \ge 0$ with $\mathbb{E}[f] = \mathbb{E}[g] = 1$ and $x = \lambda(f(1)-1), y = \lambda(g(1)-1)$, direct expansion gives
$$
\mathbb{E}[fg] \;=\; 1 + \frac{\operatorname{Cov}(M_A(u), M_B(u))}{\lambda^2(1-\lambda)^2} xy \;=\; 1 - \frac{\lambda^2 - q}{\lambda^2}\cdot\frac{xy}{(1-\lambda)^2}.
$$
Since $0 \le (\lambda^2 - q)/\lambda^2 \le 1$, the covariance is strictly weaker than at $q = 0$, so [paired_cells.md](../../paired_cells.md) `(4)` applies verbatim (`T3a`). (2) Because all $t^2$ targets are public (menu size $1$) and $|\operatorname{supp}(Y)| \le 2^{tn} \le 2^N$, the sample-and-triangulate 2D arrangement compression of `paired_cells.md` lines 113–143 (choosing $\xi = (2^{p_1}\cdot 10N)^{-C_A}$) gives simultaneous error $\le O(N H_1 m_1 \cdot R^{1-\alpha} \xi^\alpha) \le N^{-A}$ (with no $R^{1-\alpha}$ loss at all on $\mathcal{D}_{\mathrm{ind}}$ where $\alpha = 1$). $\square$

**Lemma 3 (Per-Target TV Closeness and Reverse Inequality).** *Fix $(a,b) \in [t]^2$ and let $P_{dc}^{(a,b)}$ ($d, c \in \{0,1\}$) be $\mathcal{D}_{\mathrm{ind}}$ or $\mathcal{D}_{\mathrm{mask}}$ conditioned on $\mathcal{U}_{a,b}$ and $(X_{a,u^*}, Y_{b,u^*}) = (d, c)$, with $P_+^{(a,b)} := P_{11}^{(a,b)}$ and $P_-^{(a,b)} := \frac{1}{2}(P_{10}^{(a,b)} + P_{01}^{(a,b)})$. Assume $k \ge 324\ln 2$ (so $\mu_p := \frac{2p}{1+2p} \le 1/10$).*
1. *(Observable TV closeness):* $\mathrm{TV}\big((X,Y)|_{P_{10}^{(a,b)}},\, (X,Y)|_{P_{00}^{(a,b)}}\big) \le 4(\ln 2)^{-1/4} k^{-1/4} + e^{-\Omega(k)}$, *and identically for $P_{01}^{(a,b)}$.*
2. *(Per-target reverse inequality):* *For every rectangle $R = R_A(X) \times R_B(Y)$ on $(X, Y)$,*
   $$
   P_-^{(a,b)}(R) \;\le\; 16\, P_+^{(a,b)}(R) + \frac{2}{\mu_p} e^{-\mu_p k / 256} + e^{-\Omega(k)} \;=\; 16\, P_+^{(a,b)}(R) + e^{-\Omega(\sqrt{k})}.
   $$

*Proof.* Condition on $(M_A, M_B, X_{-a}, Y_{-b}, X_{a,[n]\setminus U}, Y_{b,[n]\setminus U})$. By Chernoff, $m := |U| \in [k/2, 2k]$ except with probability $e^{-\Omega(k)}$. On $U$, conditioned on $\mathcal{U}_{a,b}$, the remaining $m-1$ coordinates have i.i.d. disjoint mask probabilities $\mu_p$ (Alice-only), $\mu_p$ (Bob-only), $1 - 2\mu_p$ (neither), with fair bits on allowed slots, and observable probabilities $\pi_{10} = \pi_{01} = p/(1+2p)$, $\pi_{00} = 1/(1+2p)$—independent of all fixed outside coordinates.
(1) Relative to $\Pi^{\otimes m}$, $P_{dc}^{(a,b)}$ has density $N_{dc}/(m\pi_{dc})$, whose $L_1$ deviation from $1$ is $\le (m\pi_{dc})^{-1/2}$ by binomial variance (`T3b`); since $m\pi_{10} \ge \frac{1}{4}\sqrt{k\ln 2}$, triangle inequality gives (1).
(2) Holding all outside coordinates fixed keeps $R$ a product rectangle on $(X_a|_U, Y_b|_U)$, so `paired_cells.md` Lemma `(11)` applies pointwise (since $\mu_p \le 1/10$), and averaging over the fixed outside coordinates proves (2) (`T3d`). $\square$

---

## 3. Theorems 3A & 3B — Multi-Head Non-Monotone / Mutual-Collision-Veto Layer 2

We now consider a genuinely multi-head, non-monotone Layer-2 aggregation strictly beyond `paired_cells.md` `(8)`'s fixed single-sign priority tiers: at each target $T$ (with completely fresh Layer-1 state $Z_T$), Layer 2 evaluates $K \le N^2$ arbitrary pair-predicate unions
$$
u_h \;=\; \bigvee_{r=1}^N g_{T,r}^{(h)}(\omega, Z_T, Z_r) \in \{0, 1\} \qquad (h = 1, \dots, K),
$$
and outputs an **arbitrary $Z_T$-dependent Boolean function** $D_T(\omega, Z_T, u_1, \dots, u_K) \in \{0,1\}$ satisfying the **mutual-collision-veto** condition $D_T(\omega, Z_T, \mathbf{u}) = 0$ whenever $|\mathbf{u}| := \sum_{h=1}^K u_h \ge 2$. This covers:
- **$u_1 \oplus u_2$ (XOR of two ORs)** (symmetric, non-monotone, non-tier),
- **Exactly-1 of $K$ ORs** ($\mathbf{1}[\sum_{h=1}^K u_h = 1]$ for any $K \le N^2$),
- **NO-veto heads above OR/XOR/Exactly-1**, with **arbitrary $Z_T$-dependent default** $D_T(\omega, Z_T, \mathbf{0}) \in \{0, 1\}$.

### 3.1 Theorem 3A — Distinct-Token BMM Power Lower Bound ($\mathcal{D}_{\mathrm{mask}}$, Fresh $Z_{T_{a,b}}$, Menu Size $1$)

**Theorem 3A.** *Suppose an unrestricted `PosFree.outputGrid` Layer 1 + $K$-head mutual-collision-veto Layer 2 ($K \le N^2$) solves distinct-token BMM mod $N^4$ ($t = n = \lfloor\sqrt{N/3}\rfloor$, $\mathcal{D}_{\mathrm{mask}}$ with $k = \lfloor N^{1/4}\rfloor$, $\lambda = (80\ln(2N))^{-1}$) either deterministically on all inputs or with average per-target error $\le N^{-20}$ over $\mathcal{D}_{\mathrm{mask}}$ and public coins $\omega$. Then for all sufficiently large $N$,*
$$
H_1 m_1 \big(p_1 + \log(2N)\big) \;=\; \Omega\!\left(\frac{N^{1/8}}{\log(2N)}\right). \tag{1}
$$
*(For $K = 1$ plain OR on BMM with any $3 \le k \le \lambda^2 n$, the packing step directly gives $\Omega(\sqrt{t/k}/\log(2N))$, reaching $\Omega(N^{1/4}/\log(2N))$ at $k = 3$.)*

*Proof.* Fix one tape $\omega^*$ with average per-target error $\le 2N^{-20}$, so at least half of all targets $(a,b) \in [t]^2$ (call them *good*) have error $\le 4N^{-20}$. Compress Layer 1 via Lemma 2 with $A = 30$ to $b$-bit cells ($b = O(H_1 m_1(p_1 + \log(2N)))$). Assume $b \le c_0 N^{1/8}/\ln(2N)$ for small constant $c_0$ (else (1) holds).

**Step 1 (2-block reverse elimination of $|\mathbf{u}| \ge 2$).** Partition $[N]$ into $g$ blocks of size $s = \lfloor \sqrt{k}/(2500 b)\rfloor \ge 1$ ($g \le N$). For every good target $(a,b)$ and pair $1 \le h < h' \le K$, $(Z_{T_{a,b}}, Z_{G_c}, Z_{G_d})$ carries at most $(1 + 2s)b \le 3sb$ bits per side ($\le 2^{6sb}$ disjoint rectangles). Since $D_{a,b}(\cdot, \mathbf{u}) = 0$ on $|\mathbf{u}| \ge 2$, $P_+^{(a,b)}(u_h \land u_{h'} = 1) = O(N^{-20})$. Applying Lemma 3(2) to each of the $g^2$ block pairs and summing over $\binom{K}{2} \le N^4$ head pairs gives
$$
P_-^{(a,b)}(|\mathbf{u}| \ge 2) \;\le\; \binom{K}{2} \cdot 16 g^2 \cdot O(N^{-20}) + N^6 \cdot \frac{2}{\mu_p} e^{6sb\ln 2 - \mu_p k / 256} + N^4 e^{-\Omega(k)} \;=\; O(N^{-14}) \qquad (\text{verified in T4b}).
$$

**Step 2 (Exact reduction to a single sound pair-predicate OR).** Put $E_c := \{D_{a,b}(Z_{T_{a,b}}, \mathbf{0}) = c\}$ ($c \in \{0,1\}$) and define the single pair-predicate unions
$$
V_{\mathrm{pos}} := \bigvee_{r=1}^N \left(\bigvee_{h=1}^K g_{a,b,r}^{(h)} \land \{D_{a,b}(Z_{T_{a,b}}, e_h) = 1\}\right), \qquad
V_{\mathrm{neg}} := \bigvee_{r=1}^N \left(\bigvee_{h=1}^K g_{a,b,r}^{(h)} \land \{D_{a,b}(Z_{T_{a,b}}, e_h) = 0\}\right).
$$
On the event $|\mathbf{u}| \le 1$, correctness implies all four implications (exhaustively verified over all $2^{K+1}$ truth tables for $K \in \{2,3,4\}$ in `T4a`): (i) $P_+^{(a,b)}(V_{\mathrm{neg}}) = O(N^{-20})$; (ii) $P_-^{(a,b)}(V_{\mathrm{pos}}) = O(N^{-14})$; (iii) $P_-^{(a,b)}(E_1) \le P_-^{(a,b)}(V_{\mathrm{neg}}) + O(N^{-14})$; (iv) $P_+^{(a,b)}(E_0) \le P_+^{(a,b)}(V_{\mathrm{pos}}) + O(N^{-20})$. Applying 1-block Lemma 3(2) to $V_{\mathrm{neg}}$ yields $P_-^{(a,b)}(E_1) = O(N^{-14})$, so $P_-^{(a,b)}(E_0) \ge 1 - O(N^{-14})$. Applying Lemma 3(2) directly to the $b$-bit event $E_0$ gives $P_+^{(a,b)}(E_0) \ge 1/17$, hence $P_+^{(a,b)}(V_{\mathrm{pos}}) \ge 1/18$ while $P_-^{(a,b)}(V_{\mathrm{pos}}) = O(N^{-14})$ on every good target $(a,b)$.

**Step 3 (BMM $\mathcal{D}_{\mathrm{mask}}$ marking and packing across all $t^2$ targets).** Set $\gamma := N^{-5}$ and $a_0 := 8(b + \lceil\log_2(10N)\rceil)$. On Alice's marginal $P_*$, mark $(a,u) \in S_A$ at $(T_{a,b}, r)$ if $\Pr_*[X_{a,u}=1 \mid M_A, m_A, A_{T_{a,b}}, A_r] \ge 1 - \gamma$, and symmetrically on Bob's marginal. Conditioning on $(M_A, m_A, M_B, m_B)$ and Bob's string $Y$ at $I_{a,b,u} = 1, Y_{b,u} = 1$, the fiber likelihood ratio summed over $r \in [N]$ bounds the missing-mark probability on $P_+^{(a,b)}$ by $\frac{2N}{\gamma} P_-^{(a,b)}(V_{\mathrm{pos}}) = O(N^{-8})$. On $P_*$, wrong marks have probability $\le N^3\gamma = N^{-2}$ and capacity failure (some $s$-set of the $\le 2N$ cells marking $> a_0 s$ distinct active pairs in $S_A$) has probability $\le \sum_{s\ge 1} (2N)^s 2^{sb} 2^{-a_0 s} = O(N^{-2})$.

On the capacity-good event, set degree threshold $D := \sqrt{t^3/N} \in [1, t]$:
- *Infrequent workers* ($\deg_{G^A_{a,u}}(r) < D$): keeping one edge per $((a,u), b)$ ($l_{a,u} \le t$) and sampling targets with $\rho_T = 1/D$ and workers with $\rho_W = D/t$ gives $\Pr[U_{a,u}>0] \ge l_{a,u}/(4t)$ and $\sum_{(a,u)\in S_A} l_{a,u} \le 4 a_0(t^3/D + ND) = O(a_0 t^2 \sqrt{n})$.
- *Popular workers* ($\deg_{G^A_{a,u}}(r) \ge D$): sampling targets with $\rho_T = 1/D$ gives $|\bigcup_{r\in Z} I_r| \le 2a_0(|Z| + 2t^2/D)$; greedily picking workers adding $> 4a_0$ pairs yields union $U_A \subseteq S_A$ of size $|U_A| \le 8 a_0 t^2/D$ and residuals $|I_r \setminus U_A| \le 4a_0$.
- *Marginal transfer (exact, zero correlation loss):* Dropping the $v \ne u$ disjointness inside $I_{a,b,u}$ in the numerator gives, for every event $E_A$ of $(M_A, m_A, X)$,
  $$
  \Pr\big[E_A \land I_{a,b,u}=1 \land X_{a,u}=Y_{b,u}=1\big]
  \;\le\; \frac{qp}{\lambda}\,\Pr_*\big[E_A \land (a,u)\in S_A \land X_{a,u}=1\big].
  $$
  Dividing by $\Pr[\mathcal{U}_{a,b} \land X_{a,u^*}=Y_{b,u^*}=1] \ge 1/40$, summing over $u \in [n]$, and averaging over $(a,b) \in [t]^2$ (prefactor $\frac{40 qp}{\lambda t^2} = \frac{40\sqrt{k\ln 2}}{\lambda n t^2}$) yields $\mathrm{Infreq} + \mathrm{Pop}_U = O\!\left(\frac{a_0\sqrt{k}}{\lambda\sqrt{n}}\right)$ and capacity-failure contribution $O(N^{-1.5})$.
- *Simultaneous residual popularity:* Dropping $I_{a,b,u}$ to $\{M_A(u)=M_B(u)=1, m_A=m_B=1, X_{a,u}=Y_{b,u}=1\}$ leaves $[n]\setminus\{u\}$ unconditioned, so Lemma 2(1) applies with $p_{r,a,u} := \Pr_*[(a,u) \in I_r \setminus U_A \mid M_A(u)=1]$ ($P_{r,u} := \sum_a p_{r,a,u} \le 4a_0$, $\sum_u P_{r,u} \le 4a_0/\lambda$):
  $$
  \mathrm{Simul} \;\le\; \frac{40\cdot 4^\alpha q}{t^2}\sum_{r=1}^N\sum_{u=0}^{n-1}\Big(\sum_a p_{r,a,u}^\alpha\Big)\Big(\sum_b q_{r,b,u}^\alpha\Big)
  \;\le\; O\!\left(\frac{k N}{\lambda n t^2}\cdot N^{24\lambda} a_0^2\right)
  \;=\; O\!\left(\frac{a_0^2 k}{\lambda t}\right).
  $$
Since good targets have density $\ge 1/2$ and $P_+^{(a,b)}(V_{\mathrm{pos}}) \ge 1/18$, we obtain
$$
\frac{1}{36} \;\le\; O\!\left(\frac{a_0\sqrt{k}}{\lambda\sqrt{n}} + \frac{a_0^2 k}{\lambda t} + N^{-1.5}\right)
\;\implies\; a_0 \;=\; \Omega\!\left(\frac{\lambda\sqrt{n}}{\sqrt{k}}\right) \;=\; \Omega\!\left(\frac{N^{1/8}}{\log(2N)}\right),
$$
proving (1) (`T4b`). $\square$

### 3.2 Theorem 3B — Full $\widetilde{\Omega}(\sqrt{N})$ Multi-Head Bound on Private-Shift Match3

**Theorem 3B.** *On [paired_cells.md](../../paired_cells.md)'s private-shift Match3 family mod $N^4$, under the exact same $K$-head mutual-collision-veto Layer-2 model ($K \le N^2$, arbitrary $Z_t$-dependent $D_t(Z_t, \mathbf{u})$ vanishing on $|\mathbf{u}| \ge 2$, deterministic exact or error $\le N^{-18}$ per input):*
$$
H_1 m_1 \big(p_1 + \log(2N)\big) \;=\; \Omega\!\left(\frac{\sqrt{N}}{\log(2N)}\right). \tag{2}
$$
*Moreover, for **NAND of $r$ ORs** or **At-Most-$(r-1)$ of $K$ ORs** ($r \ge 1$ fixed, deterministic exact with $A = 30+2r$ or error $\le N^{-3r-10}$), $r$-block Lemma `(11)` yields $H_1 m_1(p_1 + \log(2N)) = \Omega(N/(r\log N))$.*

*Proof.* Identical to Steps 1–2 of Theorem 3A using `paired_cells.md` Lemma `(11)` with $g = O(b/\lambda)$ blocks of size $\lfloor c'\lambda n/b\rfloor$ (giving $P_-(|\mathbf{u}| \ge 2) \le O(K^2 g^2 N^{-18}) = O(N^{-12})$, $P_-(E_1) = O(N^{-12})$, $P_{11}(V_{\mathrm{pos}}) \ge 1/25$, $P_{01}(V_{\mathrm{pos}}) + P_{10}(V_{\mathrm{pos}}) = O(N^{-12})$), followed directly by `paired_cells.md`'s $\Omega(\sqrt{N}/\log(2N))$ packing bound on $V_{\mathrm{pos}}$. For At-Most-$(r-1)$, $P_+(|\mathbf{u}| \ge r) = O(N^{-3r-10})$ while $P_-(|\mathbf{u}| \ge r) \ge 1 - O(N^{-3r-10})$, contradicting $r$-block Lemma `(11)` unless $r b = \Omega(\lambda n)$. $\square$

---

## 4. Theorem 4 — Distinct-Token BMM Dense Signed Decisions with Fresh Target Self-Term ($\alpha = 1$, Zero Log Loss)

Unlike [smoothing.md](../../Columns/smoothing.md) (which requires repeated token counts and forbids fresh target states) and `paired_cells.md` (which uses a private shift with correlation loss $\alpha = 1 - 8\lambda$), Theorem 4 works on **distinct-token BMM** with **$t^2$ simultaneous public targets**, **completely fresh target states $Z_{T_{a,b}}$**, **exact independence $\alpha = 1$**, and **zero logarithmic loss on $b$**.

**Theorem 4.** *Consider distinct-token BMM mod $N^4$ ($t = n = \lfloor\sqrt{N/3}\rfloor$) under the exact independent product law $\mathcal{D}_{\mathrm{ind}}(t, n, \lambda, p)$ with $k = n\lambda^2$ and $p = \sqrt{\ln 2 / k}$. Suppose Layer 1 is an unrestricted `PosFree.outputGrid` layer ($H_1, m_1, p_1$, arbitrary embeddings, `act1`, public coins $\omega$), and Layer 2 computes at each target $T_{a,b}$ the dense signed score*
$$
G_{a,b} \;=\; h_{a,b}(\omega, Z_{T_{a,b}}) \;+\; \sum_{r=1}^N f_{a,b,r}(\omega, Z_r),
$$
*obeying $|G_{a,b}| \le C_0$, average target self-term energy $\frac{1}{t^2}\sum_{a,b}\mathbb{E}[h_{a,b}^2] \le C_h^2$, average worker $L_2$ energy $\frac{1}{t^2}\sum_{a,b}\sum_{r=1}^N \mathbb{E}[f_{a,b,r}^2] \le C_2^2$ (with $C_0, C_h, C_2 \le N^2$), and average expected margin $\frac{1}{t^2}\sum_{a,b}\mathbb{E}_{P_{11}^{(a,b)}}[G_{a,b}] \ge 1$, $\frac{1}{t^2}\sum_{a,b}\mathbb{E}_{P_{dc}^{(a,b)}}[G_{a,b}] \le -1$ for $(d,c) \in \{(1,0),(0,1),(0,0)\}$. Then for all sufficiently large $N$:*
1. *(Fixed-$C_0$ scaling, $k = \lceil\max\{324\ln 2,\, (30 C_0)^4\}\rceil$, $C_0 \le c N^{1/8}$):*
   $$
   H_1 m_1 \big(p_1 + \log(2N)\big) \;=\; \Omega\!\left(\min\!\left\{\frac{N^{1/4}}{C_h^2},\; \frac{N^{1/8}}{C_2 C_0}\right\}\right). \tag{3}
   $$
2. *(Balanced hard regime $k = \lfloor N^{1/6}\rfloor$, $\lambda = \Theta(N^{-1/6})$, $C_0 \le c N^{1/24}$):*
   $$
   H_1 m_1 \big(p_1 + \log(2N)\big) \;=\; \Omega\!\left(\min\!\left\{\frac{N^{1/4}}{C_h^2},\; \frac{N^{1/12}}{C_2}\right\}\right). \tag{4}
   $$

*Proof.* Fix $\omega$ (averaging over $\omega$ at the end) and compress Layer 1 via Lemma 2(2) on $\mathcal{D}_{\mathrm{ind}}$ ($\alpha = 1$, $A = 20$) to $b$-bit cells $(A_r(X), B_r(Y))$, clipping $h_{a,b}$ to $[-C_h, C_h]$ and each $f_{a,b,r}$ to $[-C_2, C_2]$ on simulation failures (perturbing expectations by $\le N^{-20}(C_0 + C_h + N C_2) = o(1)$ and second moments by $o(1)$).

**Lower bound on the 4-point contrast.** By Lemma 3(1) and $k \ge (30 C_0)^4$, $|\mathbb{E}_{P_{00}^{(a,b)}}[G_{a,b}] - \mathbb{E}_{P_{10}^{(a,b)}}[G_{a,b}]| \le 2 C_0 \cdot \mathrm{TV}(P_{10}^{(a,b)}, P_{00}^{(a,b)}) \le 1/3$, so the average 4-point contrast across all $t^2$ targets satisfies
$$
\frac{1}{t^2}\sum_{a,b=0}^{t-1} \sum_{u=0}^{n-1} \mathbb{E}\big[I_{a,b,u}\, G_{a,b}\, \sigma_{a,u}\tau_{b,u}\big]
\;=\; \frac{1}{4 t^2}\sum_{a,b} \Pr[\mathcal{U}_{a,b}]\big(\mathbb{E}_{P_{11}}[G_{a,b}] - \mathbb{E}_{P_{10}}[G_{a,b}] - \mathbb{E}_{P_{01}}[G_{a,b}] + \mathbb{E}_{P_{00}}[G_{a,b}]\big)
\;\ge\; \frac{1}{18}.
$$

**Upper bound via $\lambda$-Hölder factorization (no blocking needed!).** Because $(M_A, m_A, X)$ and $(M_B, m_B, Y)$ are 100% independent, conditioning on $(M_A, m_A, M_B, m_B)$ and the respective cells factors $\mathbb{E}[\sigma_{a,u}\tau_{b,u} \mid \cdot]$ into separate Alice and Bob posterior means:
- *Fresh target self-term $h_{a,b}(Z_{T_{a,b}})$:* Put $\alpha^{(T)}_{a,b,u} := \mathbb{E}[\sigma_{a,u} \mid M_A, m_A, A_{T_{a,b}}]$ and $\beta^{(T)}_{a,b,u} := \mathbb{E}[\tau_{b,u} \mid M_B, m_B, B_{T_{a,b}}]$. Since at most one $u$ has $I_{a,b,u} = 1$, $(\sum_u I_{a,b,u} \alpha^{(T)} \beta^{(T)})^2 = \sum_u I_{a,b,u} (\alpha^{(T)})^2 (\beta^{(T)})^2 \le \sum_u M_A(u) m_A(a,u) (\alpha^{(T)})^2 \cdot M_B(u) m_B(b,u) (\beta^{(T)})^2$. By independence, $|\alpha^{(T)}| \le 1$, and Pinsker/subadditivity ($\sum_u \mathbb{E}[M_B m_B (\beta^{(T)})^2] \le 2b\ln 2$),
  $$
  \mathbb{E}\!\left[\left(\sum_u I_{a,b,u} \alpha^{(T)}_{a,b,u} \beta^{(T)}_{a,b,u}\right)^2\right]
  \;\le\; (2\lambda p)(2b\ln 2) \;=\; \frac{4b\ln 2\sqrt{\ln 2}}{\sqrt{n}}.
  $$
  Cauchy–Schwarz over $(a,b, X, Y)$ bounds the self-term contribution by $O(C_h \sqrt{b}/n^{1/4})$.
- *Worker sum $\sum_{r=1}^N f_{a,b,r}(Z_r)$:* Put $\bar\alpha_{a,r,u} := \mathbb{E}[\sigma_{a,u} \mid M_A, m_A, A_r]$ and $\bar\beta_{b,r,u} := \mathbb{E}[\tau_{b,u} \mid M_B, m_B, B_r]$, and set $P_{r,u} := \sum_{a=0}^{t-1}\mathbb{E}[M_A(u)m_A(a,u)\bar\alpha_{a,r,u}^2]$, $Q_{r,u} := \sum_{b=0}^{t-1}\mathbb{E}[M_B(u)m_B(b,u)\bar\beta_{b,r,u}^2]$. Crucially, **for every single $u \in [n]$**, conditioned on $M_A(u) = 1$ the active bits at $u$ remain independent fair coins while $A_r$ still has at most $b$ bits, yielding both
  $$
  \sum_{u=0}^{n-1} P_{r,u} \;\le\; 2b\ln 2 \qquad\text{and}\qquad \max_{u \in [n]} P_{r,u} \;\le\; \lambda \cdot 2b\ln 2 \qquad (\text{verified by exact enumeration in T5}).
  $$
  Hence by Hölder ($\|P\cdot Q\|_1 \le \|P\|_\infty \|Q\|_1$), $\sum_{u=0}^{n-1} P_{r,u} Q_{r,u} \le \lambda (2b\ln 2)^2$ for every worker $r \in [N]$. Applying Cauchy–Schwarz over $(a,b,r,X,Y)$ bounds the worker-sum contribution by
  $$
  C_2 \cdot \sqrt{\frac{1}{t^2}\sum_{r=1}^N \sum_{u=0}^{n-1} P_{r,u} Q_{r,u}}
  \;\le\; C_2 \cdot (2b\ln 2) \sqrt{\frac{N\lambda}{t^2}}
  \;=\; O\!\left(C_2\, b\, \sqrt{\lambda}\right).
  $$

Combining both contributions yields $\frac{1}{18} \le O(C_h \sqrt{b}/n^{1/4} + C_2 b\sqrt{\lambda})$. Substituting $n = \Theta(\sqrt{N})$ and $\lambda = \sqrt{k/n} = \Theta(\sqrt{k}/N^{1/4})$ proves (3) and (4). $\square$

---

## 5. Theorem 5 — Explicit Adversarial Barriers & Exact Missing Steps

**Theorem 5 (Exact Obstructions on BMM and Multi-Head / General Layer 2).**
1. **(5A — Triple-Masked One-Time-Pad Synergy Barrier):** *On BMM with any coordinate $u \in [n]$ and $v \ne u$, define the $b = 1$ bit encoders $A_r(X) := (\bigoplus_{a'=0}^{t-1} X_{a',u}) \oplus X_{0,v}$ and $A_{T_{a,b}}(X) := (\bigoplus_{a' \ne a} X_{a',u}) \oplus X_{0,v}$ (and symmetrically on Bob). Then for **every** $a \in [t]$, the marginal mutual informations vanish identically:*
   $$
   I\big(X_{*,u}; A_r(X)\big) \;=\; 0, \qquad I\big(X_{*,u}; A_{T_{a,b}}(X)\big) \;=\; 0 \qquad (\text{verified to } 0.0 \text{ by exact } 2^8 \text{ enumeration in T6a}),
   $$
   *yet $A_r(X) \oplus A_{T_{a,b}}(X) = X_{a,u}$ recovers $X_{a,u}$ (and $Y_{b,u}$) with $100\%$ accuracy for **all $t^2$ targets simultaneously** using a single worker $r$! Repeating across $u \in M_A$ (resp. $u \in M_B$) gives an explicit $b = O(\lambda n)$ 2-level OR paired-cell solver on $\mathcal{D}_{\mathrm{ind}}$ ($O(N^{1/3})$ at $\lambda = N^{-1/6}$). This rules out any naive marginal mutual-information or zero-synergy proof for mixed $f_{a,b,r}(Z_{T_{a,b}}, Z_r)$.*
2. **(5B — Exact 1-Sided Capacity Packing Saturation on $\mathcal{D}_{\mathrm{ind}}$):** *Under $\mathcal{D}_{\mathrm{ind}}$, $|S_A| = 2tn\lambda p = 2t\sqrt{n}$, so the number of triples $t|S_A| = 2t^2\sqrt{n}$ matches $\min_D (t^3/D + ND) = \Theta(t^2\sqrt{n})$ for **every** $(t, n)$ with $2tn + t^2 \le N$. Explicitly assigning $t/\sqrt{n}$ dedicated workers (degree $D = \sqrt{n}$, $1$ stored bit each, $2t^2 \le N$ workers total) to each $(a, u) \in S_A$ achieves $100\%$ 1-sided coverage of $S_A \times [t]$ with capacity $a_0 = 1$ (`T6b`), proving why $\mathcal{D}_{\mathrm{mask}}$ ($q = k/n \ll \lambda^2$) is strictly required for Theorem 3A.*
3. **(5C — Multi-Head $u_1 \land u_2$ Curvature Barrier, Shifted-Rank Coupling on BMM, & Fully General Layer 2 Missing Step):**
   - *Constant-error OR / $u_1 \land u_2$:* Theorem 3A/3B resolves all $Z_T$-dependent weight-$\le 1$ combinations of $K \le N^2$ ORs (including $u_1 \oplus u_2$, Exactly-1) and NAND/At-Most-$(r-1)$, stopping sharply at $u_1 \land u_2$ and XNOR. On the exact firing-count model $M_1 = 2$ (Pos) vs $M_1 \in \{0, 4\}$ (Neg, prob $1/2$ each), $\mathbb{E}_{P_+}[M_1] = \mathbb{E}_{P_-}[M_1] = 2$, $s$-sample hitting probabilities agree to $O(s^2/N^2)$ (evading Lemma `(11)`), and randomized-block concavity gives $\Delta_g = f_g(2) - \frac{1}{2}f_g(4) < 6/g \ll 1/\sqrt{g}$ (`T6c`), evading `paired_cells.md`'s $L_2$ block-sum bound.
   - *Unbounded-priority winners on BMM:* Running `Winner/REPORT.md` Theorem 4a's Shifted-Rank Coupling ($1^1 0^1 1^{N-2}$ vs $0^1 1^{N-1}$) independently per target $(a,b)$ evades fixed-threshold and $s$-sample tests identically on BMM despite menu size $1$.
   - *Exact missing step for fully general Layer 2:* On $\mathcal{D}_{\mathrm{ind}}$ / $\mathcal{D}_{\mathrm{mask}}$, both Layer-1 3D global hashing and Layer-2 sparse recovery are blocked below $N^{1/12}$ (resp. $\widetilde{\Omega}(N^{1/8})$). Proving $W \ge N^{\Omega(1)}$ for fully general `PosFree.outputGrid` Layer 2 requires a new tool controlling how $N$ mixed two-sided states $Z_r = (A_r(X), B_r(Y))$ interact nonlinearly inside Layer-2 softmax ratios (with arbitrary denominator dynamic range and arbitrary `act2`) simultaneously across $t^2$ targets, without reducing to marginal mutual information (blocked by 5A), discarding rank-1 separability (blocked by `ShiftProduct` Prop. 4b), or relying on fixed-threshold / 1-sided packing inequalities (blocked by 5B–5C).

---

## 6. Artifacts

- [REPORT.md](REPORT.md) — this report.
- [verify_bmm_info.py](verify_bmm_info.py) — stdlib-only deterministic adversarial verification suite (`T1`–`T6`).
- [tests.txt](tests.txt) — captured output (6/6 test suites passing).
