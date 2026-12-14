# Sprint C11: Randomized Late-Query Lower Bounds, Multi-Scale Softmax Generalization, and Falsifications for Winner-Take-All Priority Boolean Match3 mod $N^4$

## 1. Executive Summary & Honest Verdict

We investigate randomized late-query bit lower bounds for exact Boolean Match3 modulo $M = N^4$ (both distinct-index and reuse) in the **Winner-Take-All (WTA) priority model** and its **multi-scale normalized softmax** generalization: $N$ cells store arbitrary $b$-bit encodings $z_w \in \{0, 1\}^b$ of the data $(X, V)$ (plus public coins $\omega$ and an optional $s$-bit common message $M$ depending on the entire input including the query batch); on each query $q \in Q$, every cell yields a query-dependent priority and label, the highest-priority cell wins, and an arbitrary query-dependent decoder maps the winning label to $\{0, 1\}$. Joint success is at least $2/3$ on every input.

- **Falsification & Sharpness (Theorem 1)**:
  1. On `sprint/probes.md`'s original hard distribution (fixed Sidon $V$, random $X$), **1-head WTA and 1-head normalized softmax** (`exactMean`/`outputGrid`/`fixed` in `work/PosFree.lean`) solve Boolean Match3 mod $N^4$ with **zero error** in **$b = \lceil \log_2(6n^2)\rceil \le 2\log_2 N$ bits** (and $b = 1$ bit on fixed-$Y$ `sprint/late-queries.md`). Thus **no proof conditioning on one data side can yield $b = \omega(\log N)$**.
  2. At $n = 3$ EQ-Batch ($H = 9$ queries, $32$ truth tables) with $N = 4$ cells of $b = 2$ bits, **1-probe is provably impossible**, whereas **1-head WTA with depth 9–13 two-sided overrides solves all 9 queries with zero error** (explicitly constructed and verified).
- **New Polynomial Bit Bounds for Bounded-Tier Two-Sided WTA & Multi-Scale Normalized Softmax (Theorems 2–3)**:
  1. **EQ-Batch ($L$-tier consistent WTA & multi-scale normalized softmax, Theorem 2)**: For arbitrary query-dependent priority tiers $1, \dots, L$ (allowing two-sided claims at every tier, arbitrary unbounded scale gaps $\Lambda_L(q) \gg \dots \gg \Lambda_1(q)$ across softmax tiers, intra-tier budget $C \ge 1$, public coins, and an $s$-bit batch message),
     $$(s + 1)\big(C^{3/2}\max(1, b)\big)^{2^{L+1}-2} = \Omega_L(N)$$
     with **zero logarithmic losses**, recovering `sprint/late-queries.md` verbatim at $L = 1$ ($(s+1)\max(1,b)^2 C^3 = \Omega(N)$) and giving $b = \Omega_L((N/(s+1))^{1/(2^{L+1}-2)})$ for $C = O(1)$ (and $b = \Omega_L(N^{1/2^L})$ for zero-error).
  2. **Random-Sumset Match3 (both $X, V$ random, Theorem 3)**: Combining a new Sidon-free martingale **negative-query packing** lemma with a 5-line Hoeffding without-replacement **positive-query packing** lemma yields **linear** blowup on negative tiers ($|U_r^-| \le C_- X_{r+1}(b+\log(2N))$) versus square-root blowup on positive tiers ($|U_r^+| \le C_+ N(b+\log(2N))\sqrt{X_{r+1}}$), strictly improving alternating-tier exponents to $b = \Omega(N)$ ($L=1$ neg), $\Omega(N^{1/3})$ ($L=2$ neg-over-pos), $\Omega(N^{1/4})$ ($L=2$ pos-over-neg), $\Omega(N^{1/5})$ ($L=3$ neg-pos-neg), and $\Omega(N^{1/9})$ ($L=4$).
- **Unrestricted WTA (Unbounded $L$) — Universal Cutoff Law & Honest Open Frontier (Theorem 4)**:
  For **completely unrestricted** WTA (arbitrary $L$, arbitrary two-sided overrides), every data-independent rank cutoff $\tau : Q \to \{0, \dots, N 2^b\}$ obeys the universal coupling law $|U_\tau^-| \le C_- (|U_\tau^+| + (s+1)N)(b + \log(2N))$, forcing any $b = O(\log N)$ solver to use $L = \Omega(\log\log N)$ finely interleaved tiers with synchronized rank coupling across every cutoff. Proving a polynomial bit bound $b = \Omega(N^c)$ for **unrestricted unbounded-$L$** WTA (or even breaking $b = \Omega(\log N)$ on bounded-error random batches) remains **open**; we isolate all five formal barriers blocking standard attacks.

All arithmetic embeddings, constants, constructions, and adversarial barrier instances are verified in `sprint/C11/verify_c11.py` (log in `sprint/C11/tests.txt`).

---

## 2. Formal Model & Label-Collapse Equivalence

Fix $N$ tokens partitioned into $2n$ data tokens encoding $(X, V)$ and a batch of $N - 2n$ distinct query tokens from a universe $Q$ ($|Q| = H$).
- **Memory**: $N$ cells $w \in [N]$, each storing $z_w \in \{0, 1\}^b$ as an arbitrary function of $(X, V)$, public coins $\omega$, and a common $s$-bit message $M$ (which may depend on the entire input including the query batch).
- **WTA Query Evaluation**: Given $(q, M, \omega)$, each cell $w$ computes a priority $p_w(z_w, q) \in \mathbb{R}$ and an arbitrary label $\ell_w(z_w, q) \in \mathcal{L}$. The winner is $w^*(q) = \arg\max_{w \in [N]} (p_w(z_w, q), -w)$ (deterministic tie-breaking), and an arbitrary decoder outputs $D(q, M, \omega, w^*(q), p_{w^*}, \ell_{w^*}) \in \{0, 1\}$.

**Proposition 0 (Label Collapse & 1-Decision-List Equivalence).** *For single-head Boolean WTA with fixed $(M, \omega)$, arbitrary decoding $D(q, w^*, p_{w^*}, \ell_{w^*}) \in \{0, 1\}$ is exact-equivalent to each cell $w$ outputting $(p_w(z_w, q), \sigma_w(z_w, q)) \in \mathbb{R} \times \{0, 1\}$ with $\sigma_w(v, q) := D(q, w, p_w(v, q), \ell_w(v, q))$. Sorting all $T = N \cdot 2^b$ cards $(w, v)$ in decreasing priority order at $q$, the query function $F_q(z_1, \dots, z_N)$ is a 1-decision list over $[2^b]^N$ (Rivest 1987).*

---

## 3. Theorem 1: Explicit Falsifications & Exact Separation

### Theorem 1A (Fixed-$V$ / Fixed-$Y$ Falsification in WTA & Normalized Softmax)
1. *On `sprint/probes.md`'s hard distribution ($V = \{2ni + (i^2 \bmod n) : 0 \le i < n\}$ fixed Sidon set, $X \subset [0, 6n^2)$ uniform $n$-subset, $Q = [2n^2, 6n^2)$), both **1-head WTA** and **1-head normalized softmax** (`exactMean`/`outputGrid`/`fixed` in `work/PosFree.lean`) solve Boolean Match3 mod $N^4$ with **zero error on all $4n^2$ queries** using $b = \lceil \log_2(6n^2)\rceil \le 2\log_2 N$ bits per cell.*
2. *On `sprint/late-queries.md`'s EQ-Batch with $Y \in \{0, 1\}^n$ fixed and $X \in \{0, 1\}^n$ random, 1-head WTA solves all $n^2$ queries with zero error using $b = 1$ bit per cell.*

**Proof.** (1) Store $z_w = x_w \in X$ in cell $w \in \{1, \dots, n\}$ ($\lceil\log_2(6n^2)\rceil$ bits) and $z_{n+1} = 0$. On query $u \in Q$: cell $w \le n$ tests $u - z_w \in V$; if true it outputs $(p_w, \sigma_w) = (1, 1)$, else $(-1, 0)$; cell $n+1$ always outputs $(0, 0)$; cells $w > n+1$ output $(-2, 0)$. Then $u \in X + V$ iff some $w \le n$ beats cell $n+1$, giving zero error. For normalized softmax, set $\beta = \lceil 2\ln(2N) \rceil$, scores $s_w \in \{\beta, 0, -\beta\}$ (for hit, cell $n+1$, miss/unused) and values $v_w = \mathbf{1}[\text{hit}]$. If $u \in X + V$, the mean is $\ge \frac{e^\beta}{e^\beta + 1 + (N-2)e^{-\beta}} \ge 1 - \frac{1}{2N^2}$; if $u \notin X + V$, the mean is $0$ (every non-hitting cell has $v_w = 0$). (2) Store $z_i = X_i$ in cell $i \le n$; on query $(i, j)$, cell $i$ sets priority $1$ and outputs $\mathbf{1}[z_i = Y_j]$, while all other cells set priority $0$. $\square$

**Consequence (One-Side-Fixing Barrier).** No proof that conditions on all of $V$ (or all of $Y$) can prove $b = \omega(\log N)$ for 1-head WTA; any super-logarithmic bound must exploit joint randomness of both data sides.

### Theorem 1B (Exact Finite-$n$ Separation: 1-Head WTA Strictly Beats 1-Probe)
*For $n = 3$ EQ-Batch ($H = 9$ queries, $32$ distinct truth tables) with $N = 4$ cells of $b = 2$ bits each:*
1. *Every 1-probe data structure fails (zero-error impossible).*
2. *There exists an explicit zero-error 1-head WTA scheme on the 4 cells (no default cell) using two-sided override depths 9–13 (7–10 sign alternations).*

**Proof.** (1) By pigeonhole, some cell answers at least $\lceil 9/4 \rceil = 3$ queries. Any 3 edges in $K_{3,3}$ are acyclic (every cycle in a bipartite graph has length $\ge 4$), hence $\mathbb{F}_2$-linearly independent, so their joint truth table takes all $2^3 = 8 > 2^2 = 4$ values (`verify_c11.py` Test 2 confirms all $\binom{9}{3} = 84$ triples attain $8$ patterns). (2) By Rivest's (1987) greedy peeling theorem, an encoding $z : [32] \to \{0,1,2,3\}^4$ admits 1-decision lists for all $9$ queries iff every query peels to monochromaticity; unused cards receive priority $0$ and the final monochromatic value. `verify_c11.py` Test 2 exhibits the explicit 32-row table and verifies $0/288$ errors by direct argmax execution. $\square$

---

## 4. Theorem 2: Polynomial Bit Bounds for $L$-Tier Two-Sided WTA & Multi-Scale Normalized Softmax (EQ-Batch)

**Model ($L$-Tier Multi-Scale Normalized Softmax on EQ-Batch).** Let $N \ge 12$, $n = \lfloor N/4 \rfloor$, $h = n^2$, and encode uniform independent $X, Y \in \{0, 1\}^n$ and a uniform distinct batch of $N - 2n \ge N/2$ queries from $Q = [n]^2$ into Match3 mod $N^4$ as in `sprint/late-queries.md` ($A_i = 2h + i + hX_i$, $B_j = 8h + nj - hY_j$, $q_{ij} = -10h - i - nj$; write $x_i = (-1)^{X_i}, y_j = (-1)^{Y_j}$). For each query $q \in Q$ (given $M, \omega$), there are $L \ge 1$ query-public tiers $r \in \{1, \dots, L\}$ with arbitrary query-public scales $\Lambda_1(q), \dots, \Lambda_L(q) \in \mathbb{R}$ (arbitrary unbounded dynamic range $\Lambda_L - \Lambda_1$!) and a query-public default sign $\sigma_0(q) \in \{-1, +1\}$ when no tier $1, \dots, L$ fires. Each cell $w$ outputs $t_w(z_w, q) \in \{0, 1, \dots, L\}$, score $p_w(z_w, q) \in \mathbb{R}$, and value $v_w(z_w, q) \in \mathbb{R}$. Set $d_w^{(r)} := e^{p_w - \Lambda_r(q)} \mathbf{1}[t_w = r]$ and $a_w^{(r)} := d_w^{(r)} v_w$, assuming $d_w^{(r)} \ge 1$ whenever $t_w = r$. Assume that on every correctly answered query $q$ whose highest occupied tier is $r^* \in \{1, \dots, L\}$:
1. *(Tier dominance)* Lower tiers $< r^*$ shift the normalized softmax mean by at most $1/2$: $\left|\frac{\sum_w e^{p_w} v_w}{\sum_w e^{p_w}} - \frac{\sum_{t_w = r^*} a_w^{(r^*)}}{\sum_{t_w = r^*} d_w^{(r^*)}}\right| \le \frac{1}{2}$.
2. *(Margin & intra-tier budget $C \ge 1$)* The normalized softmax mean is $\ge 1$ on correct positives and $\le -1$ on correct negatives (hence $x_i y_j \sum_{t_w = r^*} a_w^{(r^*)} \ge \frac{1}{2} \sum_{t_w = r^*} d_w^{(r^*)} \ge \frac{1}{2}$), and $\sum_{t_w = r^*} |a_w^{(r^*)}| \le C$.

*(Special case — $L$-Tier Consistent WTA without $C$-budget)*: Each cell outputs $(t_w, \sigma_w) \in \{0, 1, \dots, L\} \times \{-1, +1\}$; highest occupied tier $r^*$ wins; on every correct query, all cells firing at $r^*$ agree on $\sigma$ (unbounded multiplicity up to $N$, two-sided claims allowed at every tier).

**Theorem 2.** *Fix $L \ge 1$. Under public randomness with worst-input joint success $\ge 2/3$ and an $s$-bit common message:*
1. *For $L$-tier multi-scale normalized softmax with intra-tier budget $C \ge 1$:*
   $$(s + 1)\big(C^{3/2} \max(1, b)\big)^{2^{L+1}-2} = \Omega_L(N).$$
2. *For $L$-tier consistent WTA (arbitrary multiplicity per tier, no $C$-budget):*
   $$(s + 1)\max(1, b)^{2^{L+1}-2} = \Omega_L(N).$$
3. *For zero-error $L$-tier consistent WTA ($s = 0$, zero errors on all $n^2$ queries):*
   $$\max(1, b)^{2^L} = \Omega_L(N) \implies b = \Omega_L\!\left(N^{1/2^L}\right).$$

**Proof.** Fix coins $\omega$, put $B := \max(1, b)$, and suppose for contradiction that $(s+1)(C^{3/2} B)^{2^{L+1}-2} \le c_L N$ for sufficiently small $c_L > 0$ (and $N \ge N_0(L)$). Put $E_{\max} := \lceil (s+5)N/8 \rceil$. For any fixed message $M$ with $E > E_{\max}$ errors on $[n]^2$, a uniform batch of $N - 2n \ge N/2$ distinct queries misses all $E$ errors with probability at most $(1 - E/n^2)^{N/2} \le e^{-8E/N} < 0.01 \cdot 2^{-s}$. By a union bound over $2^s$ messages, with probability $\ge 0.99$ over the batch every message with $> E_{\max}$ errors fails.

Define the **data-independent** upper bounds $\widehat{X}_{L+1} := E_{\max}$ and $\widehat{X}_r := 680 \, C^{3/2} N B \sqrt{\widehat{X}_{r+1}}$ for $r = L, \dots, 1$, with deterministic group sizes $g_r := \lceil \sqrt{\widehat{X}_{r+1}} / (8 \sqrt{C} B) \rceil$ and $G_r := \lceil N / g_r \rceil$. Solving the recurrence over $t = L + 1 - r$ steps gives
$$\widehat{X}_{L+1-t} \le 680^{2 - 2^{1-t}} (s+5)^{2^{-t}} (C^{3/2} B)^{2 - 2^{1-t}} N^{2 - 2^{-t}}.$$
For $c_L$ small enough, $\widehat{X}_1 < N^2 / 60$ and for every $r \in \{1, \dots, L\}$: (i) $1 \le \sqrt{\widehat{X}_{r+1}}/(8\sqrt{C}B) \le g_r \le \sqrt{\widehat{X}_{r+1}}/(4\sqrt{C}B) \le N/28$, so $G_r \le 2N/g_r$; (ii) $s \le \sqrt{8 c_L \widehat{X}_{L+1}}/C^{3/2} \le g_r B$ and $\ln(200 L G_r) \le g_r B$ (for $N \ge N_0(L)$, since $C \le (c_L N)^{1/3} \implies \sqrt{N/C} \ge N^{1/3}$), so $k_r := \lceil s + g_r B + \ln(200 L G_r) \rceil \le 3 g_r B$.

Partition $[N]$ into $G_r$ deterministic groups at each tier $r$. For each message $M$, tier $r$, and group $u \in [G_r]$, form the clipped matrix $A_u^{(r)}(q) := \operatorname{clip}_{[-C, C]}(\sum_{w \in G_u} a_w^{(r)}(q))$. By the Rademacher moment bound (`sprint/late-queries.md`, $\Pr[|x^\top A y| > 2ek\|A\|_F] \le e^{-2k}$), simultaneously for all $r, u, M$ (and the fixed default matrix $\sigma_0$ at $k = 4$), with probability $\ge 0.99$ over $(X, Y)$ we have $|x^\top A_u^{(r)} y| \le 2 e k_r \|A_u^{(r)}\|_F$ and $|x^\top \sigma_0 y| \le 8 e n$.

Fix $(X, Y)$ in this $0.99$-event and any message $M$ with error set $\mathcal{E}$ of size $E \le E_{\max}$. Let $U_r := \{q : \exists w,\, t_w(z_w, q) = r\}$, $U_{>r} := \bigcup_{j > r} U_j$, and $X_r := |U_r \cup U_{>r}| + E$ ($X_{L+1} := E \le \widehat{X}_{L+1}$). We show $X_r \le \widehat{X}_r$ by downward induction on $r$:
- On $q \in U_r \setminus (U_{>r} \cup \mathcal{E})$, clipping does nothing ($\sum_{t_w = r}|a_w^{(r)}| \le C$), so $x_i y_j \sum_u A_u^{(r)}(q) \ge 1/2$ and $\sum_u A_u^{(r)}(q)^2 \le C^2$.
- On $q \notin U_r$, $A_u^{(r)}(q) = 0$ for all $u$.
- On $q \in U_r \cap (U_{>r} \cup \mathcal{E})$, $|A_u^{(r)}(q)| \le C$, so $\sum_u |A_u^{(r)}(q)| \le C G_r$ and $\sum_u A_u^{(r)}(q)^2 \le C^2 G_r$.

Hence $\frac{1}{2}(|U_r| - X_{r+1}) - C G_r X_{r+1} \le \sum_u x^\top A_u^{(r)} y \le 2 e k_r C \sqrt{G_r} \sqrt{|U_r| + G_r X_{r+1}}$. Applying AM-GM ($2 e k_r C \sqrt{G_r}\sqrt{|U_r| + G_r X_{r+1}} \le \frac{1}{4}(|U_r| + G_r X_{r+1}) + 4 e^2 C^2 k_r^2 G_r$) yields $|U_r| \le 8 C G_r X_{r+1} + 16 e^2 C^2 k_r^2 G_r$, so
$$X_r \le 9 C G_r X_{r+1} + 16 e^2 C^2 k_r^2 G_r \le \frac{18 C N}{g_r} \widehat{X}_{r+1} + 288 e^2 C^2 N B^2 g_r \le (144 + 72 e^2) C^{3/2} N B \sqrt{\widehat{X}_{r+1}} < \widehat{X}_r.$$
Thus $X_1 \le \widehat{X}_1 < N^2/60$. However, $\sigma_0$ errs on at least $n^2/2 - 4en \ge n^2/3 \ge N^2/60$ queries, all of which must lie in $U_{\ge 1} \cup \mathcal{E}$, forcing $X_1 \ge N^2/60$ — contradiction! Thus joint success is at most $0.01 + 0.01 < 2/3$.

For part (2) ($L$-tier consistent WTA), split each tier $r$ into two $\{0,1\}$-indicators $A_u^{(r, +)}, A_u^{(r, -)} \in \{0, 1\}^{n \times n}$ clipped to $[0, 1]$ per group ($C = 1$), doubling the constant on $X_r$ with identical exponents. For part (3) (zero error, $s = 0$), at top tier $r = L$ taking $g_L = 1$ gives $X_L = |U_L| \le O(N B^2)$ (absorbing $\log N$ via $g_L = \max(1, \lceil \ln(200 LN)/B \rceil)$), saving one squaring and giving $B^{2^L} = \Omega_L(N)$. $\square$

---

## 5. Theorem 3: Sharper Asymmetric Exponents via Negative & Positive Packing on Random-Sumset Match3 mod $N^4$

**Hard Distribution (Random-Sumset Match3 mod $N^4$).** Let $N \ge 16$, $n = \lfloor N/4 \rfloor$, $Q = [2n^2, 6n^2)$ ($H = 4n^2$), $K = 20n^2$. Sample uniform independent $n$-subsets $X \subset [0, 6n^2)$ and $V \subset [0, 2n^2)$. Data tokens are $K + x$ ($x \in X$) and $3K + v$ ($v \in V$); the query batch consists of $N - 2n \ge N/2$ uniform distinct tokens $-4K - u \bmod N^4$ ($u \in Q$). All 3-term low sums have magnitude $< 18n^2 < K$ and max triple magnitude $\le 258 n^2 < N^4$, so only tag pattern $1 + 3 - 4 = 0$ cancels (even with reuse), and query $u$ is positive iff $u \in X + V$.

### Lemma 3A (Sidon-Free Negative-Query Packing)
*For any fixed set of $m \le n/8$ distinct queries $u_1, \dots, u_m \in Q$,*
$$\Pr_{X, V}[\text{all } m \text{ are } \notin X + V] \le 2 e^{-m/24}, \qquad \Pr_{X, V}\!\left[\text{at most } \lfloor m/256\rfloor \text{ are } \in X + V\right] \le 2 e^{-m/64}.$$

**Proof.** Draw $v_1, \dots, v_n$ sequentially without replacement from $[0, 2n^2)$, and set $U_t := \bigcup_{r=1}^m (u_r - \{v_1, \dots, v_t\}) \subseteq [0, 6n^2)$. Given $v_1, \dots, v_{t-1}$, $|U_{t-1}| < mn$, so the collision count $Z_t := |\{r : u_r - v_t \in U_{t-1}\}|$ satisfies $\mathbb{E}[Z_t \mid v_{<t}] \le m \cdot \frac{mn}{2n^2 - n} \le \frac{4}{7}\frac{m^2}{n} \le \frac{m}{14}$ (for $n \ge 4$). By Markov, $I_t := \mathbf{1}[Z_t \le m/2]$ obeys $\Pr[I_t = 1 \mid v_{<t}] \ge 3/4$. Martingale Chernoff yields $\Pr[\sum_{t=1}^n I_t < n/2] \le e^{-n D_{\mathrm{KL}}(1/2 \| 3/4)} < e^{-n/8}$. Whenever $\sum I_t \ge n/2$, $|U_n| \ge \frac{n}{2}\cdot\frac{m}{2} = mn/4$, and conditional on $V$, $\Pr_X[X \cap U_n = \emptyset \mid V] \le (1 - \frac{mn/4}{6n^2})^n \le e^{-m/24}$. Summing gives $e^{-n/8} + e^{-m/24} \le 2 e^{-m/24}$. Union-bounding over $\binom{m}{\lfloor m/256 \rfloor} \le e^{h_{\mathrm{nat}}(1/256) m}$ subsets with $\frac{255}{256}\cdot\frac{1}{24} - h_{\mathrm{nat}}(1/256) > \frac{1}{64}$ gives the second claim. $\square$

### Lemma 3B (Positive-Query Packing via Exact Sum Identity & Hoeffding Without-Replacement)
*For any fixed set $B \subseteq Q$ of size $S \ge 1$,*
$$\Pr_{X, V}\!\left[|B \cap (X + V)| \ge \frac{S}{2}\right] \le 7 n^2 \exp\!\left(-\frac{1}{5e}\min\!\big(n,\, \sqrt{S}\big)\right).$$

**Proof.** Set $H_V(x) := |V \cap (B - x)|$ for $x \in [0, 6n^2)$. Since $u - v \in (0, 6n^2)$ for every $u \in B \subset [2n^2, 6n^2)$ and $v \in [0, 2n^2)$, we have the **exact deterministic identity** $\sum_{x=0}^{6n^2-1} H_V(x) = n S$, and $|B \cap (X + V)| \le \sum_{x \in X} H_V(x)$. Fix $D := \max(\sqrt{S},\, e S / n) \ge e S / n$.
1. For each $x$, $H_V(x)$ is hypergeometric with mean $\mu_x \le S/(2n)$; by Hoeffding (1963, Section 6, convex comparison of without-replacement to independent draws) and multiplicative Chernoff, $\Pr_V[H_V(x) > D] \le (e\mu_x/D)^D \le 2^{-D}$, so $\Pr_V[\max_x H_V(x) > D] \le 6 n^2 2^{-D}$.
2. Conditional on any $V$ with $\max_x H_V(x) \le D$, put $w_x := H_V(x)/D \in [0, 1]$. Then $\sum_{x \in X} w_x$ is a without-replacement sum of $n$ elements with mean $\mu_w = \frac{n}{6n^2}\frac{nS}{D} = \frac{S}{6D}$. By Hoeffding (1963, Section 6) + Chernoff at $\delta = 2$, $\Pr_X[\sum_{x \in X} w_x \ge 3\mu_w \mid V] \le (e^2/27)^{S/(6D)} < e^{-S/(5D)}$.
Since $\min(D \ln 2,\, S/(5D)) \ge \frac{1}{5e}\min(n, \sqrt{S})$, summing the two terms proves the lemma. $\square$

### Lemma 3C (Additive-Energy Density of $(X+V) \cap Q$)
*With probability $\ge 0.98$ over $(X, V)$, both $|Q \setminus (X+V)| \ge 3n^2$ and $|(X+V) \cap Q| \ge n^2/1000$.*

**Proof.** $|X+V| \le n^2$ gives $|Q \setminus (X+V)| \ge 3n^2$ deterministically. Let $X_{\mathrm{hi}} := X \cap [2n^2, 4n^2)$, so $X_{\mathrm{hi}} + V \subseteq Q$. By Chernoff, $|X_{\mathrm{hi}}| \ge n/4$ w.p. $1 - e^{-\Omega(n)}$. The off-diagonal additive energy $E_+^{\mathrm{off}}(X_{\mathrm{hi}}, V) = |\{(x_1 \ne x_2, v_1 \ne v_2) : x_1+v_1 = x_2+v_2\}|$ has expectation $\le n^3 \cdot \frac{n-1}{2n^2-1} \le n^2/2$, so $E_+(X_{\mathrm{hi}}, V) \le 51 n^2$ w.p. $\ge 0.99$. By Cauchy–Schwarz, $|(X+V) \cap Q| \ge |X_{\mathrm{hi}} + V| \ge (|X_{\mathrm{hi}}||V|)^2 / E_+ \ge n^2/816$. $\square$

### Theorem 3 (Linear Negative-Tier Blowup & Asymmetric $L$-Tier Exponents)
*Consider an $L$-tier alternating WTA scheme on Random-Sumset Match3 mod $N^4$ (each tier $r \in \{1, \dots, L\}$ is purely negative or purely positive, highest active tier wins, public coins, $s$-bit common message, joint success $\ge 2/3$ on random batch of $N - 2n$ queries). Put $\tilde{b} := b + \log_2(2N)$ and $E_{\max} := \lceil 4(s+5)n^2/N \rceil = \Theta((s+1)N)$. On the high-probability event over $(X, V)$, defining $X_r := |U_{\ge r}| + E_{\max}$ ($X_{L+1} = E_{\max}$):*
- *(Negative tier $r$)*: $X_r \le C_- X_{r+1} \tilde{b}$ (**linear in $X_{r+1}$, zero square root**).
- *(Positive tier $r$)*: $X_r \le C_+ N \tilde{b} \sqrt{X_{r+1}}$.

*Consequently, for $P$ positive tiers and $M$ negative tiers ($P + M = L$), only the $P$ positive tiers square the deficit to $N^2$, giving:*

| Schedule (top $\to$ bottom) | Bounded-Error + $s$-bit Message | At $s = O(1)$ | EQ-Batch Comparison |
|---|---|---|---|
| $L = 1$ (Neg) | $(s+1)(b+\log N) = \Omega(N)$ | $b = \Omega(N)$ | $\Omega(N^{1/2})$ |
| $L = 1$ (Pos) | $(s+1)(b+\log N)^2 = \Omega(N)$ | $b = \Omega(N^{1/2})$ | $\Omega(N^{1/2})$ |
| $L = 2$ (Neg over Pos) | $(s+1)(b+\log N)^3 = \Omega(N)$ | **$b = \Omega(N^{1/3})$** | $\Omega(N^{1/6})$ |
| $L = 2$ (Pos over Neg) | $(s+1)(b+\log N)^4 = \Omega(N)$ | **$b = \Omega(N^{1/4})$** | $\Omega(N^{1/6})$ |
| $L = 3$ (Neg-Pos-Neg) | $(s+1)(b+\log N)^5 = \Omega(N)$ | **$b = \Omega(N^{1/5})$** | $\Omega(N^{1/14})$ |
| $L = 4$ (Neg-Pos-Neg-Pos) | $(s+1)(b+\log N)^9 = \Omega(N)$ | **$b = \Omega(N^{1/9})$** | $\Omega(N^{1/30})$ |
| $L = 5$ (Neg-Pos-Neg-Pos-Neg) | $(s+1)(b+\log N)^{13} = \Omega(N)$ | **$b = \Omega(N^{1/13})$** | $\Omega(N^{1/62})$ |

**Proof.** Fix deterministic upper bounds $\widehat{X}_{L+1} := E_{\max}$, with $\widehat{X}_r := C_- \widehat{X}_{r+1} \tilde{b}$ at negative tiers and $\widehat{X}_r := C_+ N \tilde{b} \sqrt{\widehat{X}_{r+1}}$ at positive tiers.
- **Negative tier $r$**: Set deterministic sample size $k_r := \lceil 512 N / (C_- \tilde{b}) \rceil$. Suppose $|U_r^-| > \widehat{X}_r$ while $X_{r+1} \le \widehat{X}_{r+1}$. Sampling a uniform $k_r$-subset $K \subseteq [N]$ and forming $B_K := \bigcup_{w \in K} R_w^-$ gives $\mathbb{E}_K[|B_K \cap \mathrm{Neg}|] \ge \frac{k_r}{N}(|U_r^-| - \widehat{X}_{r+1}) > 511 \widehat{X}_{r+1}$, while $|B_K \cap \mathrm{Pos}| \le X_{r+1} \le \widehat{X}_{r+1}$ deterministically. Thus some $K^*$ has $|B_{K^*}| \ge 511 \widehat{X}_{r+1} \ge n/8$ and false-negative fraction $\le 1/512$. A fresh uniform $m$-subset ($m = \lfloor n/8 \rfloor$) of $B_{K^*}$ has false-negative fraction $\le 1/256$ with probability $\ge 1/2$ by Markov. Averaging in the other order via Lemma 3A and union-bounding over $2^s \binom{N}{k_r} 2^{k_r b} \le 2^{s + k_r \tilde{b}}$ transcripts gives failure probability $\le 4 \cdot 2^{s + k_r \tilde{b}} e^{-m/64} < 0.01/L$ for $C_- = 10^6$ (whenever $s, \tilde{b} \le c N$).
- **Positive tier $r$**: Set deterministic $k_r := \lceil 4\sqrt{\widehat{X}_{r+1}} / (C_+ \tilde{b}) \rceil$. If $|U_r^+| > \widehat{X}_r$ while $X_{r+1} \le \widehat{X}_{r+1}$, some $K^*$ of size $k_r$ has $S = |B_{K^*}| \ge 3\widehat{X}_{r+1}$ and $|B_{K^*} \cap (X+V)| \ge \frac{3}{4} S > \frac{1}{2} S$. By Lemma 3B and a union bound over $2^{s + k_r \tilde{b}}$ transcripts, the failure probability is $\le 7n^2 2^{s + k_r \tilde{b}} \exp(-\frac{1}{5e}\min(n, \sqrt{3\widehat{X}_{r+1}})) < 0.01/L$ for $C_+ = 1000$ (since $\sqrt{\widehat{X}_{r+1}} = \Omega(\sqrt{(s+1)N})$ dominates both $s$ and $\tilde{b}$ whenever $s \le cN$ and $\tilde{b} \le c\sqrt{N}$).
At $r = 1$, Lemma 3C forces $X_1 \ge \Omega(N^2)$ regardless of whether the default is $0$ or $1$, yielding the claimed trade-offs. $\square$

*(Remark)*: If a tier allows simultaneous consistent $+$ and $-$ claims, it obeys the positive-tier bound $C_+ N \tilde{b}\sqrt{X_{r+1}}$; the sharper exponents above exploit negative-tier linearity. Notice also that $L = 1$ (Neg) holds even for **fixed Sidon $V$** (showing Theorem 1A's $b = 2\log_2 N$ construction *must* put positives above negatives!).

---

## 6. Theorem 4: Universal Priority-Truncation Law for Unrestricted WTA & Five Formalized Barriers

What happens when $L$ is **unbounded** (arbitrary query-dependent real priorities and arbitrary two-sided overrides)?

**Theorem 4 (Universal Priority-Truncation Law for Unrestricted WTA).** *Let any unrestricted 1-head WTA scheme solve Random-Sumset Match3 mod $N^4$ with joint success $\ge 2/3$ and an $s$-bit message ($s \le cN$). For **every** data-independent rank cutoff $\tau : Q \to \{0, 1, \dots, N 2^b\}$, define $U_\tau^-(D) := \{q : \exists w,\, \operatorname{rank}_q(w, z_w) \le \tau(q) \land \sigma_w(z_w, q) = 0\}$ and $U_\tau^+(D) := \{q : \exists w,\, \operatorname{rank}_q(w, z_w) \le \tau(q) \land \sigma_w(z_w, q) = 1\}$. Then for every surviving message (w.p. $\ge 0.98$ over $(X, V)$):*
$$|U_\tau^-(D)| \le C_- \big(|U_\tau^+(D)| + (s+1)N\big)\big(b + \log_2(2N)\big), \qquad |U_\tau^+(D)| \le C_+ N\big(b + \log_2(2N)\big)\sqrt{|U_\tau^-(D)| + (s+1)N}.$$

**Proof.** Every query $q \in U_\tau^-(D) \setminus U_\tau^+(D)$ has at least one active negative card above $\tau(q)$ and **zero** active positive cards above $\tau(q)$, so its winner is negative (hence $q \notin X + V$ unless $q \in \mathcal{E}$). Symmetrically, $U_\tau^+(D) \setminus U_\tau^-(D) \subseteq (X + V) \cup \mathcal{E}$. Applying the exact sampling-and-packing proofs of Theorem 3 to $U_\tau^-$ (with override set $U_\tau^+ \cup \mathcal{E}$) and $U_\tau^+$ (with override set $U_\tau^- \cup \mathcal{E}$) proves both inequalities. $\square$

### Five Structural Barriers Blocking Unbounded-$L$ Polynomial Bit Bounds (Honest Open Frontier)
1. **One-Side-Fixing Barrier** (Theorem 1A): Conditioning on $V$ (or $Y$) collapses complexity to $b = 2\log_2 N$ (or $1$ bit).
2. **Sign-Rank / LTF Barrier**: Every 1-decision list is an LTF of $N 2^b$ one-hot indicators; since $N 2^b \gg H = N^2$ for $b > \log_2 N$, linear/sign-rank methods on the $H \times |\mathcal{D}|$ query matrix cannot exceed $b = \Omega(\log N)$.
3. **Single-Card Peeling & Batch-Error Floor**: Peeling a single top card (`sprint/C9/REPORT.md` §4.1) tops $m^* = H/(N 2^b)$ queries, which vanishes at $b > \log_2 N$ and falls below the random-batch error floor $E_{\max} = \Theta((s+1)N)$ even at $b = 1$.
4. **Random-Records / Random-Subset Variance Barrier**: For a uniform $k$-subset $K \subseteq [N]$, the restricted WTA output $F_K$ satisfies the exact hypergeometric identity $\mathbb{E}_K[F_K(q)] = \sum_{r=1}^N \frac{\binom{N-r}{k-1}}{\binom{N}{k}} \sigma_r(q)$, where the true winner $\sigma_1$ carries weight $k/N$, while the Rademacher noise on $F_K$ is $O(k(b+\log N)/n) \gg k/N$. Taking record differences $\Delta_{K,w} = \frac{1}{2}(F_{K \cup \{w\}} - F_K)$ reduces $\mathbb{E}_K[\sum_{w \notin K} \|\Delta_{K,w}\|_F^2]$ to $\frac{N-k}{k+1} n^2$, raising the $c_1$-signal to $1/2$ while the noise scales as $\sqrt{k+1}(b+\log N) > 1/2$ (`verify_c11.py` Test 5).
5. **Synchronized / Finely-Interleaved Priority Elevation**: Defining $R^\pm(D, q)$ as the highest active $\pm$-card rank, Theorem 4 forces $\mathbb{E}[|U_\tau^-|] \le O((b+\log N)(\mathbb{E}[|U_\tau^+|] + (s+1)N))$ at every cutoff $\tau$. However, coupled ranks ($R^+ = R^- + 1$ with $R^- \sim \mathrm{Unif}[M]$, or i.i.d. continuous priorities for $+$ and $-$ cards) satisfy $p^-(\tau) \le 2 p^+(\tau)$ at every $\tau \ge 2$ while $\Pr[R^- < R^+] = 1$ (`verify_c11.py` Test 5). Together with Theorem 1B (depth 9–13 overrides beating 1-probe) and Theorem 2 (forcing $L = \Omega(\log\log N)$ tiers whenever $b = O(\log N)$), proving an unconditional polynomial bit bound for **unbounded-$L$** WTA remains **open**.

---

## 7. Verified Primary Literature

- **R. L. Rivest (1987)**, *Learning Decision Lists*, Machine Learning 2(3):229–246 (greedy monochromatic peeling characterization of 1-decision lists).
- **W. Hoeffding (1963)**, *Probability Inequalities for Sums of Bounded Random Variables*, J. Amer. Statist. Assoc. 58(301):13–30, Section 6 / Theorem 4 (convex/exponential moment domination of sampling without replacement by independent draws).
- **R. Panigrahy, K. Talwar, U. Wieder (2010)**, *Lower Bounds on Near Neighbor Search via Metric Expansion*, FOCS 2010, pp. 805–814 (`arXiv:1005.0418`; cell sampling).
- **A. Golovnev, S. Guo, T. Horel, S. Park, V. Vaikuntanathan (2020)**, *Data Structures Meet Cryptography: 3SUM with Preprocessing*, STOC 2020, pp. 294–307 (`arXiv:1907.08355`).
- **E. Chung, K. G. Larsen (2023)**, *Stronger 3SUM-Indexing Lower Bounds*, SODA 2023, pp. 444–455 (`arXiv:2203.09334`).
- **C. Sanford, D. Hsu, M. Telgarsky (2023)**, *Representational Strengths and Limitations of Transformers*, NeurIPS 2023 (`arXiv:2306.02896`; Match3 formulation).

## 8. Independent Verification Summary

Executed `python3 -B sprint/C11/verify_c11.py | tee sprint/C11/tests.txt` (all 5 test suites pass with zero errors):
- **Test 1**: Fixed-$V$ $b = 9, 10 \le 2\log_2 N$ WTA & normalized softmax ($0/980$ and $0/3380$ errors at $N = 32, 64$; softmax margins $\ge 0.99988$ vs $0$); fixed-$Y$ $b = 1$ ($0/2560$ errors).
- **Test 2**: Exhaustive check of all $84$ edge triples in $K_{3,3}$ ($8 > 4$ patterns $\implies$ 1-probe impossible at $n=3, N=4, b=2$); direct argmax verification of explicit $N=4, b=2$ WTA ($0/288$ errors, depths 9–13, no default cell).
- **Test 3**: Exact EQ-Batch Match3 mod $N^4$ embedding ($N = 12, 16, 20$), induction constant $144 + 72e^2 < 680$, exact $L$-tier exponents, and adversarial multi-scale softmax dynamic-range test ($\Lambda_2 - \Lambda_1 = 1000$, shift $= 0.00$).
- **Test 4**: Exact Random-Sumset Match3 mod $N^4$ embedding ($N = 12, 16, 24$), martingale KL/entropy constants ($0.1438 > 1/8$, $0.01594 > 1/64$, adversarial AP union $\ge mn/4$), exact $\sum_x H_V(x) = nS$ identity, Chernoff constant $e^2/27 < e^{-0.21}$, empirical $|(X+V)\cap Q|/n^2 \in [0.468, 0.740]$, and asymmetric $L$-tier exponents ($1, 1/2, 1/3, 1/4, 1/5, 1/9, 1/13$).
- **Test 5**: Exhaustive verification of Random-Records hypergeometric and $\Delta_{K,w}$ identities ($N = 10, k \in \{1,2,3,5\}$) and Synchronized Priority Elevation ($p^-(\tau)/p^+(\tau) \le 2$ with $\Pr[R^- < R^+] = 1$).
