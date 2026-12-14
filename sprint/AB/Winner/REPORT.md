# Track A — Unbounded-Priority Layer-2 Winner over Arbitrary Dense `PosFree.outputGrid` Layer 1

> **Reading note.** The later [priority argument](../../Columns/winner.md) and [referee report](../WinnerGameAudit/REPORT.md) address further cases beyond this draft. [Correction register](../../../docs/corrections.md)

## 0. Executive Verdict

**Setting.** Deterministic exact two-layer all-output Boolean Match3 modulo $M = N^4$ (both reuse and distinct-index variants) with genuinely arbitrary dense first layer ([work/PosFree.lean](../../../work/PosFree.lean) `outputGrid`, $H_1$ heads, $m_1$ coordinates, monotone $p_1$-bit rounding per scalar read, arbitrary embeddings and local `act1`), where Layer 2 returns the unique highest-priority sender $j^*(i) = \arg\max_{j \in [N]} \pi_i(Z_i, Z_j)$ (arbitrary pairwise priority function $\pi_i$ with deterministic tie-breaking forming a strict total order $\succ_i$, **no bound on the number of priority levels**) plus its state $Z_{j^*(i)}$, followed by an arbitrary deterministic Boolean decoder $D_i(Z_i, j^*(i), Z_{j^*(i)}) \in \{0, 1\}$. Put $v_i(j) := D_i(Z_i, j, Z_j) \in \{0, 1\}$.

**Honest Verdict.** **No unconditional power lower bound is achieved for the fully unrestricted unbounded-priority winner** (when both top-run consensus sizes satisfy $R_+ = R_- = O(1)$ and there are $\ge 2$ input-dependent sign switches on positives). Instead, we deliver **three sharp resolutions** that completely settle the public row-sampling candidate trick, strictly extend [sprint/paired_cells.md](../../paired_cells.md) `(8)`, [sprint/Columns/hybrid.md](../../Columns/hybrid.md), and [sprint/Columns/pivots.md](../../Columns/pivots.md) past fixed global single-sign tiers, and isolate the exact phase-transition barrier:

| Result | Scope & Exact Statement | Status |
|---|---|---|
| **Theorem 1** (§1) | **Constructive Refutation on `actual.md` §2 ($t \times n$ public-target DISJ):** Literal `PosFree.outputGrid` ($H_1 = 3$, $|F| = 16$, $R = 2^{\lceil\log_2(2N)\rceil}$, $p_1 = O(\log N)$) + Layer-2 **2-level** priority winner solves **all $N$ outputs** with **zero error** on all $2^{2tn}$ inputs (including dense multi-hit inputs). | **REFUTED** (`T1`) |
| **Theorem 2** (§2) | **Three Exact Barriers to Public Row Sampling ($S \subseteq [N]$, size $s$, cap $K$):** (a) **AM–GM $\gamma_2$ barrier** ($\sqrt{s \cdot t K} \le \frac{1}{2}(s + tK) < (s+tK)J$); (b) **exact Chu–Vandermonde wrong-sample blowup** $\mathbb{E}_S[|P^{(K)}(S)-1|] = \binom{N-1}{K+s}/\binom{N}{s} \ge \frac{1}{2}(\frac{N-s-K}{s+K})^K$ (even for $t=1$, 2-level OR, unique Lagrange interpolant); (c) **exact `gt-product` moment blowup** $\mathbb{E}_S[\binom{M+1}{t}] = \binom{N+1}{s+t}/\binom{N}{s}$ and missing-size unsoundness. | **EXACT BARRIERS** (`T2`) |
| **Theorem 3A** (§3.1) | **New Power Lower Bound — 1-Switch Unbounded Real Priorities:** On `paired_cells.md` private shifts, if sorted sender votes have $\le 1$ sign switch ($1^*0^*$ on positives, $0^*1^*$ on negatives, **any** $R_+, R_- \ge 1$, **unboundedly many** mixed-sign global priority levels), then $H_1 m_1 (p_1 + \log(2N)) = \Omega(\sqrt{N}/\log(2N))$. | **PROVED** (`T3`) |
| **Theorem 3B** (§3.2) | **New Power Lower Bound — Asymmetric Top-$R_-$ Consensus (Unbounded Switches on Negatives):** If positives are $1^*0^*$ (any $R_+ \ge 1$) and negatives allow **unboundedly many switches** $0^{R_-}1^*0^*\cdots$ with top $0$-run $\ge R_-$, then $H_1 m_1(p_1+\log(2N)) = \Omega(\min\{\sqrt{N}/\log(2N),\ R_-/\log^2(2N)\})$ via **shared-prefix packing**. | **PROVED** (`T3`) |
| **Theorem 3C** (§3.3) | **New Power Lower Bound — Asymmetric Top-$R_+$ Consensus (Unbounded Switches on BOTH Sides):** With **unboundedly many switches on BOTH positives and negatives** and **any $R_- \ge 1$**, top $1$-run $\ge R_+$ on positives forces $H_1 m_1(p_1+\log(2N)) = \Omega(R_+/\log^2(2N))$ (even on a **single fixed shift** $t = n-1$). | **PROVED** (`T3`) |
| **Theorem 4** (§4) | **Exact Phase-Transition & Structural Barriers:** (a) **Shifted-Rank Coupling** at $1^1 0^1 1^{N-2}$ (Pos) vs $0^1 1^{N-1}$ or $0^1 1^1 0^1 1^{N-3}$ (Neg) evades every fixed-threshold inequality `(10)` (up to $2/M$) and $s$-sample thresholding + shared-prefix packing; (b) **Super-Worker Blocking Barrier** at $g = O(b/\lambda)$ blocks of $m = \lambda n/500$ bits collapses at $b = O(\log n)$; (c) **Multi-Shift Menu Blowup** ($n^t$) vs **Bipartite Matrix-DISJ (BMM)** mod $N^4$ ($N = 2tn + t^2$, menu size $1$). | **EXACT BARRIERS** (`T4`) |

All constructions, closed-form identities, constants, and barriers are independently verified in [verify_winner.py](verify_winner.py) (captured log in [tests.txt](tests.txt); 4/4 test suites passing).

---

## 1. Theorem 1 — Constructive Refutation on Public-Alignment $t \times n$ DISJ (`actual.md` §2)

On the $t$-independent-block public-target family of [sprint/Columns/actual.md](../../Columns/actual.md) §2 (also used in [hybrid.md](../../Columns/hybrid.md) and [pivots.md](../../Columns/pivots.md)): for $t, n \ge 1$ with $t(2n+1) \le N$ ($N \ge 16$), $P = tn$, $K = 4N^2$, the $N$ distinct tokens mod $N^4$ are $A_z = (1\text{ if }x_z\text{ else }7)K + z$, $B_z = (3\text{ if }y_z\text{ else }10)K + P\lfloor z/n\rfloor + P - 1 - z$, $T_i = -4K - Pi - P + 1$, and $\mathrm{Pad}_j = 16K + j$.

**Theorem 1.** *There is a deterministic, exact, position-free two-layer network with literal `PosFree.outputGrid` Layer 1 ($H_1 = 3$, $|F| = 16$, $R = 2^L$, $L = \lceil\log_2(2N)\rceil$, i.e. $p_1 = O(\log N)$) and a Layer-2 **2-level** priority winner that solves **all $N$ outputs** of Boolean Match3 mod $N^4$ (reuse and distinct-index) with zero error on all $2^{2tn}$ inputs.*

*Proof.* Across all inputs, the token integer mod $N^4$ uniquely determines the role $r \in \{0,1,2,3\}$ (Alice, Bob, Target, Pad), index $z$, block $\lfloor z/n\rfloor$ (or $i$), own bit $b \in \{0,1\}$, and a unique row ID $u \in \{0, \dots, N-1\}$. Map each token via `embed` to the 16-dimensional vector
$$
\big(\mathbf{1}_A,\ \mathbf{1}_A z,\ \mathbf{1}_A z^2,\ \mathbf{1}_B,\ \mathbf{1}_B z,\ \mathbf{1}_B z^2,\ 1-\mathbf{1}_B,\ 1-\mathbf{1}_A,\ 1,\ u,\ u^2,\ \mathbf{1}_B(b + \tfrac{1}{2R}),\ \mathbf{1}_A(b + \tfrac{1}{2R}),\ r + \tfrac{1}{2R},\ \mathrm{blk} + \tfrac{1}{2R},\ b + \tfrac{1}{2R}\big).
$$
Set $C = 192 L$ (or $40L$ as in `T1`, giving $e^{-C} \ll (2NR)^{-1}$). Using the quadratic kernel of [work/RealHead.lean](../../../work/RealHead.lean) `keep_eq` and disjoint value coordinates (so non-owning heads contribute $0$ by `PosFree.Primitive.zero`):
- **Head 0** ($o = 0$): bilinear score $-C\mathbf{1}_A(\mathbf{1}_B(z - z')^2 + (1 - \mathbf{1}_B))$ with value $\mathbf{1}_B(y_{z'} + \frac{1}{2R})$. At $A_z$, $B_z$ has score $0$ and every other row has score $\le -C$, so `Grid.q R` recovers $y_z$ exactly.
- **Head 1** ($o = 1$): symmetric Bob-to-Alice head recovering $x_z$ at $B_z$.
- **Head 2** ($o = 2, 3, 4$): self-copy score $-C(u - u')^2$ recovering $(r, \mathrm{blk}, b)$ exactly without residuals.
- **`act1`:** produces $Z_{A_z} = (0, \lfloor z/n\rfloor, x_z \land y_z)$, $Z_{B_z} = (1, \lfloor z/n\rfloor, x_z \land y_z)$, $Z_{T_i} = (2, i, 0)$, $Z_{\mathrm{Pad}} = (3, 0, 0)$.
- **Layer 2 (2-level priority winner):** $\pi(Z_i, Z_j) = 1$ if $[r_i = 2 \land r_j = 0 \land \mathrm{blk}_j = \mathrm{blk}_i \land h_j = 1]$ or $[r_i \in \{0,1\} \land Z_j = Z_i]$, and $0$ otherwise. Target $T_i$ outputs $1$ iff the winner satisfies $(r_{j^*}, \mathrm{blk}_{j^*}, h_{j^*}) = (0, i, 1)$; Alice/Bob rows output $h_{j^*} = x_z \land y_z$ (since self always attains priority $1$); Pads output $0$. $\square$

*Why `hybrid.md`/`pivots.md` do not contradict Theorem 1:* Those theorems bound the number of exceptional senders per target by $k \ll n$ on **every** input, including dense multi-hit inputs where $\Theta(n)$ senders have $x_z y_z = 1$. A Layer-2 priority winner picks a single winner even when all $n$ senders are active hits, so Theorem 1 applies unchanged on all $2^{2tn}$ inputs (verified across shuffled all-zero, unique-hit, and dense multi-hit inputs in `T1`). Consequently, **no** lower bound $\omega(\log N)$ for Layer-2 priority winners can ever use `actual.md` §2 (or any family where each private row has $O(1)$ potential mates).

---

## 2. Theorem 2 — Exact Obstructions to the Public Row-Sampling Trick

Suppose we attempt to lower-bound Layer-2 priority winners on $t$ independent length-$n$ DISJ blocks ($N = \Theta(tn)$) by sampling a public row set $S \subseteq [N]$ of size $s$, simulating Layer 1 on the $t$ targets and $S$ to learn thresholds $\tau_i(S) = \max_{u \in S}\pi_i(Z_{T_i}, Z_u)$, and separating the locally testable beat-sets $A_i(S) := \{j \in [N] : \pi_i(Z_{T_i}, Z_j) > \tau_i(S)\}$ (truncating at size $\le K$). Even ignoring Theorem 1's alignment collapse, this approach fails unconditionally for three independent reasons:

**Theorem 2.** *On any $t$-block length-$n$ DISJ family ($N = \Theta(tn)$) with sample size $s \in [1, N)$ and per-target cap $K \ge 1$:*
1. **(Exact AM–GM $\gamma_2$ Barrier):** *The single-target overflow rate satisfies $\delta := \Pr_S[|A_i(S)| > K] = e^{-\Theta(sK/N)}$ (for $s \le N/2, K \le N/4$). The $\delta$-approximate Paturi–Sherstov $\gamma_2$ lower bound across $t$ blocks is $t \cdot \Theta(\sqrt{n \ln(1/\delta)}) = \Theta(\sqrt{tN \cdot sK/N}) = \Theta(\sqrt{s \cdot tK})$, whereas simulating $S$ and $\le K$ beat-set rows per target costs $\log_2 \gamma_2 = \Omega((s + tK) J)$. By AM–GM,*
   $$
   \sqrt{s \cdot t K} \;\le\; \frac{s + t K}{2} \;<\; (s + t K) J
   $$
   *for **every** $(t, n, s, K, \delta)$—missing by $\Omega(J)$ unconditionally. (Using exact $\gamma_2(\mathrm{DISJ}_n) \ge (\sqrt{5}/2)^n$ fails identically because $\mathbb{E}_S[P_S]$ incurs overflow error $\delta$ unless $s = N$.)*
2. **(Exact Chu–Vandermonde Wrong-Sample Blowup):** *Let $f(A) = \mathbf{1}[A \ne \varnothing]$ (2-level OR). For any set $M$ of size $r$, the degree-$K$ truncated Möbius polynomial (which is the **unique** symmetric degree-$K$ subset polynomial agreeing with $f$ on all $|A| \le K$ by Lagrange interpolation) evaluates to*
   $$
   P^{(K)}(M) \;=\; \sum_{j=1}^{\min(r, K)} (-1)^{j-1} \binom{r}{j} \;=\; \begin{cases} 0 & (r = 0), \\ 1 & (1 \le r \le K), \\ 1 - (-1)^K \binom{r - 1}{K} & (r > K). \end{cases}
   $$
   *For a uniform $s$-subset $S \subseteq [N]$ without replacement, $M = |A(S)|$ has $\Pr[M = r] = \binom{N-1-r}{s-1}/\binom{N}{s}$, yielding the exact closed-form Chu–Vandermonde expectation*
   $$
   \mathbb{E}_S\big[|P^{(K)}(S) - 1|\big] \;=\; \frac{1}{\binom{N}{s}} \sum_{r=K+1}^{N-s} \binom{r-1}{K}\binom{N-1-r}{s-1} \;=\; \frac{\binom{N-1}{K+s}}{\binom{N}{s}} \;=\; \frac{N-s}{N}\prod_{j=1}^K \frac{N-s-j}{s+j}.
   $$
   *Hence whenever $s + K \le N/3$, $\mathbb{E}_S[|P^{(K)}(S) - 1|] \ge \frac{1}{2}(\frac{N-s-K}{s+K})^K$ explodes exponentially in $K$ even for $t = 1$ target and 2-level OR (and $\mathbb{E}_S[(P^{(K)}(S)-1)^2]$ explodes at least quadratically faster by Jensen, blocking `pivots.md` §5's squared estimator $Q_z^2$).*
3. **(Exact `gt-product.md` Weighted-Tree Barrier):** *In [sprint/gt-product.md](../../gt-product.md)'s nonnegative comparison-tree mixture, guessing the single winner tuple $(j_1, \dots, j_t) \in [N]^t$ and verifying $j_i \in B_i(S) := A_i(S) \cup \{u^*_i(S)\}$ accepts $\prod_{i=1}^t (|A_i(S)| + 1)$ tuples. When all $t$ targets share a common priority order, the exact moment identity*
   $$
   \mathbb{E}_S\big[(M + 1)^t\big] \;\ge\; t!\,\mathbb{E}_S\!\left[\binom{M+1}{t}\right] \;=\; t!\,\frac{\binom{N+1}{s+t}}{\binom{N}{s}} \;\ge\; \left(\frac{t(N-s-t)}{e(s+t)}\right)^t
   $$
   *forces per-guess weight below $2^{-\alpha t}$ unless $s = \Omega(N)$. Conversely, guessing the entire beat-set $A_i(S)$ without knowing $|A_i(S)|$ locally fails soundness: any proper subset $A'_i \subsetneq A_i(S)$ omitting the true winner still passes every membership check $j \in A_i(S)$.*

*Proof.* All three identities follow directly from Pascal's identity $\binom{r}{j} = \binom{r-1}{j-1} + \binom{r-1}{j}$ and the upper-summation (Chu–Vandermonde) bijection selecting the $(K+1)$-st (resp. $(t+1)$-st) element at position $a + 1$ in a line of $N - 1$ (resp. $N + 1$) elements; verified with exact `Fraction`s in `T2`. $\square$

---

## 3. Theorems 3A–3C — New Power Lower Bounds with Unbounded Real Priority Levels

We now work on [sprint/paired_cells.md](../../paired_cells.md)'s exact private-shift Boolean Convolution embedding mod $N^4$ ($n = \lfloor(N-1)/2\rfloor$, $\lambda = (80\ln(2n))^{-1}$, $\alpha = 1 - 8\lambda$, laws $P_{11}, P_{01}, P_{10}, P_{00}$, and middle-query laws $P_+, P_-$ conditioned on $d_t \ge n/2$). By `paired_cells.md` §"Compressing a real softmax layer", an arbitrary `PosFree.outputGrid` Layer 1 compresses simultaneously to $b$-bit paired cells $(A_t(X), B_t(Y))$, $(A_z(X), B_z(Y))$ with $b = O(H_1 m_1(p_1 + \log(2N)))$ and total simulation error $O(N^{-18})$ under all four laws.

For any input $(X, Y, t)$, sort all $N$ senders in decreasing priority order $z_1 \succ_t z_2 \succ_t \dots \succ_t z_N$, and consider the binary vote sequence $v_t(z_1), \dots, v_t(z_N) \in \{0, 1\}$. Call the length of its initial constant run the **top-run size** ($R_+$ on positives, $R_-$ on negatives). Crucially, we place **no bound on the number of global priority levels** and allow **mixed signs at every global level**—strictly transcending `paired_cells.md` `(8)`'s fixed global single-sign tiers. All three bounds hold for deterministic exact solvers (and randomized solvers with error $\le N^{-9}$ per input).

### 3.1 Theorem 3A — 1-Switch Arbitrary Real Priorities ($R_+, R_- \ge 1$ Unrestricted)

**Theorem 3A.** *Suppose on the private-shift family, for every input $(X, Y, t)$ the sorted vote sequence $v_t(z_1), \dots, v_t(z_N)$ has at most $1$ sign switch ($1^*0^*$ on positives, $0^*1^*$ on negatives; arbitrary $R_+, R_- \ge 1$, arbitrary input-dependent priority cutoffs across unboundedly many mixed-sign global levels). Then*
$$
H_1 m_1\big(p_1 + \log(2N)\big) \;=\; \Omega\!\left(\frac{\sqrt{N}}{\log(2N)}\right). \tag{1}
$$

*Proof.* Fix any single sender $u \in [N]$ (e.g. $u = 1$) and merge $(A_u, B_u)$ into the query cell: $\tilde A_t := (A_t, A_u) \in \{0,1\}^{2b}$, $\tilde B_t := (B_t, B_u) \in \{0,1\}^{2b}$. Let $E_c := \{v_t(u) = c\}$ ($c \in \{0,1\}$) and define the two unions of valid pair-predicates (each depending only on $(\tilde A_t, \tilde B_t, A_z, B_z, t, z)$):
$$
U^{(0)} := \bigcup_{z=1}^N \big\{v_t(u) = 1 \land v_t(z) = 0 \land z \succ_t u\big\}, \qquad
U^{(1)} := \bigcup_{z=1}^N \big\{v_t(u) = 0 \land v_t(z) = 1 \land z \succ_t u\big\}.
$$
Assume $b \le c \lambda n$ for a small absolute constant $c$ (otherwise (1) holds).
1. *Eliminating $E_1$ on negatives:* On positives ($1^*0^*$), no $0$-sender beats any $1$-sender, so $P_+(U^{(0)}) = O(N^{-18})$. On negatives ($0^*1^*$), whenever $v_t(u) = 1$, the true winner $z^*$ satisfies $v_t(z^*) = 0$ and $z^* \succ_t u$, so $E_1 \subseteq U^{(0)}$ up to simulation error. By `paired_cells.md`'s reverse transfer `(10)` (with query cell width $2b$, partitioning $[N]$ into $O(b/\lambda)$ blocks of size $\lfloor c'\lambda n/b\rfloor$), $P_-(E_1) \le P_-(U^{(0)}) + O(N^{-18}) \le O(x N^{-18}) + e^{-\Omega(\lambda n)} = O(N^{-16})$.
2. *Transferring $E_0$ to positives:* Since $E_0 = \neg E_1$ depends solely on $(\tilde A_t, \tilde B_t)$ ($2b$ bits per side), summing `paired_cells.md` Lemma `(11)` over its $\le 2^{4b}$ disjoint rectangles on middle queries ($d_t \ge n/2$, total mass $> 3/4$) yields $1 - O(N^{-16}) \le P_-(E_0) \le 16 P_+(E_0) + 2^{4b}e^{-\Omega(\lambda n)}$, hence $P_+(E_0 \mid d_t \ge n/2) \ge 1/17$ and unconditionally $P_{11}(E_0) \ge \frac{3}{4}\cdot\frac{1}{17} > \frac{1}{25}$.
3. *Packing $U^{(1)}$:* On negatives ($0^*1^*$), no $1$-sender beats any $0$-sender, so $P_{01}(U^{(1)}) + P_{10}(U^{(1)}) = O(N^{-18})$ (unconditionally, without middle-query restriction). On positives ($1^*0^*$), $E_0 \subseteq U^{(1)}$ up to simulation error, so $P_{11}(U^{(1)}) \ge \frac{1}{25} - O(N^{-18}) \ge \frac{1}{30}$. Applying `paired_cells.md` lines 59–106 directly to $U^{(1)}$ (with cell width $2b$, $\gamma = n^{-5}$, missing-mark probability $\le (N/\gamma)\cdot O(N^{-18}) = O(N^{-12})$) forces $a = 8(2b + \lceil\log_2(10N)\rceil) = \Omega(\lambda\sqrt{n})$, proving (1). $\square$

*(Remark: As verified in `T3b`, even simple secret-offset priority rules $\pi_t(z) = M(X,Y) + \mathbf{1}[v_t(z)=f_t]$ create $\Omega(2^b)$ mixed-sign global tiers, making `paired_cells.md` `(8)` completely inapplicable while Theorem 3A still gives the full square-root exponent.)*

### 3.2 Theorem 3B — Asymmetric Top-$R_-$ Consensus (Unbounded Switches on Negatives) via Shared-Prefix Packing

**Theorem 3B.** *Suppose on the private-shift family, positives are $1^*0^*$ (any $R_+ \ge 1$), while negatives allow **unboundedly many sign switches** ($0^{R_-} 1^* 0^* 1^* \cdots$) with top $0$-run size at least $R_- \in [1, N]$. Then*
$$
H_1 m_1\big(p_1 + \log(2N)\big) \;=\; \Omega\!\left(\min\!\left\{\frac{\sqrt{N}}{\log(2N)},\; \frac{R_-}{\log^2(2N)}\right\}\right). \tag{2}
$$
*(In the abstract $b$-bit paired-cell model, $b + \log_2(10N) = \Omega(\min\{\sqrt{N}/\log(2N),\ R_-/\log^2(2N)\})$.)*

*Proof.* Set $s := \lceil 20 N \ln N / R_-\rceil$. If $s > N$ (i.e. $R_- \le 20\ln N$) or $s b > c \lambda n$ ($c = 1/1000$), then (2) holds immediately (since $H_1 m_1(p_1 + \log(2N)) \ge \log(2N)$). Otherwise $s \le N$ and $s b \le c \lambda n$.

Sample a uniform $s$-subset $S \subseteq [N]$ without replacement, and let $u^*_t(S) := \arg\max_{u \in S} \pi_t(u)$ and $U^{(1)}(S) := \bigcup_{z=1}^N \{v_t(u^*_t(S)) = 0 \land v_t(z) = 1 \land z \succ_t u^*_t(S)\}$. On every negative input, $S$ misses the top $0$-run with probability $\le (1 - R_-/N)^s \le N^{-20}$; whenever $S$ hits the top $0$-run, $v_t(u^*_t(S)) = 0$ and **no** $1$-sender beats $u^*_t(S)$ (regardless of switches below the top run!). Averaging over $S$ fixes a deterministic $S^* \subseteq [N]$ of size $s$ with
$$
P_-(v_t(u^*_t(S^*)) = 1) \le O(N^{-18}), \qquad P_{01}(U^{(1)}(S^*)) + P_{10}(U^{(1)}(S^*)) \le O(N^{-18}).
$$
Since $E_0(S^*) := \{v_t(u^*_t(S^*)) = 0\}$ depends only on $(A_{S^*}, B_{S^*}, A_t, B_t)$ ($(s+1)b \le 2c\lambda n$ bits per side), summing Lemma `(11)` over its $\le 2^{2(s+1)b}$ disjoint rectangles yields $P_+(E_0(S^*) \mid d_t \ge n/2) \ge 1/17$, hence $P_{11}(E_0(S^*)) > 1/25$. On positives ($1^*0^*$), $E_0(S^*) \subseteq U^{(1)}(S^*)$ up to simulation error, so $P_{11}(U^{(1)}(S^*)) \ge 1/30$.

**Shared-Prefix Packing.** Crucially, $(A_{S^*}(X), B_{S^*}(Y))$ is a **single** $sb$-bit prefix shared across all $2n$ queries and $N$ workers (not $2n$ separate $sb$-bit cells!). Mark an allowed Alice index $i$ at $(t, z)$ if $\Pr_*[X_i = 1 \mid M_A, A_{S^*}, A_t, A_z] \ge 1 - \gamma$ ($\gamma = n^{-5}$), and symmetrically for Bob. Unmarked claims under $P_{11}$ still have probability $\le (N/\gamma)(P_{01}+P_{10}) = O(N^{-12})$. Set $a := 8(b + \lceil\log_2(10N)\rceil)$ (independent of $s$!). For any $k \ge 1$ cells $C$, $(A_{S^*}, A_C)$ carries at most $(s+k)b$ bits, so the union bound over all $k \ge 1$, all $\le (2n+N)^k$ choices of $C$, and all $2^{(s+k)b}$ strings that $> a(s+k)$ specified active bits are $1$ is
$$
\sum_{k \ge 1} (2n+N)^k 2^{(s+k)b} 2^{-a(s+k)} \;=\; 2^{(b-a)s}\sum_{k \ge 1}\big((2n+N)2^{b-a}\big)^k \;=\; O(N^{-2}) \qquad (\text{verified in T3a}).
$$
Keeping degree threshold $D = \sqrt{n}$ ($\rho = 1/\sqrt{n}$) on the capacity-good event:
- *Infrequent workers* (degree $< \sqrt{n}$): $\sum_i l_i / (4n) \le \mathbb{E}[\#\text{marked } i] \le a(s + (2n+N)/\sqrt{n}) \le a(s + 4\sqrt{n}) \implies \frac{\sum l_i}{n^2} \le \frac{4a(s + 4\sqrt{n})}{n}$.
- *Popular workers* (degree $\ge \sqrt{n}$): every worker set $Z$ satisfies $|\bigcup_{z \in Z} I_z| \le 2a(s + |Z| + 2\sqrt{n})$. Greedily selecting workers adding $> 4a$ new indices picks $k < s + 2\sqrt{n}$ workers, whose union $U$ has size $|U| \le 4a(s + 2\sqrt{n})$, while $|I_z \setminus U| \le 4a$.
- *Simultaneous residual popularity:* unchanged at $O(a^2/(\lambda^2 n))$.

Summing with the $2/\lambda$ forced-slot factor gives $\frac{1}{31} \le O\big(\frac{a(s + \sqrt{n})}{\lambda n} + \frac{a^2}{\lambda^2 n}\big)$, forcing $a = \Omega(\min\{\lambda\sqrt{n},\ \lambda n / s\}) = \Omega(\min\{\sqrt{N}/\log(2N),\ R_-/\log^2(2N)\})$. Since $H_1 m_1(p_1 + \log(2N)) \ge \log(2N)$, this proves (2). $\square$

### 3.3 Theorem 3C — Asymmetric Top-$R_+$ Consensus (Unbounded Switches on BOTH Sides!)

**Theorem 3C.** *Suppose Layer 2 has **unboundedly many priority levels** and **unboundedly many sign switches on BOTH positives and negatives**, with **arbitrary $R_- \ge 1$** on negatives. If on positive inputs of a **single fixed shift** $t = n - 1$ (plain $\mathrm{DISJ}_n$, $N = 2n+1$, laws $P_+, P_-$) the top $1$-run has size at least $R_+ \in [1, N]$, then*
$$
H_1 m_1\big(p_1 + \log(2N)\big) \;=\; \Omega\!\left(\frac{R_+}{\log^2(2N)}\right). \tag{3}
$$
*(In the abstract $b$-bit model, $b = \Omega(R_+/\log^2(2N))$ with no additive $\log N$ term. Moreover, for $H_2$ independent argmax heads with two-sided top run $\ge R$ on both positives and negatives, sampling $s = \lceil C N \ln(2 H_2)/R \rceil$ hits all $H_2$ top runs simultaneously and forces $H_1 m_1 p_1 = \Omega(R/\log(2H_2))$ via `gt-product.md`.)*

*Proof.* Set $s := \lceil 20 N \ln N / R_+ \rceil$. If $s > N$ or $s b > c \lambda n$ ($c = 1/1000$), (3) holds immediately. Otherwise $s \le N$ and $s b \le c \lambda n$. Sample a uniform $s$-subset $S \subseteq [N]$ and put $U^{(0)}(S) := \bigcup_{z=1}^N \{v_t(u^*_t(S)) = 1 \land v_t(z) = 0 \land z \succ_t u^*_t(S)\}$. On every positive input, $S$ hits the top $1$-run of size $\ge R_+$ except with probability $\le N^{-20}$, in which case $v_t(u^*_t(S)) = 1$ and no $0$-sender beats $u^*_t(S)$. By averaging over $S$, fix $S^*$ with $P_+(v_t(u^*_t(S^*)) = 0) \le O(N^{-18})$ and $P_+(U^{(0)}(S^*)) \le O(N^{-18})$.

On **every** negative input (with **zero** switch restriction and even $R_- = 1$!), whenever $v_t(u^*_t(S^*)) = 1$, the true winner $z^*$ has $v_t(z^*) = 0 \ne v_t(u^*_t(S^*))$ and thus $z^* \succ_t u^*_t(S^*)$, witnessing $U^{(0)}(S^*)$. Partition $[N] \setminus S^*$ into $g = O(b/\lambda)$ blocks $G_a$ of size $\le \lfloor c\lambda n/b \rfloor$; each block combined with $S^*$ and $t$ carries at most $(2c\lambda n + b) \le 3c\lambda n$ bits per side. Applying Lemma `(11)` to each block and summing over $g$ blocks gives
$$
P_-(v_t(u^*_t(S^*)) = 1) \;\le\; P_-(U^{(0)}(S^*)) + O(N^{-18}) \;\le\; 16 g \cdot O(N^{-18}) + g e^{-\Omega(\lambda n)} \;=\; O(N^{-16}),
$$
so $P_-(v_t(u^*_t(S^*)) = 0) \ge 1 - O(N^{-16})$. Applying Lemma `(11)` directly to the $(s+1)b$-bit event $\{v_t(u^*_t(S^*)) = 0\}$ yields $P_+(v_t(u^*_t(S^*)) = 0) \ge \frac{1}{17}$, contradicting $O(N^{-18})$. Hence $s b > c \lambda n$, proving (3). $\square$

*(Sanity check against Theorem 1: on unique-hit `actual.md` §2 inputs, Theorem 1 has $R_+ = 1$, where (3) gives $\Omega(1/\log^2 N)$, fully consistent. Conversely, Theorem 3C shows that broadcasting a single hit to $R_+$ Layer-1 senders requires $\Omega(R_+/\log^2 N)$ Layer-1 cost.)*

---

## 4. Theorem 4 — Exact Phase-Transition & Structural Barriers for the Open Frontier

Theorems 3A–3C isolate the exact remaining open frontier as: **$R_+ = O(1)$, $R_- = O(1)$, and $\ge 2$ input-dependent sign switches on positives**. Three explicit barriers explain why all current sampling, threshold-coupling, and block-merging techniques stop right at this threshold:

**Theorem 4 (Exact Barriers).**
1. **(Shifted-Rank Coupling Barrier right above Theorem 3A):** *Consider the exact priority distributions (with $R \sim \mathrm{Unif}\{N, \dots, M-1\}$, $M \gg N$):*
   - *Positives ($2$ switches, $1^1 0^1 1^{N-2}$): priorities $R+1, R, R-1, \dots, R-(N-2)$ with votes $1, 0, 1, \dots, 1$.*
   - *Negatives ($1$ switch, $0^1 1^{N-1}$, or $3$ switches, $0^1 1^1 0^1 1^{N-3}$): priorities $R, R-1, \dots, R-(N-1)$ with votes $0, 1, \dots, 1$ (or $0, 1, 0, 1, \dots, 1$).*

   *Then: (i) the winner is $100\%$ exact; (ii) for **every** fixed threshold $\tau \in \mathbb{R}$, $P_+(U_\tau^-) = P_-(U_\tau^-)$ and $|P_+(U_\tau^+) - P_-(U_\tau^+)| \le 2/(M - N)$, obeying every fixed-threshold transfer inequality `(10)` at $x = 2$; (iii) for any $s$-sample $S$ ($s \ll N$), $P_+(U^{(0)}(S)), P_-(U^{(0)}(S)) = 1 - O(s/N)$, while $P_+(U^{(1)}(S)) \le s/N \ll a s/(\lambda n)$ (evading shared-prefix packing even when $P_-(U^{(1)}(S)) = 0$; and for $0^1 1^1 0^1 1^{N-3}$, $P_-(U^{(1)}(S)) = P_+(U^{(1)}(S)) \pm O(s/N^2)$) (verified in `T4a`).*
2. **(Super-Worker Blocking Barrier):** *Any argument on Boolean convolution that partitions the $N = 2n$ workers into $g = O(b/\lambda)$ blocks of $m = \frac{2nb}{g} = \frac{\lambda n}{500}$ bits per party and treats each block as a black-box super-worker cannot prove $b = \omega(\log n)$: once $b \ge 250/\lambda = O(\log n)$, $g = 1000 b/\lambda \le 4b^2$ super-workers of $m \ge n/(2b)$ bits satisfy $g m^2 \ge n^2$ and therefore solve all $n$ shifts of Boolean convolution with zero error using **2-level OR** (verified in `T4b` at $n = 10^{15}$, where $1 \le g \le 2n$ and $m \ge 10^8$).*
3. **(Multi-Shift Menu Blowup vs. Public-Target Bipartite Matrix-DISJ):** *Simultaneously compressing `PosFree.outputGrid` Layer 1 across $t$ varying private cyclic shifts ([sprint/AB/ShiftProduct/REPORT.md](../ShiftProduct/REPORT.md) Lemma 1) without fixing $D_{-i}$ faces an $n^t$ target-sum menu in the Layer-1 denominator, costing $\Omega(t\log N)$ bits per cell. To escape both Theorem 1's alignment collapse, 1D Fourier ($b = 6\log_2 n$ on convolution), and menu blowup simultaneously, **Bipartite Matrix-DISJ (BMM)** embeds $X, Y \in (\{0,1\}^n)^t$ and all $t^2$ public targets $T_{a,b}$ mod $N^4$ ($N = 2tn + t^2$, $P = 2n$, $Q = 2tn$, $K = 4t^2 n$; $A_{a,u} = (1/7)K + aP + u$, $B_{b,v} = (3/10)K + bQ - v$, $T_{a,b} = -4K - aP - bQ$, verified in `T4c`): it has menu size $1$, zero correlation loss ($\alpha = 1$) on product laws, and every private row has $t$ mates. Proving $b = n^{\Omega(1)}$ for unbounded-priority Layer-2 winner on BMM (or on `paired_cells.md` at $1^1 0^1 1^{N-2}$ vs $0^1 1^{N-1}$) remains open and requires a genuinely new tool that separates single-winner $\arg\max$ from arbitrary linear thresholds without fixed global tiers or black-box block merging.*

---

## 5. Artifacts

- [REPORT.md](REPORT.md) — this report.
- [verify_winner.py](verify_winner.py) — stdlib-only deterministic verification script (`T1`–`T4`).
- [tests.txt](tests.txt) — captured output (all 4 test suites passing).
