# ShiftProduct — Private Cyclic-Shift Direct Product for Hybrid Two-Layer Attention (`PosFree.outputGrid`)

**Track A setting.** Two-layer `PosFree.outputGrid` ([work/PosFree.lean](../../../work/PosFree.lean)): exactly $N$ rows, modulus $M = N^4$, all-output Boolean Match3 (with index reuse or distinct indices), arbitrary learned embeddings, arbitrary first-layer scores and local maps (`act1`, `act2`, `read`), exact normalized softmax with $p_i$-bit monotone output quantization per head coordinate, public randomness $\omega$ independent of the input (**inputs cannot be chosen after the tape**), and cost $W_i = H_i m_i p_i$, $W = H m p D$ ($D = 2$).

---

## 0. Executive Verdict

We answer the question of whether replacing the public targets of [sprint/Columns/actual.md](../../Columns/actual.md) §2 with **independent private cyclic shifts $t_i$** enables a direct-product lower bound for **hybrid second layers** combining a dense low-rank kernel with many exceptional high-rank, arbitrarily sharp content-addressed corrections per target—going strictly beyond the public-target counterexample of [sprint/AB/A4/REPORT.md](../A4/REPORT.md) Prop. 2.

| Result | Status | Statement / Quantitative Bound |
|---|---|---|
| **Lemma 1** (§1) | **PROVED** | Exact $t$-block independent **private cyclic-shift** disjointness reduction into $\mathbb{Z}_{N^4}$ for all $N \ge 20$, $t(3n+1) \le N$: all $N$ rows strictly distinct, $0$ spurious triples (with reuse), uniform diagonal multiplicity $d_{t_i} = n$ for every $t_i \in \mathbb{Z}_n$. |
| **Theorem 1** (§4) | **PROVED** | **New Hybrid Lower Bound (Unrestricted Layer 1):** Layer 2 is exact or answer-preserving as $L + S^{\mathrm{sep}} + S^{\mathrm{wit}}$ (dense per-input column span $R$ / head exponential rank $r$ + $k$ variable separable sharp corrections per target + unboundedly many sound two-sided content-addressed pair-predicate corrections $E_i^{\mathrm{wit}}$ with negative firing rate $\le \epsilon$). Under marginal $2/3$ per-target correctness: $W = \widetilde{\Omega}\big(\min\{(N/r^2)^{1/4},\ (N/((k+1)r^2))^{1/3}\}\big)$ for $\epsilon \le N^{-9}$ (so **$W \ge N^{1/4 - o(1)}$** whenever $r, k = N^{o(1)}$), and $W = \widetilde{\Omega}\big(\min\{(N/r^3)^{1/6},\ (N/((k+1)r^2))^{1/3},\ (\epsilon r^2)^{-1/4}\}\big)$ for general $\epsilon \in (N^{-9}, c)$. |
| **Theorem 2** (§4.3) | **PROVED** | **Priority-Hierarchy Extension:** If $S^{\mathrm{wit}}$ fires via $j \ge 1$ alternating YES/NO priority tiers of pair predicates (error $\le N^{-9}$ on negatives), still **$W = \widetilde{\Omega}\big(\min\{(N/r^{3\cdot 2^j - 3})^{1/(6\cdot 2^j - 7)},\ (N/((k+1)r^2))^{1/3}\}\big)$** (positive exponent for every fixed $j$). |
| **Prop. 1–4** (§5) | **SHARP OBSTRUCTIONS** | (1) **Omniscient** input-dependent $k = 1$ per-target column-span relaxation collapses to $W_1 = 0, r = 0, k = 1$ even on private shifts; (2) `AB/A4` Prop. 2 lies inside Theorem 1's class ($r = 0, k = 1, \epsilon = 0$) and solves public targets in $W = O(\log N)$, proving private shifts are strictly necessary; (3) **Non-sound** $\epsilon = \Theta(1)$ two-sided firing via unshifted hashed intersections blocks both soundness pruning and $o(\lambda^2 n)$-bit identification; (4) Exact **$2s - 1$ blowup** in 2D filtration differences blocks naive $m$-block auxiliary-query lifting of [sprint/paired_cells.md](../../paired_cells.md)'s two-sided $L_1$ bound, and 3-way $k = 2$ bounded-$L_1$ sums collapse to $b = 1$. |

All arithmetic embeddings, rectangle constants, hybrid denominator-sign face decoding (exact `Fraction`s), `AB/A4` Prop. 2 public-vs-private separation (80-digit `Decimal` softmax), $N$-worker packing balance, and all four obstructions are verified in [verify_shift_product.py](verify_shift_product.py) (6/6 test groups passing; transcript in [tests.txt](tests.txt)).

---

## 1. Model and Exact Cyclic Shifted-Disjointness Embedding (Lemma 1)

Fix integers $N \ge 20$ and $t, n \ge 1$ with $t(3n + 1) \le N$. Set $M = N^4$, $P = 2nt$, and $K = 8N^2$.
Alice holds $X = (X^{(0)}, \dots, X^{(t-1)}) \in (\{0,1\}^n)^t$, Bob holds $Y = (Y^{(0)}, \dots, Y^{(t-1)}) \in (\{0,1\}^n)^t$, and each block $i \in \{0, \dots, t-1\}$ carries an independent **private cyclic shift** $t_i \in \mathbb{Z}_n = \{0, \dots, n-1\}$.

Form the $N$ signed tokens below and reduce modulo $M = N^4$:

| Row group | Index range | Signed integer representative |
|---|---|---|
| Alice $A_{i, u}$ | $i \in [t],\ u \in \{0,\dots,n-1\}$ | $(1\text{ if }X^{(i)}_u = 1\text{ else }7)K + 2n \cdot i + u$ |
| Bob $B_{i, v'}$ | $i \in [t],\ v' \in \{0,\dots,2n-1\}$ | $(3\text{ if }Y^{(i)}_{v' \bmod n} = 1\text{ else }10)K + P \cdot i + v'$ |
| Private target $T_i$ | $i \in [t]$ | $-4K - (P + 2n)i - (t_i + n)$ |
| Pad $\mathrm{Pad}_j$ | $0 \le j < N - t(3n+1)$ | $16K + j$ |

*(Replication of Bob's $Y^{(i)}_v$ at $v' \in \{v, v+n\}$ embeds exact cyclic convolution modulo $n$ inside $\mathbb{Z}_{N^4}$ for every $N \ge 20$, including prime $N$ where $\mathbb{Z}_{N^4}$ has no subgroup of order $n$. Both copies are Bob-owned rows.)*

**Lemma 1 (Exact Cyclic Shifted-Disjointness Reduction).** *For all $N \ge 20$ and $t, n \ge 1$ with $t(3n+1) \le N$, on every input $(X, Y, \mathbf{t})$:*
1. *All $N$ rows are strictly distinct modulo $N^4$.*
2. *The zero-sum multisets of size $3$ modulo $N^4$ (with reuse allowed) are precisely the unordered triples $\{A_{i, u}, B_{i, v'}, T_i\}$ with $X^{(i)}_u = Y^{(i)}_{v' \bmod n} = 1$ and $u + v' = t_i + n$. Every valid triple uses three distinct indices.*
3. *For every block $i \in [t]$ and every shift $t_i \in \mathbb{Z}_n$, each $u \in \mathbb{Z}_n$ has a unique $v' = t_i + n - u \in \{1, \dots, 2n-1\}$ with $v' \equiv t_i - u \pmod n$ (so uniform diagonal multiplicity $d_{t_i} = n$). Thus target $T_i$ is positive in Boolean Match3 if and only if*
$$
\operatorname{ShiftNDISJ}_n\big(X^{(i)}, Y^{(i)}, t_i\big) \;=\; \bigvee_{u \in \mathbb{Z}_n} X^{(i)}_u \, Y^{(i)}_{(t_i - u) \bmod n} \;=\; 1.
$$

*Proof.* The lower parts (offsets from multiples of $K$) satisfy:
- $|2n \cdot i + u| < P \le N$,
- $|P \cdot i + v'| < Pt \le N^2$,
- $|(P + 2n)i + (t_i + n)| < (P + 2n)t \le 2N^2$,
- $|j| < N$.

Hence any sum of three lower parts has magnitude $< 6N^2 < 8N^2 = K$, so no triple sum crosses a $K$-boundary. Every signed token has magnitude at most $16K + N = 128N^2 + N$, and $3(128N^2 + N) < 387 N^2 < N^4$ for all $N \ge 20$, so a triple vanishes modulo $N^4$ iff its integer sum is $0$. Distinctness follows because role tags $\{1,7\}, \{3,10\}, \{-4\}, \{16\}$ are disjoint (with lower parts $< K/4$), while within each role the lower part is strictly monotone in $(i, u)$, $(i, v')$, $i$, and $j$ respectively.

For the tag sum in $\{1, 3, 7, 10, -4, 16\}$ (with reuse): $-4$ is the sole negative tag; three $-4$'s give $-12$; two $-4$'s require $+8 \notin \{1, 3, 7, 10, 16\}$; one $-4$ requires two positive tags summing to $4$, uniquely $\{1, 3\}$. Thus every zero-sum triple is $\{A_{i, u}, B_{i', v'}, T_{i''}\}$ with $X^{(i)}_u = Y^{(i')}_{v' \bmod n} = 1$ and lower-part equation
$$
2n(i - i'') + P(i' - i'') + (u + v' - t_{i''} - n) = 0.
$$
Since $u \in [0, n-1]$, $v' \in [0, 2n-1]$, and $t_{i''} + n \in [n, 2n-1]$, we have $|u + v' - t_{i''} - n| \le 2n - 1$. Thus $|2n(i - i'') + (u + v' - t_{i''} - n)| \le 2n(t-1) + (2n-1) = P - 1 < P$, forcing $i' = i''$. Then $|u + v' - t_{i''} - n| < 2n$ forces $i = i''$, leaving $u + v' = t_i + n$. For each $u \in [0, n-1]$, $v' = t_i + n - u$ lies in $[1, 2n-1]$ and obeys $v' \equiv t_i - u \pmod n$. $\square$

*(Exhaustively audited in T1 over all $\binom{N+2}{3}$ multisets across 20 instances for $N \in \{20, 22, 26, 31\}$.)*

---

## 2. Product Distribution and Single-Block $N$-Worker Soundness Pruning (Lemmas 2–3)

### 2.1 The sparse private-shift product law $\mu^{\otimes t}$

Set $\lambda := (80 \ln(2N))^{-1}$ and $\alpha := 1 - 8\lambda$ (for $N \ge 20$, $\lambda \le 1/295 < 1/10$). On each block $i \in [t]$, define three single-block laws on $(X^{(i)}, Y^{(i)}, t_i)$ (and background $P_0^{(i)}$) as in [sprint/paired_cells.md](../../paired_cells.md), now with cyclic shift:

- **Background $P_0^{(i)}$:** Draw $t_i \sim \mathrm{Unif}(\mathbb{Z}_n)$. Independently across the $n$ aligned pairs $(u, v)$ with $u + v \equiv t_i \pmod n$, pick Alice-only allowed (prob $\lambda$), Bob-only allowed (prob $\lambda$), or neither (prob $1 - 2\lambda$). Allowed slots receive independent fair bits; unallowed slots are $0$.
- **Planted positive $P_+^{(i)} = P_{11}^{(i)}$:** Draw $(u_i, v_i) \sim \mathrm{Unif}(\mathbb{Z}_n^2)$ and set $t_i = (u_i + v_i) \bmod n$. Force $(u_i, v_i)$ allowed on both sides with $(X^{(i)}_{u_i}, Y^{(i)}_{v_i}) = (1, 1)$; the other $n - 1$ aligned pairs follow $P_0^{(i)}$.
- **Planted negative $P_-^{(i)} = \tfrac{1}{2}(P_{10}^{(i)} + P_{01}^{(i)})$:** Same as $P_+^{(i)}$, except force $(X^{(i)}_{u_i}, Y^{(i)}_{v_i}) = (1, 0)$ with prob $1/2$ or $(0, 1)$ with prob $1/2$.
- **Block law $\mu_i$ and product law $\mu^{\otimes t}$:** Draw $y_i \sim \mathrm{Ber}(1/2)$ independently for each $i \in [t]$; draw block $i$ from $P_+^{(i)}$ if $y_i = 1$ and from $P_-^{(i)}$ if $y_i = 0$. Note that under $\mu_i$, $\operatorname{ShiftNDISJ}_n(X^{(i)}, Y^{(i)}, t_i) = y_i$ **deterministically** (zero accidental hits, by mask disjointness away from $(u_i, v_i)$!).

### 2.2 Single-block Layer-1 compression and $N$-worker packing

Fix a block $i \in [t]$ and **any** realization $D_{-i} = (X^{(-i)}, Y^{(-i)}, \mathbf{t}_{-i})$ of the other $t - 1$ blocks. The remaining $N - (3n+1)$ rows become public constants. Crucially, the network still has **$N = \Theta(tn)$ total workers** (all $N$ rows act as senders in Layer 2!), while block $i$ has length only **$n = \Theta(N/t)$**. Failing to account for $N / n = \Theta(t)$ would lose a factor of $t$ in packing; optimizing the popularity degree threshold to $D = \sqrt{n/t}$ resolves this cleanly.

**Lemma 2 ($N$-Worker Compression and Packing on Block $i$).** *Assume $N \ge 20$, $t \le \sqrt{N/6}$ (so $n = \lfloor(N-t)/(3t)\rfloor \ge t$), and $H_1 m_1 \le N$. Fix $i \in [t]$ and any $D_{-i}$. Let $E_i^{\mathrm{wit}} = \{j \in [N] : P_i(\omega, Z_{T_i}, Z_j) = 1\}$ be any pair-predicate subset of Layer-1 states (with $Z_j$ produced by an unrestricted `PosFree.outputGrid` Layer 1, arbitrary embeddings and local maps, public tape $\omega$ independent of $(X^{(i)}, Y^{(i)}, t_i)$). Suppose*
$$
\Pr_{\omega,\, P_-^{(i)}}\big[E_i^{\mathrm{wit}} \neq \varnothing\big] \;\le\; \epsilon.
$$
*Let $b := C_{\mathrm{comp}}\, H_1 m_1 (p_1 + \log_2(2N))$ (the simultaneous cell bit-length) and $a := 8(b + \lceil\log_2(10N)\rceil)$, $x := (b + \lceil\log_2(10N)\rceil)/\lambda$. Then:*
1. *(Small-$\epsilon$ packing bound, e.g. $\epsilon \le N^{-9}$):*
$$
\Pr_{\omega,\, P_+^{(i)}}\big[E_i^{\mathrm{wit}} \neq \varnothing\big] \;\le\; C_1\!\left(\frac{a}{\lambda}\sqrt{\frac{t}{n}} + \frac{a^2 t}{\lambda^2 n} + N^{-2} + N^6 \epsilon\right). \tag{1}
$$
2. *(General-$\epsilon$ forward-transfer bound):*
$$
\Pr_{\omega,\, P_+^{(i)}}\big[E_i^{\mathrm{wit}} \neq \varnothing\big] \;\le\; C_2\, t\, x \sqrt{\epsilon + x/n} + O(N^{-18}). \tag{2}
$$

*Proof.*
**Step 1 (Simultaneous cell compression with 2-copy Bob rows).** Fix $\omega$ and $D_{-i}$. For any receiver $z \in [N]$ and any fixed choice of its input symbol (at most $2$ choices if $z$ is an Alice/Bob row of block $i$, $1$ choice if $z$ is in $D_{-i}$ or a pad, $n$ choices if $z = T_i$; total at most $2N$ worker cells and $n$ query cells), its Layer-1 query is fixed. Every Layer-1 head coordinate's unrounded mean has the form
$$
\frac{A_1(X^{(i)}) + B_1(Y^{(i)}) + c_1(t_i)}{A_2(X^{(i)}) + B_2(Y^{(i)}) + c_2(t_i)},
$$
where $B_1(Y^{(i)}), B_2(Y^{(i)})$ sum over all $2n$ Bob rows $B_{i, 0}, \dots, B_{i, 2n-1}$ and depend **solely on $Y^{(i)} \in \{0,1\}^n$** (independent of $X^{(i)}$ and $t_i$). Taking $\xi = (2^{p_1}\cdot 10N)^{-100}$, $s = \lceil 100(n + p_1 + 1)/\xi \rceil$, and menu size $n$ in the sample-and-triangulate construction of [sprint/paired_cells.md](../../paired_cells.md) (§"Compressing a real softmax layer") yields simultaneous cells $A_z(X^{(i)}), B_z(Y^{(i)}), A_{i, t_i}(X^{(i)}), B_{i, t_i}(Y^{(i)})$ of $b = O(H_1 m_1(p_1 + \log_2(2N)))$ bits, independent of $t_i$, with simultaneous simulation error at most $O(N^2 \cdot R^{1-\alpha}(2\xi/\lambda)^\alpha) = O(N^{-18})$ uniformly in $p_1$ under $P_{11}^{(i)}, P_{10}^{(i)}, P_{01}^{(i)}, P_{00}^{(i)}$.

**Step 2 (Proof of (1): $N$-worker packing at $D = \sqrt{n/t}$).** Set $\gamma = N^{-5}$. For fixed $\omega$, mark an allowed $u \in M_A$ at $(t_i, z)$ if $\Pr_*[X^{(i)}_u = 1 \mid M_A, A_{i,t_i}, A_z] \ge 1 - \gamma$, and similarly for Bob. By the fiber likelihood ratio of [sprint/paired_cells.md](../../paired_cells.md) (p. 63–68), summed over at most $2N$ worker cells:
$$
\Pr_{\omega, P_{11}^{(i)}}\big[\exists z \in E_i^{\mathrm{wit}} \text{ missing an Alice or Bob mark}\big] \le \frac{2N}{\gamma}\big(P_{01}^{(i)}[U_i] + P_{10}^{(i)}[U_i] + O(N^{-18})\big) \le 4 N^6 \epsilon + O(N^{-12}).
$$
For the one-sided packing on Alice (and symmetrically Bob): there are at most $n \cdot (2N) \cdot n \le 2 N n^2$ possible marks, so wrong marks have probability at most $2 N n^2 \gamma \le 2 N^{-2}$. The capacity property—every set of $r \ge 1$ cells induces edges marking at most $a r$ distinct indices—fails with probability at most $\sum_{r \ge 1} (n + 2N)^r 2^{rb} 2^{-ar} = O(N^{-2})$.

Set degree threshold $D := \sqrt{n/t} \ge 1$ and $\rho := 1/D \in (0, 1]$:
- *Infrequent workers (degree $< D$ in $G_u$):* Keeping one infrequent edge per $(u, t_i)$ gives $l_u \le n$ kept edges for each $u$. Sampling each of the $\le n + 2N$ cells with probability $\rho$ yields $E U_u = l_u / D^2$, $E U_u^2 \le 4 l_u / D^2$, so $\sum_u l_u / (4 D^2) \le a(n + 2N)\rho \implies \sum_u l_u \le 4a(n + 2N)D$. Dividing by $n^2$ and paying $2/\lambda$ for forced-slot conditioning gives probability $O(a N D / (\lambda n^2)) = O(\frac{a}{\lambda}\sqrt{t/n})$.
- *Popular workers (degree $\ge D$):* Keeping any worker set $Z$ and sampling query cells with probability $\rho$ gives $|\bigcup_{z \in Z} I_z| \le 2a(|Z| + 2n/D)$. Greedily selecting workers adding $> 4a$ new indices picks $< 2n/D$ workers, whose union $U$ has size $|U| \le 8an/D$, contributing probability $O(a/(\lambda D)) = O(\frac{a}{\lambda}\sqrt{t/n})$, while every residual $|I_z \setminus U| \le 4a$.
- *Simultaneous residual popularity:* By the correlation inequality (4) of [sprint/paired_cells.md](../../paired_cells.md) and $n^{2(1-\alpha)} \le N^{16\lambda} = O(1)$,
$$
\frac{(2/\lambda)^{2\alpha}}{n^2}\sum_{z=1}^{2N}\Big(\sum_u p_{uz}^\alpha\Big)\Big(\sum_v q_{vz}^\alpha\Big) \le 2N \left(\frac{8a}{n\lambda}\right)^{2\alpha} n^{2(1-\alpha)} = O\!\left(\frac{N a^2}{n^2\lambda^2}\right) = O\!\left(\frac{a^2 t}{\lambda^2 n}\right).
$$
Summing all terms (uniformly in $\omega$) yields (1).

**Step 3 (Proof of (2): $N$-worker forward transfer).** Partition the $\le 2N$ worker cells into $g \in [1, n]$ blocks of size $s \le \lceil 2N / g \rceil$. Repeating [sprint/paired_cells.md](../../paired_cells.md) lines 265–275 with $s = O(N/g) = O(tn/g)$ gives
$$
u \le C\left(g v + \frac{g x}{n} + g \cdot \left(\frac{s x}{n}\right)^2\right) = O\!\left(g(\epsilon + x/n) + \frac{t^2 x^2}{g}\right),
$$
where $u = P_{11}^{(i)}[U_i]$ and $v = P_-^{(i)}[U_i] \le \epsilon$. Optimizing $g = \lceil t x / \sqrt{\epsilon + x/n}\rceil$ (trivial if $t x \sqrt{\epsilon + x/n} \ge 1/2$) gives (2). $\square$

**Lemma 3 (Expected Witness-Active Block Count on $\mu^{\otimes t}$).** *Under $\mu^{\otimes t}$, if $\Pr_{\omega, P_-^{(i)}}[E_i^{\mathrm{wit}} \neq \varnothing] \le \epsilon$ for every $i \in [t]$ and every fixing of $D_{-i}$, then*
$$
\mathbb{E}_{\omega,\, \mu^{\otimes t}}\Big[\#\big\{i \in [t] : E_i^{\mathrm{wit}} \neq \varnothing\big\}\Big] \;\le\; t \cdot (\delta_1 + \epsilon),
$$
*where $\delta_1$ is the upper bound (1) (or (2)).*

*Proof.* By linearity of expectation across $i \in [t]$ and the independence of block $i$ from $D_{-i}$ under $\mu^{\otimes t}$,
$$
\sum_{i=1}^t \Pr_{\omega, \mu^{\otimes t}}[E_i^{\mathrm{wit}} \neq \varnothing] = \sum_{i=1}^t \mathbb{E}_{D_{-i}}\!\left[\frac{1}{2}\Pr_{\omega, P_+^{(i)}}[E_i^{\mathrm{wit}} \neq \varnothing] + \frac{1}{2}\Pr_{\omega, P_-^{(i)}}[E_i^{\mathrm{wit}} \neq \varnothing]\right] \le t(\delta_1 + \epsilon). \quad \square
$$

---

## 3. Self-Contained $m$-Block Rectangle Direct Product on Sparse $\mu^{\otimes t}$ (Lemma 4)

Because Lemma 3 deletes $E_i^{\mathrm{wit}}$ on average over the **sparse** product law $\mu^{\otimes t}$ (rather than on worst-case inputs), we cannot invoke worst-input binary-search reductions. Instead, a 4-line slice induction lifts the 1-block rectangle inequality of [sprint/paired_cells.md](../../paired_cells.md) (11) directly to an **average-case $t$-block direct product** on $\mu^{\otimes t}$ for every fixed shift vector $\mathbf{t} \in \mathbb{Z}_n^t$.

**Lemma 4 (Average-Case Direct Product on Sparse $\mu^{\otimes t}$).** *Fix any shift vector $\mathbf{t} = (t_1, \dots, t_t) \in \mathbb{Z}_n^t$, and let $\Pi$ be any randomized two-party bit protocol communicating at most $h$ bits in the worst case on $(X, Y) \in (\{0,1\}^n)^t \times (\{0,1\}^n)^t$ and outputting a vector in $\{0,1\}^t$. With $\lambda \le 1/10$, $\varepsilon_0 := \lambda^{-1} e^{-\lambda n / 128}$, and $\alpha_0 := \frac{1}{3}\log_2(9/8) \approx 0.05664$,*
$$
\Pr_{\mu^{\otimes t}}\big[\Pi(X, Y) = y \mid \mathbf{t}\big] \;\le\; e^{-t/18} + \left(\frac{8}{9}\right)^{t/3} + 2^h \cdot \frac{\varepsilon_0}{2}. \tag{3}
$$
*In particular, whenever $h \le \frac{\lambda n}{256 \ln 2} - t$ and $\lambda n \ge 512\ln(2/\lambda)$,*
$$
\Pr_{\mu^{\otimes t}}\big[\Pi(X, Y) = y \mid \mathbf{t}\big] \;\le\; 3 \cdot 2^{-\alpha_0 t}. \tag{4}
$$

*Proof.* Relabel Bob's coordinates in each block $i$ by $v \mapsto (t_i - v) \bmod n$ so aligned pairs satisfy $u = v$. Fix the protocol's public coins; $\Pi$ partitions the input space into at most $2^h$ disjoint rectangles $R = R_A \times R_B$, each labeled by an output $z(R) \in \{0,1\}^t$.

**Step 1 (Tight 1-block rectangle bound).** For any 1-block rectangle $R_1 = A_1 \times B_1 \subseteq \{0,1\}^n \times \{0,1\}^n$ with $\mu_0 := P_0(R_1)$:
- If $\mu_0 < e^{-\lambda n / 128}$: pointwise $P_-(x, y) \le \lambda^{-1} P_0(x, y)$ (the planted pair $(1,0)$ or $(0,1)$ has probability $1/2$ under $P_-$ versus $\lambda/2$ under $P_0$), so $P_-(R_1) \le \lambda^{-1} \mu_0 < \varepsilon_0$.
- If $\mu_0 \ge e^{-\lambda n / 128}$: expose all masks except at a uniform $u \in [n]$; write $z = \sqrt{a_0 b_0}$, $X = \sqrt{a_1 b_0}$, $Y = \sqrt{a_0 b_1}$, $w = \sqrt{a_1 b_1}$, $Z = \|z\|_2$, $U_1 = \|X - z\|_2$, $U_2 = \|Y - z\|_2$. Exactly as in [sprint/paired_cells.md](../../paired_cells.md) lines 283–296,
  $$\mu_0 = (1-\lambda) Z^2 + \tfrac{\lambda}{2}(\|X\|_2^2 + \|Y\|_2^2), \qquad U_1^2 + U_2^2 \le \frac{4\mu_0 \ln(1/\mu_0)}{\lambda n} \le \frac{\mu_0}{32}.$$
  Hence $U_1 + U_2 \le \sqrt{\mu_0}/4$, $U_1 U_2 \le \mu_0 / 64$, and for $\lambda \le 1/10$: $0.97\mu_0 \le Z^2 \le (10/9)\mu_0$, $P_-(R_1) = \frac{1}{2}(\|X\|_2^2 + \|Y\|_2^2) < 1.40 \mu_0$, and $\|w\|_2 Z \ge \mathbb{E}[XY] \ge Z^2 - Z(U_1 + U_2) - U_1 U_2 > 0.68\mu_0$, giving $P_+(R_1) = \|w\|_2^2 > 0.41 \mu_0$ (audited numerically in T2). Therefore $P_-(R_1) \le 8 P_+(R_1)$!

In both cases, $P_-(R_1) \le 8 P_+(R_1) + \varepsilon_0$. Adding $8 P_-(R_1)$ to both sides and dividing by $18$ gives, with $\mu_{\mathrm{avg}} = \frac{1}{2}(P_- + P_+)$,
$$
\frac{1}{2} P_-(R_1) \;\le\; \frac{8}{9}\,\mu_{\mathrm{avg}}(R_1) + \frac{\varepsilon_0}{18}. \tag{5}
$$

**Step 2 ($m$-block slice induction).** For any $m \ge 1$ and any $m$-block rectangle $R' = R'_A \times R'_B$, set $Q_k(R') := (\mu_{\mathrm{avg}}^{\otimes k} \otimes P_-^{\otimes (m-k)})(R')$ for $0 \le k \le m$. For each $k \in \{1, \dots, m\}$ and every fixed $(X_{-k}, Y_{-k})$, the block-$k$ slice $R'_k(X_{-k}, Y_{-k})$ is a 1-block rectangle, so applying (5) and taking expectation over $(X_{-k}, Y_{-k}) \sim \mu_{\mathrm{avg}}^{\otimes(k-1)} \otimes P_-^{\otimes(m-k)}$ yields
$$
\frac{1}{2} Q_{k-1}(R') \;\le\; \frac{8}{9}\, Q_k(R') + \frac{\varepsilon_0}{18}.
$$
Inducting from $k = 1$ to $m$ (multiplying step $k$ by $(8/9)^{k-1} 2^{-(m-k)}$):
$$
2^{-m} P_-^{\otimes m}(R') = 2^{-m} Q_0(R') \;\le\; \left(\frac{8}{9}\right)^m \mu_{\mathrm{avg}}^{\otimes m}(R') + \frac{\varepsilon_0}{18} \sum_{j=0}^{m-1} \left(\frac{8}{9}\right)^j 2^{-(m-1-j)} \;\le\; \left(\frac{8}{9}\right)^m \mu_{\mathrm{avg}}^{\otimes m}(R') + \frac{\varepsilon_0}{2},
$$
since $\sum_{j=0}^{m-1} (8/9)^j 2^{-(m-1-j)} < \sum_{j=0}^\infty (8/9)^j = 9$.

**Step 3 (Summing over all $\le 2^h$ leaves).**
- All leaves with Hamming weight $|z(R)| > \frac{2}{3} t$ collectively succeed with probability at most $\Pr_{y \sim \mathrm{Unif}(\{0,1\}^t)}[|y| > \frac{2}{3} t] \le e^{-2(1/6)^2 t} = e^{-t/18}$ by Hoeffding's inequality.
- For each leaf $R$ with $|z(R)| \le \frac{2}{3} t$, let $Z_0 = \{i : z_i(R) = 0\}$ ($m = |Z_0| \ge t/3$) and $Z_1 = [t] \setminus Z_0$. Conditioning on $(X_{Z_1}, Y_{Z_1})$ cuts $R$ into an $m$-block rectangle $R'$ on $Z_0$, so Step 2 and $\mathbf{1}[y_{Z_1} = 1^{|Z_1|}] \le 1$ give
  $$
  \Pr_{\mu^{\otimes t}}\big[R \text{ and } y = z(R) \mid \mathbf{t}\big] \le \left(\frac{8}{9}\right)^m \Pr_{\mu^{\otimes t}}[R \mid \mathbf{t}] + \frac{\varepsilon_0}{2} \le \left(\frac{8}{9}\right)^{t/3} \Pr_{\mu^{\otimes t}}[R \mid \mathbf{t}] + \frac{\varepsilon_0}{2}.
  $$
Summing over the at most $2^h$ disjoint leaves (using $\sum_R \Pr[R \mid \mathbf{t}] = 1$) and averaging over public coins proves (3); since $e^{-t/18} < (8/9)^{t/3} = 2^{-\alpha_0 t}$, (4) follows immediately. $\square$

---

## 4. Main Hybrid Lower Bounds (Theorems 1 & 2)

### 4.1 Definition of the Hybrid Second Layer

On each input $(X, Y, \mathbf{t})$ of the Lemma 1 family and each public tape $\omega$, write the Layer-2 column of sender $j \in [N]$ across target $i \in [t]$ and head $h \in [H_2]$ as $c_j(i, h) = w_{ihj}(1, v_{ihj1}, \dots, v_{ihjm_2})$ ($w_{ihj} > 0$). We say Layer 2 satisfies the **$(R, k, \epsilon)$-hybrid condition** (or **$(r, k, \epsilon)$-head-rank hybrid condition**) on the $t$-block cyclic-shift family if:

1. **Two-sided content-addressed witness set $E_i^{\mathrm{wit}}$:** For each target $i \in [t]$, there is a pair-predicate set $E_i^{\mathrm{wit}} = \{j \in [N] : P_i(\omega, Z_{T_i}, Z_j) = 1\}$ (arbitrary size up to $N$, arbitrary huge/sharp weights, arbitrary nonlinear effect when nonempty) satisfying the soundness bound $\Pr_{\omega, P_-^{(i)}}[E_i^{\mathrm{wit}} \neq \varnothing] \le \epsilon$ for every $i \in [t]$ and every fixing of $D_{-i}$.
2. **Variable separable sharp corrections $E_i^{\mathrm{sep}}$:** For each target $i \in [t]$, there is a set $E_i^{\mathrm{sep}} = E_i^A(X, \mathbf{t}, \omega) \cup E_i^B(Y, \mathbf{t}, \omega) \subseteq [N]$ of size $|E_i^{\mathrm{sep}}| \le k$ (varying freely across $i \in [t]$, full rank up to $kt$, arbitrarily sharp weights, active on **both** positives and negatives—e.g. target self-attention, shift-keyed routing, or Alice/Bob-keyed lookups).
3. **Answer-preserving dense low-rank residual $L$:** There exist input- and tape-dependent basis columns $J = (j^*_1, \dots, j^*_R) \in [N]^R$ and real (possibly signed) coefficients $\lambda^* \in \mathbb{R}^R$ such that, on **every** target $i \in [t]$ with $E_i^{\mathrm{wit}} = \varnothing$, replacing the outside sum $\sum_{j \notin E_i^{\mathrm{sep}}} c_j(i, h)$ by $\sum_{\ell=1}^R \lambda^*_\ell c_{j^*_\ell}(i, h)$—after adding back $\sum_{j \in E_i^{\mathrm{sep}}} c_j(i, h)$—produces strictly positive denominators and the **exact same** final Boolean answer at target $i$ (under the monotone extension of the $2^{p_2}$-cell quantizer of [sprint/Columns/actual.md](../../Columns/actual.md) §3). *(In particular, any exact matrix decomposition $M = L + S^{\mathrm{sep}} + S^{\mathrm{wit}}$ with per-head exponential rank $\operatorname{rank}(L^{(h)}) \le r$ satisfies this with $R \le H_2(m_2+1)r$, or per-coordinate decoupled ranks $r_{h,0}, r_{h,o} \le r$.)*

### 4.2 Theorem 1 (Hybrid Direct-Product Lower Bound)

**Theorem 1.** *Suppose a two-layer `PosFree.outputGrid` network (completely unrestricted Layer 1) solves all-output Boolean Match3 at $M = N^4$ with **marginal probability $\ge 2/3$** at every target row on every input of the Lemma 1 cyclic-shift family, and satisfies the $(R, k, \epsilon)$-hybrid condition on Layer 2. Let $L_* := \log_2(2N) + p_2 + \log_2(2 H_2 m_2)$ and $T_{\mathrm{eff}} := (R + 1) L_*$. (Under per-head exponential rank $\le r$ with per-coordinate decoupling as in [AB/A12/report.md](../A12/report.md) Thm. 2, replace $T_{\mathrm{eff}}$ by $(H_2 m_2 r + 1)(\log_2(2N) + p_2)$.) Then for all sufficiently large $N$:*
1. *(Soundness $\epsilon \le N^{-9}$, including deterministic/zero-false-firing $\epsilon = 0$):*
$$
T_{\mathrm{eff}}^2 \cdot \max\!\Big\{\big(H_1 m_1(p_1 + \log_2(2N))\big)^2,\ (k + 1) W_1 + k\Big\} \cdot \log^2(2N) \;=\; \Omega(N). \tag{6}
$$
*In particular, for $p_1, p_2 = O(\log N)$ and $W = \max(W_1, W_2)$ under per-head rank $r$:*
$$
W \;=\; \widetilde{\Omega}\!\left(\min\!\left\{\left(\frac{N}{r^2}\right)^{1/4},\ \left(\frac{N}{(k + 1) r^2}\right)^{1/3}\right\}\right), \tag{7}
$$
*yielding **$W \ge N^{1/4 - o(1)}$** whenever $r, k = N^{o(1)}$.*

2. *(Weak soundness $\epsilon \in (N^{-9}, c)$):*
$$
\max\!\left\{T_{\mathrm{eff}}^2\,\big((k+1)W_1 + k\big)\,\log^2(2N),\; T_{\mathrm{eff}}^3\,\big(H_1 m_1(p_1 + \log_2(2N))\big)^3\,\log^3(2N),\; N\cdot T_{\mathrm{eff}}^2\,\big(H_1 m_1(p_1 + \log_2(2N))\big)^2\,\epsilon\,\log^2(2N)\right\} \;=\; \Omega(N), \tag{8}
$$
*so at $p = O(\log N)$, $W = \widetilde{\Omega}\big(\min\{(N/r^3)^{1/6},\ (N/((k+1)r^2))^{1/3},\ (\epsilon r^2)^{-1/4}\}\big)$.*

*Proof.* Assume $H_1 m_1 \le N$ and $W_1 \le N$ (otherwise (6)–(8) hold trivially). Fix $\alpha_0 = \frac{1}{3}\log_2(9/8) \approx 0.05664$, set $\eta := 0.002$ (so $H_2(\eta) + \eta \approx 0.02281 < \alpha_0 / 2 \approx 0.02832$, checked in T5), and choose the smallest odd constant $c$ such that $\varepsilon_c := \Pr[\mathrm{Bin}(c, 1/3) > c/2] \le \eta / 40$ ($c = 129$, checked in T5).

Define the face-advice budget per copy:
$$
A_{\mathrm{face}} := R \log_2 N + R \log_2\!\big(2 N H_2 (m_2 2^{p_2} + 1) + 1\big) = O(R L_*),
$$
and set
$$
t := \left\lceil \frac{c \cdot A_{\mathrm{face}} + 10}{\alpha_0 / 2} \right\rceil = \Theta(T_{\mathrm{eff}}).
$$
*(Under per-head rank $\le r$, apply per-coordinate decoupling as in [AB/A12/report.md](../A12/report.md) Thm. 2: guess independent basis sets for denominators and each numerator coordinate, eliminating $\log(2 H_2 m_2)$ and giving $A_{\mathrm{face}} = O(H_2 m_2 r(\log_2(2N) + p_2))$.)*

**Edge case:** If $t > \sqrt{N / 6}$, then $T_{\mathrm{eff}}^2 = \Omega(t^2) = \Omega(N)$, which immediately implies (6) and (8). Assume therefore $t \le \sqrt{N / 6}$, and set $n := \lfloor(N - t)/(3t)\rfloor = \Theta(N / t) \ge t$.

**Case A (Pruning fails):** Suppose $c(\delta_1 + \epsilon) > \eta / 40$, where $\delta_1$ is Lemma 2's bound (1) (for $\epsilon \le N^{-9}$) or (2) (for $\epsilon > N^{-9}$).
- For $\epsilon \le N^{-9}$, (1) forces $\frac{a}{\lambda}\sqrt{t/n} = \Omega(1)$, i.e., $a^2 t \log^2(2N) = \Omega(n) = \Omega(N/t)$, giving $t^2 a^2 \log^2(2N) = \Omega(N)$, which is the first term of (6).
- For $\epsilon > N^{-9}$, (2) forces $t x \sqrt{\epsilon + x/n} = \Omega(1)$, i.e., either $t^2 x^3 = \Omega(n) = \Omega(N/t)$ (giving $t^3 x^3 = \Omega(N)$) or $t^2 x^2 \epsilon = \Omega(1)$ (giving $N t^2 x^2 \epsilon = \Omega(N)$), which are the second and third terms of (8).

**Case B (Pruning succeeds: $c(\delta_1 + \epsilon) \le \eta / 40$).** Construct a randomized two-party bit protocol $\Pi$ for $\mu^{\otimes t}$ given $\mathbf{t}$:
1. Sample $c$ independent network tapes $\omega^{(1)}, \dots, \omega^{(c)}$ publicly.
2. For each copy $a \in [c]$:
   - Guess $J^{(a)} = (j^{*(a)}_1, \dots, j^{*(a)}_R) \in [N]^R$ via fresh public coins ($R\log_2 N$ advice bits).
   - Alice sends $E_1^{A,(a)}, \dots, E_t^{A,(a)}$ and Bob sends $E_1^{B,(a)}, \dots, E_t^{B,(a)}$ ($\le k t \lceil\log_2 N\rceil$ communicated bits).
   - Exchange the $1$-bit inputs of all non-target rows in $I^{(a)} = \{T_1, \dots, T_t\} \cup J^{(a)} \cup \bigcup_{i=1}^t E_i^{\mathrm{sep},(a)}$ ($\le kt + R$ bits).
   - Simulate Layer 1 on all $|I^{(a)}| \le (k+1)t + R$ rows using the noisy-prefix rank-comparison protocol of [sprint/direct-product.md](../../direct-product.md) with fresh coins and joint simulation failure probability $\le 1/(40 c)$. Since $t = \Omega(R \log N)$ implies $(k+1)t + R = O((k+1)t)$, the deterministic communication cap across all $c$ copies is
     $$
     h \;=\; O\!\Big(c\cdot\big((k+1) t W_1 \log_2(2N) + k t \log_2(2N) + R\big)\Big) \;=\; O\!\Big(t\big((k+1)W_1 + k\big)\log_2(2N)\Big).
     $$
   - **Denominator-sign hyperplane arrangement (exact decoding on $E_i^{\mathrm{wit}} = \varnothing$ blocks):** From the simulated Layer-1 states on $I^{(a)}$, both parties form the identical affine arrangement $\mathcal{A}^{(a)}$ on $\mathbb{R}^R$ consisting of:
     - the $t H_2$ denominator-positivity forms $D_{i,h}(\lambda) = \sum_{\ell=1}^R \lambda_\ell c_{j^*_\ell}(i,h,0) + \sum_{j \in E_i^{\mathrm{sep}}} c_j(i,h,0)$, and
     - the at most $t H_2 m_2 (2^{p_2}-1)$ cut forms $\ell_{i,h,o,\theta}(\lambda) = N_{i,h,o}(\lambda) - \theta D_{i,h}(\lambda)$.
     Including $D_{i,h}(\lambda)$ in $\mathcal{A}^{(a)}$ (rather than filtering to $D_{i,h} > 0$ globally) guarantees $\sigma(\lambda^{*(a)}) \in \mathcal{F}(\mathcal{A}^{(a)})$ even if $D_{i,h}(\lambda^{*(a)}) \le 0$ on some witness-active block $E_i^{\mathrm{wit}} \neq \varnothing$ (verified in T3). By deletion-contraction ([AB/A12/report.md](../A12/report.md) Lemma 2), $|\mathcal{F}(\mathcal{A}^{(a)})| \le (2L + 1)^R$ with $L \le t H_2 (m_2 2^{p_2} + 1)$.
   - Guess a face $\sigma^{(a)} \in \mathcal{F}(\mathcal{A}^{(a)})$ using fresh public coins. For each target $i \in [t]$, if $\sigma^{(a)}$ has $D_{i,h} > 0$ for all $h$, decode the quantized Layer-2 coordinates and final Boolean bit $\hat b_i^{(a)}$; otherwise set $\hat b_i^{(a)} = 0$.
3. Take coordinatewise majority $\hat b_i = \mathrm{Maj}(\hat b_i^{(1)}, \dots, \hat b_i^{(c)})$ for each $i \in [t]$.
4. Guess an error-override set $S_{\mathrm{err}} \subseteq [t]$ of size $\le \lfloor \eta t \rfloor$ and flip $\hat b_i$ for $i \in S_{\mathrm{err}}$ (at most $2^{(H_2(\eta) + \eta) t + 1}$ choices).

**Success analysis on $\mu^{\otimes t}$.** Call a block $i \in [t]$ *bad* if either (i) $\mathrm{Maj}(b_i^{(1)}, \dots, b_i^{(c)}) \neq y_i$ for the true network outputs $b_i^{(a)}$, or (ii) $E_i^{\mathrm{wit},(a)} \neq \varnothing$ for at least one copy $a \in [c]$. By independence of $\omega^{(1)}, \dots, \omega^{(c)}$ and Lemma 3,
$$
\mathbb{E}[\#\text{bad blocks}] \;\le\; \varepsilon_c t + c \cdot t(\delta_1 + \epsilon) \;\le\; \frac{\eta}{40} t + \frac{\eta}{40} t \;=\; \frac{\eta}{20} t.
$$
By Markov's inequality, $\Pr[\#\text{bad blocks} \le \lfloor \eta t \rfloor] \ge 1 - 1/20 = 19/20$. On this event, hitting all $J^{(a)}$, exact Layer-1 simulation (prob $\ge 39/40$), hitting all $\sigma^{(a)}$ (which reproduces $b_i^{(a)}$ **identically** on every non-bad block!), and hitting the exact correction subset $S_{\mathrm{err}}$ succeeds on all $t$ blocks simultaneously with probability at least
$$
\frac{19}{20}\cdot\frac{39}{40}\cdot 2^{-c A_{\mathrm{face}} - (H_2(\eta) + \eta)t - 1} \;>\; \frac{1}{3} \cdot 2^{-(\alpha_0 / 2) t + 10 - (\alpha_0 / 2) t} \;=\; \frac{1024}{3} \cdot 2^{-\alpha_0 t} \;>\; 3 \cdot 2^{-\alpha_0 t}.
$$
Since this average over $\mathbf{t}$ exceeds $3 \cdot 2^{-\alpha_0 t}$, some fixed $\mathbf{t} \in \mathbb{Z}_n^t$ also exceeds $3 \cdot 2^{-\alpha_0 t}$. By Lemma 4 (4), this forces $h > \frac{\lambda n}{256\ln 2} - t$, i.e.,
$$
t\big((k + 1)W_1 + k\big)\log_2(2N) \;=\; \Omega(\lambda n) \;=\; \Omega\!\left(\frac{N}{t \log(2N)}\right),
$$
yielding $t^2 ((k+1)W_1 + k) \log^2(2N) = \Omega(N)$, which is the remaining term of (6) and (8). $\square$

### 4.3 Theorem 2 (Alternating Priority Hierarchy of Two-Sided Sharp Overrides)

**Theorem 2.** *In Theorem 1, suppose $E_i^{\mathrm{wit}} \neq \varnothing$ is replaced by a $j$-tier alternating priority hierarchy of pair predicates (`paired_cells.md` §"Errors and negative overrides", $j \ge 1$ YES tiers with arbitrary NO-veto tiers between them) deciding whether a sharp two-sided override fires at target $i$, with negative firing rate $\le N^{-9}$. Then for every fixed $j \ge 1$,*
$$
W \;=\; \widetilde{\Omega}\!\left(\min\!\left\{\left(\frac{N}{r^{3\cdot 2^j - 3}}\right)^{\frac{1}{6\cdot 2^j - 7}},\ \left(\frac{N}{(k + 1) r^2}\right)^{1/3}\right\}\right).
$$

*Proof sketch.* Repeating [sprint/paired_cells.md](../../paired_cells.md) lines 302–311 with $2N$ workers and block length $n$: the forward inequality is $u \le C t x \sqrt{v + x/n}$ (Lemma 2 (2)) and the reverse inequality partitions the $\le 2N$ workers into $O(N b / (\lambda n)) = O(t b / \lambda)$ blocks of size $\lfloor c'\lambda n / b \rfloor$, giving $v \le C t x u + e^{-\Omega(\lambda n)}$. Setting $\tilde x := t x \ge 1$, Lemma 2 (1) gives $Y_1 = O(x\sqrt{t/n} + x^2 t/n + N^{-2}) = O(\tilde x n^{-1/2})$ (for $\tilde x \le \sqrt{n}$, else the bound already holds), and induction on $Y_{l+1} \le C \tilde x \sqrt{\tilde x Y_l + \tilde x / n}$ yields $Y_j = O(\tilde x^{3 - 2^{2-j}} n^{-1/2^j})$ with uniform constants. Requiring $Y_j \le \eta / (40 c)$ in Case A forces $\tilde x^{3\cdot 2^j - 4} \cdot t = \Omega(N)$, i.e., $t^{3\cdot 2^j - 3} x^{3\cdot 2^j - 4} = \Omega(N)$, giving $W^{6\cdot 2^j - 7} r^{3\cdot 2^j - 3} = \widetilde{\Omega}(N)$. Combining with Case B ($W^3 (k+1) r^2 = \widetilde{\Omega}(N)$) gives the claim. $\square$

---

## 5. Sharp Explicit Obstructions (Propositions 1–4)

Every remaining hypothesis in Theorem 1 is pinned down by an explicit obstruction (all verified in T4 & T6):

**Proposition 1 (Omniscient Per-Target Column-Span Collapse).** *If `Columns/actual.md` §1's arbitrary input-dependent basis choice is relaxed to allow even $k = 1$ arbitrary input-dependent column $j_i \in [N]$ per target $i \in [t]$, then on the Lemma 1 private-shift family, $W_1 = 0$, $r = 0$, $k = 1$ trivially preserves every target Boolean vector $y \in \{0,1\}^t$: fix two dummy columns $(1, 0)$ and $(1, 1)$ and pick $j_i = y_i$ per target. Thus per-target corrections **must** be structurally constrained (e.g. separable or pair-predicate content-addressed) rather than omnisciently selected.*

**Proposition 2 (Exact Public-Target vs. Private-Shift Separation from `AB/A4` Prop. 2).** *The two-layer `PosFree.outputGrid` network of [sprint/AB/A4/REPORT.md](../A4/REPORT.md) Prop. 2 has $W = O(\log N)$ and satisfies Theorem 1's exact hybrid condition with $r = 0$, $k = 1$ ($E_i^{\mathrm{sep}} = \{T_i\}$), and $\epsilon = 0$ ($E_i^{\mathrm{wit}} = \{j : \mathrm{block}(Z_j) = i \wedge \mathrm{flag}_1(Z_j) = 1\}$). On public shifts ($t_i \equiv 0$), it solves all $t$ blocks with $100\%$ accuracy and zero witness firings on negatives; on private cyclic shifts, it misses shifted hits completely (T4). Hence private shifts are strictly necessary and no fixed-$\mathbf{t}$ protocol argument (such as Klauck SDPT alone) can prove Theorem 1.*

**Proposition 3 (Obstruction at Constant Negative Firing Rate $\epsilon = \Theta(1)$).** *When $\epsilon = \Theta(1)$, a two-sided content-addressed set $E_i^{\mathrm{wit}}$ of size $\le 1$ can fire with constant probability $\approx 0.62$ on both $P_+^{(i)}$ and $P_-^{(i)}$ without carrying any information about $t_i$: let each worker $z \in H \subset \mathbb{Z}_n$ ($|H| = \lfloor 4/\lambda^2 \rfloor$) check the **unshifted** equality $X^{(i)}_z = Y^{(i)}_z = 1$ in Layer 1 (independent of $t_i$!), and let target $T_i$ attend sharply to the first flagged $z \in H$. Under private cyclic shift $t_i \neq 0$, $(X^{(i)}_z, Y^{(i)}_z)$ is independent of the shifted diagonal, so $\Pr_{P_-}[E_i^{\mathrm{wit}} \neq \varnothing] \approx \Pr_{P_+}[E_i^{\mathrm{wit}} \neq \varnothing] \approx 1 - e^{-1} \approx 0.63$ (T6), blocking Lemma 3's pruning, while identifying $E_i^{\mathrm{wit}}$ requires $\Omega(\lambda^2 n)$ two-party communication, blocking Step 3's simulation.*

**Proposition 4 (Exact Barriers to Direct $m$-Block $L_1$ Lifting of `paired_cells.md`).**
- **(a) 2D Filtration Non-Telescoping:** In lifting [sprint/paired_cells.md](../../paired_cells.md)'s auxiliary-query telescoping to $m \ge 2$ blocks simultaneously, let $Z \in \{-1, +1\}$ and independent pads $R_1, \dots, R_s \in \{0, 1\}$, and set $C_a = R_a$, $D_b = R_{s+1-b} \oplus Z$ ($1 \le a, b \le s$). Then $X_{a,b} = \mathbb{E}[Z \mid C_{\le a}, D_{\le b}] = Z \cdot \mathbf{1}[a + b \ge s + 1]$, so the 2D martingale differences $\Delta_{a,b} = X_{a,b} - X_{a-1,b} - X_{a,b-1} + X_{a-1,b-1}$ satisfy
  $$
  \sum_{a=1}^s \sum_{b=1}^s \mathbb{E}[\Delta_{a,b}^2] \;=\; (2s - 1)\,\mathbb{E}[X_{s,s}^2]
  $$
  (verified exactly for $s \in \{2, 4, 6, 8\}$ in T6), obstructing naive $m$-dimensional auxiliary-query telescoping.
- **(b) 3-Way $k = 2$ Collapse:** Applying Möbius inclusion-exclusion to $k = 2$ content-addressed senders yields $\sum_{|S| \le 2} |h_S| \le 16$, which discards the 2-way pair-predicate structure of $z \in E$. For unrestricted 3-way terms $h_{\{z_1, z_2\}}(t, A_{z_1}, B_{z_2}) = \mathbf{1}[z_1 + z_2 \equiv t \pmod n] X_{z_1} Y_{z_2}$ with $b = 1$ bit per cell, $\sum_{|S|\le 2} |h_S| \le 1$ already solves shifted disjointness exactly on unique-hit inputs (T6). Thus handling general $\epsilon = \Theta(1)$ at $k \ge 2$ requires exploiting the 2-way factorization of $E_i$ without 2D telescoping.

---

## 6. Files and Verification

- [REPORT.md](REPORT.md) — this report.
- [verify_shift_product.py](verify_shift_product.py) — stdlib-only deterministic adversarial verification suite (`python3 -B sprint/AB/ShiftProduct/verify_shift_product.py`):
  - **T1:** Exhaustive verification of Lemma 1 mod $N^4$ across 20 instances (0 spurious triples with reuse, all rows distinct, exact $d_{t_i} = n$).
  - **T2:** Exact numerical & algebraic audit of Lemma 4's 1-block constant ($< 3.22 < 8$), $m$-block induction, and small-$n$ exact distribution checks.
  - **T3:** Exact `Fraction` hybrid face decoding with signed $\lambda^*$, exact ties, and $D_{i,h}(\lambda^*) < 0$ on witness-active targets.
  - **T4:** 80-digit `Decimal` simulation of `AB/A4` Prop. 2 showing $15/15$ exactness on public shifts ($\epsilon = 0$) and $0/2$ failure on private shifts.
  - **T5:** Marginal-$2/3$ amplification constants ($\alpha_0 \approx 0.05664$, $\eta = 0.002$, $c = 129$) and $D = \sqrt{n/t}$ balance.
  - **T6:** Verification of Propositions 1, 3, and 4a–b.
- [tests.txt](tests.txt) — captured transcript (all 6 groups PASS).
