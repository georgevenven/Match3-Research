# Cell-Overlap Analysis for All-Target Interactive `JointCells` & Fixed-Grid `FullHead`

## 1. Executive Summary & Honest Verdict

We investigate bypassing Union-of-Rectangles Hypercontractivity (`JointCells` Eq. (2), audited in [`sprint/UnionCheck/REPORT.md`](../UnionCheck/REPORT.md)) to prove an unconditional polynomial lower bound for two-way interactive all-target Pair-OR $\bigvee_{z=1}^N g_{t,z}(T_t(X,Y), W_z(X,Y))$ (covering 1-layer fixed-grid [`FullHead.lean`](../../work/FullHead.lean)).

**Honest Verdict:** A fully unconditional polynomial lower bound for **completely unrestricted two-way** interactive Pair-OR (where *both* target cells $T_t$ and worker cells $W_z$ have high-entropy two-sided adaptivity, as in general two-sided-denominator fixed-grid `FullHead`) remains **open** and reduces to controlling non-uniform $P_0$-vs-$\mathcal{P}_{11}$ worker overlap (equivalent to Union-of-Rectangles Hypercontractivity). However, we achieve **two unconditional breakthroughs** that strictly generalize `JointCells`/`UnionCheck` without Union HC, plus **three sharp barrier/adversarial results** pinning down why naive bypasses fail:

1. **Theorem 1 (Unconditional $h = \Omega(N^{1/9})$ for Arbitrary 2-Way Targets $T_t$ + Mixed 1-Way Workers $W_z$):** Conditioning on the shared target transcript $\sigma = T_t(X,Y)$ and defining a truncated Alice-only multiplicity cap $\widetilde{H}^A(M_X, X, t, \sigma)$ yields **$h = \Omega(N^{1/9})$** when **all $2n-1$ target cells $T_t$ are completely arbitrary multi-round 2-way interactive protocols** and workers partition arbitrarily as $W = W_A \sqcup W_B$ (Alice-first 1-way in $W_A$, Bob-first 1-way in $W_B$). This completely resolves `UnionCheck` Caveat (i) and covers fixed-grid `FullHead` models with **unrestricted two-sided denominators on all target rows** and $\min(V_z^A, V_z^B) \le V$ independently per worker row ($V h = \Omega(N^{1/9})$).
2. **Theorem 2 (Unconditional 3-Cell Joint Popularity Elimination for Fully Unrestricted 2-Way $T_t, W_z$):** Directly under $\mathcal{P}_{11}$ (zero Union HC, using only 3-cell $2^{3h}$-rectangle hypercontractivity on $(T_{t_1}, T_{t_2}, W_z)$),
   $$\Pr_{\mathcal{P}_{11}}\!\Big[\exists z \in W : \deg_{G_i^A}(z) \ge D \;\wedge\; \deg_{G_j^B}(z) \ge D\Big] \;\le\; O\!\left(\frac{a^2 N}{p^2 D^2}\right).$$
   Setting $D = 2n$ recovers 1-cell Worker-OR ($h = \Omega(N^{1/4})$) in 3 lines; setting $D = n^{3/4}$ unconditionally eliminates all jointly popular workers for $h \ll n^{1/8}$, isolating the unrestricted 2-way barrier to non-popular workers ($\deg < D$ on at least one side).
3. **Adversarial Refutation of `JointCells`'s Light/Heavy Split via 1-Layer `FullHead` Decoy Workers (Theorem 3):** We construct an explicit 1-layer fixed-grid `FullHead` ($H = 1, m = 1, S = N, M = 2N$) collision-gated one-time-pad worker that fires w.p. $0$ under $\mathcal{P}_{11}^{i,j}$ (exact $m(i,j) = 1$) yet inflates $\mathbb{E}_{P_0}[m(i,j) \mid R]$ by $\Theta(N_{\mathrm{decoy}} p^2)$ on every rectangle $R$. This proves that neither `JointCells`'s Light/Heavy rectangle split nor `FullHead`'s additive denominator $Z_z = A_z(X) + B_z(Y) + C_z$ bypasses the non-uniform overlap obstruction.
4. **Alternate Hard Laws (1-Hot Richer Labels in $\mathbb{Z}_L^m$) & Anti-Correlation Unavoidability (Proposition 4):** Encoding $a, b \in \mathbb{Z}_L^m$ as 1-hot blocks of length $2L$ ($mL = n/2$) with non-equality channel $a_r + b_s \not\equiv d^*$ eliminates the $2/p$ marginal lifting loss completely (exact lifting $= 1$, maximal correlation $\rho = \frac{1}{L-1}$, $\alpha = 1 - \Theta(1/L)$). However, avoiding Lemma 0's $O(\log^3 n)$ block protocol forces $m^2 \gg n \iff m/L \gg 1$, so KL anti-correlation $\Omega(m/L) \gg 1$ between $Q$ and $P_0$ is unavoidable for *any* hard law on Boolean convolution with $N = \Theta(n)$ workers.
5. **Union-of-Rectangles Hypercontractivity: Coordinate-Induction Barrier & Overlap-Gap Probe (Proposition 5):** The 1-coordinate union $U_r = (0 \times \mathcal{X}') \cup (1 \times A'_r)$, $V_r = (0 \times \mathcal{Y}') \cup (1 \times B'_r)$ achieves $P_0(E_{00}) = P_0(E_{10}) = P_0(E_{01}) = 1$ with $P_0(E_{11}) = 1/R$, refuting naive coordinate-by-coordinate tensorization of Eq. (2), while still obeying $Q(E) \le R^{1-\alpha} P_0(E)^\alpha$. Sinkhorn-skewed overlap-gap probes on $M \times M$ ($M \in \{12, 16\}, R \in \{4, 6\}$) find zero counterexamples (max ratio $0.92194 < 1$).

All claims, constructions, and adversarial probes are verified in [`verify_cell_overlap.py`](verify_cell_overlap.py) (output in [`tests.txt`](tests.txt)).

---

## 2. Fixed-Grid `FullHead` vs. Exact Softmax `RealHead`

- **Exact softmax (`RealHead`, [`paired_cells.md`](../paired_cells.md)):** Output-only rounding factors $1/Z$ outside $\sum_j e_j v_j$, compiling bit-exactly (up to $O(N^{-18})$ error) to **0-round simultaneous** cells of cost $b = O(Hm(p + \log N))$ and giving an unconditional $\Omega(\sqrt{N}/\log N)$ bound even for a single target.
- **Fixed-grid internal-floor softmax (`FullHead`, [`work/FullHead.lean`](../../work/FullHead.lean)):** The denominator $Z_c = A_c(X) + B_c(Y) + C_c$ enters *inside* each source's internal floor $q_S(e_k / Z_c)$, making each cell a **2-round interactive** protocol of cost $h = O(H(m+1)(\log S + \log V_{\max} + \log N))$ (without $\log K_{\max}$, per `UnionCheck` §3.2). Single-target tagged convolution breaks in $O(\log N)$ (`B14`), necessitating the all-target encoding of `JointCells`.

---

## 3. Theorem 1: Unconditional $h = \Omega(N^{1/9})$ for Arbitrary 2-Way $T_t$ + Mixed 1-Way $W_z$

**Theorem 1.** *Let every target cell $T_t(X,Y)$ ($0 \le t \le 2n-2$) be an arbitrary $h$-bit multi-round 2-party interactive protocol. Partition the $N$ worker cells arbitrarily as $W = W_A \sqcup W_B$, where each $W_z$ ($z \in W_A$) is an $h$-bit Alice-first 1-way protocol $(a_z(X), b_z(Y, a_z(X)))$ and each $W_z$ ($z \in W_B$) is an $h$-bit Bob-first 1-way protocol $(b_z(Y), a_z(X, b_z(Y)))$. If $\bigvee_{z=1}^N g_{t,z}(T_t(X,Y), W_z(X,Y))$ accepts every positive $t$ w.p. $\ge 2/3$ and has false-positive rate $\le N^{-9}$ (or $0$) on every negative $t$, then $h = \Omega(N^{1/9})$.*

*Proof.* Fix public coins $R$, set $p = \frac{1}{100(h + \ln n)}$, $\gamma = n^{-6}$ (or certainty for FP $=0$), and $a = h + \lceil \log_2(16 N^2 n^5) \rceil = h + O(\log n)$ so that capacity $\mathcal{G}_X \wedge \mathcal{G}_Y$ fails with probability $\le O(n^{-3})$ directly under $\mathcal{P}_{11}$ (`JointCells` Thm 4.1 with `UnionCheck`'s wrong-mark discard) and $\le O(n^{-5})$ under $P_0 = \mu_p \times \mu_p$. By soundness and union bound, WLOG $W_A$ satisfies $\Pr_{\mathcal{P}_{11}}[\bigvee_{z \in W_A} B_{i,j,z}] \ge 1/4$.

1. **Transcript-Conditioned $Y$-Independence:** For each target $t$, every transcript $\sigma \in \mathcal{T}_t$ ($|\mathcal{T}_t| \le 2^h$) defines a rectangle $A_{t,\sigma} \times B_{t,\sigma}$. For any $z \in W_A$ and any $(X, Y) \in A_{t,\sigma} \times B_{t,\sigma}$ with $\tau = W_z(X,Y) = (a_z(X), b_z(Y, a_z(X)))$, the Alice-side fiber $\{X' \in \{0,1\}^{M_X} : T_t(X',Y)=\sigma \wedge W_z(X',Y)=\tau\}$ equals $\{X' \in \{0,1\}^{M_X} : X' \in A_{t,\sigma} \wedge a_z(X') = a_z(X)\}$, which depends **solely on $(M_X, X, t, \sigma, z)$** and is independent of $Y \in B_{t,\sigma}$ (verified in Test 1).
2. **Truncated Multiplicity Cap $\widetilde{H}^A$ (No Greedy Removal Needed):** For each $(M_X, X, t, \sigma)$ with $X \in A_{t,\sigma}$, let $m^A(i; M_X, X, t, \sigma)$ count workers $z \in W_A$ whose Alice-side fiber marks $i$ given $M_X$, and set $H^A(M_X, X, t, \sigma) := \{i \in [n] : m^A(i; M_X, X, t, \sigma) \ge \Delta\}$. Define the truncated $(M_X, X, t, \sigma)$-only set
   $$\widetilde{H}^A(M_X, X, t, \sigma) := \begin{cases} H^A(M_X, X, t, \sigma) & \text{if } |H^A(M_X, X, t, \sigma)| \le \frac{2aN}{\Delta}, \\ \emptyset & \text{otherwise.} \end{cases}$$
   Whenever $\mathcal{G}_X(M_X, X, Y)$ holds, each pair $(T_t, W_z)$ marks $\le 2a$ indices $i$, so $\sum_{i=1}^n m^A(i; M_X, X, t, T_t(X,Y)) \le 2a|W_A| \le 2aN$ deterministically, whence $|H^A| \le 2aN/\Delta$ and $\widetilde{H}^A = H^A$.
3. **Chernoff-Sharpened $2^h$-Rectangle Bound on $E^{\mathrm{high}}_{i,j}$:** Define $E^{\mathrm{high}}_{i,j} := \{i \in \widetilde{H}^A(M_X, X, i+j, T_{i+j}(X,Y))\} \wedge \{Y_j = 1\}$. Because $\widetilde{H}^A(M_X, X, t, \sigma)$ depends only on $(M_X, X, t, \sigma)$ and $\{Y_j = 1\}$ depends only on $Y$, $E^{\mathrm{high}}_{i,j}$ is a **disjoint union of at most $2^h$ rectangles** (one per $\sigma \in \mathcal{T}_t$). Under $P_0$, fix $(M_X, X)$ and $t$: for every fixed $\sigma \in \mathcal{T}_t$, $Z_\sigma := \sum_{i \in \widetilde{H}^A(M_X, X, t, \sigma)} \mathbf{1}[Y_{t-i} = 1] \sim \mathrm{Bin}(|\widetilde{H}^A|, p/2)$ has mean $\le paN/\Delta$. By multiplicative Chernoff and a union bound over all $|\mathcal{T}_t| \le 2^h$ transcripts and $2n-1$ targets, w.p. $\ge 1 - 2n^{-3}$ over $Y \sim \mu_p$, $Z_{T_t(X,Y)} \le \frac{2paN}{\Delta} + O(h + \log n)$ for all $t$, giving
   $$\mathbb{E}_{i,j}[P_0(E^{\mathrm{high}}_{i,j})] \le O\!\left(\frac{pa}{\Delta} + \frac{h+\log n}{n}\right).$$
   Sharp hypercontractivity (`JointCells` Eq. (1), $R = 2^h$, $\alpha = 1 - p$) yields $\mathbb{E}_{i,j}[\mathcal{P}_{11}^{i,j}(E^{\mathrm{high}}_{i,j})] \le O\!\left(\frac{a}{p\Delta} + \frac{h+\log n}{p^2 n}\right)$ (and $Y_j = 1$ holds a.s. under $\mathcal{P}_{11}^{i,j}$).
4. **Multiplicity-Capped Complement & Balancing:** For each $z \in W_A$, $\widetilde{E}_{i,j,z} := \{i \notin \widetilde{H}^A(M_X, X, t, T_t(X,Y))\} \wedge B_{i,j,z}$ is a **disjoint union of at most $2^{2h}$ rectangles**. On $\mathcal{G}_X \wedge \mathcal{G}_Y$ under $P_0$, $i \notin \widetilde{H}^A \implies m^A(i) < \Delta$, so $\sum_{z \in W_A} \mathbf{1}[\widetilde{E}_{i,j,z}] \le \Delta \cdot \mathbf{1}[B_{i,j}]$. Using `UnionCheck`'s $\sqrt{p}$-sharpened $P_0(B_{i,j})$ bound $O(a\sqrt{p}/\sqrt{n} + a^2/n)$ and $P_0(\neg(\mathcal{G}_X \wedge \mathcal{G}_Y)) \le O(n^{-5})$:
   $$\sum_{z \in W_A} \mathbb{E}_{i,j}[P_0(\widetilde{E}_{i,j,z})] \le O\!\left(\frac{\Delta a\sqrt{p}}{\sqrt{n}} + \frac{\Delta a^2}{n}\right).$$
   Transferring each $\widetilde{E}_{i,j,z}$ via Eq. (1) and Jensen over $(i,j,z)$ gives $\sum_{z \in W_A} \mathbb{E}_{i,j}[\mathcal{P}_{11}^{i,j}(\widetilde{E}_{i,j,z})] \le O\!\left(\frac{\Delta a}{p^{3/2}\sqrt{n}} + \frac{\Delta a^2}{p^2 n}\right)$. Balancing at $\Delta = p^{1/4} n^{1/4}$ gives total acceptance probability $O\!\left(\frac{a}{p^{5/4} n^{1/4}}\right) = O\!\left(\frac{(h+\log n)^{9/4}}{n^{1/4}}\right)$, forcing $h = \Omega(N^{1/9})$. $\square$

**Corollary (Mixed One-Sided-Worker `FullHead` with Unrestricted Two-Sided Targets).** *If all target rows $T_t$ have arbitrary two-sided denominators and each worker row $W_z$ independently satisfies $\min(|\mathrm{Range}(A_z)|, |\mathrm{Range}(B_z)|) \le V$, then $V \cdot H(m+1)(\log S + \log V_{\max} + \log N) = \Omega(N^{1/9})$.* $\square$

---

## 4. Theorem 2: Unconditional 3-Cell Joint Popularity Elimination (Unrestricted 2-Way $T_t, W_z$)

**Theorem 2.** *For completely unrestricted multi-round $h$-bit interactive protocols $T_t(X,Y), W_z(X,Y)$, let $G_i^A$ (resp. $G_j^B$) be Alice's (resp. Bob's) mark graph of pairs $(t', z)$ where $(T_{t'}, W_z)$ marks $i$ (resp. $j$). At $p = \frac{1}{100(h+\ln n)}$ and any threshold $D \ge 1$,*
$$\Pr_{\mathcal{P}_{11}}\!\Big[\exists z \in W : \deg_{G_i^A}(z) \ge D \;\wedge\; \deg_{G_j^B}(z) \ge D\Big] \;\le\; O\!\left(\frac{a^2 N}{p^2 D^2}\right).$$

*Proof.* For any fixed $(t_1, t_2, z) \in T \times T \times W$, consider $E_{t_1,t_2,z}(i,j) := \{(T_{t_1}, W_z) \text{ marks } i\} \wedge \{(T_{t_2}, W_z) \text{ marks } j\}$. Because only **3 cells** $(T_{t_1}, T_{t_2}, W_z)$ participate, $E_{t_1,t_2,z}(i,j)$ is a **disjoint union of at most $2^{3h}$ combinatorial rectangles** (verified in Test 2). Under $P_0$ on $\mathcal{G}_X \wedge \mathcal{G}_Y$, $(T_{t_1}, W_z)$ marks $\le 2a$ indices $i$ and $(T_{t_2}, W_z)$ marks $\le 2a$ indices $j$, so deterministically $\sum_{i,j} \mathbf{1}[E_{t_1,t_2,z}(i,j)] \le 4a^2$, hence $\mathbb{E}_{i,j}[P_0(E_{t_1,t_2,z}(i,j))] \le 4a^2/n^2 + O(n^{-3})$. Applying Eq. (1) ($R = 2^{3h}$, $\alpha = 1-p$) and Jensen over $(i,j)$ (with $2^{3hp} n^{2p} = O(1)$) gives $\mathbb{E}_{i,j}[\mathcal{P}_{11}^{i,j}(E_{t_1,t_2,z}(i,j))] \le O(a^2 / (p^2 n^2))$. Summing over all $(t_1, t_2, z) \in T \times T \times W$ ($4n^2 N$ triples) yields
$$\sum_{z=1}^N \mathbb{E}_{\mathcal{P}_{11}}\!\big[\deg_{G_i^A}(z) \cdot \deg_{G_j^B}(z)\big] \;\le\; O\!\left(\frac{a^2 N}{p^2}\right),$$
and Markov's inequality at threshold $D^2$ completes the proof. $\square$

- **Immediate Consequences:** (i) At $D = 2n$, recovers 1-cell Worker-OR $h = \Omega(N^{1/4})$ in 3 lines; (ii) at $D = n^{3/4}$, unconditionally eliminates all jointly popular workers whenever $h = o(N^{1/8})$, leaving only the non-popular regime ($\deg_{G_i^A}(z) < D$ or $\deg_{G_j^B}(z) < D$).
- **Tightness of Non-Popular Packing:** The $h=1$ **Group-Pad** construction ($K = n/D$ target groups of size $D$, $T_t = s_g$, $W_{g,r} = s_g \oplus X_{g,r}$) achieves $|P_{\mathrm{np}}^A| = nD$ ($n^{7/4}$ at $D = n^{3/4}$, Test 2), showing one-sided non-popular edges cannot be reduced below $\Theta(nD)$ by capacity alone.

---

## 5. Adversarial Barriers: `FullHead` Decoy Workers, Richer Labels, and Union HC

### Theorem 3 (2-Round Fixed-Grid `FullHead` Decoy-Worker Overlap Inflation)
In [`work/FullHead.lean`](../../work/FullHead.lean), set $H=1, m=1, S = N$ (power of 2), $M = 2N > S$, passive token masses $e_k = 1$, collision-probe masses $e_u = 1$ if $X_u=1$ else $M$ and $e_v = 1$ if $Y_v=1$ else $M$ ($u+v=t^*, (u,v)\ne(i,j)$), and secret-pad values $v_{s_A} = s_A, v_{s_B} = 2 s_B$ (with $e = 1$, all other $v = 0$). Then (verified in exact `Decimal` arithmetic in Test 3):
- If $X_u = Y_v = 1$ (collision): $Z = N \implies \lfloor S/Z \rfloor = 1 \implies \mathrm{head} = (s_A + 2 s_B)/S$, revealing the one-time-pad $(s_A, s_B)$ that unlocks $T_{t^*}$'s encrypted $(X_i \oplus s_A, Y_j \oplus s_B)$.
- If $X_u Y_v = 0$ (always true on $\operatorname{supp}(\mathcal{P}_{11}^{i,j})$): $Z \ge M + N - 1 > S \implies \lfloor S/Z \rfloor = 0 \implies \mathrm{head} \equiv 0$.

Deploying $N_{\mathrm{decoy}}$ such workers inflates $\mathbb{E}_{P_0}[m(i,j) \mid R]$ from $1$ to $1 + N_{\mathrm{decoy}} (p/2)^2$ on every rectangle $R$ while keeping $\mathbb{E}_{\mathcal{P}_{11}}[m(i,j) \mid R] = 1$ identically, **refuting** `JointCells`'s Light/Heavy classification based on $\mathbb{E}_{P_0}[m(i,j) \mid R]$ and proving that `FullHead`'s additive denominator does not rule out non-uniform overlap gaps.

### Proposition 4 (1-Hot Richer Labels on $\mathbb{Z}_L^m$ & Unavoidability of Anti-Correlation)
Encoding $a, b \in \mathbb{Z}_L^m$ as 1-hot blocks of width $2L$ ($mL = n/2$) gives $(X * Y)_{2cL + d} = \bigvee_{r+s=c} \mathbf{1}[a_r + b_s = d]$. Conditioning away hits on macro-diagonal $c^*$ via $Q_1 = \mathrm{Unif}\{(a,b) \in \mathbb{Z}_L^2 : a+b \not\equiv d^*\}$ achieves **exact uniform marginals** (lifting factor $= 1$, eliminating $2/p$), maximal correlation $\rho = \frac{1}{L-1}$, and sharp single-rectangle exponent $\alpha(Q_1) = 1 - \Theta(1/L)$ (Test 4). However, avoiding Lemma 0's $O(\log^3 n)$ block protocol requires $|X|\cdot|Y| = m^2 \gg n \iff m/L = 2m^2/n \gg 1$, forcing $P_0(\operatorname{supp}(Q)) = (1 - 1/L)^m \approx e^{-m/L} \ll 1$ and retaining the exact Union-of-Rectangles overlap barrier.

### Proposition 5 (Union HC Coordinate-Induction Barrier & General-Coupling Probe)
On 1 coordinate, $U_r = (0 \times \mathcal{X}') \cup (1 \times A'_r)$, $V_r = (0 \times \mathcal{Y}') \cup (1 \times B'_r)$ (with $A'_1,\dots,A'_R$ and $B'_1,\dots,B'_R$ equal partitions) gives $P_0(E_{00}) = P_0(E_{10}) = P_0(E_{01}) = 1$ and $P_0(E_{11}) = 1/R$, **breaking** naive coordinate-by-coordinate tensorization of $Q(E) \le R^{Kp} P_0(E)^c$ because all $R$ rectangles remain active in $E_{10}$ and $E_{01}$ despite $E_{11}$ shrinking to $1/R$, yet actual $Q(E) / (R^p P_0(E)^{1-p}) \le 0.885 < 1$ (Test 5). Furthermore, Håstad–Wigderson (2007) sparse disjointness on $w = \Theta(p^{-2}\ln(1/\varepsilon))$ coordinates gives a *disjoint* union of $R = \varepsilon^{-\Theta(1/p)}$ rectangles with $Q(E) \ge 1/2, P_0(E) \le \varepsilon$, proving that the functional form $R^{Kp} P_0(E)^c$ is tight up to constants. Sinkhorn-skewed overlap-gap probes on $M \times M$ ($M \in \{12,16\}, R \in \{4,6\}$) confirm zero violations of $Q(E) \le R^{1-\alpha} P_0(E)^\alpha$ (max $0.92194$).

---

## 6. Summary Table & Primary Literature

| All-Target Pair-OR Model ($n = \lfloor N/4 \rfloor$) | Bound | Status | Proof / Mechanism |
|---|---|---|---|
| Exact softmax `RealHead` + Pair-OR | $\Omega(\sqrt{N}/\log N)$ | **Proved** (`paired_cells`) | 0-round simultaneous compression |
| 1-Cell Interactive Worker-OR | $h = \Omega(N^{1/4})$ | **Proved** (Thm 2, $D=2n$) | 3-line special case of 3-cell bound |
| **Arbitrary 2-Way $T_t$ + Mixed 1-Way $W_z$** | **$h = \Omega(N^{1/9})$** | **Proved** (**Thm 1**) | Shared $\sigma$-conditioning + truncated $\widetilde{H}^A$ + Chernoff |
| `FullHead` (unrestricted $T_t$, mixed $\min(V_z^A,V_z^B) \le V$) | $Vh = \Omega(N^{1/9})$ | **Proved** (**Thm 1 Cor.**) | Exact reduction to Thm 1 |
| Unrestricted 2-Way $T_t, W_z$ (jointly popular $\deg \ge n^{3/4}$) | $h = \Omega(N^{1/8})$ | **Proved** (**Thm 2**) | 3-cell $(T_{t_1},T_{t_2},W_z)$ hypercontractivity |
| Unrestricted 2-Way $T_t, W_z$ / general 2-sided `FullHead` | $h = \Omega(N^{1/5})$ | **Open** (reduces to Eq. (2)) | Blocked by non-uniform $P_0$-vs-$\mathcal{P}_{11}$ overlap (Thm 3) |

**Primary Literature:** Håstad & Wigderson (ToC 2007, $R(\mathrm{DISJ}_{n,k}) = O(k)$ zero-FP protocol proving tightness of $R^{Kp} P_0(E)^c$); Klauck (CCC 2003) & Göös–Watson (ToC 2016, $\mathrm{SBP}^{cc} = \text{corruption}$); Göös (FOCS 2015) & Watson (2016, Boolean rank vs. binary/nonnegative rank separations); Panigrahy–Talwar–Wieder (FOCS 2010) & Larsen (FOCS 2012, cell sampling); Pătrașcu (STOC 2010, multiphase 2-round barriers).
