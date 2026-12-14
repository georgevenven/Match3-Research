# Many-Masks Coupling, $\mathrm{AM}^{cc}$ Barrier for Union-of-Rectangles Hypercontractivity, and Multi-Diagonal / Parallel-Worker Barriers for 2-Way Pair-OR

## 1. Executive Summary & Honest Verdict

We analyze the **Many-Masks Coupling** $\mathcal{C}_k$ ($k \le \lfloor \ln 2 / \ln(1/(1-p)) \rfloor \approx \frac{\ln 2}{p}$), new multi-diagonal/Behrend planted distributions, sparsification, and simultaneous-cells graph packing for Targets (i) and (ii).

**Honest Verdict:** Neither Target (i) nor Target (ii) is proved unconditionally; instead, we establish **three sharp structural barriers** explaining *why* Target (i) and naive multi-mask / block-contrast bypasses fail, plus a **3-line constant-free strengthening** of `UnionCheck` Theorem B:

1. **Theorem 1 (Exact $\mathrm{AM}^{cc}$ Barrier for Target (i)):** Any inequality of the form $Q(E) \le C \cdot R^{K p^a} \cdot P_0(E)^{c_0}$ (for *any* absolute constants $C, K, a, c_0 > 0$) for disjoint Bernoulli-$p$ $Q$, $P_0 = \mu_p \times \mu_p$, and unions $E = \bigcup_{r=1}^R (U_r \times V_r)$ **unconditionally implies**
   $$\mathrm{AM}^{cc}(\mathrm{DISJ}_m) = \Omega\!\left(m^{a/2}\right)$$
   (and even $R^{f(p)}$ with $f(p) = o(1/\log(1/p))$ implies $\mathrm{AM}^{cc}(\mathrm{DISJ}_m) = \omega(\log m)$). Proving *any* $\omega(\log m)$ explicit $\mathrm{AM}^{cc}$ lower bound remains open as of 2026. Restricting Target (i) to **$Q$-unambiguous** ($m(x,y) \in \{0,1\}$ on $\operatorname{supp}(Q)$) unions still implies $\mathrm{UAM}_1^{cc}(\mathrm{DISJ}_m) = \Omega(m^{a/2})$.
2. **Theorem 2 (Exact Analysis & Black-Box Barrier of $\mathcal{C}_k$):** We verify $\mathcal{C}_k$'s exact independent marginals $\mu_p^{\otimes k}$, exact cross-pair law $Q$, exact sharp hypercontractivity exponent $\alpha(\mathcal{C}_k) = 1 - q_k = (1-p)^k$, Paley–Zygmund sharpness ($L > 1/p$ pairwise-independent $\mathrm{Bern}(p)$ bits force $\Pr[\bigvee_a X_a = 1] > 1/2$), exchangeable $L$-list de Finetti limit $Q = \mathbb{E}_Z[\pi_A^Z \times \pi_B^Z]$, and an independent $k \times k$ dense-subgraph tail $2(2e\sqrt{\varepsilon}/\delta)^{\delta k/2}$. However, the explicit **Matrix-Transpose Coupling** $\Pi_{\text{trans}}$ (rows/columns of i.i.d. $M \in [R]^{k\times k}$) satisfies exact $\mu^{\otimes k}$ marginals and every cross-pair has identical law $Q_{\text{trans}}$ with maximal correlation $\rho(Q_{\text{trans}}) = 1/k$, yet $E = \bigcup_{r=1}^R (\{r \in X\}\times\{r \in Y\})$ has **$Q_{\text{trans}}(E) = 1$** and **$P_0(E) \le k^2/R$** (refuting $R^{O(k^{-a})} P_0(E)^c$ for all $a, c > 0$ at $R = k^6$, because $\alpha(Q_{\text{trans}}) \to 1/2$).
3. **Theorem 3 (Attacks on Multi-Diagonal $\mathcal{C}_k$-Planting, Behrend Planting, Sparsification, & Parallel-Worker Transfer):**
   - **Block-/Stride-Disjoint $\mathcal{C}_k$ Planting:** Making $k = \Theta(1/p)$ aligned diagonals simultaneously disjoint via $\mathcal{C}_k$ is broken by a **2-round $O(\log^2 n)$-bit zero-FP protocol** for *every* $p \in (0, 1/2)$ (Round 1 identifies $c^*$ via $O(\log n)$ active blocks since $q_k = \Theta(1)$; Round 2 lets worker $z = r$ resolve block $(I_r, J_{c^*-r})$ which has $O(kp) = O(1)$ ones).
   - **Behrend Isolated Diagonals:** $M_X = A$, $M_Y = A + s$ (3-AP-free $A$, $|A| = n \cdot 2^{-O(\sqrt{\log n})}$) has $K = |A|$ isolated diagonals but breaks in $O(\log n)$ bits (broadcast $s$, worker $z = a$ checks $X_a Y_{a+s}$), and $|\mathrm{Iso}(M_X,M_Y)| \le 2n - 1 \ll O(an^{3/2})$ pointwise.
   - **Parallel $s$-Worker Hypercontractivity Barrier:** $s$ *separate, non-communicating* $h$-bit 2-way protocols $W_1, \dots, W_s$ distinguish $Q$ from $P_0$ with $Q(\bigwedge_z W_z) \ge 1/2, P_0(\bigwedge_z W_z) \le e^{-L}$ at $s h = O(L/p)$ (block-wise Håstad–Wigderson), proving `UnionCheck` §3.3's $2^{\Omega(shp)}$ barrier is sharp and cannot be bypassed by worker parallelism or direct planted posterior contrast. Worker subsampling also fails whenever $m_{P_0} \gg m_{\mathcal{P}_{11}}$ (hurting $\mathcal{P}_{11}$ by $1/M$ while leaving $P_0$ unchanged).
4. **Theorem 4 (3-Line Constant-Free Proof of `UnionCheck` Theorem B):** For *every* $\alpha$-hypercontractive coupling $Q$ and union $E = \bigcup_{r=1}^R (U_r \times V_r)$, applying hypercontractivity at $\gamma = \alpha/2$ plus 3-term Hölder yields
   $$Q(E) \;\le\; R^{\frac{1}{\alpha+1}} \cdot P_0(E)^{\frac{3\alpha}{2(\alpha+1)}} \qquad (\text{exact constant } C = 1)$$
   in 3 lines (no thresholding, no tensor-powering), and $\gamma = 1/2$ uniquely maximizes the exponent ratio $c_0/\beta = 3\alpha/2$ in the $p_r^\gamma q_r^\gamma$ family.

All claims and attacks are verified in [`verify_many_masks.py`](verify_many_masks.py) (output in [`tests.txt`](tests.txt)).

---

## 2. Theorem 1: Exact $\mathrm{AM}^{cc}$ Barrier for Target (i)

**Theorem 1.** *Suppose there exist constants $C, K, a, c_0 > 0$ such that for all $m \ge 1$, $p \in (0, 1/4)$, and every union $E = \bigcup_{r=1}^R (U_r \times V_r) \subseteq \{0,1\}^m \times \{0,1\}^m$, disjoint Bernoulli-$p$ $Q$ and $P_0 = \mu_p \times \mu_p$ satisfy*
$$Q(E) \;\le\; C \cdot R^{K p^a} \cdot P_0(E)^{c_0}. \tag{1}$$
*Then $\mathrm{AM}^{cc}(\mathrm{DISJ}_m) = \Omega(m^{a/2})$. More generally, replacing $K p^a$ by any $f(p) = o(1/\log(1/p))$ yields $\mathrm{AM}^{cc}(\mathrm{DISJ}_m) = \Omega(1/f(\Theta(m^{-1/2}))) = \omega(\log m)$.*

*Proof.* Let $\Pi$ be any $\mathrm{AM}^{cc}$ protocol for $\mathrm{DISJ}_m$ of cost $c = c_M + c_V$ (Arthur sends public coins $r$; Merlin sends $w \in \{0,1\}^{c_M}$; Alice and Bob run a $c_V$-bit deterministic verification; completeness $\ge 2/3$ on disjoint pairs, soundness $\le 1/3$ on intersecting pairs). Fix constant $L := \lceil \frac{2}{c_0}\ln(4 C \cdot 6^{c_0}) \rceil$ (independent of $m$), and repeat $\Pi$ in parallel $t := 18 L$ times with majority vote. By Chernoff (verified exactly via binomial sums in Test 3), the amplified $\mathrm{AM}^{cc}$ protocol has cost $c' = 18 L c$, completeness $\ge 1 - e^{-L} \ge 5/6$, and soundness $\le e^{-L}$. For every fixed coin tuple $\mathbf{r} = (r_1, \dots, r_t)$, each witness tuple $\mathbf{w}$ ($2^{t c_M}$ choices) induces a $t c_V$-bit deterministic verification partition ($\le 2^{t c_V}$ rectangles), so the accepted set $E_{\mathbf{r}}$ is a **union of at most $R = 2^{18 L c}$ rectangles**.

Set $p := \sqrt{L / m}$ (for $m > 16 L$). Under $Q$, every pair is disjoint, so $\mathbb{E}_{\mathbf{r}}[Q(E_{\mathbf{r}})] \ge 5/6$. Under $P_0$, $P_0(X \cap Y = \emptyset) = (1 - p^2)^m \le e^{-L}$ and every intersecting pair accepts w.p. $\le e^{-L}$, so $\mathbb{E}_{\mathbf{r}}[P_0(E_{\mathbf{r}})] \le 2 e^{-L}$. By Markov on $\mathbf{r}$, $\Pr[1 - Q(E_{\mathbf{r}}) > 1/2] \le 1/3$ and $\Pr[P_0(E_{\mathbf{r}}) > 6 e^{-L}] \le 1/3$, so some fixed $\mathbf{r}^*$ has $Q(E_{\mathbf{r}^*}) \ge 1/2$ and $P_0(E_{\mathbf{r}^*}) \le 6 e^{-L}$. Plugging $E = E_{\mathbf{r}^*}$ into (1) gives
$$\frac{1}{2} \;\le\; C \cdot 6^{c_0} \exp\!\Big(L\big(18 (\ln 2) K c p^a - c_0\big)\Big).$$
By choice of $L$, $C \cdot 6^{c_0} e^{-c_0 L / 2} < 1/2$, forcing $18(\ln 2) K c p^a \ge c_0/2$, i.e., $c = \Omega(p^{-a}) = \Omega(m^{a/2})$. $\square$

*Remark (Unambiguous Variant):* For one-sided $\mathrm{UAM}_1^{cc}$ (completeness $1$ with a unique witness on every disjoint pair), $t$-fold parallel AND preserves unambiguity on $\operatorname{supp}(Q)$, so Target (i) restricted to $Q$-disjoint unions still implies $\mathrm{UAM}_1^{cc}(\mathrm{DISJ}_m) = \Omega(m^{a/2})$.

---

## 3. Theorem 2: Many-Masks Coupling $\mathcal{C}_k$ & Matrix-Transpose Black-Box Barrier

Let $q_k := 1 - (1-p)^k \le 1/2$ ($k \le \lfloor \frac{\ln 2}{\ln(1/(1-p))} \rfloor$). At each coordinate $j \in [m]$ independently, draw $Z_j \in \{A, B, 0\}$ with probabilities $(q_k, q_k, 1 - 2q_k)$: if $Z_j = A$, draw $\mathbf{X}_j \sim (\mathrm{Bern}(p)^{\otimes k} \mid \{\neq \mathbf{0}\})$ and $\mathbf{Y}_j = \mathbf{0}$; if $Z_j = B$, draw $\mathbf{Y}_j \sim (\mathrm{Bern}(p)^{\otimes k} \mid \{\neq \mathbf{0}\})$ and $\mathbf{X}_j = \mathbf{0}$; if $Z_j = 0$, set $\mathbf{X}_j = \mathbf{Y}_j = \mathbf{0}$.

1. **Exact Marginals & Sharp Hypercontractivity (Test 1):** $\mathbf{X} \sim \mu_p^{\otimes k}$, $\mathbf{Y} \sim \mu_p^{\otimes k}$, and every cross-pair $(X^{(a)}, Y^{(b)}) \sim Q$. Because $(\mathbf{X}_j, \mathbf{Y}_j)$ depends only through the disjoint Bernoulli-$q_k$ pair $(\mathbf{1}[\mathbf{X}_j \neq 0], \mathbf{1}[\mathbf{Y}_j \neq 0])$, conditional-expectation Jensen gives exact sharp hypercontractivity exponent $\alpha(\mathcal{C}_k) = 1 - q_k = (1-p)^k \ge 1 - kp$.
2. **Paley–Zygmund Limit & Exchangeable Lists:** For any $L > 1/p$ pairwise-independent $\mathrm{Bern}(p)$ bits $X^{(1)}_j, \dots, X^{(L)}_j$, Paley–Zygmund gives $\Pr[\sum_a X^{(a)}_j > 0] \ge \frac{Lp}{1+(L-1)p} > 1/2$, so $k = \Theta(1/p)$ is sharp even for pairwise independence. Sampling $L$ conditionally i.i.d. $k$-tuples given $Z$ yields arbitrarily many $k$-wise independent lists with all $L^2 k^2$ cross-pairs distributed as $Q$; as $L \to \infty$, this recovers the de Finetti mixture $Q = \mathbb{E}_Z[\pi_A^Z \times \pi_B^Z]$.
3. **Independent $k \times k$ Dense-Subgraph Tail:** For *any* event $E$ with $P_0(E) = \varepsilon$, splitting rows at $d(x) \ge \sqrt{\varepsilon}$ (Markov $\mu_A(H_{\mathrm{big}}) \le \sqrt{\varepsilon}$) and applying Chernoff to $W_b = \frac{1}{k}\sum_{a \text{ light}} \mathbf{1}[(X^{(a)}, Y^{(b)}) \in E] \in [0, 1]$ gives
   $$\Pr_{\mu_A^{\otimes k} \times \mu_B^{\otimes k}}\!\left[\frac{1}{k^2}\sum_{a,b=1}^k \mathbf{1}[(X^{(a)}, Y^{(b)}) \in E] \ge \delta\right] \;\le\; 2\!\left(\frac{2e\sqrt{\varepsilon}}{\delta}\right)^{\delta k / 2}.$$
4. **Sharp Black-Box Counterexample ($\Pi_{\text{trans}}$, Test 2):** Sample $M \in [R]^{k \times k}$ i.i.d. uniform; set $X^{(a)} = \text{row } a$, $Y^{(b)} = \text{col } b$ (or unordered multisets), and $E = \bigcup_{r=1}^R (U_r \times V_r)$ where $U_r = \{r \in x\}, V_r = \{r \in y\}$. Then $\mathbf{X} \sim \mu^{\otimes k}$ and $\mathbf{Y} \sim \mu^{\otimes k}$ are *exact* independent products, every cross-pair $(X^{(a)}, Y^{(b)})$ shares $M_{a,b}$ (with maximal correlation $\rho(Q_{\text{trans}}) \approx 1/k$), yet **$Q_{\text{trans}}(E) = 1$** while **$P_0(E) \le k^2 / R$**. At $R = k^6$, $R^{k^{-a}} P_0(E)^c \to 0$ for all $a, c > 0$. Diagnosis: $\Pi_{\text{trans}}$ has single-rectangle exponent $\alpha(Q_{\text{trans}}) \to 1/2$ on $U_1 \times V_1$ (despite $\rho = 1/k$), so $\mathcal{C}_k$'s product-marginal coupling property alone cannot prove Target (i).

---

## 4. Theorem 3: Attacks on Multi-Diagonal Planting, Behrend Sets, & Parallel-Worker Transfer

1. **Block-/Stride-Disjoint $\mathcal{C}_k$ Planting (Test 4):** Partition $[n]$ into padded blocks $I_r = \{2rk, \dots, 2rk+k-1\}$, $J_s = \{2sk, \dots, 2sk+k-1\}$ ($m = n/(2k)$) and couple $(I_r, J_{c^*-r})$ by $\mathcal{C}_k$ ($k = \lfloor 1/(2p) \rfloor$), making all $2k-1$ diagonals $2c^* k + d$ disjoint away from a planted hit. Because every non-target macro-pair has block-activity prob $q_{\mathrm{bit}} = 1 - (1-p/2)^k = \Theta(1)$ (independent of $p$!), Round 1 needs only $s = O(\log n)$ active Alice blocks ($O(\log^2 n)$ bits) for Bob to uniquely identify $c^*$ (100/100 runs in Test 4 across $p \in \{0.05, 0.025, 0.0125\}$). Round 2 broadcasts $c^*$ and worker $z = r$ exchanges the $O(kp) = O(1)$ active bits in $(I_r, J_{c^*-r})$ in $O(\log^2 n)$ bits with zero false positives. Identical $O(\log^2 n)$ attack breaks stride-$n/k$ residue-class alignments.
2. **Behrend Isolated Diagonals (Test 5):** For any 3-AP-free set $A \subseteq [n/2]$ ($|A| = n \cdot 2^{-O(\sqrt{\log n})}$) and shift $s$, $M_X = A, M_Y = A + s$ yields $|A|$ simultaneously isolated diagonals $t = 2a + s$. However, Bob broadcasts $s$ in $\log n$ bits and worker $z = a$ checks $X_a Y_{a+s}$ in 2 bits; more generally, $|\mathrm{Iso}(M_X, M_Y)| \le 2n - 1$ always (at most 1 isolated pair per diagonal), far below the pointwise capacity packing bound $|S| \le O(an^{3/2} + a^2 n)$.
3. **Parallel $s$-Worker Hypercontractivity Barrier (Test 5):** On $m = L/p^2$ coordinates partitioned into $s$ blocks of size $m/s$, $s$ *completely separate, non-communicating* 2-way protocols $W_1, \dots, W_s$ each run Håstad–Wigderson on their own block in $h = O(p \cdot m/s) = O(L/(sp))$ bits, achieving $Q(\bigwedge_z W_z) \ge 1/2$ and $P_0(\bigwedge_z W_z) \le e^{-L}$ at $s h = O(L/p)$. Thus any transfer for $s$ parallel $h$-bit cells must pay $2^{\Omega(s h p)}$, confirming `UnionCheck` §3.3's barrier ($p \le O(1/(sh))$) is sharp even for parallel workers and blocks direct planted posterior contrast (`paired_cells.md` Eqs. (5)–(7)) for 2-way cells.

---

## 5. Theorem 4: 3-Line Constant-Free Proof of `UnionCheck` Theorem B

**Theorem 4.** *For any coupling $Q$ with marginals $(\mu_A, \mu_B)$ satisfying $\mathbb{E}_Q[fg] \le \|f\|_{1/\alpha}\|g\|_{1/\alpha}$ ($\alpha \in [1/2, 1]$) and any union $E = \bigcup_{r=1}^R (U_r \times V_r)$:*
$$Q(E) \;\le\; R^{\frac{1}{\alpha+1}} \cdot P_0(E)^{\frac{3\alpha}{2(\alpha+1)}} \qquad (\text{exact constant } C = 1).$$

*Proof.* Partition $E = \bigsqcup_{r=1}^R E_r$ ($E_r \subseteq U_r \times V_r$) and set $p_r(x) := Q(E_r \mid X = x)$, $q_r(y) := Q(E_r \mid Y = y)$.
1. Since $\sum_r p_r \le 1$, $\sum_r q_r \le 1$, and $\operatorname{supp}(p_r \otimes q_r) \subseteq U_r \times V_r \subseteq E$, Cauchy–Schwarz gives $\sum_r p_r(x)^{1/2} q_r(y)^{1/2} \le \mathbf{1}_E(x,y)$, hence $\sum_r \mathbb{E}_{\mu_A}[p_r^{1/2}]\mathbb{E}_{\mu_B}[q_r^{1/2}] \le P_0(E)$.
2. By hypercontractivity at exponent $\alpha/2$, $\mathbb{E}_Q[\mathbf{1}_{E_r} p_r^{\alpha/2} q_r^{\alpha/2}] \le (\mathbb{E}_{\mu_A}[p_r^{1/2}]\mathbb{E}_{\mu_B}[q_r^{1/2}])^\alpha$. Also $\mathbb{E}_Q[\mathbf{1}_{E_r} p_r^{-1}] \le \mu_A(U_r)$ and $\mathbb{E}_Q[\mathbf{1}_{E_r} q_r^{-1}] \le \mu_B(V_r)$.
3. Writing $1 = (p_r^{\alpha/2} q_r^{\alpha/2})^{\frac{1}{1+\alpha}} (p_r^{-1})^{\frac{\alpha}{2(1+\alpha)}} (q_r^{-1})^{\frac{\alpha}{2(1+\alpha)}}$ and applying 3-term Hölder on $Q|_{E_r}$ gives
   $$Q(E_r)^{1 + 1/\alpha} \;\le\; \mathbb{E}_{\mu_A}[p_r^{1/2}]\,\mathbb{E}_{\mu_B}[q_r^{1/2}] \cdot (\mu_A(U_r)\mu_B(V_r))^{1/2} \;\le\; \mathbb{E}_{\mu_A}[p_r^{1/2}]\,\mathbb{E}_{\mu_B}[q_r^{1/2}] \cdot P_0(E)^{1/2}.$$
Summing over $r \in [R]$ gives $\sum_r Q(E_r)^{1+1/\alpha} \le P_0(E)^{3/2}$, and Hölder finishes with $C = 1$. Across all $\gamma > 0$ in $\sum_r p_r^\gamma q_r^\gamma$, $\gamma = 1/2$ uniquely maximizes the exponent ratio $c_0/\beta = 3\alpha/2$ (Test 6). $\square$

---

## 6. Relevant 2025–2026 Literature

- **Andoni, Jiang & Weinstein (STOC 2025, arXiv:2506.20761):** *A Framework for Building Data Structures from Communication Protocols* — $\tilde{\Theta}(\sqrt{d\log(1/\varepsilon)})$ 1-sided $\varepsilon$-error Set-Disjointness under product distributions (sharpening Babai–Frankl–Simon 1986) and $\tilde{O}(\sqrt{w\log(1/\varepsilon)})$ UAM for $w$-wildcard Partial Match (matching our dimension-reduction analysis; note that for symmetric $m = L/p^2$, $\sqrt{mL} = L/p$).
- **Göös, Pitassi & Watson (ITCS 2015 / Algorithmica 2016):** *Zero-Information Protocols and Unambiguity in Arthur–Merlin Communication* — $\mathrm{UAM}(\mathrm{INT}_n) = \Omega(n)$, discrepancy vs. corruption separation for UAM, and the standing $\omega(\log m)$ explicit lower-bound barrier for full $\mathrm{AM}^{cc}$ (still open in 2026; cf. **Ghosh & Shah, arXiv:2401.06378**, achieving explicit OMA/MA bounds while confirming full $\mathrm{AM}^{cc}$ remains stuck at $O(\log n)$).
- **Göös & Watson (ToC 2016):** $\mathrm{SBP}^{cc} = \text{corruption}$ and $\mathrm{USBP}(\mathrm{DISJ}_n) = \Omega(n)$.
