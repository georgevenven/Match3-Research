# Independent Audit of `JointCells`, Union-of-Rectangles Hypercontractivity, and All-Target Fixed-Grid `FullHead`

## 1. Union-of-Rectangles Hypercontractivity (JointCells Eq. (2))

Target inequality: for disjoint Bernoulli-$p$ $Q$ vs. $P_0 = \mu_p \times \mu_p$ ($\alpha = 1 - p$) and any union $E = \bigcup_{r=1}^R (U_r \times V_r)$,
$$Q(E) \;\le\; C \cdot R^{K p} \cdot P_0(E)^c. \tag{2}$$

### Verdict: **Still Open (No Proof of $R^{O(p)}$; Zero Counterexamples Found)**
We establish two new structural results, correct an algebraic error in `JointCells` Thm 5.2, and rule out natural counterexample families:

1. **Theorem A (Nonnegative-Rank Hypercontractivity & Exact LP Dual):** For **any** coupling $Q$ with hypercontractivity exponent $\alpha \in [1/2, 1]$ and any event $E$ admitting $h(x,y) = \sum_{r=1}^R f_r(x) g_r(y)$ ($f_r, g_r \ge 0$) with $\mathbf{1}_{E \cap \operatorname{supp}(Q)} \le h \le \mathbf{1}_E$ (or $\sum_r (f_r g_r)^{1/\alpha} \le C' \mathbf{1}_E$),
   $$Q(E) \le \sum_{r=1}^R \|f_r\|_{1/\alpha}\|g_r\|_{1/\alpha} \le R^{1-\alpha}\left(\sum_{r=1}^R \|f_r\|_{1/\alpha}^{1/\alpha}\|g_r\|_{1/\alpha}^{1/\alpha}\right)^\alpha \le (C')^\alpha R^{1-\alpha} P_0(E)^\alpha.$$
   By LP duality over couplings $Q$ with $\alpha(Q) \ge \alpha$, $\sup_{Q} Q(E)$ equals the minimum of $\sum_s \|f_s\|_{1/\alpha}\|g_s\|_{1/\alpha} + \mathbb{E}_{\mu_A}[u] + \mathbb{E}_{\mu_B}[v]$ over $\sum_s f_s g_s + u + v \ge \mathbf{1}_E$. Hence any violation of (2) requires a **non-uniform overlap gap**: multiplicity $m(x,y) \approx 1$ on $E \cap \operatorname{supp}(Q)$ vs. $m(x,y) \gg 1$ on $E \setminus \operatorname{supp}(Q)$ (separating Boolean rank $\operatorname{rank}_B(E)$ from fractional $L_{1/\alpha}$ nonnegative covering).

2. **Theorem B (New Unconditional Bound & Correction of `JointCells` Thm 5.2):** Partitioning $E = \bigsqcup_{r=1}^R E_r$ ($E_r \subseteq U_r \times V_r$), setting $p_r(x)=Q(E_r\mid X=x), q_r(y)=Q(E_r\mid Y=y)$, and thresholding $A_r = \{p_r \ge Q(E_r)/(4\mu_A(U_r))\}$, $B_r = \{q_r \ge Q(E_r)/(4\mu_B(V_r))\}$ gives $Q(A_r \times B_r) \ge \frac{1}{2}Q(E_r)$, hence $\mu_A(A_r)\mu_B(B_r) \ge (Q(E_r)/2)^{1/\alpha}$. Integrating $\sum_r p_r^{1/2} q_r^{1/2} \le \mathbf{1}_E$ over $P_0$ and using $P_0(U_r \times V_r) \le P_0(E)$ yields $\sum_r Q(E_r)^{1+1/\alpha} \le 4\cdot 2^{1/\alpha} P_0(E)^{3/2}$. Hölder plus tensor-powering $(Q^{\otimes k}, E^{\otimes k}, R^k)$ ($k \to \infty$) eliminates the constant:
   $$Q(E) \;\le\; R^{\frac{1}{\alpha + 1}} \cdot P_0(E)^{\frac{3\alpha}{2(\alpha+1)}} \qquad \Big(\to R^{1/2} P_0(E)^{3/4} \text{ as } \alpha \to 1\Big).$$
   Using $\sum_r p_r q_r \le \mathbf{1}_E$ ($t=1$) yields $R^{\frac{\alpha+1}{2\alpha+1}} P_0(E)^{\frac{2\alpha}{2\alpha+1}}$, **not** `JointCells` line 102's claimed $R^{\frac{1}{2\alpha+1}} P_0(E)^{\frac{2\alpha}{2\alpha+1}}$ (which misapplied Hölder with $s=2\alpha+1$ instead of $s=(2\alpha+1)/\alpha$). However, the $R$-exponent remains $\ge 1/2$, not $O(p)$.

3. **Counterexample Probes (All Yield $< 1.0$):**
   - **Small-$m$ caveat:** `JointCells` Test 5 ($m=5, p=0.1$) had $p^2 m = 0.05 \ll 1$, where even $E = \operatorname{supp}(Q)$ satisfies $Q / (2^p P_0^{1-p}) < 1$.
   - **Large-$p^2 m$ & analytic families:** Tested disjointness/Kneser slice covers ($\frac{\ln(1/P_0)}{p\ln R} \le \frac{1}{2\ln 2}$), random halfspaces/spherical LSH (tight at ratio $1$), subcube LSH ($O(p)$), gap-disjointness covers ($\le \frac{1}{2\ln 2}$), correlated Gaussians (CLT limit), weight-space ($m \le 200, p^2 m \le 14.7$), hypercube ($m=7, p \le 0.48$), $\mathrm{BSC}_\rho^5$, $\mathrm{NEQ}_M$, intersecting $k$-sets, and general $M \times M$ couplings ($M \le 8$): zero violations of $Q(E) \le R^{1-\alpha} P_0(E)^\alpha$ (`probe_union_hc.py`, `search_counterexamples.py`, `deep_probe.py`).

---

## 2. Independent Audit of `JointCells` Interactive Lower Bounds

| Claim in `JointCells` | Audit Verdict | Findings & Sharpenings |
|---|---|---|
| **Thm 1** ($O(p^{-1}\log^2 n)$ dense attack) | **Sound** | Confirmed: interactive lower bounds require $p = O(1/(h+\log n))$. |
| **Thm 2** (1-Cell Worker-OR, $h = \Omega(N^{1/4})$) | **Sound** | Posterior conditioning given $(M_X, M_Y, Y)$ is exact because $(M_X, M_Y, Y)$ has identical law under $\mathcal{P}_{11}^{i,j}$ and $\mathcal{P}_{01}^{i,j}$ and $A_{z,\tau}$ partitions $\{0,1\}^n$. Transcript split at $p_\tau q_\tau \ge 2^{-2h}$ works (using $x_\tau^{0.8} \cdot O(1) \le 2^{-1.6h}$ for small $x_\tau$). |
| **Thm 3** (1-Way Pair-OR, $h = \Omega(N^{1/10})$) | **Sound; sharpened to $\Omega(N^{1/9})$** | Both Alice-side (fibers of $(a_t, a_z)$) and Bob-side (fibers of $(b_t(\cdot, a_t), b_z(\cdot, a_z))$) posterior conditionings are exact; $\widetilde{E}_{i,j,z}$ is a disjoint union of $\le 2^{2h}$ rectangles. **Sharpening:** On $P_0$, restricting $G_i^A$ to $t \in i + M_Y$ ($|M_Y| \le 2pn$) with $D = \sqrt{pn}$ tightens $\mathbb{E}_{i,j}[P_0(B_{i,j})]$ from $O(a/\sqrt{n})$ to $O(a\sqrt{p}/\sqrt{n} + a^2/n)$, improving 1-way Pair-OR to **$h = \Omega(N^{1/9})$** ($\Delta = p^{1/4} n^{1/4}$). Note: for FP $\le N^{-9}$ (nonzero), take $\gamma = n^{-6}$ so wrong-mark probability $4Nn^2\gamma = O(n^{-3})$. |
| **Thm 3 Cor.** (One-sided `FullHead`) | **Sound (with two caveats)** | Bob-row query dependence on $Y_j \in \{0,1\}$ costs only a factor $2$ (Alice sends both cases). **Caveats:** (i) All cells must be one-sided on the *same* party's side (mixed Alice/Bob one-sidedness breaks $G^A(M_X, X)$); (ii) fails for general polynomial-grid `FullHead` (see §3). |
| **Thm 4.1** (Direct Planted Capacity) | **Sound for $\gamma=0$; gap + fix for $\gamma>0$** | For $\gamma > 0$, the literal claim $|\{X \in \Omega_v : X_{i_0}=1\}| \le 2^{|M_X|-ak}$ is **false**: Test 3 gives an explicit $\gamma=0.1$ instance ($|M_X|=12, |F_S^A|=9$) with $|\Omega_v| = 10 \cdot 2^{|M_X|-9}$. **Fix:** Discard the wrong-mark event first ($\le 4Nn^2\gamma = O(n^{-3})$ at $\gamma=n^{-6}$), then $|\Omega_v \cap \text{Good}| \le 2^{|M_X|-ak}$. |
| **Thm 5.1** (Conditional $h = \Omega(N^{1/6})$) | **Subtlety + sharpened to $\Omega(N^{1/5})$** | Lifting $(4/p^2)$ *outside* (2) yields $O(p^{-2}(a/\sqrt{n})^c) \implies h = \Omega(N^{\frac{c}{2(2+c)}})$ ($c$-dependent, e.g. $N^{1/10}$ at $c=1/2$). To recover $c$-independent **$N^{1/6}$** (for any $c \in (0, 1]$), one **must** apply (2) directly to $(\mathcal{P}_{11}^{i,j}, \widetilde{P}_0^{i,j})$ after conditioning on private bits $(U, V)$ (via $X_u = M_X(u) U_u$) and off-diagonal masks, using Jensen for $c \le 1$, which places $4/p^2$ *inside* $(\cdot)^c$. Combining with our $\sqrt{p}$-sharpening upgrades this to **$h = \Omega(N^{1/5})$** (still conditional on (2)). |

---

## 3. Fixed-Grid `FullHead` with All-Target Paired-OR Readout

1. **Why One-Sided Reduction Fails for General `FullHead`:** Even with $O(1)$-bounded logits ($s \in [0, 1]$) and polynomial grid $S = N^3$, setting $e_A(i, 1) = 1 + (i+1)/S$, $e_B(j, 1) = 1 + (j+1)/S$ makes *both* $A_c(X)$ and $B_c(Y)$ take $V = \binom{n+1}{2}+1 = \Theta(N^2)$ distinct values (Test 5A), rendering `JointCells` Thm 3 Corollary ($Vh = \Omega(N^{1/10})$) vacuous.
2. **New Structural Result ($K_{\max}$-Free 2-Round Compression):** Because $0 \le e_k / Z \le 1$ always, $q_S(e_k / Z) \in \{0, 1/S, \dots, 1\}$ has at most $S$ jump points per source, so $|\Theta_{c,r}| \le 6nS$ **regardless of $K_{\max}$** (Test 5B). Applying `paired_cells.md`'s 1D-interval sampling to $A_{c,r}(X) \in \mathbb{R}$ and $B_{c,r}(Y) \in \mathbb{R}$ compresses Round 1 to $O(H(\log N + \log S))$ bits (error $O(N^{-18})$), completely eliminating $\log K_{\max}$ from the 2-round cost $h = O(H(m+1)(\log S + \log V_{\max} + \log N))$.
3. **Why Block-Partition Posterior Contrast (`paired_cells.md` Eqs. (5)–(7)) Fails for 2-Round `FullHead`:** Partitioning workers into $g = N/s$ blocks of size $s$ and adding $r = s$ auxiliary targets gives an interactive $(2s+1)h$-bit protocol $\Pi_{G,t}$. Transferring the posterior-change term $(u_{\mathrm{pre},t}(i) - u_{\mathrm{pre}}(i))^2$ from $P_0$ to $\mathcal{P}_{\mathrm{mix}}$ via sharp hypercontractivity forces $p = O(1/(sh))$, making the summed $g$-block bound $O(h/(s p^2)) = O(s h^3) \ge 1$.
4. **Honest Status:** An **unconditional** polynomial lower bound for general two-sided-denominator fixed-grid `FullHead` with arbitrary all-target paired-OR readout remains **open**; it reduces unconditionally to proving Union-of-Rectangles Hypercontractivity (2) (giving $H(m+1)(\log S + \log V_{\max} + \log N) = \Omega(N^{1/5})$ without any $K_{\max}$ assumption).

---

## 4. Literature Context & Files

- **Literature:** Klauck (CCC 2003, corruption/rectangle bounds & $\mathrm{MA}(\mathrm{DISJ})=\Omega(\sqrt{n})$); Aaronson–Wigderson (TOCT 2009, $\mathrm{MA}(\mathrm{DISJ})=\widetilde{O}(\sqrt{n})$); Göös (FOCS 2015, $\mathrm{UP}^{cc}$ vs. $\mathrm{NP}^{cc}$); Göös–Lovett–Meka–Watson–Zuckerman (STOC 2015, nonnegative juntas); Göös–Watson (ToC 2016, $\mathrm{SBP}^{cc} = \text{corruption}$, noting $\mathrm{NP}^{cc} \subseteq \mathrm{SBP}^{cc}$); Ahlswede–Gács (1976) & Kamath–Anantharam / Nair (2014–2016, hypercontractivity ribbons); Babai–Frankl–Simon (1986, product-distribution disjointness).
- **Artifacts in `sprint/UnionCheck/`:** [`REPORT.md`](REPORT.md), [`verify_union_check.py`](verify_union_check.py), [`tests.txt`](tests.txt), [`probe_union_hc.py`](probe_union_hc.py), [`search_counterexamples.py`](search_counterexamples.py), [`deep_probe.py`](deep_probe.py).
