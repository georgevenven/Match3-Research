# Audit of Theorem (3) in `sprint/stability.md`

**Verdict:** Theorem (3) and its proof ([stability.md](../stability.md#L28-L32), [lines 80–134](../stability.md#L80-L134)) are **sound**. No counterexample or fatal gap was found. Below is a component-by-component audit, minor fixes/tightenings, the strongest valid version, and a literature comparison. All adversarial checks live in [audit_tests.py](audit_tests.py).

---

## 1. Component Audit

1. **Public univariate proxies & captured groups ([lines 86–99](../stability.md#L86-L99)).**
   - Grouping level-$(a-1)$ proxies by their unique free switch on $C_{a-1}$ persists on $C_j \subseteq C_a \subseteq C_{a-1}$: a nonconstant function of a switch still free in $C_j$ remains nonconstant after fixing other switches; already-revealed switches never move on forced paths.
   - Because each stage-$a$ observation includes both source identities and old proxy records (and the receiver's old proxy), fixing $u_{ia}$ forces every moving group $G_a(v)$ ($v \neq u_{ia}$) to be unselected at both $z$ and $z^v$ (both in $C_j \subseteq C_a$).
   - Zero-total edge case ([line 117](../stability.md#L117)) is airtight: if $Z_z = 0$, the complement has mass $0$ at $z^v$; positive mass in $G_a(v)$ at $z^v$ would give share $1 > \theta_a$, contradicting capture without selection at $z^v$. Hence $Z_{z^v} = 0$ and the entire path has zero mass.

2. **Radii $R_{j,a}$ ([lines 97, 111–115](../stability.md#L97)).**
   - With $R_{j,a} = 2 + 2(j-a)$ and paths allowing $\le j-a+1$ overrides, both $d_H(x, z^v) \le j-a+2 \le R_{j,a}$ and $(j-a+1)+R_{a,d} \le R_{j,d}$ (tight at $a=j-1$) hold.
   - **Tightening:** Since layer $a=j$ needs $0$ overrides, inducting $P'(a)$ on paths with $\le j-1-a$ overrides (so forced paths at layer $a$ use $\le j-a$ overrides) makes **$R'_{j,a} = 1 + (j-a)$** exact: $(j-a)+1 = R'_{j,a}$ and $(j-a)+R'_{a,d} = R'_{j,d}$.
   - **Tightness:** Test 2 in [audit_tests.py](audit_tests.py) gives explicit counterexamples breaking $R_{1,1}=0$ ($200$ moving switches lifting total mass from $1$ to $201$, giving mean jump $1.99$ while all moving shares stay $\le 1/201 \le \theta$ at both endpoints, caught only at $x^{v_1}$) and $R_{2,1}=1$ (overriding $u_0$ shifts $x$ by $1$, placing the witness neighbor at distance $2$). Thus $R'_{j,a} = 1+(j-a)$ is sharp for this proof.

3. **Random paths with overrides ([lines 107–123](../stability.md#L107-L123)).**
   - Sharing one underlying vector of iid $\mathrm{Unif}(0,1)$ flip times across all forced paths guarantees that adding override $u_{ia}:=w(u_{ia})$ produces a path $\Pi'$ passing through $w$ at the same time $\tau$ without conditioning on $w$.
   - Every edge $(v_{s-1}, v_s)$ lies wholly in the $t \le 1/2$ half or the $t \ge 1/2$ half (midpoint $v_r$ lies in both). Hoeffding gives failure $\le \exp(-1/(8\theta_a))$ per half-constraint since $\sum m_r^2 \le \theta_a Z_z^2$.
   - The per-edge mean change bound is sharp: $\max_{|v|,|v'|,|\mu|\le V,\, 0\le \alpha,\alpha'\le \beta} |\alpha(v-\mu)-\alpha'(v'-\mu)| = 2\beta V$, giving $2(8\theta_a)V = 16\theta_a V \le \eta_a V/8 < \eta_a V/2$.

4. **Reachable separation ([lines 7–11, 95, 121–123](../stability.md#L121-L123)).**
   - Separation is never invoked at $z^v$ or on malformed/default proxy tuples: $z^v$ is only used to bound proxy mass $m_v(z^v) \le 2\theta_a Z_z$, which equals the true mass on $\Pi'$ because $\tilde{r}_{i,a-1}$ and $\tilde{r}_{s,a-1}$ ($s \in G_a(v)$) depend only on $(u_{ia}, v)$. Separation is applied solely to adjacent vertices $(u, u')$ on $\Pi'$, where $P(a-1)$ already guarantees all level-$(a-1)$ proxies equal the true reachable records.
   - **Strengthening:** Separation need only hold on **distinct** inputs (no repetitions required at modulus $N^4$). The $\le 2N$ symbols of the disjointness cube (and likewise the $2N$ symbols of the small-face $N$-cube) are all pairwise distinct except with probability $\le 4/N^2$; on that public event every vertex of the cube is distinct, and aborting with output $0$ on public collision shifts $\mu_0(E), \mu_1(E)$ by $O(1/N^2)$.

5. **Adaptive exposures ([lines 101, 127–131](../stability.md#L101)).**
   - Valid: at entry to stage $a$, $C_{a-1}$, the level-$(a-1)$ proxies, and the stage-$a$ grouping are fixed conditionally on banks $1,\dots,a-1$, and are independent of bank $a$. Checking capture on $B_{C_{a-1}}(x, R_{L,1}+2)$ (defined in the *entry* cube $C_{a-1}$) avoids all conditioning on stage-$a$ reveals and covers every distance-$\le 2$ surviving neighbor at every later stage, under both $\mu_0$ and $\mu_1$.
   - Minor wording slack in [line 101](../stability.md#L101): $R_{j,a}+2 \le 2D$ already fits in radius $2D$ (the text mentions $2D+2$ while quoting $(2N)^{2D+1}$ vertices; $(2N)^{2D+2}$ still leaves $e^{-J}$ negligible).
   - For the $m = O(1)$ amplified runs in [line 131](../stability.md#L131), running independent simplifications (or reusing disclosed bits with fresh banks) keeps $\Pr[\neg G] \le m \cdot 10^{-6}$ and $E[\mathbf{1}_G D_{\text{tot}}] = O(cr)$ with no adaptive leak.

6. **Charging to five-position cubes ([lines 68–70, 127–133](../stability.md#L127-L133)).**
   - Each disclosure $u_t$ at stage $j_t$ charges to a free pair $\{u_t, v_t\}$; since $u_t$ is permanently fixed afterwards, all charged pairs across all stages are distinct.
   - On the good event $G$, all four vertices of $\{x, x^{u_t}, x^{v_t}, x^{u_t v_t}\} \subseteq C_{j_t-1}$ have exact level-$(j_t-1)$ proxies, so the true-record bank-$j_t$ observation is multivariate on that face $\subseteq K_{\{u_t, v_t\}}$. Thus $\mathbf{1}_G \cdot D \le \sum_{\{u,v\}} \mathbf{1}_{E_{\{u,v\}}}$ without conditioning $E_{\{u,v\}}$ on $G$.
   - For each fixed $K_{\{u,v\}}$ under $\mu_0$, alternatives are pairwise independent uniform and outside observed pairs are independent of $K$ (even with active mates). Splitting $E_{\{u,v\}}$ into Case 1 (some level-$<L$ true record is multivariate on $K$, cost $O(B_{L-1}^2/N)$ via fresh $q_j$ observations) and Case 2 (all level-$<L$ true records are univariate on $K$ and some bank-$j$ true-record observation is multivariate on a $0^k$-face, cost $\sum_{j=1}^L O(((Q_j/q_j)B_j)^2/N) = O(A^2/N)$, valid conditionally on any fixed realization of bank $j$) is completely rigorous.

---

## 2. Strongest Valid Version & Simplifications

1. **Sharper radius:** $R'_{j,a} = 1 + (j-a)$, reducing the entry-cube ball radius from $2D$ to $D+1$.
2. **Eliminate $D^2$ and $H$ from $J$:** Whenever $H > N$, $B_L \ge H > N$ makes (3) trivial. For $H \le N$ and $D \le \log_2 N$, both the capture union bound ($\le (2N)^{D+5} e^{-J'}$) and Hoeffding union bound ($\le (2N)^{2D+2} \exp(-1/(8\theta_a))$) hold with
   $$J' = 10(D+2)\ln(2N),\qquad \theta_j = \min\!\left(\frac{\eta_j}{128},\,\frac{1}{64 J'}\right),\qquad Q_j = \lceil J'/\theta_j \rceil.$$
3. **Sharper oversampling factor:** Since $Q_j/q_j = O(J' + \eta_j (J')^2)$, setting $A' = \max_{j \le L} (J' + \eta_j (J')^2) B_j \le (J' + \eta_{\max}(J')^2) B_L$ gives
   $$(A')^2 (C+1) = \Omega(N),$$
   improving the overhead in $A$ from $\Theta(D^4 \ln^2(2NDH))$ to $O(D^2 \ln^2(2N))$ (and $O(D \ln(2N))$ when all $\eta_j \le 1/J'$), while holding under separation on **distinct** inputs only.

---

## 3. Literature Comparison

- **Sanford, Hsu, Telgarsky (NeurIPS 2023; ICML 2024):** Proved 1-layer Match3 communication lower bounds and logarithmic-depth MPC equivalences; no unconditional multi-layer dense-attention lower bound for Match3.
- **Peng, Narayanan, Papadimitriou (2024) & Chen, Peng, Wu (arXiv:2412.02975):** Multi-layer lower bounds for function composition via multi-party autoregressive communication require **causal (decoder-only)** masking; Chen–Peng–Wu explicitly separate causal decoders from bidirectional encoders. Theorem (3) applies to **bidirectional** dense attention.
- **Hahn (2020), Hao–Angluin–Frank (2022), Ding (2026, arXiv:2611.39147):** Switching-lemma lower bounds for UHAT and dynamic top-$k$ sparse attention (e.g., Andreev's function) require exact hard/top-$k$ selection on all layers. Theorem (3) handles **dense positive-weight** attention under reachable $\eta_l$-separation in the prefix AND an **unrestricted dense** final layer via Klauck (2010) / Chattopadhyay–Lovett–Vinyals (2019) comparison-tree corruption bounds.
- **Kozachinskyi et al. (2026):** 1-layer softmax head-separation via real-closed-field sensitivity; orthogonal to multi-layer Match3.

**Conclusion:** Theorem (3) is neither implied by nor subsumed by competing published results.
