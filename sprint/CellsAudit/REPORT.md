# Independent Audit: 4-Cell OR Lower Bound for Boolean Convolution

## 1. Executive Verdict

- **Main Result Audited**: **SOUND.** Every step of the one-sided-error lower bound for separated $b$-bit query/worker encodings with $\mathrm{Out}_t(X,Y) = \bigvee_{z=1}^N g_{t,z}(X^{\mathrm{q}}_t, X^{\mathrm{w}}_z, Y^{\mathrm{q}}_t, Y^{\mathrm{w}}_z)$ ($N \approx 3n$, zero false positives on negatives, $\ge 2/3$ acceptance on unique positives) holds with zero fatal gaps.
- **Sharp Improvement & Simplification**: The tensorized inequality for disjoint Bernoulli-$p$ masks holds with the **exact sharp exponent $\alpha = 1 - p$** (not merely $1 - \sqrt{p}$), via an elementary 10-line calculus + Minkowski proof. Setting $p = 1/\ln n$ immediately improves the lower bound by a full $\log n$ factor from $\Omega(\sqrt{n}/\log^2 n)$ to
  $$b = \Omega\!\left(\frac{\sqrt{n}}{\log n}\right),$$
  and asymmetric cell sampling generalizes this to **$b\sqrt{N} = \Omega(n/\log n)$** for all $1 \le N \le n^2$, matching the trivial block upper bound $b = \lceil n/\sqrt{N} \rceil$ across the entire range up to one $\log n$ factor. Step 5 (union bound + greedy removal) also collapses into a single 4-line pass.
- **Two-Sided Error Extension**: Extends cleanly to polynomially small false-positive rate $\varepsilon_0 \le n^{-6}$ via $\eta$-soft-forcing + Shannon-entropy fiber counting (same $\Omega(\sqrt{n}/\log n)$ bound). At $\varepsilon_0 \ge 1/N$ (including ordinary two-sided error $\varepsilon_0 = 1/3$), the per-worker forcing/bias method **fundamentally breaks**: we construct an explicit $b = 1$ encoding with $\mathrm{TP} = 1$, $\mathrm{FP} = 1/N$, and $I(X_1; X^{\mathrm{w}}_z) = 0$ for every worker $z \in [N]$.
- **Normalized Softmax Extension**: Complete four-regime dichotomy:
  1. *One-sided zero-boundary* ($w_{t,z} > 0, v_{t,z} \ge 0$, $\mathrm{Attn}_t = 0$ on negatives): reduces verbatim to $\mathrm{OR}_z \implies b = \Omega(\sqrt{n}/\log n)$.
  2. *Bounded weight ratio $R = w_{\max}/w_{\min}$ & expectation gap $\eta$* (even two-sided, single query $t$): reduces to 1-worker $\mathrm{UDISJ}_n \implies b = \Omega(\eta^2 n / R^2)$ (hence $\Omega(n)$ for constant $R, \eta$).
  3. *Unrestricted gap ($\eta = \Theta(1/n^2)$)*: **REFUTED** by an exact deterministic $b = O(\log n)$-bit conjugate-symmetric FFT protocol using $N = 2(n+1) \le 3n$ workers, binary values $v_{t,z} \in \{0,1\}$, and $w_{t,z} \in [1/2, 3/2]$ ($R \le 3$).
  4. *Interior threshold $\tau \in (0,1)$, constant gap $\eta = \Omega(1)$, weight ratio $R = \Theta(N^2)$*: implements depth-2 decision lists $(\bigvee g^+_z) \wedge \neg(\bigvee g^-_z)$ with zero error and gap $> 0.98$, breaking per-worker forcing via our $b = 1$ gadget (remains open).

All claims and counterexamples are verified in [`audit_tests.py`](audit_tests.py) (output in [`tests.txt`](tests.txt)).

---

## 2. Line-by-Line Audit of the Proposed Proof

### Step 0: Yao Reduction to Deterministic Sound Protocols
Because false positives have probability $0$ on every negative triple $(X, Y, t)$ (a finite set), almost every fixed realization $r$ of public/private randomness yields a **deterministic** protocol with zero false positives on all negative inputs. Averaging acceptance probability over $r$ on any distribution supported on unique-positive inputs $(X, Y, t)$ yields a fixed deterministic protocol accepting with probability $\ge 2/3$ and zero false positives everywhere. **Verified.**

### Step 1: Planted Distribution $\mathcal{P}$ and Exact $2/p$ Lifting
Draw $(i, j) \sim \mathrm{Unif}([n]^2)$ and set $t = i + j \in T := \{2, \dots, 2n\}$ ($|T| = 2n - 1 < 2n$). Set $i \in M_X, j \in M_Y$ and $X_i = Y_j = 1$. For every other pair $(r, s) \in [n]^2$ with $r + s = t$, choose independently: $(r \in M_X, s \notin M_Y)$ w.p. $p$, $(r \notin M_X, s \in M_Y)$ w.p. $p$, or neither w.p. $1 - 2p$ (valid for $p \le 1/2$). Include every unpaired $r$ in $M_X$ and unpaired $s$ in $M_Y$ independently w.p. $p$. Set $X_r = 0$ for $r \notin M_X$, $X_r \sim \mathrm{Bern}(1/2)$ i.i.d. for $r \in M_X \setminus \{i\}$, and symmetrically for $Y$.

- **Unique hit**: For every $(r, s) \ne (i, j)$ with $r + s = t$, $M_X$ and $M_Y$ are disjoint on $(r, s)$, so $X_r Y_s = 0$; meanwhile $X_i Y_j = 1$. **Exact.**
- **Marginal independence & $2/p$ lifting**: Conditioned on $(i, j) = (i_0, j_0)$, every $r \ne i_0$ belongs to a distinct pair or is unpaired, so $\mathbf{1}[r \in M_X] \sim \mathrm{Bern}(p)$ i.i.d., independent of $j_0$. Thus the conditional marginal of $(M_X, X)$ given $(i_0, j_0)$ equals the unplanted base law $\mu_p$ ($M_X \sim \mathrm{Bern}(p)^n$, fair bits on $M_X$, $0$ outside) conditioned on $\{i_0 \in M_X, X_{i_0} = 1\}$, an event of $\mu_p$-probability $p/2$. Hence for every event $A(M_X, X)$,
  $$\Pr_{\mathcal{P} \mid i_0, j_0}[A(M_X, X)] \le \frac{2}{p} \Pr_{\mu_p}[A(M_X, X)].$$
  This lifting is exact and tight (verified in Test 1).

### Step 2: Individual Forcing Lemma
Suppose deterministic $g_{t,z}(X^{\mathrm{q}}_t(X), X^{\mathrm{w}}_z(X), Y^{\mathrm{q}}_t(Y), Y^{\mathrm{w}}_z(Y)) = 1$ on planted $(i, j, M_X, M_Y, X, Y)$. For any $X' \in \{0,1\}^{M_X}$ (meaning $X'_r = 0$ for $r \notin M_X$) matching $(X^{\mathrm{q}}_t(X), X^{\mathrm{w}}_z(X))$, if $X'_i = 0$ then $(X', Y)$ is a negative input for $t$ yet $g_{t,z} = 1$, contradicting soundness. Hence $X'_i = 1 = X_i$. Symmetrically, $(Y^{\mathrm{q}}_t(Y), Y^{\mathrm{w}}_z(Y))$ forces $Y_j = 1$ conditional on $M_Y$. Crucially, forcing depends **only** on $(M_X, X)$ (resp. $(M_Y, Y)$), not on the other party or the planted index. **Verified.**

### Step 3: Uniform Counting Lemma
Fix any mask $M \subseteq [n]$ and draw $X \sim \mathrm{Unif}(\{0,1\}^M)$. For any nonempty cell subset $S$ of size $k$ among all $M_{\mathrm{tot}} = |T| + N \le 2n + N$ cells, let $C_S : \{0,1\}^M \to \{0,1\}^{bk}$ be its label tuple and $F_S(M, X) := \{i \in M : \forall X' \in \{0,1\}^M,\, C_S(X') = C_S(X) \implies X'_i = X_i\}$. On each fiber $\Omega_v = C_S^{-1}(v)$, $F_S(M, v)$ is constant and $|\Omega_v| \le 2^{|M| - |F_S(M, v)|}$. Hence
$$\Pr_X[|F_S(M, X)| > a k] \le \sum_{v : |F_S(M, v)| > ak} 2^{-ak} \le 2^{-(a - b)k}.$$
Union-bounding over all $k \ge 1$ and $\binom{M_{\mathrm{tot}}}{k} \le M_{\mathrm{tot}}^k$ sets $S$, choosing $a := b + \lceil \log_2(2 M_{\mathrm{tot}} n^3) \rceil = b + O(\log n)$ yields $\Pr_{\mu_p}[\neg \mathcal{G}_X] \le n^{-3}$, where $\mathcal{G}_X := \{\forall S,\, |F_S(M_X, X)| \le a|S|\}$ (note $F_\emptyset = \emptyset$ always). Monotonicity $S' \subseteq S \implies F_{S'} \subseteq F_S$ holds deterministically. Lifting to $\mathcal{P}$ gives $\Pr_{\mathcal{P}}[\neg \mathcal{G}_X \vee \neg \mathcal{G}_Y] \le \frac{4}{p} n^{-3}$. **Verified.**

### Step 4: Nonpopular Edges via Second Moment (and General-$N$ Extension)
Fix $(M_X, X) \in \mathcal{G}_X$. For each $i \in [n]$, form the bipartite graph $G_i = (T, W, E_i)$ where $(t, z) \in E_i \iff i \in F_{\{t, z\}}(M_X, X)$ (we may restrict $t \in \{i+1,\dots,i+n\}$ so $|L_i| \le n$). Call $z$ **popular at $i$** if $\deg_{G_i}(z) \ge D$ (originally $D = \sqrt{n}$). Let $P_{\mathrm{np}} = \{(i, t) : \exists z \text{ nonpopular at } i \text{ with } (t, z) \in E_i\}$, $L_i = \{t : (i, t) \in P_{\mathrm{np}}\}$, $d_i = |L_i| \le n$. Pick one nonpopular witness $z(i, t)$ per $(i, t) \in P_{\mathrm{np}}$.

Sample $S_T \sim \mathrm{Bern}(q_T)^T$ and $S_W \sim \mathrm{Bern}(q_W)^W$ independently, $S = S_T \cup S_W$, and set $Z_i = \sum_{t \in L_i} \mathbf{1}[t \in S_T \wedge z(i, t) \in S_W]$. Since each fiber $\{t \in L_i : z(i, t) = z\}$ has size $< D$,
$$\mathbb{E}[Z_i] = d_i q_T q_W, \qquad \mathbb{E}[Z_i^2] \le d_i q_T q_W + d_i D q_T^2 q_W + d_i^2 q_T^2 q_W^2.$$
Taking $q_T = 1/D$ gives $\mathbb{E}[Z_i^2] \le 2 d_i q_T q_W + (d_i q_T q_W)^2$, so Paley–Zygmund gives
$$\Pr[i \in F_S] \ge \Pr[Z_i \ge 1] \ge \frac{d_i}{2/(q_T q_W) + d_i} \ge \frac{d_i}{2/(q_T q_W) + n}.$$
- **Original choice ($N \approx 3n, D = \sqrt{n}, q_T = q_W = 1/\sqrt{n}$)**: $\Pr[Z_i \ge 1] \ge \frac{d_i}{3n}$, while $\mathbb{E}[|F_S|] \le a(2n + N)/\sqrt{n}$, giving $|P_{\mathrm{np}}| \le 3a(2n+N)\sqrt{n} = O(an^{1.5})$ and lifted probability $\le \frac{6a(2n+N)}{p n^{3/2}} = O\!\left(\frac{a}{p\sqrt{n}}\right)$. *(Minor edge case: if query and worker cells overlapped, self-loops $t=z$ contribute at most $2an$ pairs and can be removed first; no effect.)* **Verified.**
- **General-$N$ improvement ($1 \le N \le n^2$)**: Balancing $2n q_T = N q_W$ and $N D = n^2/D$ sets $D = n/\sqrt{N}$, $q_T = \sqrt{N}/n$, $q_W = 1/\sqrt{N}$ (capping at $1$ if $N \ge n^2$), giving $\mathbb{E}[|S|] \le 3\sqrt{N}$ and $|P_{\mathrm{np}}| \le 9 a n \sqrt{N}$, lifted probability $\le \frac{18 a \sqrt{N}}{p n}$.

### Step 5: Popular Labels $I_z$ and Merged 4-Line Greedy Removal
Fix $(M_X, X) \in \mathcal{G}_X$, and let $I_z = \{i \in [n] : \deg_{G_i}(z) \ge D\}$. Note that greedy removal is **essential**: if query cells broadcast a shared pool of $\Theta(a\sqrt{n})$ bits, every worker $z$ becomes popular at all of them (Test 3B).

**Simplified merged proof** (eliminating the universal quantifier over all $Z$):
Initialize $E_{\mathrm{exc}} = \emptyset, Z = \emptyset$. While $\exists z \in W$ with $|I_z \setminus E_{\mathrm{exc}}| > 4a$ (pick lexicographically first for determinism), set $E_{\mathrm{exc}} \leftarrow E_{\mathrm{exc}} \cup I_z$ and $Z \leftarrow Z \cup \{z\}$.
1. By construction, $|E_{\mathrm{exc}}| \ge 4a|Z|$.
2. Every $i \in E_{\mathrm{exc}} = \bigcup_{z \in Z} I_z$ has $\ge D$ neighbors in $G_i$ attached to some $z \in Z$. Sampling $S_T \sim \mathrm{Bern}(1/D)^T$ forces $i$ via $Z \cup S_T$ with probability $\ge 1 - (1 - 1/D)^D \ge 1 - e^{-1} > 1/2$.
3. On $\mathcal{G}_X$: $\frac{1}{2}|E_{\mathrm{exc}}| \le \mathbb{E}_{S_T}[|F_{Z \cup S_T}|] \le a(|Z| + 2n/D) \le \frac{1}{4}|E_{\mathrm{exc}}| + \frac{2an}{D}$, hence $|E_{\mathrm{exc}}| \le \frac{8an}{D}$ ($= 8a\sqrt{n}$ at $D = \sqrt{n}$; $= 8a\sqrt{N}$ at $D = n/\sqrt{N}$).
4. Setting $I'_z := I_z \setminus E_{\mathrm{exc}}$ on $\mathcal{G}_X$ and $\emptyset$ otherwise gives $|I'_z| \le 4a$ deterministically, and lifting gives $\Pr_{\mathcal{P}}[i \in E_{\mathrm{exc}} \wedge \mathcal{G}_X] \le \frac{16 a}{p D}$. **Verified.**

---

## 3. Exact Sharp Hypercontractivity ($\alpha = 1 - p$) and Final Bound

### Theorem (Sharp Disjoint-Bernoulli-$p$ Hypercontractivity)
*Let $0 < p \le 1/2$, and let $(A, B) \in \{0,1\}^2$ have $P(0,0) = 1-2p$, $P(1,0) = P(0,1) = p$, $P(1,1) = 0$. Let $q = \frac{1}{1-p} \le 2 \le \frac{1}{p} = q'$. Then for all $f, g : \{0,1\} \to [0,\infty)$,*
$$\mathbb{E}[f(A) g(B)] \le \|f\|_q \|g\|_q.$$
*Equivalently, the Markov operator $(Tg)(a) = \mathbb{E}[g(B) \mid A = a]$ satisfies $\|T\|_{L_q \to L_{q'}} \le 1$. Moreover, $\alpha = 1/q = 1 - p$ is sharp (any $\alpha > 1 - p$ fails).*

**Elementary Proof.**
By scaling, put $f(0) = g(0) = 1$, $f(1) = x^{1-p} \ge 0$, $g(1) = y^{1-p} \ge 0$. We must show $\phi(x, y) := ((1-p)+px)^{1-p}((1-p)+py)^{1-p} - p x^{1-p} - p y^{1-p} - (1-2p) \ge 0$ for all $x, y \ge 0$. At $p = 1/2$ this is Cauchy–Schwarz (equality at $x = y$). For $p \in (0, 1/2)$, fixing $y \ge 0$, write $V = 1 - p + py \ge 1 - p$. Since $(1-p)\ln(1-p) > p\ln p$ on $(0, 1/2)$, we have $V^{\frac{1-p}{p}} \ge (1-p)^{\frac{1-p}{p}} > p$. Setting $\partial_x \phi = 0$ yields the unique minimizer $x^*(y) = \frac{1-p}{V^{(1-p)/p} - p} > 0$, at which $U^{1-p}V^{1-p} - px^{1-p} = (1-p)x^{-p}$. Substituting $x^*(y)$ reduces $\phi(x^*(y), y) \ge 0$ to
$$G(y) := (1-p+py)^{\frac{1-p}{p}} - \frac{(1-2p + py^{1-p})^{1/p}}{(1-p)^{(1-p)/p}} - p \ge 0 \qquad \forall y \ge 0.$$
Note $G(1) = 0$. Differentiating and taking $\frac{p}{1-p}$-th powers, the sign of $G'(y)$ equals the sign of
$$H(y) := (1-p) y^{\frac{p^2}{1-p}} (1-p+py)^{\frac{1-2p}{1-p}} - (1-2p + py^{1-p}).$$
Dividing by $y^{1-p}$ and substituting $z := \frac{1-p}{y} + p \in (p, \infty)$ (so $y \gtrless 1 \iff z \lessgtr 1$) gives $H(y)/y^{1-p} = K(z) := (1-p)z^{\frac{1-2p}{1-p}} - p - (1-2p)\left(\frac{z-p}{1-p}\right)^{1-p}$, with $K(1) = 0$ and
$$K'(z) = (1-2p)\left[z^{-\frac{p}{1-p}} - \left(\frac{z-p}{1-p}\right)^{-p}\right].$$
By strict convexity of $z \mapsto z^{\frac{1}{1-p}}$ on $(0, \infty)$, its tangent line at $z = 1$ lies below it: $z^{\frac{1}{1-p}} \ge \frac{z-p}{1-p}$ for all $z > p$. Raising to the power $-p < 0$ yields $K'(z) \le 0$ everywhere on $(p, \infty)$. Thus $K(z) \ge 0$ for $z < 1$ ($G'(y) \ge 0$ for $y > 1$) and $K(z) \le 0$ for $z > 1$ ($G'(y) \le 0$ for $y < 1$), so $G(y) \ge G(1) = 0$ for all $y \ge 0$. $\square$

- **Tensorization**: Because $q \le q'$, $\|T_1 \otimes T_2\|_{L_q \to L_{q'}} = \|T_1\|_{L_q \to L_{q'}} \|T_2\|_{L_q \to L_{q'}}$ by Minkowski's integral inequality. Independent unpaired coordinates have $\|T_{\mathrm{ind}}\|_{L_q \to L_{q'}} \le 1$ (since $\|g\|_1 \le \|g\|_q$), the planted coordinate $(i_0, j_0)$ is deterministic, and bits $(X_r, Y_s)$ are conditionally independent given $(M_X, M_Y)$ (contractive by Jensen). Hence for every $(i_0, j_0)$ and any events $E(M_X, X), F(M_Y, Y)$,
  $$\Pr_{\mathcal{P} \mid i_0, j_0}[E \wedge F] \le \big(\Pr_{\mathcal{P} \mid i_0}[E] \cdot \Pr_{\mathcal{P} \mid j_0}[F]\big)^{1 - p}.$$
- **Sharpness**: Testing $f = 1 + \varepsilon\phi, g = 1 - \varepsilon\phi$ (with $\mathbb{E}\phi = 0, \mathbb{E}\phi^2 = 1$) requires $q - 1 \ge \rho(A, B) = \frac{p}{1-p} \iff \alpha \le 1 - p$; in $m$ coordinates, opposite-sign halfspaces approach exponent $1 - p$ via CLT (Test 2B–C).

### Completing Step 6 with $\alpha = 1 - p$ and $p = 1/\ln n$
Let $p_{z, i} = \Pr_{\mathcal{P} \mid i}[i \in I'_z]$ and $q_{z, j} = \Pr_{\mathcal{P} \mid j}[j \in J'_z]$. By lifting, $\sum_{i=1}^n p_{z, i} \le \frac{2}{p}\mathbb{E}_{\mu_p}[|I'_z|] \le \frac{8a}{p}$, and similarly $\sum_j q_{z, j} \le \frac{8a}{p}$. By Hölder, $\sum_{i=1}^n p_{z, i}^{1-p} \le n^p (8a/p)^{1-p}$. Summing over $z \in [N]$ (using $8a/p \ge 1$):
$$\Pr_{\mathcal{P}}[\exists z : i \in I'_z \wedge j \in J'_z] \le \frac{N}{n^2} n^{2p} \left(\frac{8a}{p}\right)^{2(1-p)} \le \frac{64 e^2 N a^2 \ln^2 n}{n^2}$$
at $p = 1/\ln n$ (where $n^{2p} = e^2$; this $p = \Theta(1/\ln n)$ optimizes $p \cdot n^{-p/(2(1-p))}$). Combining all four error events for general $N \le n^2$ with $u := \frac{a\sqrt{N}\ln n}{n}$ gives acceptance probability $\le o(1) + 68 u + 64 e^2 u^2$. Acceptance $\ge 2/3$ forces $u = \Omega(1)$, hence
$$b = \Omega\!\left(\frac{n}{\sqrt{N}\log n}\right) \qquad \left(\text{and } b = \Omega\!\left(\frac{\sqrt{n}}{\log n}\right) \text{ at } N \approx 3n\right).$$

---

## 4. Extension to Ordinary Two-Sided Error

Let $\varepsilon_0$ be the worst-case false-positive probability on negatives and $1 - \varepsilon_1$ the minimum true-positive probability on unique positives.

1. **Positive Extension (Polynomially Small False Positives $\varepsilon_0 \le n^{-6}$)**:
   Define **$\eta$-soft-forcing**: $(t, z)$ $\eta$-soft-forces $i$ at $(M, X)$ if $\Pr_{X' \sim \mathrm{Unif}(\Omega_{(X^{\mathrm{q}}_t, X^{\mathrm{w}}_z)})}[X'_i = 1] \ge 1 - \eta$. On any fiber $\Omega_v$ of $k$ cells where $m$ bits have bias $\ge \frac{1}{2} + \gamma$, Shannon entropy gives $\log_2 |\Omega_v| = H(X') \le |M| - c_\gamma m$ with $c_\gamma = 1 - h_2(\frac{1}{2} + \gamma) \ge 2\gamma^2$, recovering the Step 3 counting bound with $a_\gamma = O_\gamma(b + \log n)$. When $\varepsilon_0 \ll \frac{1}{N n^5}$, union-bounding over $z \in [N]$ and over $\le 6n^2$ pairs $(t, z) \subseteq S$ ensures $\eta$-soft-forcing with $\eta = \Theta(n^{-5})$ holds with probability $1 - o(1)$ and remains biased upon refining from pairs $\{t, z\}$ to any cell set $S$, giving the same $b = \Omega(\sqrt{n}/\log n)$ bound.

2. **Three Fundamental Obstructions at Ordinary Two-Sided Error ($\varepsilon_0 = 1/3$, and even $\varepsilon_0 = 1/N$)**:
   - **($1/N$ OR-Collapse Counterexample — Test 4A)**: Fix $M$ bits and $N$ workers ($b = 1$). Partition $\{X_1 = 1\}$ into $N$ equal sets $U_1, \dots, U_N$ (measure $\frac{1}{2N}$ each) and pick one set $K \subseteq \{X_1 = 0\}$ of measure $\frac{1}{2N}$. Set $X^{\mathrm{w}}_z(X) = \mathbf{1}[X \in U_z \cup K]$. Then $\bigvee_{z=1}^N X^{\mathrm{w}}_z$ achieves $\mathrm{TP} = 1$ and $\mathrm{FP} = 1/N$, **yet for every single worker $z \in [N]$, $\Pr[X_1 = 1 \mid X^{\mathrm{w}}_z = 1] = \Pr[X_1 = 1 \mid X^{\mathrm{w}}_z = 0] = 1/2$ and $I(X_1; X^{\mathrm{w}}_z) = 0$**. Thus individual-worker forcing/bias is **provably false** as soon as $\varepsilon_0 \ge 1/N$.
   - **($\varepsilon = 1/3$ Linear-Mixing Barrier — Test 4B)**: Naive Yao union-bounding via $\Pr[\mathcal{P}_{11}] - \Pr[\mathcal{P}_{10}] - \Pr[\mathcal{P}_{01}]$ collapses to $2/3 - 1/3 - 1/3 = 0$ (witnessed by $\frac{1}{3} X_i + \frac{1}{3} Y_j$); one needs either $\varepsilon < 1/3$ or a non-union-bound extraction.
   - **(Sensitivity Blowup — Test 4C)**: Replacing forcing by sensitivity ($C_{\{t,z\}}(X) \ne C_{\{t,z\}}(X^{\oplus i})$, which does follow from two-sided error $\varepsilon < 1/3$) fails Step 3 completely: a 1-bit parity cell has sensitivity $|M|$ on every input.
   - *(Note on amplification)*: Standard majority/AND amplification of an $\mathrm{OR}_N$ protocol blows up $N$ to $N^k$, leaving the model. Proving $b = \widetilde{\Omega}(\sqrt{n})$ for $\varepsilon_0 = 1/3$ therefore requires a genuinely global (non-per-worker-forcing) argument.

---

## 5. Extension to Normalized Softmax

Consider $\mathrm{Attn}_t(X, Y) = \frac{\sum_{z=1}^N w_{t,z} v_{t,z}}{\sum_{z=1}^N w_{t,z}}$ where $w_{t,z} > 0$ and $v_{t,z} \in [0, 1]$ are arbitrary functions of $(t, z, X^{\mathrm{q}}_t, X^{\mathrm{w}}_z, Y^{\mathrm{q}}_t, Y^{\mathrm{w}}_z)$.

| Softmax Regime | Bound on $b$ | Proof / Construction |
|---|---|---|
| **1. Zero-boundary** ($v_{t,z} \ge 0$, $\mathrm{Attn}_t = 0$ on all negatives, $>0$ w.p. $\ge 2/3$ on positives) | $b = \Omega\!\left(\frac{\sqrt{n}}{\log n}\right)$ | $\mathrm{Attn}_t > 0 \iff \bigvee_{z=1}^N \mathbf{1}[v_{t,z} > 0]$; audited proof applies verbatim. |
| **2. Bounded weight ratio $R = w_{\max}/w_{\min}$ & expectation gap $\eta$** (even two-sided, single query $t$) | $b = \Omega\!\left(\frac{\eta^2 n}{R^2}\right)$ | $\phi_{t,z} = \frac{w_{t,z}(v_{t,z}-\tau)}{R} \in [-1,1]$ has $\frac{1}{N}\sum_z \phi_{t,z} \le 0$ on neg, $\ge \eta/R$ on pos. Sampling one random $z \in [N]$ gives a $2b$-bit 2-party $\mathrm{UDISJ}_n$ protocol with advantage $\frac{\eta}{2R}$; BJKS (2004) Hellinger/information complexity gives $b = \Omega(\eta^2 n / R^2)$ (tight at $R=1, b=1, \eta=\Theta(1/\sqrt{n})$ on Razborov's law via 1-bit majority, Test 5C). |
| **3. Unrestricted gap ($\eta = \Theta(1/n^2)$)**, binary $v_{t,z} \in \{0,1\}$, $w_{t,z} \in [1/2, 3/2]$ ($R \le 3$), $N = 2(n+1) \le 3n$ | **$b = O(\log n)$ (REFUTED)** | **Exact deterministic conjugate-symmetric FFT** (Test 5A): Alice/Bob store quantized $\widehat{X}(k)/n, \widehat{Y}(k)/n$ for $k = 0, \dots, n$ ($M_{\mathrm{fft}} = 2n$, precision $4\log_2 n + 6$ bits). Worker pair $(k, \pm)$ has $v = 1, 0$ and $w_{t,(k,\pm)} = 1 \pm \frac{m_k}{4}\operatorname{Re}(\widehat{X}(k)\widehat{Y}(k)\omega^{-tk}/n^2) \in [1/2, 3/2]$ ($m_k \in \{1,2\}$). Denominator is exactly $2(n+1)$; $\mathrm{Attn}_t = \frac{1}{2} + \frac{(X * Y)_t}{4n(n+1)} \pm O(n^{-4})$. Zero error across all $2n-1$ queries! |
| **4. Interior $\tau \in (0,1)$, constant gap $\eta = \Omega(1)$, $R = \Theta(N^2)$** | Open (forcing breaks) | Implements zero-error depth-2 decision lists $(\bigvee_{z \in W_+} g^+_{t,z}) \wedge \neg(\bigvee_{z \in W_-} g^-_{t,z})$ with gap $> 0.98$ (Test 5B). Placing the Test 4A $b=1$ gadget in Level 1 and overriding $K$ at Level 2 yields zero error, gap $0.983$, and $I(X_1; X^{\mathrm{w}}_z) = 0$ for every Level-1 worker. *(Note: pure veto $\mathrm{AND}_z$ alone requires $b = \Omega(n)$ via Razborov's 0-rectangle bound for Disjointness.)* |

---

## 6. Literature Connections

1. **Cell Sampling** (Panigrahy–Talwar–Wieder, FOCS 2010; Larsen, FOCS 2012): Sampling a random subset of cells and bounding determined bits/queries via counting is the direct precursor of Steps 3–5 here.
2. **Hypercontractivity Ribbons** (Ahlswede–Gács 1976; Mossel–O'Donnell–Regev–Steif–Sudakov 2006; Nair 2014; Kamath–Anantharam 2016): Our sharp $\alpha = 1 - p$ theorem characterizes the exact symmetric hypercontractivity point of the anti-correlated binary channel $P(1,1)=0$, matching its maximal correlation $\rho = \frac{p}{1-p}$ via $\alpha = \frac{1}{1+\rho}$.
3. **2-Query Locally Decodable Codes** (Katz–Trevisan 2000; Kerenidis–de Wolf 2004): Each realization's forcing graph $G_i$ mirrors a 2-query LDC recovery graph, adapted to data-dependent fibers.
4. **Unique Disjointness & MA Communication** (Kalyanasundaram–Schnitger 1992; Razborov 1992; Klauck 2003; Bar-Yossef–Jayram–Kumar–Sivakumar 2004; Aaronson–Wigderson 2009): Supplies the $b = \Omega(\eta^2 n / R^2)$ bounded-ratio softmax bound and the $\Omega(n)$ pure-veto $\mathrm{AND}_z$ bound.
5. **Transformer Limitations** (Sanford–Hsu–Telgarsky, NeurIPS 2023 / ICML 2024; Peng–Narayanan–Papadimitriou, COLM 2024): Situates 4-cell Boolean convolution as an unconditional separated-encoding bottleneck for 2-layer Match3/convolution attention.

---

## 7. Verification & Adversarial Test Log

Executed `python3 sprint/CellsAudit/audit_tests.py` ([`tests.txt`](tests.txt)):
- **Test 1**: 0 unique-hit violations over 40,000 samples; marginal independence of $(M_X, X)$ from $j$ and exact tightness of lifting factor $2/p$ verified.
- **Test 2**: 50-digit verification of $\alpha = 1 - p$ and $K'(z) \le 0$ for $p \in [10^{-3}, 0.5]$; explicit violation at $\alpha = 1 - p + 10^{-4}$; exact $m = 40$ trinomial halfspace test confirms $\alpha_{\mathrm{eff}} = 0.92112 \ge 1 - p = 0.90$.
- **Test 3**: Sparse-fiber counting check, query-broadcast hub test confirming greedy removal necessity ($|I_z| = 42 \to |I'_z| \le 2$ after removing $|E_{\mathrm{exc}}| = 42 \le 160$), and general-$N$ scaling across $N \in [1, 10^8]$.
- **Test 4**: Exact enumeration of $1/N$ OR-collapse ($M=8, N=16, b=1$: $\mathrm{TP}=1, \mathrm{FP}=1/16$, $\max_z I(X_1; X^{\mathrm{w}}_z) = 0$), $\varepsilon = 1/3$ linear-mixing barrier, and parity sensitivity $= M$.
- **Test 5**: Binary-value $O(\log n)$-bit FFT softmax achieves **0 errors** across all $2n-1$ queries at $n \in \{16, 32, 64\}$ with $N = 2(n+1) \le 3n, R \le 3$, matching exact theoretical gap $\frac{1}{4n(n+1)}$; depth-2 softmax gadget achieves gap $0.98325$ with 0 errors and 0 Level-1 MI; 1-bit majority confirms $\Omega(\eta^2 n)$ tightness on Razborov's law.
