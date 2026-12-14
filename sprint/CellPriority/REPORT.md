# CellPriority: Extending Paired-Cell Two-Layer Lower Bounds to Priority Winners Returning NO, Bounded-Cancellation Signed Thresholds, Rounded-Sum Decoders, and Longer-Label Match3

## 1. Executive Summary & Honest Verdict

We attack the main remaining gap in [`sprint/paired_cells.md`](../paired_cells.md) (which proves $b = \Omega(\sqrt{n}/\log^2 n)$ in the simultaneous paired-cell model—and hence $Hm(p+\log(2N)) = \Omega(\sqrt{N}/\log^2(2N))$ for 2-layer softmax transformers with Layer-1 monotone $p$-bit rounding—when Layer 2 is an **OR over workers $z$** on short-range Boolean Convolution $f_t(X,Y) = \bigvee_{i+j=t} X_i Y_j$). We resolve what extends, what is provably impossible on short-range inputs, which longer-label formulations fail adversarially, and where the exact open frontier lies.

| Layer-2 Aggregator over $z \in [W]$ ($W = O(n)$) | Problem / Regime | Verdict & Exact Bound | Lifts to 2-Layer Softmax? |
|---|---|---|---|
| **Signed threshold / Uniform normalized softmax / Rounded-sum decoder** (unbounded cancellation) | Short-range Boolean Conv ($t \in [2n]$) | **IMPOSSIBLE** ($\omega(\log n)$): exact zero-error **Fourier** uses $b = 6\log_2 n + O(1)$, $0$-bit query cells, uniform weights $s_{t,z}=0$, nonnegative $v_{t,z}\in[0,1]$ (Thm 1) | Yes (`Two-Layer-Additive-Matching`, $W = O(\log^3 N)$) |
| **Equality Conv** ($\bigvee_{i+j=t}\mathbf{1}[X_i=Y_j]$, $L \le 2^n$) | Disjoint / $\sqrt{n}$-sparse (signed sum) or Dense (even OR!) | **TRAP** ($b = O(\log n)$ via 1D Fourier + random sign sketch on sparse/disjoint; $b = O(\log^2 n)$ **even for OR** via value-hashing on dense!) (Prop 1B) | — |
| **Priority winner (WTA) returning NO**: $L = 1$ (NO, def YES) | Short-range Boolean Conv ($\epsilon \le N^{-10}$, incl. exact) | **$b = \Omega(n/\log^2 n)$** (Thm 2C) | Yes: $Hm(p+\log 2N) = \Omega(N/\log^2 2N)$ |
| **Priority winner (WTA) returning NO**: $L = 2$ (NO over YES, def NO) | Short-range Boolean Conv ($\epsilon \le N^{-10}$, incl. exact) | **$b = \Omega(\sqrt{n}/\log^2 n)$** — directly resolves `paired_cells.md` line 19 negative override! (Thm 2C) | Yes: $Hm(p+\log 2N) = \Omega(\sqrt{N}/\log^2 2N)$ |
| **Priority winner (WTA) returning NO**: $L = 2$ (YES over NO) & $L = 3$ (NO-YES-NO) | Short-range Boolean Conv ($\epsilon \le N^{-10}$, incl. exact) | **$b = \Omega(n^{1/4}/\log^2 n)$** (Thm 2C) | Yes: $Hm(p+\log 2N) = \Omega(N^{1/4}/\log^2 2N)$ |
| **Unrestricted unbounded-$L$ WTA** (with query cells $X_t, Y_t$) | Short-range Boolean Conv | **Universal Cutoff Coupling** $P_0(U_\tau^-) \le O((b/\lambda)(P_1(U_\tau^+)+\epsilon_1)) + e^{-\Omega(\lambda n)}$ (Lemma 2B); **$L \ge 3$ YES-NO-YES & unbounded-$L$ OPEN** due to exact $N$-worker stacking barrier at $\beta \ge 1/N$ (Prop 2D) | — |
| **Distortion-$C$ signed threshold** ($f \cdot \sum_z g_{t,z} \in [1, C]$, $\sum_z \|g_{t,z}\|_\infty \le B_{\mathrm{tot}}$) | All-input Boolean Conv / Match3 mod $N^4$ | **$b + \log_2(2 B_{\mathrm{tot}}) = \Omega(\sqrt{n/C})$** — sharp up to $\log^2 n$ against Fourier at $C = 2n$! (Thm 3) | Yes (both boundary & grid via `sparse_layers.md` $\gamma_2$): $J + \log_2 B_{\mathrm{tot}} = \Omega(\sqrt{N/C})$ |
| **Arbitrary decoder $D$ on $K$-valued rounded sum** ($S = \sum_z g_{t,z} \in \{0, \dots, K-1\}$) | Short-range / Longer-label Match3 mod $N^4$ | **$K(b + \log_2(K B_{\mathrm{tot}})) = \Omega(\sqrt{n})$** (short-range); **$b = \Omega(N^{1-12\delta}/\log^{12} N)$** for $K = N^\delta$ on $M = N^4$ via `planted_xor.md` (Thm 4) | Yes (via `sparse_layers.md` / `planted_xor.md`) |
| **Unrestricted signed threshold ($C = \mathrm{poly}(N)$) / $O(\log N)$-bit rounded sum** | Large-modulus Match3 ($M = N^4$) | **OPEN** (escapes both Fourier and value-hashing; single-query collapses to $b = O(\log n)$ by cuckoo/bucket hashing, fixed-$Y$ collapses to $b = O(\log n)$ by `C11` Thm 1A; requires multi-query threshold-cover lower bounds) | — |

All upper bounds, adversarial counterexamples, exact identities, and proof constants are independently verified in [`sprint/CellPriority/verify_cell_priority.py`](verify_cell_priority.py) (output log in [`sprint/CellPriority/tests.txt`](tests.txt)).

---

## 2. Formal Model & Bridge to Two-Layer Softmax

Following [`sprint/paired_cells.md`](../paired_cells.md):
- **Paired-Cell Indexing Model**: Alice holds $X$ and Bob holds $Y$ (for Boolean Convolution, $X, Y \in \{0,1\}^n$ and $f_t(X,Y) = \bigvee_{i+j=t} X_i Y_j$ for $t \in [2n]$; for longer-label Match3 mod $M$, $X, Y \subset [M]$ of size $n$ and $f_t(X,Y) = \mathbf{1}[t \in X + Y \bmod M]$). Given public coins $\omega$, Alice independently maps $X$ to $b$-bit query cells $\{X_t(X)\}_t$ and $b$-bit worker cells $\{X_z(X)\}_{z=1}^W$ ($W = O(n)$); Bob independently maps $Y$ to $\{Y_t(Y)\}_t$ and $\{Y_z(Y)\}_{z=1}^W$. At each $(t, z)$, an arbitrary function of $(X_t, Y_t, X_z, Y_z, t, z, \omega)$ is evaluated, and Layer 2 aggregates over $z \in [W]$ by:
  1. **Priority Winner (WTA)**: each $(t,z)$ outputs $(p_{t,z}, \sigma_{t,z}) \in \mathbb{R} \times \{0,1\}$ (by `C11` Prop 0, arbitrary label decoding collapses to $\sigma_{t,z} \in \{0,1\}$); the highest-priority worker wins (breaking ties by $-z$). Crucially, a worker may win with **NO ($\sigma = 0$)**, overriding lower-priority YES claims.
  2. **Signed Threshold**: $\mathbf{1}[\sum_{z=1}^W g_{t,z} \ge \theta_t]$.
  3. **Normalized Softmax**: $\mathbf{1}[\frac{\sum_z e^{s_{t,z}} v_{t,z}}{\sum_z e^{s_{t,z}}} \ge \theta_t]$ (which reduces to $\mathbf{1}[\sum_z e^{s_{t,z}}(v_{t,z} - \theta_t) \ge 0]$).
  4. **Arbitrary Decoder on Rounded Sums**: $D_t(X_t, Y_t, \operatorname{round}(\sum_{z=1}^W g_{t,z}))$.
- **Layer-1 Softmax Lift**: By `paired_cells.md` §"Compressing a real softmax layer on these distributions", on any distribution obeying the tensorizing correlation bound $P(E, F) \le (P(E)P(F))^\alpha$ with $\alpha = 1 - \sqrt{\lambda}$ ($\lambda = (10\ln(2n))^{-2}$), a full Layer-1 exact normalized softmax with $H$ heads, width $m$, and monotone $p$-bit per-coordinate rounding compresses to paired cells with $b = O(Hm(p+\log(2N)))$ and total simulation error $< N^{-19}$. On worst-case single-target inputs, `sparse_layers.md` §"A norm bound for comparison transcripts" gives $\log_2 \gamma_2(g_{t,z}) \le \log_2 \|g_{t,z}\|_\infty + O(H(m+1)(p+\log(2N)))$ under **both** boundary-rounding and internal-grid semantics.

---

## 3. Theorem 1 & Proposition 1B: Fourier Impossibility on Short-Range Instances & Longer-Label Traps

### Theorem 1 (Exact Zero-Error Fourier Upper Bound & Parseval Budget on Short-Range Boolean Convolution)
*On short-range Boolean Convolution ($X, Y \in \{0,1\}^n$, $t \in [2n]$) in the paired-cell model with $W = 2n$ workers, **$0$-bit query cells** ($X_t = Y_t = \emptyset$), and worker cell size $b = 2\lceil\log_2(200n^3 + 2)\rceil = 6\log_2 n + O(1)$ bits:*
1. *Exact **signed threshold** $\mathbf{1}[\sum_{z=0}^{2n-1} g_{t,z}(X_z, Y_z) \ge 1/2]$, exact **uniform normalized softmax** with **nonnegative** values $v_{t,z} \in [0, 1]$ and uniform scores $s_{t,z} = 0$ ($\mathbf{1}[\frac{1}{2n}\sum_z v_{t,z} \ge \frac{1}{2} + \frac{1}{4n^2}]$), and exact **rounded-sum decoder** (recovering the exact integer count $(X * Y)_t$) ALL solve Boolean Convolution with **zero error on all $2^{2n}$ inputs and all $2n$ queries**.*
2. *By Parseval's identity, the signed sum obeys $\sum_{z=0}^{2n-1} |g_{t,z}| \le \sqrt{|X|\cdot|Y|} + o(1)$ on every input: $\le n$ worst-case, $\le \lambda n = O(n/\log^2 n)$ on `paired_cells.md`'s distribution, and $\le \sqrt{n}$ on $\sqrt{n}$-sparse inputs (where $\Pr[f_t = 0], \Pr[f_t = 1] = \Theta(1)$).*

**Proof.** Set $\omega = e^{2\pi i / (2n)}$ and precision grid $S = 100 n^2$. Alice stores $X_z = \operatorname{round}_{1/S}(\sum_{i=0}^{n-1} X_i \omega^{zi})$ (two real coordinates in $[-n, n]$, costing $2\lceil\log_2(2nS+2)\rceil$ bits); Bob stores $Y_z = \operatorname{round}_{1/S}(\sum_{j=0}^{n-1} Y_j \omega^{zj})$. Put $g_{t,z} := \frac{1}{2n}\operatorname{Re}(\omega^{-zt} X_z Y_z)$. Rounding error per term is at most $\frac{1}{2n}\cdot\frac{3n}{S} = \frac{3}{200 n^2}$, so $|\sum_z g_{t,z} - (X*Y)_t| \le \frac{3}{100n} < \frac{1}{10}$. Hence $\operatorname{round}(\sum_z g_{t,z}) = (X*Y)_t$ and thresholding at $1/2$ gives exact Boolean OR. Shifting to $v_{t,z} := \frac{1}{2} + \frac{\operatorname{Re}(\omega^{-zt} X_z Y_z)}{2n^2} \in [0, 1]$ gives uniform softmax mean $\frac{1}{2} + \frac{(X*Y)_t \pm 0.1}{2n^2}$, separated at $\frac{1}{2} + \frac{1}{4n^2}$. By Cauchy–Schwarz and Parseval, $\frac{1}{2n}\sum_z |X_z||Y_z| \le \frac{1}{2n}\sqrt{2n|X|}\sqrt{2n|Y|} = \sqrt{|X|\cdot|Y|}$. (In an actual 2-layer softmax transformer, Volume I `Two-Layer-Additive-Matching.typ` implements this with $mpHD = O(\log^3 N)$.) $\square$

### Proposition 1B (Three Longer-Label Traps & The Exact Escape Criterion)
Naively enlarging the alphabet on $[n]$ does **not** escape Fourier or OR upper bounds:
1. **Trap 1 (Disjoint-Mask & $\sqrt{n}$-Sparse Equality Convolution with $L = 2^n$ labels)**: Let $X_i, Y_j \in [L] \cup \{\bot\}$ ask $\bigvee_{i+j=t} \mathbf{1}[X_i = Y_j \ne \bot]$. Using $d$ public random sign sketches $r_u : [L] \to \{-1, +1\}$ ($r_u(\bot) = 0$) inside a $2n$-point Fourier transform, $S_t = \frac{1}{d}\sum_{u=1}^d \sum_{i+j=t} r_u(X_i) r_u(Y_j)$ has signal $1$ and noise variance $q_{\mathrm{pair}} n / d$, where $q_{\mathrm{pair}}$ is the density of simultaneously active non-matching pairs.
   - On `paired_cells.md`'s **disjoint activity masks**, $q_{\mathrm{pair}} = 0$, so **$d = 1$ sketch ($b = O(\log n)$) solves Equality Convolution with ZERO error** even at $L = 2^n$!
   - On $\sqrt{n}$-sparse inputs ($q = 1/\sqrt{n}$), $q_{\mathrm{pair}} n = O(1)$, so $d = O(1)$ sketches ($b = O(\log n)$) solve it with bounded error!
2. **Trap 2 (Dense Equality Convolution, $X, Y \in [L]^n$, $L = \mathrm{poly}(n)$)**: Even with $q_{\mathrm{pair}} = 1$ (defeating Fourier+sketching, which needs $d = \Omega(n)$), a public universal hash $h : [L] \to [n]$ assigns each worker $z \in [n]$ the bucket lists $X_z = \{(i, X_i) : h(X_i) = z\}$ and $Y_z = \{(j, Y_j) : h(Y_j) = z\}$. With probability $1 - n^{-2}$, every bucket has size $O(\log n / \log\log n)$, so **$b = O(\log^2 n)$ bits solve Dense Equality Convolution EVEN WITH AN OR OVER $z$**!
3. **Trap 3 (EQ-Batch with Query Cells)**: On $t = (i, j) \in [n]^2$ asking $X_i = Y_j$ (`C11` Thm 2), query cells immediately set $X_{ij}(X) = X_i$ and $Y_{ij}(Y) = Y_j$, collapsing complexity to **$b = 1$ bit** with $0$ workers.
4. **Exact Escape Criterion (Large-Modulus Additive Match3 / 3SUM-Indexing)**: To defeat **both** Fourier+sketching **and** value-hashing **and** query-cell cheating simultaneously, the target relation must be **query-dependent across a super-linear group**: $X, Y \subset \mathbb{Z}_M$ ($|X| = |Y| = n$, $M \ge \Theta(n^2)$ or $M = N^4$), asking $t \in X + Y \bmod M$. Here $x + y \equiv t \pmod M$ prevents pre-query value hashing, while 1D Fourier modulo any prime $P = O(n)$ incurs $\Theta(n^2/P) = \Theta(n)$ false collisions with noise std $\Theta(\sqrt{n})$ (verified in `verify_cell_priority.py` Test 2: mean $100.4$, std $9.36 \gg 1$ at $n = 200, P = 401$).

---

## 4. Theorem 2: Priority Winners Returning NO (Sparse-Mask Corruption, Universal Cutoff Coupling & $L \le 3$ Extensions)

Notice that Theorem 1's Fourier attack uses a **sum** over $2n$ frequencies, **not** a priority winner. We now extend `paired_cells.md`'s lower bound to **priority winners that can return NO**—directly addressing the negative-override gap flagged in `paired_cells.md` line 19.

For a middle query $t \in [n/2, 3n/2]$ ($m_t = \min(t+1, 2n-1-t) \ge n/2$ pairs $u + v = t$), let $P_0^{(t)}$ be the unplanted disjoint-mask law of `paired_cells.md` with $\lambda = (10\ln(2n))^{-2}$: on each matching pair $k \in [m_t]$, draw $D_k \in \{A, B, \emptyset\}$ independently with probabilities $(\lambda, \lambda, 1 - 2\lambda)$; set $X_{u_k} \sim \mathrm{Bern}(1/2), Y_{v_k} = 0$ if $D_k = A$; $X_{u_k} = 0, Y_{v_k} \sim \mathrm{Bern}(1/2)$ if $D_k = B$; $(0,0)$ if $D_k = \emptyset$; and give unpaired slots independent $\lambda$-allowed fair bits. Let $P_1^{(t)}, P_{01}^{(t)}, P_{10}^{(t)}$ be the averages of `paired_cells.md`'s planted laws $P_{11}^{ij}, P_{01}^{ij}, P_{10}^{ij}$ over uniform $(i, j)$ with $i + j = t$.

### Lemma 2A (Sparse-Mask Razborov Corruption on `paired_cells.md`'s Exact Laws)
*For every query $t \in [n/2, 3n/2]$ (with $\lambda \le 1/10$) and **every combinatorial rectangle** $R = R_A \times R_B \subseteq \{0, 1\}^n \times \{0, 1\}^n$,*
$$P_1^{(t)}(R) \ge 0.3\, P_0^{(t)}(R) - e^{-\lambda m_t / 64}, \qquad P_{01}^{(t)}(R),\, P_{10}^{(t)}(R) \le 2\, P_0^{(t)}(R) + e^{-\Omega(\lambda m_t)}.$$

**Proof.** Condition first on the unpaired slots $(X_{\mathrm{unp}}, Y_{\mathrm{unp}})$ (independent of all $m_t$ paired slots under all four laws), obtaining a slice rectangle $R' = R'_A \times R'_B$ on $\{0, 1\}^{m_t} \times \{0, 1\}^{m_t}$ with $\mu := P_0^{(t)}(R')$. For each $k \in [m_t]$ and $D_{-k}$, let $a_x(D_{-k}) := \Pr[X \in R'_A \mid D_{-k}, X_k = x]$ and $b_y(D_{-k}) := \Pr[Y \in R'_B \mid D_{-k}, Y_k = y]$ ($x, y \in \{0, 1\}$). Because $X$ and $Y$ are independent given $D_{-k}$ and $R'$ is a rectangle, the four conditional probabilities are $a_0 b_0, a_1 b_0, a_0 b_1, a_1 b_1$.

For any $q \in [0, 1]$ (putting $q = (1+\delta)/2$), $1 - 2\sqrt{q(1-q)} = \frac{\delta^2}{1+\sqrt{1-\delta^2}} \le \delta^2 \le 2 D_{\mathrm{KL}}(\mathrm{Bern}(q)\|\mathrm{Bern}(1/2))$ (verified in Test 3a, max ratio $0.7213 \le 1$). Setting $q_k = a_1/(a_0 + a_1)$ on $D_k = A$, we get
$$\frac{1}{2} b_0 (\sqrt{a_1} - \sqrt{a_0})^2 \le 2\left(\frac{a_0+a_1}{2} b_0\right) D_{\mathrm{KL}}\!\left(X_k|_{R', D_{-k}, D_k=A} \,\Big\|\, \mathrm{Bern}(1/2)\right).$$
Multiplying by $\lambda$, taking $\mathbb{E}_{D_{-k}}$, and summing over $k = 1, \dots, m_t$ gives (using super-additivity of KL divergence against the product prior $X|_D$ and the chain rule):
$$\frac{\lambda}{2} \sum_{k=1}^{m_t} \mathbb{E}_{D_{-k}}\!\left[b_0(\sqrt{a_1}-\sqrt{a_0})^2 + a_0(\sqrt{b_1}-\sqrt{b_0})^2\right] \le 2\mu\,\mathbb{E}_{D\mid R'}\!\left[D_{\mathrm{KL}}((X, Y)|_{R', D} \,\|\, (X, Y)|_D)\right] \le 2\mu \ln\frac{1}{\mu}.$$
Putting $E_A := \frac{1}{m_t}\sum_k \mathbb{E}[b_0(\sqrt{a_1}-\sqrt{a_0})^2]$ and $E_B := \frac{1}{m_t}\sum_k \mathbb{E}[a_0(\sqrt{b_1}-\sqrt{b_0})^2]$ yields $E_A + E_B \le \frac{4\mu}{\lambda m_t}\ln\frac{1}{\mu}$. By concavity of $\mu \mapsto \mu\ln(1/\mu)$, averaging over $(X_{\mathrm{unp}}, Y_{\mathrm{unp}})$ preserves this exact inequality for $R$ with $\mu = P_0^{(t)}(R)$.

Now let $(x, y, z, w) = (\sqrt{a_1 b_0}, \sqrt{a_0 b_1}, \sqrt{a_0 b_0}, \sqrt{a_1 b_1})$ over uniform $k$, $D_{-k}$, and unpaired slots, so $wz = xy$ pointwise. Suppose $\mu \ge e^{-\lambda m_t/64}$, so $E_A + E_B \le \mu/16$. Write $Z = \sqrt{\mathbb{E}[z^2]}$, $U = \sqrt{E_A}$, $V = \sqrt{E_B}$; then $U + V \le \frac{\sqrt{\mu}}{2\sqrt{2}}$ and $UV \le \frac{\mu}{32}$. From $\mu = (1-\lambda)\mathbb{E}[z^2] + \frac{\lambda}{2}\mathbb{E}[x^2] + \frac{\lambda}{2}\mathbb{E}[y^2] \le (1+\lambda)Z^2 + \lambda(E_A + E_B)$ we get $Z^2 \ge \frac{1-\lambda/16}{1+\lambda}\mu \ge 0.903\mu$ (for $\lambda \le 1/10$). Applying Cauchy–Schwarz to $wz = xy = (z + (x-z))(z + (y-z))$ gives
$$\sqrt{P_1^{(t)}(R)}\, Z \ge \mathbb{E}[wz] = \mathbb{E}[xy] \ge Z^2 - Z(U + V) - UV \implies \sqrt{P_1^{(t)}(R)} \ge Z - (U + V) - \frac{UV}{Z} > 0.563\sqrt{\mu},$$
hence $P_1^{(t)}(R) > 0.318\mu > 0.3\, P_0^{(t)}(R)$. Finally, for the Radon–Nikodym bound, let $N_{01}(x', y) = |\{k : x'_k = 0, y_k = 1\}|$; direct counting gives the exact identity $\frac{P_{01}^{(t)}(x', y)}{P_0^{(t)}(x', y)} = \frac{N_{01}(x', y)}{(\lambda/2) m_t}$ (verified to $8.88 \times 10^{-16}$ in Test 3c). By Chernoff on $N_{01} \sim \mathrm{Bin}(m_t, \lambda/2)$, $\Pr_{P_0^{(t)}}[N_{01} > \lambda m_t] \le e^{-\Omega(\lambda m_t)}$, proving $P_{01}^{(t)}(R) \le 2 P_0^{(t)}(R) + e^{-\Omega(\lambda m_t)}$ (and symmetrically for $P_{10}^{(t)}$). $\square$

### Lemma 2B (Universal Priority-Cutoff Coupling for Unrestricted Unbounded-$L$ WTA with Query Cells)
*For **any** unrestricted WTA paired-cell scheme (arbitrary real priorities $p_{t,z}(X_t, Y_t, X_z, Y_z)$, arbitrary votes $\sigma_{t,z} \in \{0, 1\}$, **unbounded** number of tiers) with $W = O(n)$ workers, $b \le \frac{\lambda n}{2000}$, and **any** query-dependent priority threshold $\tau(t) \in \mathbb{R}$, define $U_\tau^\pm := \{\exists z \in [W] : p_{t,z} \ge \tau(t) \land \sigma_{t,z} = \mathbf{1}[\pm = +]\}$. Let $\epsilon_1$ be the solver's average error on $P_1 = \mathbb{E}_{t \in [n/2, 3n/2]}[P_1^{(t)}]$. Then:*
$$P_0(U_\tau^-) \le O\!\left(\frac{b}{\lambda}\right) P_1(U_\tau^-) + e^{-\Omega(\lambda n)} \le O\!\left(\frac{b}{\lambda}\right)\big(P_1(U_\tau^+) + \epsilon_1\big) + e^{-\Omega(\lambda n)},$$
*and the identical bound holds for $P_{01}(U_\tau^-)$ and $P_{10}(U_\tau^-)$.*

**Proof.** Fix coins and $t \in [n/2, 3n/2]$, and set $k := \lfloor \frac{\lambda m_t}{300 b} \rfloor \ge 1$. For a uniform $k$-subset $S \subseteq [W]$, let $U_{\tau, S}^- := \bigcup_{z \in S} \{p_{t,z} \ge \tau(t) \land \sigma_{t,z} = 0\}$. Since every $(X, Y) \in U_\tau^-$ has at least one witness worker $z \in [W]$, $\mathbb{E}_S[P_0^{(t)}(U_{\tau, S}^-)] \ge \frac{k}{W} P_0^{(t)}(U_\tau^-)$, so some $S_t^*$ achieves $P_0^{(t)}(U_{\tau, S_t^*}^-) \ge \Omega(\frac{\lambda}{b}) P_0^{(t)}(U_\tau^-)$. Crucially, $U_{\tau, S_t^*}^-$ depends only on $(X_t, \{X_z\}_{z \in S_t^*})$ ($(k+1)b$ bits of $X$) and $(Y_t, \{Y_z\}_{z \in S_t^*})$ ($(k+1)b$ bits of $Y$), so it is an **exact disjoint union** of at most $2^{2(k+1)b}$ combinatorial rectangles. Summing Lemma 2A over these disjoint rectangles yields
$$P_1^{(t)}(U_\tau^-) \ge P_1^{(t)}(U_{\tau, S_t^*}^-) \ge 0.3\,P_0^{(t)}(U_{\tau, S_t^*}^-) - 2^{2(k+1)b} e^{-\lambda m_t / 64} \ge \Omega\!\left(\frac{\lambda}{b}\right) P_0^{(t)}(U_\tau^-) - e^{-0.005 \lambda m_t},$$
since $2(k+1)b\ln 2 \le \frac{4\ln 2}{300}\lambda m_t < 0.01\lambda m_t$ (Test 3e). Finally, any input in $U_\tau^- \setminus U_\tau^+$ wins with NO, so $P_1(U_\tau^-) \le P_1(U_\tau^+) + \epsilon_1$. Applying the Radon–Nikodym half of Lemma 2A to $U_{\tau, S_t^*}^-$ transfers the bound to $P_{01}, P_{10}$. $\square$

### Theorem 2C (Polynomial Lower Bounds for $L \le 3$ Priority Winners Returning NO & 2-Layer Softmax Lift)
*Consider an $L$-tier alternating WTA paired-cell scheme on Boolean Convolution ($W = O(n)$ workers, $b$-bit query and worker cells) achieving average success $\ge 2/3$ on $P_1$ and average error $\le N^{-10}$ on $P_0, P_{01}, P_{10}$ (covering deterministic exact and negligible-error randomized solvers). Then:*
1. **$L = 1$ (NO over default YES)**: $b = \Omega(n / \log^2 n)$.
2. **$L = 2$ (NO over YES, default NO)**: $b = \Omega(\sqrt{n} / \log^2 n)$.
3. **$L = 2$ (YES over NO, default YES)** and **$L = 3$ (NO over YES over NO, default YES)**: $b = \Omega(n^{1/4} / \log^2 n)$.

*Via `paired_cells.md`'s Layer-1 planar-arrangement compression (simulation error $< N^{-19} \ll N^{-10}$), the exact same lower bounds hold for $Hm(p + \log(2N))$ in a **2-layer softmax transformer** with exact-normalized monotone $p$-bit Layer-1 rounding and Layer-2 priority aggregation.*

**Proof.**
1. ($L = 1$ NO): Set $\tau$ to Tier 1 ($U_\tau^+ = \emptyset$). Since default is YES, $P_0(U_1^-) \ge 1 - N^{-10}$, while $P_1(U_1^-) \le N^{-10}$. Lemma 2B fails unless $b = \Omega(\lambda n) = \Omega(n/\log^2 n)$.
2. ($L = 2$ NO over YES): Apply Lemma 2B at Tier 2 (NO, $U_2^+ = \emptyset$): $P_{01}(U_2^-) + P_{10}(U_2^-) \le O((b/\lambda) N^{-10}) + e^{-\Omega(\lambda n)} \le N^{-8.5}$ (for $b \le n$). Every Tier-1 YES claim on $P_{01}$ or $P_{10}$ must either be overridden by Tier 2 or err, so $P_{01}(U_1^+) + P_{10}(U_1^+) \le N^{-8.5} + 2 N^{-10} \le 2 N^{-8.5}$. Thus `paired_cells.md`'s exact marking proof (with $\gamma = n^{-5}$, giving $(N/\gamma)\cdot 2N^{-8.5} = O(N^{-2.5})$ unmarked claim probability) applies verbatim to Tier 1, yielding $b = \Omega(\lambda \sqrt{n}) = \Omega(\sqrt{n}/\log^2 n)$!
3. ($L = 2$ YES over NO, and $L = 3$ NO-over-YES-over-NO): If Tier 3 (NO) is present, Lemma 2B bounds its $(P_{01}+P_{10})$-mass by $N^{-8.5}$ as above. Then `paired_cells.md`'s packing bound on the YES tier (Tier 2) bounds its total $P_1$-coverage by $P_1(U_{\mathrm{YES}}) \le O((b+\log n)/(\lambda\sqrt{n}))$ (as `paired_cells.md` lines 92–106 bound the probability of *any* simultaneous mark under $P_{11}$ by $O(a/(\lambda\sqrt{n}) + a^2/(n\lambda^2))$). Applying Lemma 2B at Tier 1 (NO, default YES) gives
   $$1 - N^{-10} \le P_0(U_1^-) \le O\!\left(\frac{b}{\lambda}\right)\!\left(O\!\left(\frac{b+\log n}{\lambda\sqrt{n}}\right) + N^{-10}\right) + e^{-\Omega(\lambda n)} \implies b = \Omega(\lambda n^{1/4}) = \Omega\!\left(\frac{n^{1/4}}{\log^2 n}\right). \quad \square$$

### Proposition 2D (Exact Barrier for $L \ge 3$ YES-NO-YES & Unbounded-$L$ WTA: $N$-Worker False-Positive Stacking)
Why does Theorem 2C stop before $L = 3$ `YES-over-NO-over-YES` (and bounded-error OR)?
1. **Tightness of the $N$-Factor in Pairwise Marking**: Consider a 1-party encoding on $(X_i, X_{-i}) \in \{0,1\} \times [N]$ (uniform) where worker $z \in [N]$ fires iff $(X_i = 1 \land X_{-i} = z) \lor (X_i = 0 \land X_{-i} = 0)$. Then $\Pr[\exists z \text{ fires} \mid X_i = 1] = 1$ and $\Pr[\exists z \text{ fires} \mid X_i = 0] = 1/N$, yet for **every** worker $z$, $\Pr[X_i = 1 \mid z \text{ fires}] = 1/2$ (**zero pairwise marking!** Verified in Test 4a for $N = 16, 64, 256$). Consequently, once a higher-priority NO tier covers mass $\beta \ge 1/N$ of $P_{01}$, pairwise cell marking cannot penetrate a lower YES tier.
2. **Synchronized Unbounded-$L$ Cutoffs**: As in `C11` §6 Barrier 5, coupled positive/negative winner ranks ($R^- \sim \mathrm{Unif}\{1, \dots, M-1\}$, $R^+ = R^- + 1$) satisfy Lemma 2B's ratio $p^-(\tau)/p^+(\tau) \le 2$ at every cutoff $\tau \ge 2$ while $\Pr[R^- < R^+] = 1$ (Test 4b). Thus proving $b = \Omega(n^c)$ for **unbounded-$L$ WTA with query cells** remains open.

---

## 5. Theorems 3 & 4: Sharp Distortion-$C$ Signed Thresholds, $K$-Valued Rounded Sums & Longer-Label Multi-Hit Lifts

Theorem 1 proved that Fourier solves short-range Boolean Convolution in $b = O(\log n)$ bits with signed-sum dynamic range $C = 2n$ (and $K = n + 1$ integer sum values). We now prove **matching lower bounds** showing that **any** sublinear dynamic range $C = o(n/\log^2 n)$ or sub-$\sqrt{n}$ rounded-sum alphabet $K = o(\sqrt{n}/\log n)$ forces polynomial cell size—and on **longer-label Match3 mod $N^4$**, `planted_xor.md` amplifies the $K$-valued rounded-sum bound from $\Omega(\sqrt{n}/K)$ to **near-linear** $\widetilde{\Omega}(N)$!

### Theorem 3 (Sharp Distortion-$C$ Signed Threshold Lower Bound — Matching Fourier Up to $\log^2 n$)
*Suppose a paired-cell signed sum $F_t(X, Y) = \sum_{z=1}^W g_{t,z}(X_t, Y_t, X_z, Y_z)$ solves Boolean Convolution (even for the **single query** $t = n - 1$, or single-target Match3 mod $N^4$) on all inputs with distortion $C \ge 1$—i.e., $f_t^{\pm}(X, Y) \cdot F_t(X, Y) \in [1, C]$ for all $(X, Y)$ (in expectation over coins), where $f_t^{\pm} \in \{-1, +1\}$ and $B_{\mathrm{tot}} := \sum_{z=1}^W \|g_{t,z}\|_\infty$. Then:*
$$b + \log_2(2 B_{\mathrm{tot}}) = \Omega\!\left(\sqrt{\frac{n}{C}}\right).$$
*Moreover, in an **unrestricted 2-layer softmax transformer** (under **both** exact-normalized boundary rounding and internal-grid ticks, $J = H(m+1)(p + \lceil\log_2(2N)\rceil)$),*
$$H(m+1)(p + \log(2N)) + \log_2(2 B_{\mathrm{tot}}) = \Omega\!\left(\sqrt{\frac{N}{C}}\right).$$

**Proof.** Embed Sherstov's Pattern Matrix for $\mathrm{OR}_u$ ($u = \lfloor n / 4 \rfloor$, `sparse_layers.md` lines 85–103) into query $t = n - 1$ (or the single Match3 target in `sparse_layers.md`). Set $P(X, Y) := F_t(X, Y) / C$, so $f^{\pm} P \in [1/C, 1]$ and $|P - f^{\pm}| \le 1 - 1/C$ everywhere.

Let $d_0 := \lfloor \sqrt{u / (9C)} \rfloor$. Suppose for contradiction some polynomial $p$ of degree $\le d_0$ on $\{0, 1\}^u$ obeys $\|p - \mathrm{OR}_u^{\pm}\|_\infty \le 1 - \frac{1}{2C}$. Symmetrizing over $S_u$ gives a univariate polynomial $\tilde{p}$ of degree $\le d_0$ with $|\tilde{p}(j)| \le 2$ for $j \in \{0, \dots, u\}$ and $\tilde{p}(1) - \tilde{p}(0) \ge 1/C$. On $[0, u]$, Markov's polynomial inequality gives $\|\tilde{p}'\|_\infty \le \frac{2 d_0^2}{u}\|\tilde{p}\|_\infty \le \frac{2 d_0^2}{u}(2 + \frac{1}{2}\|\tilde{p}'\|_\infty)$. Since $d_0^2/u \le 1/9 < 1/2$, we obtain $\frac{1}{C} \le \|\tilde{p}'\|_\infty \le \frac{8 d_0^2}{u} \le \frac{8}{9C}$, contradiction! (Verified numerically against exact Chebyshev minimax error in Test 5a.)

By finite-dimensional Hahn–Banach separation, there exists $\psi : \{0, 1\}^u \to \mathbb{R}$ with $\mathbb{E}|\psi| = 1$, zero Fourier weight on degrees $\le d_0$, and $\mathbb{E}[\mathrm{OR}_u^{\pm} \psi] > 1 - \frac{1}{2C}$. Hence
$$\mathbb{E}[P \psi] = \mathbb{E}[\mathrm{OR}_u^{\pm}\psi] + \mathbb{E}[(P - \mathrm{OR}_u^{\pm})\psi] > \left(1 - \frac{1}{2C}\right) - \left(1 - \frac{1}{C}\right) = \frac{1}{2C}.$$
Lifting $\psi$ to Sherstov's $4^u \times 4^u$ Pattern Matrix $\Psi$ (`sparse_layers.md` lines 94–101, $\|\Psi\|_{\mathrm{op}} \le 4^u 2^{-(d_0+1)/2}$) gives $\frac{1}{2C} < 4^{-2u}\langle P, \Psi\rangle \le \gamma_2(P) 2^{-(d_0+1)/2}$, so $\gamma_2(F_t) = C\,\gamma_2(P) > \frac{1}{2} 2^{(d_0+1)/2}$.

In the paired-cell model, for each worker $z$ (and fixed coins), $g_{t,z}(X_t, Y_t, X_z, Y_z)$ has at most $R = 2^{2b}$ distinct rows, so factoring $g_{t,z} = U V^\top$ with one-hot row indicators $\|U_{X,\cdot}\|_2 = 1$ and $\|V_{Y,\cdot}\|_2 \le \sqrt{R}\|g_{t,z}\|_\infty = 2^b \|g_{t,z}\|_\infty$ gives $\gamma_2(g_{t,z}) \le 2^b \|g_{t,z}\|_\infty$, hence $\gamma_2(F_t) \le 2^b B_{\mathrm{tot}}$. Comparing with $\gamma_2(F_t) > \frac{1}{2} 2^{(d_0+1)/2}$ yields $b + \log_2(2 B_{\mathrm{tot}}) > \frac{1}{6}\sqrt{u/C} = \Omega(\sqrt{n/C})$. For an unrestricted 2-layer softmax transformer, `sparse_layers.md` lines 66–72 bound $\log_2 \gamma_2(g_{t,z}) \le \log_2 \|g_{t,z}\|_\infty + O(J)$, giving $J + \log_2(2 B_{\mathrm{tot}}) = \Omega(\sqrt{N/C})$. $\square$

**Sharpness & Softmax Separation**:
- Theorem 3 is tight up to $\log^2 n$ against Theorem 1's Fourier solver (which uses $C = 2n$ on all inputs, where $\sqrt{n/C} = O(1)$), and strictly dominates `C11` Theorem 2's $L=1$ budget bound $C^{3/2} b = \Omega(\sqrt{N})$ across the entire range $C \in [1, N^{1-\varepsilon}]$.
- Conversely, **single-query normalized softmax** separates sharply from unnormalized signed sums: on $t = n-1$ ($\mathrm{DISJ}_n$), setting $X_z = X_z, Y_z = Y_{n-1-z}$ ($b = 1$), $s_z = (2\ln n) X_z Y_z$, $v_z = X_z Y_z$ achieves margin $\eta > 0.45$ on **all** inputs with $k = 0, \dots, n$ intersections (Test 5b), because the denominator $\sum_z e^{s_z}$ absorbs the dynamic range $k \in [1, n]$. Thus any lower bound for normalized softmax (even at $\eta = 1/2$) **must** use multiple queries $t$ (e.g., Theorem 2C or `C11` Theorems 2–3).

### Theorem 4 (Arbitrary Decoder on $K$-Valued Rounded Sums — Short-Range $\gamma_2$ & Longer-Label `planted_xor.md` Amplification)
*Suppose the rounded sum $S_t(X, Y) = \sum_{z=1}^W g_{t,z}(X_t, Y_t, X_z, Y_z)$ takes values in $\{0, 1, \dots, K - 1\}$ with $\sum_z \|g_{t,z}\|_\infty \le B_{\mathrm{tot}}$, and an **arbitrary** Boolean decoder $D : \{0, \dots, K-1\} \to \{0, 1\}$ outputs $D(S_t) = f_t(X, Y)$ (within error $1/4$ in expectation).*
1. *(Short-range Boolean Convolution, single query $t = n - 1$)*:
   $$K\big(b + \log_2(2 K B_{\mathrm{tot}})\big) = \Omega(\sqrt{n}).$$
   *(Matches Fourier's $K = n + 1$, while forcing $b = \Omega(\sqrt{n}/K)$ for every $K = o(\sqrt{n}/\log n)$.)*
2. *(Longer-label Match3 mod $M = N^4$, via [`sprint/planted_xor.md`](../planted_xor.md))*:
   Let $k' := \lceil K \log_2(2 K B_{\mathrm{tot}}) \rceil + 6$. Then
   $$(k')^{10}\big(2 K b + (k')^2 \log(2N)\big) = \Omega(N).$$
   *For $B_{\mathrm{tot}} = \mathrm{poly}(N)$, this amplifies the exponent from $\sqrt{n}$ to **near-linear** $b = \Omega(N/\log^{12} N)$ at $K = O(1)$, and gives $b = \Omega(N^{1-12\delta}/\log^{12} N)$ for any $K = N^\delta$ ($\delta < 1/13$), lifting directly to 2-layer softmax transformers via `planted_xor.md` line 222.*

**Proof.** Lagrange interpolation writes $D(S) = \sum_{m=0}^{K-1} D(m) \prod_{j \ne m} \frac{S - j}{m - j} = \sum_{d=0}^{K-1} c_d S^d$ with $\sum_{d=0}^{K-1} |c_d| \le (2K)^K$ (verified in Test 5c).
1. By submultiplicativity of $\gamma_2$, $\gamma_2(D(S_t)) \le \sum_{d=0}^{K-1} |c_d| (2^b B_{\mathrm{tot}})^d \le (2 K \cdot 2^b B_{\mathrm{tot}})^K$. Comparing with Sherstov's $\log_2 \gamma_2(\mathrm{DISJ}_n) = \Omega(\sqrt{n})$ proves (1).
2. Expanding $D(S_t) = \sum_{d=0}^{K-1} c_d \sum_{z_1, \dots, z_d \in [W]} g_{t,z_1} \cdots g_{t,z_d}$ expresses $D(S_t)$ as a signed sum of branches, each depending on $(X_t, Y_t)$ and at most $K - 1$ workers—hence computable by a two-party protocol of $h \le 2 K b$ bits—with total magnitude budget $B \le \sum_{d=0}^{K-1} |c_d| B_{\mathrm{tot}}^d \le (2 K B_{\mathrm{tot}})^K$. Applying `planted_xor.md` Equation (14) directly gives (2). $\square$

### Honest Open Frontier: Unrestricted Signed Thresholds ($C = \mathrm{poly}(N)$) on $M = N^4$
Proving $b = \omega(\log N)$ on large-modulus Match3 ($M = N^4$) for **unrestricted signed thresholds** ($C = \mathrm{poly}(N)$) or **$O(\log N)$-bit rounded sums** ($K = \mathrm{poly}(N)$) remains **open**. Three structural barriers isolate what any proof must overcome:
1. **Single-Query Hashing Collapse**: On a single fixed query $t = 0$ even at $M = N^4$, hashing $X, Y$ into $W = n$ buckets solves $X \cap Y \ne \emptyset$ even with OR in $b = O(\log n)$ bits (constant error) or $O(\log^2 n)$ bits (w.h.p.). Hence single-query communication/sign-rank bounds cannot exceed $O(\log N)$ (whereas on Parity-Match3 $\bigoplus_{i+j=t} X_i Y_j$, Forster's 2002 sign-rank bound $\operatorname{sign-rank}(\mathrm{IP}_2) \ge 2^{n/2}$ immediately forces $b = \Omega(n)$ for all of WTA, signed threshold, and normalized softmax).
2. **One-Side-Fixing Collapse**: Fixing $Y$ collapses signed threshold, normalized softmax, and rounded sums on $M = N^4$ to $b = 2\log_2 N$ (`C11` Theorem 1A).
3. **Partial-Sum Cancellation & Multi-Output Threshold Covers**: Sampling $k \ll W$ workers reveals only a partial sum of signed terms whose sign can be reversed by the remaining $W - k$ terms; proving super-logarithmic lower bounds for multi-query families of shared-partition linear threshold functions ($\mathbf{1}[\sum_{z=1}^W g_{t,z}(X_z, Y_z) \ge 0]$ over $t \in [N^4]$) without a budget $C = o(N)$ is equivalent to a breakthrough on simultaneous threshold-cover lower bounds for 3SUM-indexing.

---

## 6. Verified Primary Literature

- **A. A. Razborov (1992)**, *On the distributional complexity of disjointness*, Theor. Comput. Sci. 106(2):385–390 (rectangle corruption method for $\mathrm{DISJ}$).
- **Z. Bar-Yossef, T. S. Jayram, R. Kumar, D. Sivakumar (2004)**, *An information statistics approach to data stream and communication complexity*, J. Comput. Syst. Sci. 68(4):702–732 (Hellinger–KL cut-and-paste proof of disjointness).
- **H. Klauck (2003)**, *Rectangle size bounds and threshold covers in communication complexity*, CCC 2003, pp. 118–134; and **H. Klauck (2010)**, *A strong direct product theorem for disjointness*, STOC 2010 (`arXiv:0908.2940`).
- **A. A. Sherstov (2008 / 2011)**, *The pattern matrix method*, SIAM J. Comput. 40(6):1969–2000 (`arXiv:0906.4291`; $\gamma_2$ and approximate-degree lifting).
- **R. Paturi (1992)**, *On the degree of polynomials that approximate symmetric Boolean functions*, STOC 1992, pp. 468–474 (Markov polynomial inequality for $\mathrm{OR}_u$).
- **J. Forster (2002)**, *A linear lower bound on the unbounded error probabilistic communication complexity*, J. Comput. Syst. Sci. 65(4):612–625 (sign-rank of $\mathrm{IP}_2$).
- **R. L. Rivest (1987)**, *Learning decision lists*, Machine Learning 2(3):229–246.
- **A. Golovnev, S. Guo, T. Horel, S. Park, V. Vaikuntanathan (2020)**, *Data structures meet cryptography: 3SUM with preprocessing*, STOC 2020 (`arXiv:1907.08355`).
- **E. Chung, K. G. Larsen (2023)**, *Stronger 3SUM-indexing lower bounds*, SODA 2023 (`arXiv:2203.09334`).
- **C. Sanford, D. Hsu, M. Telgarsky (2023)**, *Representational strengths and limitations of transformers*, NeurIPS 2023 (`arXiv:2306.02896`).

---

## 7. Independent Verification Summary

Executed `python3 -B sprint/CellPriority/verify_cell_priority.py | tee sprint/CellPriority/tests.txt` (all 5 test suites pass with zero errors):
- **Test 1**: Zero-error Fourier paired-cell solver ($n \in \{16, 32, 64\}$, $0$-bit query cells, $b = 52$ at $n = 64$) passes signed threshold, uniform nonnegative normalized softmax, and exact integer count across dense, all-ones, $\sqrt{n}$-sparse, and $\lambda$-sparse regimes; verifies Parseval $\ell_1 / \sqrt{|X||Y|} \le 1.0000$.
- **Test 2**: Verifies all three longer-label traps (disjoint-mask Equality Conv $0/50$ errors at $L=10^9, d=1$; $\sqrt{n}$-sparse Equality Conv at $d=32$; dense Equality Conv OR via value hashing $0/255$ errors, max load $5$) and the 3SUM mod $N^4$ escape (1D Fourier mod $P=401$ has collision std $9.36 \gg 1$, SNR $0.107$).
- **Test 3**: Verifies scalar Hellinger–KL bound (max ratio $0.7213 \le 1$), corruption constants ($Z^2/\mu \ge 0.9034, P_1/P_0 \ge 0.3181 > 0.30$), exact Radon–Nikodym identity ($8.88 \times 10^{-16}$ error across all 243 states at $m_t = 5$), exact KL–Hellinger bound $E_A+E_B \le \frac{4\mu}{\lambda m_t}\ln(1/\mu)$ on 5 adversarial rectangles (ratios $0.195$–$0.560$), non-vacuous large-$m_t$ corruption ($m_t = 2000$), and $k$-worker sampling exponent.
- **Test 4**: Verifies the exact $N$-worker false-positive stacking counterexample ($N \in \{16, 64, 256\}$: $\mathrm{TP} = 1, \mathrm{FP} = 1/N$, max posterior $= 0.500000$) and synchronized unbounded-$L$ priority ranks.
- **Test 5**: Verifies exact Chebyshev minimax lower bound at $d_0 = \lfloor\sqrt{u/(9C)}\rfloor$ ($u = 256, C \in \{2,4,8,16\}$), single-query normalized softmax separation ($b = 1, \eta = 0.472 > 0.45$), and Lagrange coefficient bound $\le (2K)^K$.
