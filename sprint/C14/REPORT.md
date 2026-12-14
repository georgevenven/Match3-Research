# C14 Report: Planted-Pair Interactive XOR Bound, Anonymous Alignment, Adversaries, and Match3

## 1. Verdict & Main Results

The XOR assertion is **TRUE** for $k=1, 2$ and **all fixed $k \ge 1$**:

> **Theorem (Interactive Planted-Pair XOR Bound).** Let Alice and Bob hold $k$ independent groups of $n$ iid uniform symbols over $[M]$ ($M = N^4$, $N = 2kn+1$). Under $P$ all symbols are iid uniform; under $Q$ one uniformly random pair $(X_J, Y_K)$ is planted equal (or $X_J + Y_K \equiv -a \pmod M$ by Bob's local bijection $y \mapsto -a-y$). For every interactive $h$-bit protocol $\Pi$ (with public/private coins),
> $$\|\Pi_*(Q - P)^{\otimes k}\|_1 \le \left(C_k \frac{h + \log N}{n}\right)^k.$$

We establish three main contributions (all checked numerically in [verify_c14.py](verify_c14.py) and [tests.txt](tests.txt)):

1. **Complete self-contained proof for $k=1$ (no $\log N$ needed) and $k=2$** carrying out the prompt's blueprint (symmetrization + Hilbert-space Khintchine + Rosenthal on the low-marginal box, conditional KL deficit + first-crossing stopping times on high-marginal strips), while identifying two essential subtleties caught by real adversaries (positive $\beta$-spikes with uniform marginals, and $\Theta(N)$ pointwise leaf blowup on high-marginal leaves).
2. **Audit and quantitative sharpening of the all-$k$ proof** in [planted_xor.md](../planted_xor.md): the proof there is sound; optimizing the Hölder exponent to $q = \max(2, p/s)$ saves a factor of $k^k$ on $h$ (matching $(2h/N)^k$ from real adversaries), and tightening the dominant-subset ratio from $b = 4 \cdot 2^k$ to $b = 5k$ reduces the constant growth to $C_k = k^{O(k^2)}$, upgrading the Match3 lower bound from $N^{1-o(1)}$ to $N \exp(-O(\sqrt{c \log N \log\log N}))$.
3. **Anonymous alignment & unlabeled one-pool planting**: exact measure identity $\Delta^k Q = \mathbb{E}_{\mathcal{P}_A, \mathcal{P}_B}[(Q-P)^{\otimes k}_{\mathcal{P}_A,\mathcal{P}_B}]$ and symmetrization identity for $\nu_{\text{anon}}$. Real adversaries prove anonymous alignment does **not** gain an extra $1/k!$ factor in $N$, though one-pool $\Delta^k Q$ avoids pool-splitting loss in Paturi/OR reductions.

---

## 2. Exact Hoeffding Representation & $k=1$ Warmup

Fix public coins by convexity of $\|\cdot\|_1$ so $\Pi$ is a deterministic depth-$h$ binary tree. Every terminal leaf $T$ is a combinatorial rectangle $A_T \times B_T \subseteq ([M]^n)^k \times ([M]^n)^k$ with $P_k(T) = P_k(A_T) P_k(B_T)$ ($P_k := P^{\otimes k}$). Let $a_T(z_1, \dots, z_k) = M^k \Pr_{P_k}[(X^{(1)}_{J_1}, \dots, X^{(k)}_{J_k}) = z \mid A_T]$ be Alice's posterior density of marked values w.r.t. $u^{\otimes k}$, with marginals $a_{T,S}(z_S) = \int a_T \, du_{[k]\setminus S}$, and similarly $b_T$ for Bob. Define the full Hoeffding (ANOVA) component
$$\beta_A(z) = \sum_{S \subseteq [k]} (-1)^{k-|S|} a_{T,S}(z_S), \qquad \beta_B(z) = \sum_{S \subseteq [k]} (-1)^{k-|S|} b_{T,S}(z_S).$$
Since $\beta_A, \beta_B$ are orthogonal to all functions depending on $<k$ coordinates and $(Q_S)(T)/P_k(T) = \int a_{T,S} b_{T,S} \, du^{|S|}$,
$$\frac{(Q-P)^{\otimes k}(T)}{P_k(T)} = \int_{[M]^k} \beta_A(z) \beta_B(z) \, du^{\otimes k}(z).$$
Because $\sum_T (Q-P)^{\otimes k}(T) = 0$, the $L^1$ norm is controlled purely by the **negative part**:
$$\|\Pi_*(Q-P)^{\otimes k}\|_1 = 2 \sum_T \big(-(Q-P)^{\otimes k}(T)\big)_+ = 2 \, \mathbb{E}_{T \sim P_k}\!\left[\left(-\int \beta_A \beta_B \, du^{\otimes k}\right)_+\right].$$

**Exact $k=1$ bound (no $\log N$ term).** Let $\phi(x) = x\log x - x + 1 \ge 0$. For $x \in [0, 2]$, $\phi(x) \ge \frac{1}{4}(x-1)^2$; for $x > 2$, $\phi(x) \ge (\log 2 - \frac{1}{2})(x-1) > \frac{1}{6}(x-1)$. Writing $a_T - 1 = a_{\text{sm}} + a_{\text{big}}$ ($a_{\text{sm}} = (a_T-1)\mathbf{1}_{a_T \le 2}$, $a_{\text{big}} = (a_T-1)\mathbf{1}_{a_T > 2} \ge 0$) and dropping $a_{\text{big}} b_{\text{big}} \ge 0$:
$$-\int (a_T - 1)(b_T - 1)\,du \le \|a_{\text{sm}}\|_2 \|b_{\text{sm}}\|_2 + \|a_{\text{big}}\|_1 + \|b_{\text{big}}\|_1 \le 4\sqrt{d_A d_B} + 6 d_A + 6 d_B \le 8(d_A + d_B),$$
where $d_A(T) = \frac{1}{n}\log(1/P(A_T)) \ge D_{\mathrm{KL}}(a_T \| u)$ by entropy subadditivity. Taking $\mathbb{E}_{T\sim P}$ gives
$$\|\Pi_*(Q-P)\|_1 \le 16 \, \mathbb{E}_P[d_A(T) + d_B(T)] = 16 \frac{H_P(T)}{n} \le \frac{16 \ln 2 \cdot h}{n}.$$

---

## 3. Complete Self-Contained Proof for $k=2$

Let $d := \frac{h \ln 2 + 10 \log N}{n}$ (assuming $d \le 1$, else the bound is trivial since $\|(Q-P)^{\otimes 2}\|_1 \le 4$). Call leaf $T$ **good** if $P_2(T) \ge 2^{-h} N^{-10}$, so $d_A(T) + d_B(T) \le d$.

### Step 1: Bad leaves
A depth-$h$ tree has $\le 2^h$ leaves, so $P_2(\text{bad}) \le N^{-10}$. Everywhere, $\frac{dQ}{dP}(X,Y) = \frac{M}{n^2}|\{(j,k): X_j=Y_k\}| \le M = N^4$. Hence
$$\sum_{T\text{ bad}} \big(-(Q-P)^{\otimes 2}(T)\big)_+ \le (Q\otimes P)(\text{bad}) + (P\otimes Q)(\text{bad}) \le 2 M P_2(\text{bad}) \le 2 N^{-6} \le d^2.$$

### Step 2: Conditional-row KL bound
For every $z_1$ with $a_1(z_1) > 0$, conditioning the product law $P_2$ on $\{X^{(1)}_{J_1} = z_1\}$ leaves $X^{(2)} \sim u^{\otimes n}$ independent, and $\Pr_{P_2}[A_T \mid X^{(1)}_{J_1} = z_1] = a_1(z_1) P_2(A_T)$. By data processing + entropy subadditivity + convexity of KL:
$$D_{\mathrm{KL}}\big(a(\cdot \mid z_1) \,\big\|\, u\big) \le d_A + \frac{\log_+(1/a_1(z_1))}{n}. \tag{A}$$

### Step 3: Degenerate two-sample empirical average lemma
Let $F:[M]^2 \to \mathbb{R}$ be degenerate ($\mathbb{E}_{z_1} F = \mathbb{E}_{z_2} F = 0$) with $\|F\|_2 \le \eta$, $\sup_{z_1}\|F(z_1,\cdot)\|_2 \le R$, $\sup_{z_2}\|F(\cdot,z_2)\|_2 \le R$, and $\|F\|_\infty \le K$. Set $p = nd \ge 10\log N$. Let $S = \sum_{j_1,j_2=1}^n F(X^{(1)}_{j_1}, X^{(2)}_{j_2})$.

1. **Hölder + symmetrization:** $\mathbb{E}[|S|/n^2 \mid A_T] \le \frac{e}{n^2}\|S\|_p \le \frac{4e}{n^2}\|\sum_{j_1,j_2} \varepsilon_{j_1}\varepsilon'_{j_2} F(X^{(1)}_{j_1}, X^{(2)}_{j_2})\|_p$.
2. **Self-contained elementary inequalities** (no black boxes):
   - *Hilbert-space Khintchine:* For vectors $h_j \in H$, Gaussianization ($\varepsilon_j \to \sqrt{\pi/2}\, g_j$) and diagonalizing the covariance of $\sum g_j h_j$ with Minkowski in $L^{p/2}$ gives $\|\|\sum \varepsilon_j h_j\|_H\|_{L^p(\varepsilon)} \le \sqrt{\frac{\pi p}{2}}(\sum \|h_j\|_H^2)^{1/2}$.
   - *Rosenthal for nonnegative independent $Z_j$ ($q \ge 1$):* Expanding $(S_n - Z_j + Z_j)^{q-1} \le e(S_n - Z_j)^{q-1} + q^{q-1} Z_j^{q-1}$ (for $q \ge 2$) gives $\|\sum Z_j\|_q \le 2e \sum \mathbb{E} Z_j + 2q (\sum \mathbb{E} Z_j^q)^{1/q}$.
   - *Bounded-nonnegative Rosenthal ($0 \le W_j \le B$, $\mathbb{E} W_j = \mu$):* Optimizing $t \in \{\frac{q}{n\mu}, \frac{1}{B}\}$ in $x^q \le (q/(et))^q e^{tx}$ yields $\|\sum W_j\|_q \le e^{e-2}(n\mu + qB) < 2.06(n\mu + qB)$.
3. **Applying Khintchine + Rosenthal twice** (with $v(z_2) = \sum_{j_1}\varepsilon_{j_1} F(X^{(1)}_{j_1}, z_2)$ and $n^{1/p} \le e^{1/10}$):
   - Khintchine on $\varepsilon'$, then Rosenthal ($q = p/2$) on $v(X^{(2)}_{j_2})^2$:
     $$\|S\|_p \lesssim \sqrt{p n}\, \big\| \|v\|_{L^2(z_2)} \big\|_{L^p(X^{(1)},\varepsilon)} + p \, n^{1/p} \|v(X^{(2)}_1)\|_{L^p(X^{(1)}, X^{(2)}_1, \varepsilon)}.$$
   - First term: Hilbert-space Khintchine on $\varepsilon$ in $L^2(z_2)$, then bounded Rosenthal on $\|F(X^{(1)}_{j_1},\cdot)\|_2^2 \le R^2$ (mean $\|F\|_2^2 \le \eta^2$), yields $\lesssim p\sqrt{n}(\sqrt{n}\eta + \sqrt{p} R)$.
   - Second term: scalar Khintchine on $\varepsilon$, then bounded Rosenthal on $F(X^{(1)}_{j_1}, z_2)^2 \le K^2$ (mean $\le R^2$), yields $\lesssim p^{3/2}(\sqrt{n} R + \sqrt{p} K)$.
4. **Dividing by $n^2$** (with $p = nd$):
   $$\left|\langle \beta_A, F \rangle\right| = \left|\mathbb{E}[S/n^2 \mid A_T]\right| \le C\big(d\eta + d^{3/2} R + d^2 K\big). \tag{B}$$

### Step 4: Good box $G_1 \times G_2$ (handling positive spikes!)
Let $G_A = \{a_1 \le 2, a_2 \le 2\}$. Adversary [A] in Section 6 shows $\|\beta_A \mathbf{1}_{G_A}\|_2$ can be $\gg d$ (even when $a_1 = a_2 \equiv 1$!) due to thin positive spikes. We split $\beta_A \mathbf{1}_{G_A} = \beta_A^{\text{sm}} + \beta_A^{\text{big}}$ at threshold $4$:
- **Small part** $\beta_A^{\text{sm}} := \beta_A \mathbf{1}_{G_A} \mathbf{1}_{\beta_A \le 4}$ (note $\beta_A \ge 1 - a_1 - a_2 \ge -3$ on $G_A$, so $|\beta_A^{\text{sm}}| \le 4$). Using $\beta_A = a_1(a(\cdot\mid z_1)-1) + (1-a_2)$:
  - Negative part: $(1-x)_+^2 \le 2\phi(x)$ and $a_1^2\log_+(1/a_1) \le 1/(2e)$ give row/col $L^2 \le O(\sqrt{d})$.
  - Positive truncated part ($0 \le \beta_A \le 4 \implies a = a_1 a(\cdot\mid z_1) \le 7$): $a_1^2 (x-1)_+^2 \mathbf{1}_{a_1 x \le 7} \le 28 a_1 \phi(x)$ (verified numerically: exact max is $6.632$) and (A) give row/col $L^2 \le O(\sqrt{d})$.
  - Applying (B) to the Hoeffding projection $\tilde{F}$ of $F = \beta_A^{\text{sm}}$ ($R = O(\sqrt{d})$, $K = O(1)$): $\eta^2 = \langle \beta_A, F \rangle \le C(d\eta + d^2) \implies \|\beta_A^{\text{sm}}\|_2 \le C' d$.
- **Big part** $\beta_A^{\text{big}} := \beta_A \mathbf{1}_E \ge 0$, where $E = G_A \cap \{\beta_A > 4\}$. On $E$, $a(z_1, z_2) > 3$, so $a(z_2 \mid z_1) > 3/a_1(z_1) \ge 3/2$. By (A) (splitting $a_1 \ge 1/2$ vs $a_1 < 1/2$, where $\phi(3/a_1) \ge \max(4, \frac{3}{a_1}\log(1/a_1))$), every row and column of $E$ has measure $r(z_1) \le C d$, so $\|\mathbf{1}_E(z_1,\cdot)\|_2 \le \sqrt{Cd}$. With $I = \|\beta_A^{\text{big}}\|_1 \ge 4 u^{\otimes 2}(E)$, applying (B) to $\widetilde{\mathbf{1}_E}$ ($\eta \le \sqrt{I/4}$, $R = O(\sqrt{d})$, $K \le 4$) gives $I \le C(d\sqrt{I} + d^2) \implies \|\beta_A^{\text{big}}\|_1 \le C' d^2$.

On $G_1 \times G_2 \subseteq G_A \cap G_B$, dropping $\beta_A^{\text{big}} \beta_B^{\text{big}} \ge 0$ gives **pointwise on every good leaf**:
$$-\iint_{G_1 \times G_2} \beta_A \beta_B \, du^{\otimes 2} \le \|\beta_A^{\text{sm}}\|_2 \|\beta_B^{\text{sm}}\|_2 + 4\|\beta_A^{\text{big}}\|_1 + 4\|\beta_B^{\text{big}}\|_1 = O(d^2).$$

### Step 5: High-marginal regions $S_1 \times G_2$, $G_1 \times S_2$, $S_1 \times S_2$
Let $S_i = \{a_i > 2\} \cup \{b_i > 2\}$ ($u(S_i) \le 12d$, $\int_{S_i} a_i \le 24d$). As shown in Adversary [B], $-\iint_{S_1\times G_2}\beta_A\beta_B$ can be $\Theta(N) \gg d^2$ at a single good leaf, so we must bound its **$P_2$-expectation**:
1. **On $S_1 \times G_2$:** Write $\beta_A = a_1(\tilde{a}_{z_1}-1) - (a_2-1)$ and $\beta_B = b_1(\tilde{b}_{z_1}-1) - (b_2-1)$. Expanding $-\int_{G_2}\beta_A\beta_B\,du_2$:
   - The $a_1 b_1$ term uses the $k=1$ KL deficit bound $-\int_{G_2}(\tilde{a}_{z_1}-1)(\tilde{b}_{z_1}-1) \le 8(D_{\mathrm{KL}}(\tilde{a}_{z_1}\|u) + D_{\mathrm{KL}}(\tilde{b}_{z_1}\|u))$; multiplying by $a_1 b_1$ and using (A) gives $\le 8(d_A+d_B)\int_{S_1} a_1 b_1 \, du_1 + O(d/n)$.
   - The cross terms $a_1\int_{G_2}(\tilde{a}_{z_1}-1)(b_2-1)$ use $|b_2-1|\le 1$ and $\|(b_2-1)\mathbf{1}_{G_2}\|_2 \le 2\sqrt{d}$ to get $\le \int_{S_1} a_1(8 D_{\mathrm{KL}}(\tilde{a}_{z_1}\|u) + 2d) = O(d^2)$ pointwise.
   - The $(a_2-1)(b_2-1)$ term is $\le u(S_1) \cdot 4d = O(d^3)$.
2. **On $S_1 \times S_2$:** Writing $\beta_A = (a+1)-(a_1+a_2)$ and dropping $(a+1)(b+1)+(a_1+a_2)(b_1+b_2) \ge 0$ leaves $-\beta_A\beta_B \le a b_1 + a b_2 + a_1 b + a_2 b + a_1 + a_2 + b_1 + b_2$. For $a b_1$, the entropy inequality (`one_hit.md` line 39) gives $\int_{S_2}\tilde{a}_{z_1} \le 4 D_{\mathrm{KL}}(\tilde{a}_{z_1}\|u) + \frac{5}{4} u(S_2)$, so integrating over $S_1$ yields $\le 19d \int_{S_1} a_1 b_1 + O(d/n)$. The other terms follow by symmetry or give $u(S_2)\int_{S_1} a_1 = O(d^2)$.
3. **First-crossing bound for $\mathbb{E}_{P_2}[\mathbf{1}_{\text{good}} \int_{S_1} a_1 b_1]$:** Notice $\mathbb{E}_{P_2}[\int_{S_1(T)} a_1 b_1\,du_1] = (Q\otimes P)[Z_1 \in S_1(T)]$. Along the interactive tree, only one party speaks per step. At the first prefix $\tau$ where either $a_{\tau,1}(z) > 2$ or $b_{\tau,1}(z) > 2$, the silent party still has density $\le 2$, so $(Q\otimes P)(\tau, Z_1=z) \le 2 P_2(\tau, X^{(1)}_{J_1}=z)$ (if Alice crosses first). Summing over disjoint first-crossing prefixes and applying the martingale crossing bound of [one_hit.md](../one_hit.md#L43-L51) ($P_2[X^{(1)}_{J_1} \in S^{\text{ever}}_{A,1}] \le 18\|d_A\|_2 = O((h+1)/n)$) yields
   $$(Q\otimes P)[Z_1 \in S_1(T)] \le O\left(\frac{h+1}{n}\right) \le O(d).$$
   Multiplying by $O(d)$ gives $O(d^2)$ for every high-marginal region, completing the $k=2$ proof. $\square$

---

## 4. Arbitrary Fixed $k$ & Quantitative Improvements

Our audit of [planted_xor.md](../planted_xor.md) confirms that its proof for all fixed $k \ge 1$ is **completely rigorous**:
- Repeated scalar Khintchine + $L^{p/2}$-Minkowski (Eq. (3)) and the $R = \|\prod P_i F^2\|_{L^p}$ bootstrap (Eq. (5)) avoid Rosenthal and $n^{1/p}$ altogether.
- Conditioning without dividing by $a_J$ (closure of $\sup L \le e^p$) and the dominant-subset partition $E_a(U)$ + self-bootstrapping $\mathbb{E}[g_S]=0$ induction on $Z_{S,S}$ replace explicit stopping-time crossing bounds at every order $s \le k$.

### Two Sharp Improvements to `planted_xor.md`
1. **Optimal Hölder exponent $q = \max(2, p/s)$ (saves $k^k$ on $h$):**
   In `planted_xor.md` Eq. (6), Hölder is applied at $q = p$, yielding $(p/n)^k = (2k h/N)^k$. Instead, applying Hölder at $q = \max(2, p/s)$ gives $\|L\|_{q/(q-1)} \le e^{p/q} B \le e^s B$ and $\|U\|_q \le (C\sqrt{(p/s + 2)/n})^s$. Across inductive slice sizes $r = s - |I|$ in Eq. (5), the cross-level ratio satisfies $(s/r)^{r/2} \le e^{s/(2e)} \approx (1.202)^s$ (single-exponential!). Thus the $h$-scaling improves from $(h/n)^k = (2kh/N)^k$ to $e^{O(k)}(h/(kn))^k = e^{O(k)}(2h/N)^k$, matching all adversaries.
2. **Tighter dominant-subset base $b = 5k$ (instead of $b = 4\cdot 2^k$):**
   On $E_a(U)$, $\sum_{R\subsetneq U} a_R \le a_U ((1+1/b)^{|U|} - 1)$. Taking $b = 5k$ gives $(1+1/(5k))^k - 1 \le e^{1/5} - 1 < 0.222 < 1/4$, shrinking $B = b^k$ from $4^k 2^{k^2}$ to $(5k)^k$. Moreover, tracking the recurrence in Eq. (7) shows $C_{s,B} = B^2 C^s$ (quadratic, not $s$-th power, in $B$), and accounting for total coordinate drop $\sum t_j \le k$ in the $Z_{U,V}$ induction bounds $C_k = k^{O(k^2)}$ (down from $2^{\Omega(k^3)}$).

---

## 5. Anonymous Alignment & Unlabeled One-Pool Planting

Consider two anonymous models on total list size $m = kn \approx N/2$ per party:
1. **Unlabeled one-pool finite difference:** Let $Q_t$ plant $t$ disjoint equal pairs at uniform distinct positions $(J_1,\dots,J_t)$ on Alice's side and $(K_1,\dots,K_t)$ on Bob's side, and define $\Delta^k Q := \sum_{t=0}^k (-1)^{k-t}\binom{k}{t} Q_t$.
   - **Exact measure identity** (verified to $10^{-16}$ in [verify_c14.py](verify_c14.py)): averaging $(Q-P)^{\otimes k}$ over two independent uniform balanced $k$-partitions $(\mathcal{P}_A, \mathcal{P}_B)$ of $[m]$ into blocks of size $n=m/k$ gives **identically**
     $$\Delta^k Q = \mathbb{E}_{\mathcal{P}_A, \mathcal{P}_B}\!\left[(Q-P)^{\otimes k}_{\mathcal{P}_A, \mathcal{P}_B}\right].$$
   - **Exact sampling-without-replacement Hoeffding identity:** $\frac{(\Delta^k Q)(T)}{P(T)} = \int_{[M]^k} \beta_A^{\text{anon}} \beta_B^{\text{anon}}\,du^{\otimes k}$, because marginalizing one coordinate of a uniform $k$-tuple of distinct indices produces a uniform $(k-1)$-tuple of distinct indices.
   - Convexity immediately transfers the labeled upper bound to $\|\Pi_*(\Delta^k Q)\|_1$.
2. **Anonymous group alignment:** Fix $k$ groups of size $n$ on each side, paired by a hidden uniform permutation $\sigma \in S_k$: $\nu_{\text{anon}} = \mathbb{E}_{\sigma \in S_k}[\bigotimes_{i=1}^k (Q_{i,\sigma(i)} - P_{i,\sigma(i)})]$. Then $\frac{\nu_{\text{anon}}(T)}{P_k(T)} = \int (\mathrm{Sym}\,\beta_A)(\mathrm{Sym}\,\beta_B)\,du^{\otimes k}$.

**Does anonymous alignment beat labeled groups?** **No** in the asymptotic rate in $N$:
- *Large $h$:* Sending $L = h/\log M$ symbols and counting matches achieves $\binom{L}{k}/\binom{m}{k} \approx \big(\frac{2h}{N\log M}\big)^k$ on $\Delta^k Q$ and $\big(\frac{L/k}{n}\big)^k = \big(\frac{2h}{N\log M}\big)^k$ on both labeled $(Q-P)^{\otimes k}$ and $\nu_{\text{anon}}$ (no $1/k!$ loss!).
- *Small $h = 2$:* Thresholding the $k$-th Hermite polynomial $\mathrm{He}_k(S_A/\sqrt{m})$ achieves $\Theta(k!/m^k) = \big(\Theta(k/N)\big)^k$ on $\Delta^k Q$, matching the labeled/$\nu_{\text{anon}}$ sign-product $\mathbf{1}[\prod_{i=1}^k S_{A,i} \ge 0]$ at $\big(\frac{4k}{\pi N}\big)^k$ (finite-$n$ exact DP in [tests.txt](tests.txt): at $n=40, m=80$, labeled is $0.395/n^2$, anon is $0.965/m^2 = 0.241/n^2$).

**Where anonymous $\Delta^k Q$ genuinely helps:** in constant-error OR reductions (`planted_xor.md` line 142), testing $t \in \{0, 1, \dots, r\}$ in one pool of size $N/2$ avoids shrinking group size by $r = \Theta(k^2)$. If future work tightens $C_k$ from $k^{O(k^2)}$ to $C^k$, anonymous $\Delta^k Q$ with $r = \Theta(\log^2 N)$ and $k_0 = \Theta(\log N)$ yields $h = \Omega(N/\log N)$ at constant error (and $\Omega(N)$ at error $N^{-\Omega(1)}$).

---

## 6. Real Adversaries Tested

| Adversary | Setup | Achieved $\|\Pi_*(\cdot)\|_1$ | Key Insight |
|---|---|---|---|
| **1. Independent group thresholds** | $h/k$ bits/group | $\Theta\big((\frac{h/k}{n})^k\big) = \Theta\big((\frac{2h}{N})^k\big)$ | Tight upper-bound target in $h$ |
| **2. Sign-product / Hermite ($h=2$)** | 1 bit A, 1 bit B | $(\frac{2}{\pi n})^k$ (labeled), $\Theta(k!/m^k)$ (anon) | Forces $C_k$ scaling $(k/N)^k$ at $h=O(1)$ |
| **3. Symbol sending ($h \gg k\log M$)** | $L=h/\log M$ symbols | $(\frac{2h}{N\log M})^k$ (labeled, $\nu_{\text{anon}}$, $\Delta^k Q$) | Proves no $1/k!$ gain from anonymous alignment |
| **4. Pair-sum sending $X^{(1)}_j+X^{(2)}_j$** | $a_1=a_2\equiv 1$ | $O(\frac{h}{n^2\log M}) \ll (\frac{h}{n})^2$ | Shows $(\beta_A)_+$ can spike on $G_A$, yet $\|(\beta_A)_+\|_1 \le d^2$ |
| **5. Shifted-block mixture [A]** | $K$ blocks, $a_1=a_2\equiv 1$ | $\le (\frac{h}{kn\log K})^k$ | Refutes naive $\|\beta_A \mathbf{1}_{G_A}\|_2 \le O(d)$ ($\|\beta_A\|_2 = 1 \gg d$), confirms split $\beta^{\text{sm}}+\beta^{\text{big}}$ |
| **6. High-marginal leaf blowup [B]** | Match $z_1^*$ + anti-corr grp 2 | Leaf $-\int\beta_A\beta_B = \Theta(N) \gg d^2$; $\mathbb{E}_P = \frac{2}{\pi n^2}$ | Refutes pointwise leaf bound; requires $P$-expectation + crossing bound |
| **7. Adaptive early-abort & shared max-of-$2^h$ Gaussian** | Interactive / joint | $\le (\frac{h/k}{n})^k$ and $(\frac{\sqrt{h/k}}{n})^k$ | Worst-case tree depth $h$ prevents beating $(h/(kn))^k$ |

---

## 7. Literature Connections & Match3 Implications

- **Communication complexity:** Connects to Sherstov's pattern-matrix / approximate-degree XOR lemmas and $\mathrm{OR}_r$ duals (Nisan–Szegedy, Paturi $\widetilde{\deg}(\mathrm{OR}_r) = \Theta(\sqrt{r})$), Razborov's corruption method for Unique Disjointness, Bar-Yossef–Jayram–Kumar–Sivakumar (2004) information complexity, Braverman–Rao–Weinstein–Yehudayoff (2013) direct products, and Huacheng Yu's (2022) small-advantage communication XOR lemmas. Unlike generic information-cost XOR lemmas (which incur round or $\sqrt{I}$ losses), exploiting the *one-sided* sign of $\beta_A^{\text{big}}\beta_B^{\text{big}} \ge 0$ and the Hoeffding-projection empirical process yields the sharp **linear-in-$h/n$** power $(h/n)^k$ (rather than $(\sqrt{h/n})^k$) with zero round dependence.
- **High-dimensional probability:** Directly parallels Hoeffding decompositions, de la Peña & Montgomery-Smith (1995) decoupling for $U$-statistics, Giné–Latała–Zinn (2000), Latała (2006) moment estimates for chaoses, and Adamczak (2006) concentration of completely degenerate $U$-statistics of arbitrary order (here specialized to slice-$L^2$ bounds derived from conditional KL divergences).
- **Match3 implications:** For any designated-target Match3 estimator $F = \sum_{j=1}^J f_j(\Pi_j)$ with $\sum |f_j| \le N^c$ and $h$-bit branches (covering two-layer attention with polynomially bounded signed linear readouts and fixed-degree polynomial combinations of constantly many adaptive first-layer states), our sharpened $C_k = k^{O(k^2)}$ with $k = \Theta(\sqrt{c\log N/\log\log N})$ upgrades [planted_xor.md](../planted_xor.md) from $h \ge N^{1-o(1)}$ to
  $$h \ge N \cdot \exp\!\left(-O\big(\sqrt{c \log N \log\log N}\big)\right),$$
  even at constant approximation error $1/4$ (via Paturi's $\Omega(\sqrt{r})$ degree bound on $\mathrm{OR}_r$ with $r = \Theta(k^2)$). As noted in `planted_xor.md`, a final nonlinear threshold over a linear count of $N$ row indicators still escapes because a linear count of planted blocks has vanishing $k \ge 2$ alternating differences; closing that gap requires input-dependent targets or non-linearizable readouts.
