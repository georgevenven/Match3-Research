# A12 — Mathematical Audit: Per-Input Column-Span / Empirical-Rank Lower Bounds via Klauck SDPT and Ternary Faces

## 0. Executive Verdict

**Core mechanism: SOUND and a major strengthening of [AB/A4/REPORT.md](../A4/REPORT.md).** Replacing A4's global reachable-state rank and $k$-group XOR lemma with per-input column guessing + ternary-face enumeration + Klauck's strong direct product theorem (SDPT) improves the two-layer width bound from $N^{1/9}$ to **$N^{1/2}$** while weakening the hypothesis from global reachable-state rank to **per-input aggregate column span** over the $t$ actual targets.

However, the audit identifies **one genuine fatal gap** in the unamended stacked-rank formula, **five necessary protocol/hypothesis clarifications**, and **three sharpenings**:

1. **Fatal Gap (Omitted $\log(2 H_2 m_2)$ in stacked-rank bound — refuted by exact counterexample).** For the stacked matrix $M_{(i,h,o),j}=e^{s_{ihj}}(1,v_{hj})_o$, the arrangement has $L\le t H_2 m_2 2^{p_2}$ hyperplanes, giving face advice $O(R(\log N + p_2 + \log(2 H_2 m_2)))$, **not** $O(R(\log N + p_2))$. Without $\log(2 H_2 m_2)$, the claimed tradeoff $C_1(R+1)(\log N+p_2)=\Omega(N)$ is **false**: a uniform-attention Layer 2 with exact rank $R=2$, $p_2=1$, $m_2=1$, $H_2=2^{2P}$ solves $t$-fold $\mathrm{NDISJ}_n$ exactly with $C_1=O(\log^2 N)$ (Section 2, T1).
   * **Repair A (stacked rank $R$):** $(C_1+1)(R+1)(\log(2N)+p_2+\log(2 H_2 m_2))=\Omega(N)$.
   * **Repair B (per-coordinate decoupling for target exponential rank $r_h$):** guessing per-$(h,o)$ basis columns and independent $\mathbb{R}^{2r_h}$ face arrangements eliminates $\log(2 H_2 m_2)$ completely (Section 4, T4).
2. **Missing communication step for non-public guessed columns.** Unlike the $t$ public targets, guessed columns $j_1,\dots,j_R\in[N]$ may be Alice or Bob rows; their owners must send their $1$-bit inputs ($\le R$ bits total) so both parties know the Layer-1 queries (and any residual/input dependence) of all $t+R$ simulated rows. Writing $(C_1+1)$ also fixes the vacuous $H_1=0$ edge case.
3. **Per-input and randomized nuances.** Input- and coin-dependent bases $(j_1^*,\dots,j_r^*)$ with varying $r\le R$ are handled cleanly by padding and fresh public coins; Layer-1 comparison error only needs $\delta=1/(10 L_{\mathrm{sim}})$ (not $\ll 2^{-A}$). However, for **randomized** networks with marginal $2/3$ correctness, if the rank bound itself only holds with probability $1-\eta$, one **must** require $\eta<1/6$ (at $\eta=1/3$, an adversary gives conditional accuracy $1/2$ on low-rank runs, breaking parallel repetition; T7).
4. **Fixed-grid Layer 2 (`FullHead.head`) is sound and stronger than stated.** Two-stage reconstruction needs **zero row-index advice** (canonical pivot rows $U_1,U_2$ are computed deterministically from the simulated basis columns), works under the weaker aggregate-column-span condition, and has **no $\log(H_2 m_2)$ term**. Crucially, however, flooring destroys continuous rank: a rank-$1$ exact kernel $e^{\alpha_i+\beta_j}$ blows up to full rank $t$ in both tick matrices (T6), so fixed-grid L2 genuinely requires empirical tick rank rather than continuous exponential rank.
5. **Sharpenings.**
   * Using [sprint/gt-product.md](../../gt-product.md) removes the $\log N$ simulation factor from $C_1$ for exact `outputGrid` Layer 1, giving $W=\Omega(\sqrt{N/(r\log(2N))})$ (and $\Omega(\sqrt{N/r})$ with **zero log factors** when $p_2\ge\log(2N)$).
   * Deletion-contraction yields the sharp face bound $\sum_{k=0}^R 2^k\binom{L}{k}\le(2L+1)^R$ (saving a factor of $2$ in the exponent over A4 Lemma 1) unconditionally for degenerate/coincident hyperplanes and exact ties.
   * For `fixed` Layer 1 with internal tick bound $2^{p_1}$, direct partial-sum exchange gives deterministic zero-error $C_1^{\mathrm{fixed}}=H_1(m_1+1)(p_1+\log(2N))\le 4 H_1 m_1 p_1\log(2N)$.
6. **Tightness.** On the $t$-fold public-target $\mathrm{NDISJ}_n$ family, $W_1 W_2 = \widetilde{\Theta}(N)$ is tight for rank-$1$ (uniform global pooling) Layer 2 (Section 7, T8).

---

## 1. Model, Reduction, and Communication Primitives

We adopt the exact arithmetic embedding of [sprint/direct-product.md](../../direct-product.md) for $N\ge 16$, modulus $M=N^4$, $t\ge 1$ public targets, $n=\lfloor(N-t)/(2t)\rfloor$, $P=tn$, and $K=4N^2$:
$$
A_z = (1\text{ if }X_z\text{ else }7)K + z,\quad
B_z = (3\text{ if }Y_z\text{ else }10)K + P\lfloor z/n\rfloor + P - 1 - z,\quad
q_i = -4K - Pi - P + 1,
$$
with $N-2P-t$ distinct padding rows $16K+j$. All $N$ rows are distinct; on every input $(X,Y)\in(\{0,1\}^n)^t\times(\{0,1\}^n)^t$, target $q_i$ participates in a zero-sum triple modulo $N^4$ (with reuse allowed) if and only if $\mathrm{NDISJ}_n(X^{(i)},Y^{(i)})=1$ (checked in T8).

**Network class.** Public randomness $\omega$, nonuniform parameters, arbitrary embeddings, public positional encodings, arbitrary local maps `act1`, `act2`, optional residual connections from inputs, and an arbitrary **joint** decoder $\mathrm{Decode}$ reading the Layer-2 outputs (and Layer-1 states/inputs) at the $t$ public targets $q_1,\dots,q_t$.
* **Layer 1:** Either exact softmax with per-head monotone rounding to $\le 2^{p_1}$ outcomes (`outputGrid`), or `FullHead.head` (`fixed`) with absolute integer exponential and weighted-summand ticks $\le 2^{p_1}$ (public scale $S_1$).
* **Layer 2:** Either (i) exact exponential attention $e^{s_{ihj}}$ with per-head monotone rounding $q_{i,h,o}:\mathbb{R}\to\Sigma_{i,h,o}$ ($|\Sigma_{i,h,o}|\le 2^{p_2}$, possibly depending on $i,h,o,Z_{q_i},\omega$), or (ii) fixed-grid `FullHead.head` with scale $S_2$ and internal ticks bounded in magnitude by $2^{p_2}$.

**SDPT primitives imported:**
* **Klauck's SDPT** ([direct-product.md](../../direct-product.md)): absolute constants $\alpha,\beta>0, r_0\ge 2$ such that any randomized bit protocol solving $\mathrm{NDISJ}_n^{\otimes t}$ ($n\ge r_0$) with $\le \beta t n$ bits has worst-input joint success $\le 2^{-\alpha t}$.
* **Real-comparison SDPT** ([gt-product.md](../../gt-product.md)): absolute constants $\alpha,\beta>0, t_0, r_0$ such that any randomized protocol using $\le \beta t n$ real comparisons $f(x)\ge g(y)$ and ordinary bits (unit cost each) has worst-input joint success $\le 2^{-\alpha t}$.

---

## 2. Fatal Gap #1: Omitted $\log(2 H_2 m_2)$ in the Stacked-Rank Formula

Let $M\in\mathbb{R}^{(t H_2 (m_2+1))\times N}$ be the stacked matrix
$$
M_{(i,h,0),j} = e^{s_{ihj}},\qquad M_{(i,h,o),j} = e^{s_{ihj}}\,v_{h,o}(Z_j)\quad (i\in[t],\ h\in[H_2],\ o\in[m_2],\ j\in[N]).
$$
The claim states that $L\le t H_2 m_2 2^{p_2}$ cut hyperplanes yield success $\ge 2^{-O(R\log(N 2^{p_2}))}$ and hence $C_1(R+1)(\log N+p_2)=\Omega(N)$.

**Why this fails.** In $\mathbb{R}^R$, $L$ hyperplanes can have $\Theta(L^R)$ faces, so $\log_2 F(L,R)=\Theta(R\log L)=\Theta(R(\log t + \log(H_2 m_2) + p_2))$. Omitting $\log(2 H_2 m_2)$ assumes $H_2 m_2 = \mathrm{poly}(N)$. When $H_2 m_2$ is superpolynomial, the stated bound is literally false:

**Proposition 1 (Rank-2 Counterexample, verified exhaustively in T1).** *For every $N,t,n$ with $P=tn$ and $2P+t\le N$, there exists a deterministic two-layer network with $H_1=1, m_1=1, p_1=O(\log N)$ (so $C_1=O(\log^2 N)$), $m_2=1$, $p_2=1$, $H_2=2^{2P}$, and uniform Layer-2 attention ($s_{ihj}\equiv 0$) such that:*
1. *On every input $(X,Y)$, the stacked matrix $M$ has exact rank $\operatorname{rank}(M)\le 2$ ($R=2$).*
2. *The network solves $\mathrm{NDISJ}_n^{\otimes t}$ exactly on all inputs.*
3. *Yet $C_1(R+1)(\log N+p_2)=O(\log^3 N)=o(N)$.*

*Proof.* Layer 1 copies each row's input $x_j$ into $Z_j$ via one sharp self-attention head (as in A4 Prop. 2 Head 3; or $H_1=0$ with a residual connection). Define $V_j = 2^z X_z$ on Alice row $A_z$, $V_j = 2^{P+z} Y_z$ on Bob row $B_z$, and $V_j=0$ on public rows, so $\sum_{j=1}^N V_j = \mathrm{int}(X,Y)\in\{0,\dots,2^{2P}-1\}$. For each head $h\in\{0,\dots,2^{2P}-1\}$, set $s_{ihj}=0$, $v_{h,1}(Z_j)=V_j - h/N$, and $1$-bit monotone rounding $q(\mu)=\mathbf{1}[\mu\ge 0]$. Every column $M_{\bullet,j}$ is $1\cdot u_1 + V_j\cdot u_2$ where $(u_1)_{i,h,o}=\mathbf{1}[o=0]-\frac{h}{N}\mathbf{1}[o=1]$ and $(u_2)_{i,h,o}=\mathbf{1}[o=1]$, so $\operatorname{rank}(M)\le 2$. At every target $i$, $\mu_{i,h,1}=(\mathrm{int}(X,Y)-h)/N$, so $(q(\mu_{i,h,1}))_{h=0}^{2^{2P}-1}$ recovers $\mathrm{int}(X,Y)$ uniquely and the decoder outputs $\mathrm{NDISJ}_n^{\otimes t}(X,Y)$ with probability $1$. On the $D>0$ half-plane, the $H_2$ cut hyperplanes $\ell_h(\lambda_1,\lambda_2)=0$ realize exactly $2 H_2 + 1 = 2^{2P+1}+1$ ternary faces (T1). $\square$

---

## 3. Sharp Unconditional Ternary Face Lemma (Exact Ties & Degenerate Forms)

**Lemma 1 (Monotone rounding from ternary signs).** *Let $q:\mathbb{R}\to\Sigma$ be any monotone map with $|\Sigma|\le 2^{p_2}$. There exists a finite set $\Theta\subset\mathbb{R}$ of size $|\Theta|\le 2^{p_2}-1$ such that the ternary sign vector $(\operatorname{sgn}(\mu-\theta))_{\theta\in\Theta}\in\{-1,0,+1\}^{|\Theta|}$ uniquely determines $q(\mu)$ for all $\mu\in\mathbb{R}$, including all exact ties and isolated singleton values $q(\theta)$.*

*Proof.* Order the realized image $y_1<\dots<y_M$ ($M\le 2^{p_2}$). Each preimage $I_c=q^{-1}(y_c)$ is a nonempty interval partitioning $\mathbb{R}$ in order. Let $\Theta=\{\sup I_c : 1\le c\le M-1\}$ (deduplicated, so $|\Theta|\le M-1\le 2^{p_2}-1$). Every point $\mu\in\Theta$ has its fixed value $q(\mu)$, and every open interval between consecutive points of $\Theta\cup\{-\infty,+\infty\}$ is disjoint from all interval endpoints and hence lies inside a single $I_c$. $\square$

**Lemma 2 (Unconditional ternary face bound).** *Let $\ell_1,\dots,\ell_L:\mathbb{R}^R\to\mathbb{R}$ be any (possibly zero, duplicate, or dependent) affine or linear forms. The set of realized ternary sign vectors $\mathcal{F}=\{(\operatorname{sgn}(\ell_a(\lambda)))_{a=1}^L : \lambda\in\mathbb{R}^R\}$ satisfies*
$$
|\mathcal{F}| \le F(L,R) := \sum_{k=0}^{\min(L,R)} 2^k \binom{L}{k} \le (2L+1)^R.
$$

*Proof.* Induct on $L$ and $R$. Base cases: $L=0$ or $R=0$ gives $|\mathcal{F}|=1=F(L,R)$. For $L\ge 1, R\ge 1$, let $\mathcal{A}'=\{\ell_1,\dots,\ell_{L-1}\}$. Each nonempty face $C$ of $\mathcal{A}'$ is defined by finitely many linear equalities and strict inequalities, hence is convex and relatively open in its affine hull. If $\ell_L\equiv 0$ on $\mathbb{R}^R$, adding $\ell_L$ does not split any face ($|\mathcal{F}|=|\mathcal{F}'|$). Otherwise $H=\{\ell_L=0\}$ is an $(R-1)$-dimensional affine subspace. If a face $C$ meets $H$ and $H^+=\{\ell_L>0\}$ at $x\in C\cap H$, $y\in C\cap H^+$, relative openness gives $x-\varepsilon(y-x)\in C\cap H^-$ for small $\varepsilon>0$. Symmetrically, any $C$ not wholly contained in one of $H^+, H^-, H$ meets all three and splits into $3$ faces (+2 net), while $C\mapsto C\cap H$ injects split faces into distinct nonempty faces of the restricted arrangement $\mathcal{A}'|_H$ in $H\cong\mathbb{R}^{R-1}$. Thus $|\mathcal{F}|\le |\mathcal{F}'| + 2|\mathcal{F}'|_H| \le F(L-1,R) + 2 F(L-1,R-1) = F(L,R)$ by Pascal's identity. Finally, since $\binom{L}{k}\le L^k\le \binom{R}{k}L^k$ for all $0\le k\le R$, we obtain $\sum_{k=0}^R 2^k\binom{L}{k}\le \sum_{k=0}^R \binom{R}{k}(2L)^k = (2L+1)^R$. $\square$

*(Remark: This sharpens A4 Lemma 1's $(L+1)^{2R}$ by a factor of $2$ in the exponent and hits equality $33=1+8+24$ on generic 2D affine arrangements; T2.)*

**Denominator positivity & signed coefficients.** Suppose $\mathbf{S}=\sum_{j=1}^N M_{\bullet,j}=\sum_{k=1}^R \lambda^*_k M_{\bullet,j^*_k}$ for some real (possibly signed!) $\lambda^*\in\mathbb{R}^R$. Because $D_{i,h}(\lambda^*)=\sum_{j=1}^N e^{s_{ihj}}>0$ strictly, every cut test satisfies
$$
\operatorname{sgn}\!\left(\frac{N_{i,h,o}(\lambda^*)}{D_{i,h}(\lambda^*)}-\theta\right)
= \operatorname{sgn}\bigl(N_{i,h,o}(\lambda^*)-\theta D_{i,h}(\lambda^*)\bigr)
= \operatorname{sgn}\bigl(\ell_{i,h,o,\theta}(\lambda^*)\bigr),
$$
where $\ell_{i,h,o,\theta}(\lambda)=\sum_{k=1}^R \lambda_k\bigl(M_{(i,h,o),j^*_k}-\theta M_{(i,h,0),j^*_k}\bigr)$ is a homogeneous linear form in $\lambda\in\mathbb{R}^R$. Faces arising from $\lambda$ with $D_{i,h}(\lambda)\le 0$ may be non-monotone in $\theta$; restricting to $\mathcal{F}_+=\{\sigma(\lambda):\lambda\in\mathbb{R}^R,\ \forall i,h,\ D_{i,h}(\lambda)>0\}\subseteq\mathcal{F}$ preserves $\sigma(\lambda^*)\in\mathcal{F}_+$ and $|\mathcal{F}_+|\le F(L,R)$ (verified with signed $\lambda^*$ and exact ties in T2).

---

## 4. Main Theorems: Stacked Rank, Per-Coordinate Decoupling, and Sharpenings

Define the Layer-1 per-row simulation cost:
$$
C_1 = \begin{cases}
H_1 m_1 p_1 & \text{`outputGrid` L1 under real-comparison SDPT ([gt-product.md](../../gt-product.md))},\\
H_1 m_1 p_1 \log(2N) & \text{`outputGrid` L1 under bit SDPT (Klauck)},\\
H_1(m_1+1)(p_1+\log(2N)) & \text{`fixed` L1 with internal tick bound }2^{p_1}\text{ (deterministic)}.
\end{cases}
$$

**Theorem 1 (Stacked Aggregate-Column Bound — Repaired & Sharpened).** *Suppose a two-layer network solves $\mathrm{NDISJ}_n^{\otimes t}$ jointly with probability $\ge 2/3$ on every input (for the $t$ chosen below), and on every input $(X,Y)$ and good coin string $\omega$, the aggregate column sum $\mathbf{S}=\sum_{j=1}^N M_{\bullet,j}$ is a real linear combination of at most $R$ actual columns of $M$ (in particular, if $\operatorname{rank}(M)\le R$). Then*
$$
(C_1 + 1)(R + 1)\bigl(\log_2(2N) + p_2 + \log_2(2 H_2 m_2)\bigr) = \Omega(N).
$$

*Proof (incorporating all per-input and protocol fixes).*
Let $L_{\max}=t H_2 m_2 (2^{p_2}-1)$ and $F_{\max}=F(L_{\max}, R)\le (2 N H_2 m_2 2^{p_2}+1)^R$ (using $t\le N$). Define the advice budget
$$
A := R\log_2 N + R\log_2(2 N H_2 m_2 2^{p_2} + 1) + 2 = O\bigl(R(\log_2(2N) + p_2 + \log_2(2 H_2 m_2)) + 1\bigr),
$$
and set $t := \max(t_0, \lceil A/\alpha \rceil)$.
* **Case 1:** $t > N/(2 r_0 + 1)$. Then $(R+1)(\log_2(2N)+p_2+\log_2(2 H_2 m_2)) = \Omega(t) = \Omega(N)$, and multiplying by $(C_1+1)\ge 1$ gives the bound immediately.
* **Case 2:** $t \le N/(2 r_0 + 1)$, so $n=\lfloor(N-t)/(2t)\rfloor\ge r_0$ and $tn = \Theta(N)$. We may assume $H_1 m_1 p_1 < N$ (otherwise $C_1\ge N$ already proves the bound). Notice $t \ge \Omega(R\log N)$, hence $t+R = O(t)$.

Construct the public-coin protocol for $\mathrm{NDISJ}_n^{\otimes t}$:
1. Sample network coins $\omega$ publicly.
2. Using fresh public coins $\rho_1$, sample $(j_1,\dots,j_R)\in[N]^R$ uniformly. *(Per-input padding: if the true representation uses $r<R$ columns, pad with arbitrary indices and $\lambda^*_k=0$; Lemma 2 holds for duplicate/dependent columns.)*
3. **Input-bit exchange ($\le R$ bits):** For each $k\in[R]$, if $j_k$ is an Alice (resp. Bob) row, Alice (resp. Bob) sends its $1$-bit input $X_z$ (resp. $Y_z$). Both parties now know the exact input symbol and position of every row in $I = \{q_1,\dots,q_t\}\cup\{j_1,\dots,j_R\}$ ($|I|\le t+R$).
4. **Layer-1 simulation on $I$:**
   * *`outputGrid` + `gt-product.md`:* Binary search over $\le 2^{p_1}-1$ cuts using strict and weak real comparisons ($2p_1$ comparisons per $(i,h,o)$); zero error, deterministic cost $\le 2(t+R) H_1 m_1 p_1 + R = O(t(C_1+1))$.
   * *`outputGrid` + Klauck SDPT:* Run the LCP comparison protocol of [direct-product.md](../../direct-product.md) with fresh coins $\rho_2$ and per-comparison error $\delta = \frac{1}{20(t+R) H_1 m_1 p_1}$. Conditioned on $(\omega,\rho_1)$ and the $\le R$ exchanged bits, each party's expression takes $\le 2^{tn}$ values, so ranks have $b\le tn+2\le N$ bits; since $H_1 m_1 p_1 < N$ and $t+R\le 2N$, each comparison costs $O(\log N + \log(1/\delta)) = O(\log(2N))$ bits with a fixed step cap, giving deterministic worst-case communication $O(t(C_1+1))$ and joint exactness probability $\ge 9/10$ on every fixed $(\omega,\rho_1)$.
   * *`fixed` L1:* Exchange partial exp-tick and product-tick sums for each row in $I$; deterministic, zero error, cost $O((t+R) H_1(m_1+1)(p_1+\log(2N)) + R) = O(t(C_1+1))$.
5. **Deterministic face enumeration & public face guess:** From the simulated L1 states on $I$ (and inputs on $I$), both parties hold the identical linear forms $\ell_{i,h,o,\theta}$ on $\mathbb{R}^R$. With unbounded private computation and zero communication, both compute the identical lexicographically sorted list of $\mathcal{F}_+$ ($|\mathcal{F}_+|\le F_{\max}$). Using fresh public coins $\rho_3$, sample uniform $u\in\{1,\dots,F_{\max}\}$. If $u\le |\mathcal{F}_+|$, decode all quantized Layer-2 outputs at $q_1,\dots,q_t$ via Lemma 1 and apply the arbitrary decoder; otherwise output $0^t$.

Fix any input $(X,Y)$. Condition on $\omega$ being good (probability $\ge 2/3$). Conditioned on $\omega$, $(j_1^*,\dots,j_R^*)$ and $\lambda^*$ are fixed, so $\rho_1$ hits $(j_1^*,\dots,j_R^*)$ with probability $N^{-R}$. Conditioned on this hit, Layer-1 simulation is exact with probability $\ge 9/10$ over $\rho_2$ (or $1$ in the exact models). Conditioned on exact Layer-1 states, $\sigma(\lambda^*)\in\mathcal{F}_+$ is hit by $\rho_3$ with probability $1/F_{\max}$. Thus worst-input joint success is at least
$$
\frac{2}{3}\cdot\frac{9}{10}\cdot N^{-R} F_{\max}^{-1} = \frac{3}{5}\cdot 2^{-(A-2)} > 2^{-A} \ge 2^{-\alpha t}.
$$
By Klauck's SDPT (resp. `gt-product.md`), communication exceeds $\beta t n$, so $O(t(C_1+1)) > \beta t n = \Omega(N)$, yielding $(C_1+1)t = \Omega(N)$ and hence the theorem. $\square$

*(Note on $R$ vs $t$: the theorem assumes $R$ is an upper bound valid at the chosen $t$; trivially $R\le t H_2(m_2+1)$, so if $R=\Omega(t)$ no contradiction arises—consistent with A4 Prop. 2 where $r=\Theta(t)$ suffices.)*

**Theorem 2 (Per-Coordinate Decoupling — Eliminating $\log(2 H_2 m_2)$).** *Suppose on every input $(X,Y)$ and good $\omega$, for each Layer-2 head $h\in[H_2]$, the denominator vector $(D_{i,h})_{i\in[t]}$ lies in the span of $\le r_{h,0}$ actual columns of $E^{(h)}_{i,j}=e^{s_{ihj}}$, and for each $o\in[m_2]$, the numerator vector $(N_{i,h,o})_{i\in[t]}$ lies in the span of $\le r_{h,o}$ actual columns of $M^{(h,o)}_{i,j}=e^{s_{ihj}}v_{h,o}(Z_j)$. Set $R_{\mathrm{col}}=\sum_h(r_{h,0}+\sum_o r_{h,o})$ and $R_{\mathrm{var}}=\sum_{h,o}(r_{h,0}+r_{h,o})$. Then*
$$
(C_1+1)\Bigl(R_{\mathrm{col}}\log_2(2N) + R_{\mathrm{var}}\bigl(\log_2(2N)+p_2\bigr) + 1\Bigr) = \Omega(N).
$$
*In particular, if each Layer-2 head has per-input target exponential rank $\operatorname{rank}(E^{(h)})\le r_h$ (and $r=\max_h r_h$), then $\operatorname{rank}(M^{(h,o)})\le r_h$ by right-diagonal scaling, so $R_{\mathrm{col}}\le H_2(m_2+1)r$, $R_{\mathrm{var}}\le 2 H_2 m_2 r$, and*
$$
(C_1+1)\bigl(H_2 m_2 r + 1\bigr)\bigl(\log_2(2N) + p_2\bigr) = \Omega(N).
$$

*Proof.* Guess $J_{h,0}\in[N]^{r_{h,0}}$ and $J_{h,o}\in[N]^{r_{h,o}}$ ($R_{\mathrm{col}}\log_2 N$ bits of advice), exchange their $\le R_{\mathrm{col}}$ input bits, and simulate Layer 1 on $\{q_1,\dots,q_t\}\cup\bigcup J_{h,0}\cup\bigcup J_{h,o}$ ($\le t + R_{\mathrm{col}}$ rows). For each $(h,o)$ **independently**, the cut forms $\ell_{i,h,o,\theta}(\alpha^{(h)},\beta^{(h,o)})$ live in $\mathbb{R}^{r_{h,0}+r_{h,o}}$ with only $L_{h,o}\le t(2^{p_2}-1)$ hyperplanes (no $H_2 m_2$ factor!). The true tuple of signs lies in $\prod_{h,o}\mathcal{F}_{h,o,+}$, whose cardinality is at most $\prod_{h,o}(2 N 2^{p_2}+1)^{r_{h,0}+r_{h,o}} = 2^{R_{\mathrm{var}}\log_2(2N 2^{p_2}+1)}$. Repeat the proof of Theorem 1 with $t=\max(t_0, \lceil A/\alpha\rceil)$ (note $t\ge \Omega(R_{\mathrm{col}}\log N)\implies t+R_{\mathrm{col}}=O(t)$). $\square$

**Corollary 1 (Square-Root Bound).** *Under per-input target exponential rank $\le r$ per Layer-2 head, let $W_1=H_1 m_1 p_1$, $W_2=H_2 m_2 p_2$, and $W=\max(W_1,W_2)$ ($H_l,m_l,p_l\ge 1$). Since $H_2 m_2(\log_2(2N)+p_2) \le W_2\bigl(1+\frac{\log_2(2N)}{p_2}\bigr)$:*
* *Via Klauck bit SDPT:* $W_1 W_2 r \log^2(2N) = \Omega(N)$, so $W = \Omega\!\left(\frac{\sqrt{N}}{\sqrt{r}\log(2N)}\right)$.
* *Via [gt-product.md](../../gt-product.md) (`outputGrid` L1):* $W_1 W_2 r \max\!\left(1, \frac{\log_2(2N)}{p_2}\right) = \Omega(N)$, so
  $$
  W = \Omega\!\left(\sqrt{\frac{N}{r\log(2N)}}\right),\qquad\text{and}\qquad W = \Omega\!\left(\sqrt{\frac{N}{r}}\right)\ \text{ whenever }p_2\ge\log_2(2N).
  $$

*(Per-head vs. per-coordinate note: if $r_{h,0}$ is large while most $r_{h,o}=0$, coupling per head gives $R_h(\log(2N)+p_2+\log(2m_2))$ instead of multiplying $r_{h,0}$ by $m_2$. Also note that per-head rounding is essential for linear hyperplanes: summing unrounded head means before rounding yields degree-$H_2$ polynomial surfaces in $\lambda$ instead of hyperplanes.)*

---

## 5. Marginal $2/3$ Amplification and the Randomized Rank-Failure Trap

Suppose each target $i\in[t]$ is only **marginally** correct with probability $\ge 2/3$ on every input (errors across targets may be arbitrarily correlated), and the Layer-2 rank/column-span hypothesis holds on every coin string $\omega$.

**Theorem 3 (Marginal $2/3$ Lifting).** *The bounds of Theorems 1, 2, and 4 hold unchanged under marginal $2/3$ per-target correctness.*

*Proof.* Run $k$ independent parallel copies of the protocol (odd $k$ chosen below) with independent coins $\omega^{(1)},\dots,\omega^{(k)}$; project each target's output to its Boolean $\mathrm{NDISJ}_n$ decision bit, take coordinatewise majority $\hat b_i = \mathrm{Maj}(b_i^{(1)},\dots,b_i^{(k)})$ for each $i\in[t]$, and XOR with a uniformly guessed error vector $e\in\{0,1\}^t$ of Hamming weight $\le \lfloor 2\varepsilon_k t\rfloor$, where $\varepsilon_k = \Pr[\mathrm{Bin}(k,1/3)>k/2]\le (2\sqrt{2}/3)^k$.
1. Let $E=|\{i\in[t] : \hat b_i \neq \mathrm{NDISJ}_n(X^{(i)},Y^{(i)})\}|$. By linearity of expectation (valid for arbitrary correlations across $i$), $\mathbb{E}[E]\le \varepsilon_k t$. Because $E$ is a nonnegative integer, $E > \lfloor 2\varepsilon_k t\rfloor \iff E\ge \lfloor 2\varepsilon_k t\rfloor + 1 > 2\varepsilon_k t$, so Markov's inequality gives $\Pr[E \le \lfloor 2\varepsilon_k t\rfloor] > 1/2$.
2. Choose the smallest odd constant $k=k(\alpha)=O(\log(1/\alpha))$ such that $2\varepsilon_k < 1/2$ and $H_2(2\varepsilon_k)\le \alpha/2$ (e.g., $k=65$ for $\alpha=0.1$, $k=107$ for $\alpha=0.01$, $k=189$ for $\alpha=10^{-4}$; T7).
3. The Hamming ball size is $M_H = \sum_{w=0}^{\lfloor 2\varepsilon_k t\rfloor}\binom{t}{w} \le 2^{H_2(2\varepsilon_k)t} \le 2^{(\alpha/2)t}$.
4. Set per-comparison error in Layer 1 to $\delta/k$ (costing only $+O(\log k)=O(1)$ per comparison) so all $k$ Layer-1 simulations succeed jointly with probability $\ge 9/10$.
5. Total communication is $k\cdot O(t(C_1+1)) = O(t(C_1+1))$. Total success probability is at least $\frac{1}{2}\cdot\frac{9}{10}\cdot 2^{-k(A-2)}\cdot 2^{-(\alpha/2)t} > 2^{-\alpha t}$ upon choosing $t = \max(t_0, \lceil 2(kA+2)/\alpha\rceil) = \Theta(A)$. Klauck / `gt-product.md` closes identically. $\square$

**Important Caveat — Randomized Rank-Failure Trap (verified in T7).** If the rank hypothesis does not hold for all $\omega$, but only with probability $1-\eta$, then **$\eta < 1/6$ is strictly necessary** under marginal $2/3$ correctness. At $\eta=1/3$, a randomized network can be exact (accuracy $1$) on the $1/3$ high-rank runs and output uniform random bits (accuracy $1/2$) on the $2/3$ low-rank runs: marginal accuracy is $\frac{2}{3}\cdot\frac{1}{2}+\frac{1}{3}\cdot 1 = \frac{2}{3}$, yet conditioned on low rank it has zero advantage and parallel repetition fails. Conversely, if $\eta < 1/6$ (e.g., $\eta\le 1/12$), conditional marginal accuracy on low-rank runs is $\ge (2/3-\eta)/(1-\eta) > 1/2$, and conditioning on all $k$ copies landing in the low-rank event (constant probability $(1-\eta)^k$) restores Theorem 3. (Similarly, marginal accuracy $1/2+\gamma_0$ replaces $O(1)$ by $O(\gamma_0^{-4})$ via $k=\Theta(\gamma_0^{-2}\log(1/\alpha))$.)

---

## 6. Fixed-Grid Layer 2 (`FullHead.head`): Two-Stage Reconstruction & Flooring Warning

In `PosFree.fixed` ([work/FullHead.lean](../../../work/FullHead.lean)), Layer 2 has public scale $S$ and integer ticks bounded in magnitude by $2^{p_2}$:
* **Stage 1 (Exp ticks & denominators):** $E^{(1)}_{(i,h),j} = \lfloor S e^{s_{ihj}}\rfloor \in [0, 2^{p_2}]\cap\mathbb{Z}$, with denominator vector $\mathbf{Z} = \sum_{j=1}^N E^{(1)}_{\bullet,j} \in [0, N 2^{p_2}]^{t H_2}$.
* **Stage 2 (Product ticks & outputs, given $\mathbf{Z}$):** $w_{ihj} = \lfloor S E^{(1)}_{(i,h),j}/Z_{i,h}\rfloor / S$ (with $0/0=0$), $P^{(2)}_{(i,h,o),j} = \lfloor S w_{ihj} v_{h,o}(Z_j)\rfloor \in [-2^{p_2}, 2^{p_2}]\cap\mathbb{Z}$, and output tick vector $\mathbf{Y} = \sum_{j=1}^N P^{(2)}_{\bullet,j} \in [-N 2^{p_2}, N 2^{p_2}]^{t H_2 m_2}$.

**Theorem 4 (Fixed-Grid Layer 2 — No $\log(H_2 m_2)$ Factor, Zero Row-Index Advice).** *Suppose on every input $(X,Y)$ and good $\omega$, $\mathbf{Z}$ lies in the column span of $\le R_1$ actual columns of $E^{(1)}$ (in particular if $\operatorname{rank}(E^{(1)})\le R_1$), and $\mathbf{Y}$ lies in the column span of $\le R_2$ actual columns of $P^{(2)}$ (in particular if $\operatorname{rank}(P^{(2)})\le R_2$). Then*
$$
(C_1 + 1)(R_1 + R_2 + 1)\bigl(\log_2(2N) + p_2\bigr) = \Omega(N).
$$

*Proof.* Guess column tuples $J_1\in[N]^{R_1}$ and $J_2\in[N]^{R_2}$ (advice $(R_1+R_2)\log_2 N$ bits), exchange their $\le R_1+R_2$ input bits, and simulate Layer 1 on $\{q_1,\dots,q_t\}\cup J_1\cup J_2$ ($\le t+R_1+R_2$ rows).
1. **Stage 1 reconstruction (zero row-index advice):** Both parties know the entire matrix $B_1 = E^{(1)}_{\bullet, J_1}\in\mathbb{Z}^{(t H_2)\times R_1}$. Both deterministically compute $r_1'=\operatorname{rank}(B_1)\le R_1$, pick the lexicographically first $r_1'$ pivot columns $J_1'\subseteq J_1$ and $r_1'$ pivot rows $U_1\subseteq [t]\times[H_2]$ so $A_1 = (B_1)_{U_1, J_1'}$ is $r_1'\times r_1'$ invertible over $\mathbb{Q}$. Using fresh public coins, guess $z\in\{0,\dots,N 2^{p_2}\}^{R_1}$ (advice $R_1\log_2(N 2^{p_2}+1)$ bits) and take its prefix $z_{1..r_1'}$. Because $\mathbf{Z}\in\operatorname{col}(B_1)=\operatorname{col}((B_1)_{\bullet, J_1'})$, there is a unique $\lambda^{(1)}\in\mathbb{Q}^{r_1'}$ with $\mathbf{Z}=(B_1)_{\bullet, J_1'}\lambda^{(1)}$, forced to satisfy $\lambda^{(1)}=A_1^{-1}\mathbf{Z}_{U_1}$. When $z_{1..r_1'}=\mathbf{Z}_{U_1}$, $\mathbf{Z}=(B_1)_{\bullet, J_1'} A_1^{-1} z_{1..r_1'}$ is recovered **exactly**. (If any reconstructed entry is not an integer in $[0, N 2^{p_2}]$, output $0^t$.)
2. **Stage 2 reconstruction (zero row-index advice):** Having exact $\mathbf{Z}$ and Layer-1 states on $\{q_1,\dots,q_t\}\cup J_2$, both parties compute $B_2 = P^{(2)}_{\bullet, J_2}\in\mathbb{Z}^{(t H_2 m_2)\times R_2}$ exactly (applying Lean's $0/0=0$ if $Z_{i,h}=0$). Deterministically extract the canonical invertible $r_2'\times r_2'$ submatrix $A_2 = (B_2)_{U_2, J_2'}$ ($r_2'\le R_2$), guess $y\in\{-N 2^{p_2},\dots,N 2^{p_2}\}^{R_2}$ (advice $R_2\log_2(2N 2^{p_2}+1)$ bits), and reconstruct $\mathbf{Y}=(B_2)_{\bullet, J_2'} A_2^{-1} y_{1..r_2'}$ **exactly**.

Total advice is $A = O((R_1+R_2)(\log_2(2N)+p_2)+1)$ with **no $\log(H_2 m_2)$ term** (why: unlike exact softmax where $\lambda\in\mathbb{R}^R$ has unbounded precision and can cross $2^{2P}$ cut hyperplanes, fixed-grid ticks bound every sum entry to $O(\log N+p_2)$ bits!). Setting $t=\max(t_0, \lceil A/\alpha\rceil)$ gives $t+R_1+R_2=O(t)$, closing via Klauck / `gt-product.md` (verified in T5). $\square$

**Critical Warning — Flooring Destroys Continuous Low Rank (T6).** Unlike Theorems 1–2, low continuous target exponential rank $\operatorname{rank}(e^{s_{ihj}})=1$ does **not** imply low $R_1$ or $R_2$ in `FullHead.head`. Even a rank-$1$ kernel $E_{i,j}=a_i b_j$ blows up to full rank $\operatorname{rank}(\lfloor S E_{i,j}\rfloor)=t$ and $\operatorname{rank}(P^{(2)})=t$ after flooring (T6). Theorem 4 genuinely requires low rank of the *quantized tick* matrices—which **does** hold automatically when either target queries take $\le Q$ distinct values or key/value pairs take $\le L$ distinct values per head (T6).

---

## 7. Tightness on the $t$-Fold Public-Target NDISJ Family

The $\sqrt{N}$ barrier of Corollary 1 ($W_1 W_2 = \widetilde{\Omega}(N)$ for $r=1$) is **tight up to log factors** for this reduction:
* For $t\le \sqrt{N}$: Layer 1 flags each Alice row matching a Bob partner ($W_1 = O(\log N)$); Layer 2 uses uniform global pooling ($r=1$, $H_2=1$, $m_2=t$, $p_2=1$) where coordinate $i$ sums block-$i$'s flags and applies $\mathbf{1}[\mu>0]$ ($W_2 = O(t)$; verified in T8).
* For $t > \sqrt{N}$: each block has size $n < \sqrt{N}/2$; Layer 1 lets each target $q_i$ read all $2n$ bits of block $i$ directly into $m_1=2n$ coordinates ($W_1 = O(n\log N)$) and solves $\mathrm{NDISJ}_n$ inside `act1`, with trivial Layer 2 ($W_2 = O(1)$).

At every $t$, $W_1 W_2 = \widetilde{O}(N)$ is achievable, so beating $\sqrt{N}$ requires moving beyond public-target $t$-fold NDISJ (consistent with A4 §9).

---

## 8. Numerical Verification

All tests are in [tests.py](tests.py) (stdlib-only, deterministic seeds, exact `fractions.Fraction` arithmetic) with full transcript in [tests.txt](tests.txt). All 8 groups pass:
* **T1:** Exhaustive ($256/256$) verification of Prop. 1 ($R=2, p_2=1, H_2=256$, $513=2H_2+1$ realized $D>0$ faces).
* **T2:** Lemma 2 tightness ($33/33$ faces in generic 2D affine arrangement), degenerate forms, signed $\lambda^*$, exact ties/singletons, and $D\le 0$ filtering.
* **T3:** Full-rank $M$ ($\operatorname{rank}\ge N-1$) with $R=2$ aggregate column span and per-input varying basis $r_{\mathrm{eff}}\in\{1,2\}$.
* **T4:** Per-coordinate decoupled reconstruction (Theorem 2) for $H_2=3, m_2=3, r_h=2$.
* **T5:** Two-stage fixed-grid `FullHead.head` exact reconstruction (Theorem 4) with zero row-index advice, $Z_{i,h}=0$, and negative values.
* **T6:** Rank-$1$ continuous kernel blowing up to full rank $8/8$ in both $E^{(1)}$ and $P^{(2)}$ under flooring, vs. query-quantized stability.
* **T7:** Exact odd $k(\alpha)$ for marginal $2/3$ amplification, correlated-error simulation, and $\eta=1/3$ randomized-rank trap.
* **T8:** Mod-$N^4$ embedding check ($45$ random instances with reuse) and $r=1$ uniform-pooling upper bound ($20$ instances).
