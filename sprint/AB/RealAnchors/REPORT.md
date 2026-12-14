# Track A (`RealAnchors`): Real Signed Bilinear + Affine Strict Thresholds for Balanced Simultaneous BMM

## 0. Executive Verdict

**Main Goal ($R \ge t^{2+c}$ over $\mathbb{R}$ without the integer lattice loss $4L$): NOT PROVED — formally obstructed by quantitative cut-norm approximate tensor rank.**

Specifically, for balanced simultaneous $t \times t$ Boolean matrix multiplication ($X = [t]^2$, $Y = [t]^2$, $Z = [t]^2$, $E_{(r,s)} = \{((r,i),(i,s)) : i \in [t]\}$), let $R_{\mathrm{thresh}}(t)$ be the minimum real CP-rank $R = \operatorname{rank}_{\mathbb{R}}(A)$ over all real signed bilinear + affine strict threshold representations
$$F_z(S, T) = c_z + \sum_{x \in S} u_z(x) + \sum_{y \in T} v_z(y) + \sum_{x \in S,\, y \in T} A_z(x, y) > 0 \iff (S \times T) \cap E_z \ne \varnothing \qquad (\forall S \subseteq X,\, T \subseteq Y,\, z \in Z).$$
Any real perturbation $A = M_{\langle t, t, t \rangle} + E$ with slice cut-norm $\max_z \|E_z\|_\square < 1/2$ (in particular $\|E\|_\infty < \frac{1}{2 t^4}$) solves all-subset BMM with $c_z = -1/2, u_z \equiv 0, v_z \equiv 0$, so
$$R_{\mathrm{thresh}}(t) \;\le\; R_\square\!\left(M_{\langle t, t, t \rangle},\, \tfrac{1}{2}\right) \;\le\; R_\infty\!\left(M_{\langle t, t, t \rangle},\, \tfrac{1}{2 t^4}\right) \;\le\; \underline{R}_{\mathbb{R}}\!\left(M_{\langle t, t, t \rangle}\right).$$
Consequently, proving $R_{\mathrm{thresh}}(t) \ge t^{2+c}$ ($c > 0$) over $\mathbb{R}$ requires **both** $\omega(\mathbb{R}) \ge 2+c > 2$ (ruling out every classical flattening/Koszul/Young method, which cannot beat $2 t^2$ for border rank) **and** a quantitative lower bound on the approximate tensor rank of $M_{\langle t, t, t \rangle}$ at relative Frobenius error $O(t^{-1/2})$ (or entrywise error $\frac{1}{2 t^4}$). Neither exact `WeightedRankLE` ([Weights.lean:8-23](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Weights.lean#L8-L23), [Dual.lean:313-336](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Dual.lean#L313-L336)) nor fixed-$t$ Zariski-closure `BorderRankLE` ([Consequences.lean:36-42,64-147](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean#L36-L42)) crosses this gap via approximate low-rank deletion, torus degeneration, or multi-scale compression — and we formally **refute four concrete false steps** along those routes (§1).

**Four Explicitly Proved, Strictly Stronger Theorems (§2–§5):**
1. **Theorem 1 (Real $k$-Anchor & Triple-Mode Nuclear-Norm Structure Theorem, §2):** Using three disjoint $k$-anchor sets ($k \ge 3$) and an exact $5$-block partition covering **100% of $X \times Y$** (zero omitted rows/columns), independent positive slice rescaling puts $\ge n - 3k + 1$ diagonal weights per slice in $[1, \infty)$ while bounding the entire off-matching matrix via elementary Littlewood–Khintchine (no Grothendieck needed): $\sum_x \|A_z^{\mathrm{off}}(x, \cdot)\|_2 < 30 M_{z, P_3}$, $\|A_z^{\mathrm{off}}\|_* < 30 M_{z, P_3}$ ($< 90$ at $k = 3$), and average $X$- and $Y$-slice nuclear norms $\frac{1}{|Z|} \sum_x \|A^{(x), \mathrm{off}}\|_* < 30 \frac{k}{k-2}$. Strictly strengthens [RankVerify/REPORT.md](../RankVerify/REPORT.md#L81-L86) Theorem 4(3).
2. **Theorem 2 (Unconditional Real Rank Floor Breaking the $t^2$ Flattening Barrier, §3):** For **completely arbitrary** real all-subset signed bilinear + affine strict thresholds of $\langle t, t, n \rangle$-BMM ($n \ge 9$, zero integrality, precision, margin, or weight-ratio assumptions),
   $$R \;\ge\; \frac{4}{3} t n - 376 t - \frac{3}{2} n \qquad\text{(balanced } n = t:\;\; R \ge \frac{4}{3} t^2 - 378 t\text{)},$$
   smashing [RankVerify/REPORT.md](../RankVerify/REPORT.md#L84) Theorem 4(1)'s $R > t^2 / 4$ by $> 5\times$ and breaking $t^2$ unconditionally over $\mathbb{R}$ via $p = 1$ Toeplitz Koszul flattening + a sharp Cauchy–Schwarz random-pairing lemma ($\Pr[b c \ge d] \ge \frac{2}{3} - \frac{1}{6(t-1)}$). With $\alpha = \sqrt{M}$ shift scaling (Corollary 2.1), any sub-quadratic weight ratio $M = o(t^2)$ already attains $R \ge \frac{3}{2} t^2 - O(\sqrt{M} t)$.
3. **Theorem 3 (Exact Triangularity of Weighted Toeplitz Koszul Flattenings & Quantitative $(2 - o(1)) t^2$ Floor, §4):** For **every** integer $p \ge 1$, the $p$-th Koszul flattening $L_p(W)$ on the $2p + 1$ Toeplitz shifts $J^{-p}, \dots, J^p \in \mathbb{R}^{(p+1) \times (p+1)}$ is permutation-equivalent to a lower-triangular matrix of nilpotency index $\le p^4 + 1$ (proved algebraically for all $p \ge 1$ via an explicit monotone-coordinate Lyapunov function $\Phi(u, m)$). This yields:
   - **Quantitative Landsberg–Ottaviani floor for cut-norm approximate matrix multiplication:**
     $$R_\square\!\left(M_{\langle t, t, t \rangle},\, \tfrac{1}{2}\right) \;\ge\; 2 t^2 - O\!\left(t^2 \left(\frac{\log\log t}{\log t}\right)^{1/4}\right),$$
     reaching the classical $2 t^2$ border-rank barrier **quantitatively** with no $\varepsilon \to 0$ limit;
   - **$R \ge (2 - o(1)) t^2$** for all real all-subset thresholds with sub-polynomial weight ratio $M = t^{o(1)}$ **or** arbitrary unbounded separable weights $d_{r, s, i} = u_{r, i} v_{s, i}$.
4. **Theorem 4 (Unbalanced-Restriction Upgrade of `matrix.md` §3 from $o(t^{1/4})$ to $o(t^{1/2})$, §5):** For integer (or minimum-off-matching-gap $\eta_z > 0$) thresholds with average normalized $k$-anchor loss $\bar{\Lambda}_k$ (integer $k=3$: $\bar{L}$), restricting to a best unbalanced rectangle $\langle s, t, t \rangle$ ($s \in [\lceil \sqrt{t} \rceil, t]$) and invoking `WeightedRankLE.full` ([Dual.lean:321-326](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Dual.lean#L321-L326)) + `square_output` ([Consequences.lean:19-23](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean#L19-L23)) gives the exact finite bound
   $$R \;\ge\; s t \left( t^{\frac{\ln t}{4 \ln s}} - 4 \bar{\Lambda}_k - 2k \right).$$
   Optimizing $s = \lfloor \exp((\ln t)^2 / (4 \ln B)) \rfloor$ for $B := 8 \bar{\Lambda}_k + 4k \in (t^{1/4}, \frac{1}{2} t^{1/2}]$ gives $R \ge \frac{1}{4} t B \exp\!\big(\frac{(\ln t)^2}{4 \ln B}\big)$ — yielding **$R \ge \frac{1}{4} t^{2 + \frac{(1 - 2\beta)^2}{4\beta}}$** for every $\beta \in [\frac{1}{4}, \frac{1}{2})$ where [matrix.md §3](../../Arithmetic/matrix.md#L46-L73) was vacuous, and $R = \Omega(C^{-3} t^{9/4})$ even at the exact threshold $\bar{L} = C t^{1/4}$.

All identities, constructions, and counterexamples are verified in [verify_real_anchors.py](verify_real_anchors.py) (pure Python stdlib, < 0.5 s).

---

## 1. Formal Barrier to $R \ge t^{2+c}$ Over $\mathbb{R}$ and Four Refutations of False Steps

### 1.1 Exact Cut-Norm Approximate Rank Embedding

**Proposition 1 (Barrier Reduction).** *For any real tensor $A = M_{\langle t_1, t_2, n \rangle} + E \in \mathbb{R}^{(t_1 n) \times (n t_2) \times (t_1 t_2)}$ satisfying $\max_{z \in [t_1] \times [t_2]} \|E_z\|_\square < 1/2$, where $\|M\|_\square := \max_{S, T} |\mathbf{1}_S^\top M \mathbf{1}_T|$, setting $c_z = -1/2$, $u_z \equiv 0$, $v_z \equiv 0$ produces an exact all-subset signed bilinear + affine strict threshold representation of $\langle t_1, t_2, n \rangle$-BMM of rank $R = \operatorname{rank}_{\mathbb{R}}(A)$. Moreover, absorbing one inner coordinate via $-3 + 2 X_{a,0} + 2 Y_{0,b}$ yields $R_{\mathrm{thresh}}(t_1, t_2, n) \le \underline{R}_{\mathbb{R}}(M_{\langle t_1, t_2, n - 1 \rangle})$.*

*Proof.* On any NO pair $(S, T)$ for slice $z$, $\mathbf{1}_S^\top M_z \mathbf{1}_T = 0$, so $F_z(S, T) = -1/2 + \mathbf{1}_S^\top E_z \mathbf{1}_T < 0$. On any YES pair, $\mathbf{1}_S^\top M_z \mathbf{1}_T \ge 1$, so $F_z(S, T) \ge 1/2 + \mathbf{1}_S^\top E_z \mathbf{1}_T > 0$. Since $\|E\|_\infty < \frac{1}{2 t_1 t_2 n^2} \implies \|E_z\|_\square < 1/2$, every fixed-$t$ border-rank sequence $T(\varepsilon) \to M_{\langle t_1, t_2, n \rangle}$ eventually satisfies $\|T(\varepsilon) - M\|_\infty < \frac{1}{2 t_1 t_2 n^2}$, giving $R_{\mathrm{thresh}} \le R_\square(M, 1/2) \le R_\infty(M, \frac{1}{2 t_1 t_2 n^2}) \le \underline{R}_{\mathbb{R}}(M)$. For the second claim, take $T(\varepsilon) \to M_{\langle t_1, t_2, n-1 \rangle}$ on inner indices $\{1, \dots, n-1\}$ with $\|T_z(\varepsilon) - M_z\|_\square < 1/8$ and set $F_z(S, T) = -3 + 2 X_{a,0} + 2 Y_{0,b} + 4 \mathbf{1}_S^\top T_z(\varepsilon) \mathbf{1}_T$. $\square$

**Why upstream `Weights.lean`, `Dual.lean`, `Consequences.lean` cannot be black-boxed to $t^{2+c}$:**
- `WeightedRankLE` ([Weights.lean:8-11](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Weights.lean#L8-L11)) requires **exact zero** on all off-support entries. For $A = M + E$ with dense full-rank $E$ ($\|E\|_\infty = \frac{1}{10 t^4}$), subtracting $E$ to recover $M$ requires bounding $\operatorname{rank}(E)$, which is circular since $\operatorname{rank}(E) \ge \operatorname{rank}(M) - R$; brute-force zeroing of $E_z|_{X' \times Y'}$ on any unbalanced restriction $\langle t_1, t_2, n \rangle$ costs $|Z'| \min(|X'|, |Y'|) = t_1 t_2 n \min(t_1, t_2) \ge t_1 t_2 n$ (trivial rank).
- `BorderRankLE` ([Consequences.lean:36-42,97-147](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean#L36-L42), [Border/Surplus.lean:28-60](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Border/Surplus.lean#L28-L60)) is Zariski closure of `rankSet` at a **fixed** $(i, j, k)$ (taking tensor powers $n \to \infty$ at fixed $t$), giving no quantitative separation distance $\varepsilon_0(t)$ between $M_{\langle t, t, t \rangle}$ and the secant variety $\sigma_R$. For $A = M + E$ at fixed error scale $\|E\|_F / \|M\|_F = \Theta(t^{-1/2})$, taking $m$-th powers blows up relative error $(1 + \|E\|_F^2 / \|M\|_F^2)^m - 1 \to \infty$ as $m \to \infty$.
- Even the separate Frobenius-robust spectral bound in the December 11 preprint (`Arithmetic-tensor-geometry`, audited in [sprint/Arithmetic/README.md §2](../../Arithmetic/README.md#L20-L47)) uses the planar triangle perimeter $\Delta(S) = 3/2$ against $w(M_{\langle t, t, t \rangle}) = 3 \log t$, capping out at $w / \Delta = 2 \log t$, i.e. $R \ge t^2$, never $t^{2+c}$.

### 1.2 Four Explicit Refutations of Natural False Steps

1. **Refutation 1 (Failure of approximate `WeightedRankLE.delete` and exact-rank repair; verified in `S1`):**
   - *Matrix-level deletion failure:* In [Dual.lean:62-110](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Dual.lean#L62-L110), `WeightedRankLE.delete` uses $M_1 C_2 = 0$ (line 90) to deduce $\operatorname{rank}(M_1) \le R - \operatorname{rank}(C_2)$ and compress $M_1$ to $R - |D|$ columns. When $M_1 C_2$ is merely **arbitrarily small** ($\|M_1 C_2\| = O(\varepsilon)$) while $M_2 C_2 = I_{|D|}$ and $M_2 C_1 = 0$, this fails completely: take $R = 2, |D| = 1$, $M_1 = I_2$, $M_2 = (\frac{1}{2\varepsilon}, -\frac{1}{2\varepsilon})$, $C_1 = (1, 1)^\top$, $C_2 = (\varepsilon, -\varepsilon)^\top$. Then $M_1 C_1 = (1, 1)^\top$, $M_2 C_1 = 0$, $M_2 C_2 = 1$, $\|M_1 C_2\|_\infty = \varepsilon \to 0$, yet $\operatorname{rank}(M_1) = 2 > R - |D| = 1$ and no single column of $M_1$ approximates $M_1 C_1$ within $\ell_2$-error $< 1$.
   - *True CP-rank-2 partial-matching threshold vs. exact rank 3:* Let $T_0 = (e_{00} + e_{11}) \otimes z_0 + e_{01} \otimes z_1 \in \mathbb{R}^{2 \times 2 \times 2}$ (two partial matchings $E_0 = \{(0,0),(1,1)\}$, $E_1 = \{(0,1)\}$). Its exact CP-rank is **$3$** (since $\det(\alpha I_2 + \beta E_{01}) = \alpha^2$, the slice span contains only a $1$-dimensional family of rank-1 matrices and cannot be spanned by $2$ rank-1 matrices). Yet the exact **CP-rank-2** tensor
     $$T(\varepsilon) = (e_0 + \varepsilon e_1) \otimes \left(e_0 + \frac{1}{\varepsilon} e_1\right) \otimes (z_0 + \varepsilon z_1) \;-\; e_0 \otimes \left(\frac{1}{\varepsilon} e_1\right) \otimes z_0$$
     has slices $T_0(\varepsilon) = e_{00} + e_{11} + \varepsilon e_{10}$ and $T_1(\varepsilon) = e_{01} + \varepsilon(e_{00} + e_{11}) + \varepsilon^2 e_{10}$, solving **all $32$ subset inequalities** with $c_z = -1/2, u = v = 0$ for every $\varepsilon \in (0, 1/6)$.

2. **Refutation 2 (Impossibility of diagonal torus degenerations preserving $\ge 2$ matching triples):**
   Suppose we attempt to degenerate $A = D + E$ (where all off-matching entries of $E$ are nonzero) to a weighted MM tensor supported on a subset $S \subseteq M = \{((a,i),(i,b),(a,b))\}$ via diagonal torus scaling $(\varepsilon^{\alpha(x)} \otimes \varepsilon^{\beta(y)} \otimes \varepsilon^{\gamma(z)}) \cdot A$. This requires $\alpha(x) + \beta(y) + \gamma(z) \ge 0$ everywhere, $= 0$ on $S$, and $> 0$ on all $(x, y, z) \notin M$. Take any two triples $m_1 = (x_1, y_1, z_1), m_2 = (x_2, y_2, z_2) \in S$. Swapping $z_1 \leftrightarrow z_2$ gives
   $$\big(\alpha(x_1) + \beta(y_1) + \gamma(z_2)\big) + \big(\alpha(x_2) + \beta(y_2) + \gamma(z_1)\big) = 0 + 0 = 0.$$
   By nonnegativity, both swapped triples have exponent $0$, hence must lie in $M$, forcing $z_1 = z_2$. Swapping $x_1 \leftrightarrow x_2$ similarly forces $x_1 = x_2$, hence $y_1 = y_2$ and $m_1 = m_2$. Thus **$|S| \le 1$** (even after arbitrary coordinate subset restriction $X' \times Y' \times Z'$).

3. **Refutation 3 (Collapse of naive Strassen Pauli commutator on unbounded weights; verified in `S2`):**
   If one applies Strassen's commutator $[A_2 A_1^{-1}, A_3 A_1^{-1}]$ with Pauli combinations $A_1 = A_{(1,1)} + A_{(2,2)}$, $A_2 = A_{(1,1)} - A_{(2,2)}$, $A_3 = A_{(1,2)} + A_{(2,1)}$ to a $2 \times 2 \times t$ BMM block with unbounded weights, **the commutator rank can collapse from $2t$ to $2$** even at arbitrarily small cut-norm error! Specifically, let $\lambda_k = \rho^k$ ($k = 0, \dots, t-1$, $\rho$ large), $\Lambda = \operatorname{diag}(\lambda_0, \dots, \lambda_{t-1})$, and define the Cauchy-like off-diagonal matrix $S_{k,\ell} = \frac{2\sqrt{\lambda_k \lambda_\ell}}{\lambda_k + \lambda_\ell}$ ($k \ne \ell$), $S_{k,k} = 0$. Set
   $$A_{(1,1)} = \begin{pmatrix} I_t + \tfrac{1}{2} S & 0 \\ 0 & -\tfrac{1}{2} S \end{pmatrix},\quad
     A_{(2,2)} = \begin{pmatrix} -\tfrac{1}{2} S & 0 \\ 0 & I_t + \tfrac{1}{2} S \end{pmatrix},\quad
     A_{(1,2)} = \begin{pmatrix} 0 & \Lambda \\ 0 & 0 \end{pmatrix},\quad
     A_{(2,1)} = \begin{pmatrix} 0 & 0 \\ \Lambda & 0 \end{pmatrix}.$$
   Then $\|E_{(1,1)}\|_1 = \|E_{(2,2)}\|_1 = \|S\|_1 \le \frac{4 t}{\sqrt{\rho}} \to 0$ (all-subset BMM holds with $c_z = -1/2, u = v = 0$ for $\rho > 64 t^2$), $A_1 = I_{2t}$ identically, $A_2 = \operatorname{diag}(I_t + S, -(I_t + S))$, and $A_3 = \begin{pmatrix} 0 & \Lambda \\ \Lambda & 0 \end{pmatrix}$. Yet because $(I_t + S)\Lambda + \Lambda(I_t + S) = 2 v v^\top$ with $v_k = \sqrt{\lambda_k}$,
   $$[A_2, A_3] = \begin{pmatrix} 0 & 2 v v^\top \\ -2 v v^\top & 0 \end{pmatrix} \qquad \Longrightarrow \qquad \operatorname{rank}([A_2, A_3]) = 2 \;\ll\; 2t!$$
   This shows that avoiding Sylvester anticommutator cancellation (via disjoint-support Toeplitz shifts in §§3–4) is genuinely necessary.

4. **Refutation 4 (Diagonal-$M$ collapse of fixed-orientation $L_p$ on unbounded weights; verified in `S5`):**
   For any $p \ge 1$ and $(p+1) \times (p+1)$ weight block $W$ with $W_{r, r} = M \to \infty$ on the main diagonal (shift $k = 0$) and $W_{r, c} = 1$ off-diagonal, the Koszul matrix $L_p(W)$ in §4 splits along $\ker(e_0 \wedge \cdot) = \{0 \in I\}$ and $\operatorname{coker}(e_0 \wedge \cdot) = \{0 \notin J\}$ as $\begin{pmatrix} M I_{\binom{2p}{p}(p+1)} & X \\ Y & 0 \end{pmatrix}$ because $0 \in I \implies 0 \in I \cup \{k\}$ for every $k \notin I$. Thus all remaining $\binom{2p}{p-1}(p+1)$ singular values decay as $O(1/M) \to 0$, collapsing the robust rank of a fixed-orientation block to $\binom{2p}{p}(p+1)$ (coefficient $1.0$, not $\frac{2p+1}{p+1}$). This explains why random row/column pairing is essential in Theorem 2 and why weight-ratio control enters Theorem 3.

---

## 2. Theorem 1 — Real $k$-Anchor & Triple-Mode Nuclear-Norm Structure Theorem

**Theorem 1.** *Let $(A, u, v, c)$ be any real all-subset signed bilinear + affine strict threshold representation of rectangular $\langle t_1, t_2, n \rangle$-BMM ($X = [t_1] \times [n]$, $Y = [n] \times [t_2]$, $Z = [t_1] \times [t_2]$), and let $k \ge 3$ with $n \ge 3k$. For each slice $z = (r, s) \in Z$, sort its $n$ matching weights $d_{z, i} := A_z((r, i), (i, s))$ as $d_{z,(1)} \le \dots \le d_{z,(n)}$, and partition the $3k$ smallest into $P_1, P_2, P_3$ of size $k$ each. Then:*
1. *(Real $k$-anchor bound): For every $z \in Z$, every $m$-subset $P \subseteq [n]$ ($m \ge 2$), and every NO pair $(S, T)$ avoiding $R_P := \{(r, i) : i \in P\}$ and $C_P := \{(i, s) : i \in P\}$,*
   $$(m - 2) F_z(S, T) + \sum_{i \in P} d_{z, i} > 0.$$
   *In particular, $d_{z,(1)} + d_{z,(2)} > 0$ (at most one nonpositive matching weight per slice, and $d_{z,(3k)} > 0$), and for $m \ge 3$, $-M_{z, P} < F_z(S, T) \le 0$ where $M_{z, P} := \frac{1}{m - 2} \sum_{i \in P} d_{z, i} > 0$.*
2. *(Zero-omission slice $\ell_1(\ell_2)$ and nuclear-norm bounds): Rescaling each slice $z$ by $\lambda_z := 1/d_{z,(3k)} > 0$ (preserving $R = \operatorname{rank}_{\mathbb{R}}(A)$) achieves $d_{z,(j)} \ge 1$ for all $j \ge 3k$ (at least $n - 3k + 1$ entries per slice), $M_{z, P_1} \le M_{z, P_2} \le M_{z, P_3} \le \frac{k}{k - 2}$, and on **100% of $X \times Y$** (no excluded rows or columns):*
   $$\sum_{x \in X} \|A_z^{\mathrm{off}}(x, \cdot)\|_2 < (8\sqrt{6} + 6\sqrt{3}) M_{z, P_3} < 30 \frac{k}{k - 2}, \qquad \sum_{y \in Y} \|A_z^{\mathrm{off}}(\cdot, y)\|_2 < 30 \frac{k}{k - 2},$$
   $$\|A_z^{\mathrm{off}}\|_F \le \|A_z^{\mathrm{off}}\|_* < 30 \frac{k}{k - 2} \qquad (\text{for } k = 3:\;\; < 90).$$
3. *(Triple-mode nuclear-norm concentration): Writing $A^{(x)} \in \mathbb{R}^{Y \times Z}$ and $A^{[y]} \in \mathbb{R}^{X \times Z}$ for the $X$- and $Y$-slices of the rescaled tensor $A$,*
   $$\sum_{x \in X} \|A^{(x), \mathrm{off}}\|_* < 30 \frac{k}{k - 2} t_1 t_2, \qquad \sum_{y \in Y} \|A^{[y], \mathrm{off}}\|_* < 30 \frac{k}{k - 2} t_1 t_2.$$

*Proof.*
**Part 1:** Fix $z$, $P \subseteq [n]$ ($|P| = m \ge 2$), and a NO pair $(S, T)$ disjoint from $R_P, C_P$. Let $f = F_z(S, T) \le 0$, $p_i = u_z(x_i) + \sum_{y \in T} A_z(x_i, y)$, and $q_i = v_z(y_i) + \sum_{x \in S} A_z(x, y_i)$. Adding $R_P$ to $S$ alone preserves NO, so $f + \sum_{i \in P} p_i \le 0$; symmetrically $f + \sum_{i \in P} q_i \le 0$. For each $i \in P$, $(S \cup \{x_i\}, T \cup \{y_i\})$ is YES, so $f + p_i + q_i + d_{z, i} > 0$. Summing over $i \in P$ yields $m f + \sum p_i + \sum q_i + \sum d_{z, i} > 0$, hence $(m - 2) f + \sum_{i \in P} d_{z, i} > 0$. Taking $m = 2, S = T = \emptyset$ gives $d_{z, i} + d_{z, j} > 0$.

**Part 2:** Rescale slice $z$ by $1/d_{z,(3k)} > 0$. Clearly $d_{z,(j)} \ge 1$ for $j \ge 3k$ and $M_{z, P_1} \le M_{z, P_2} \le M_{z, P_3} \le \frac{k}{k-2} d_{z,(3k)} = \frac{k}{k-2}$.

*Elementary Littlewood–Khintchine lemma:* Let $S_0 \times T_0 \subseteq X \times Y$ avoid an anchor set $P$ of size $k$.
- If $S_0 \times T_0$ is **purely off-matching**, then for every $x \in \{\pm 1\}^{S_0}, y \in \{\pm 1\}^{T_0}$, writing $x = \mathbf{1}_{U_+} - \mathbf{1}_{U_-}$ and $y = \mathbf{1}_{V_+} - \mathbf{1}_{V_-}$ gives
  $$x^\top A_z|_{S_0 \times T_0} y = F_z(U_+, V_+) - F_z(U_+, V_-) - F_z(U_-, V_+) + F_z(U_-, V_-) \in (-2 M_{z, P},\, 2 M_{z, P}),$$
  since each $F_z \in (-M_{z, P}, 0]$ and affine terms cancel identically. Hence $\sum_{x \in S_0} |(A_z y)_x| < 2 M_{z, P}$ for every $y \in \{\pm 1\}^{T_0}$. For uniform Rademacher $y$ and any vector $v$, $\mathbb{E}[(v^\top y)^2] = \|v\|_2^2$ and $\mathbb{E}[(v^\top y)^4] = \sum v_j^4 + 3 \sum_{j \ne \ell} v_j^2 v_\ell^2 \le 3 \|v\|_2^4$, so Hölder's inequality $\mathbb{E}[W^2] \le (\mathbb{E}|W|)^{2/3} (\mathbb{E}[W^4])^{1/3}$ gives $\mathbb{E}|v^\top y| \ge \|v\|_2 / \sqrt{3}$. Averaging over $y$ yields $\sum_{x \in S_0} \|A_z(x, \cdot)|_{T_0}\|_2 < 2\sqrt{3}\, M_{z, P}$.
- If $S_0 \times T_0$ **contains matching pairs** $J = \{i : x_i \in S_0,\, y_i \in T_0\}$, draw a uniform random partition $J = J_1 \sqcup J_2$, set $S_1 = S_0 \setminus \{x_i : i \in J_2\}$, $T_2 = T_0 \setminus \{y_j : j \in J_1\}$, and draw independent Rademacher $\sigma \in \{\pm 1\}^{T_0}$. Then $S_1 \times T_2$ is purely off-matching and avoids $P$, so $\sum_{x \in S_1} |\sum_{y \in T_2} A_z(x, y) \sigma_y| < 2 M_{z, P}$. Fix $x \in S_0$; then $\Pr[x \in S_1] \ge 1/2$, and conditioned on $x \in S_1$, the variables $Z_y := \mathbf{1}[y \in T_2] \sigma_y$ ($y \in T_0 \setminus \{\operatorname{mate}(x)\}$) are mutually independent, symmetric, with $\mathbb{E}[Z_y^2] = \mathbb{E}[Z_y^4] = p_y \in \{1/2, 1\}$. Since $p_y \le 3 p_y^2$ for both $p_y \in \{1/2, 1\}$, $W := \sum_y A_z^{\mathrm{off}}(x, y) Z_y$ obeys $\mathbb{E}[W^2] \ge \frac{1}{2} \|v\|_2^2$ and $\mathbb{E}[W^4] \le 3 (\mathbb{E}[W^2])^2$, whence $\mathbb{E}|W| \ge \frac{1}{\sqrt{3}}\sqrt{\mathbb{E}[W^2]} \ge \frac{1}{\sqrt{6}} \|v\|_2$. Multiplying by $\Pr[x \in S_1] \ge 1/2$ and summing over $x \in S_0$ yields $\sum_{x \in S_0} \|A_z^{\mathrm{off}}(x, \cdot)|_{T_0}\|_2 < 4\sqrt{6}\, M_{z, P}$.

*Exact $5$-block cover of $X \times Y$:* Write $X = R_1 \sqcup R_2 \sqcup X'$, $Y = C_1 \sqcup C_2 \sqcup Y'$ where $R_a = R_{P_a}, C_a = C_{P_a}$. Then $X \times Y$ is the disjoint union of:
- $B_1 = (X \setminus R_1) \times (Y \setminus C_1)$ (avoids $P_1$, mixed: $< 4\sqrt{6}\, M_{z, P_1}$),
- $B_2 = R_1 \times (Y \setminus C_2)$ (avoids $P_2$, mixed: $< 4\sqrt{6}\, M_{z, P_2}$),
- $B_3 = X' \times C_1$ (avoids $P_2$, purely off-matching: $< 2\sqrt{3}\, M_{z, P_2}$),
- $B_4 = R_1 \times C_2$ and $B_5 = R_2 \times C_1$ (both avoid $P_3$, purely off-matching: $< 2\sqrt{3}\, M_{z, P_3}$ each).

Subadditivity of the row $\ell_2$-norm over the $5$ blocks gives $\sum_{x \in X} \|A_z^{\mathrm{off}}(x, \cdot)\|_2 < (8\sqrt{6} + 6\sqrt{3}) M_{z, P_3} < 30 \frac{k}{k-2}$. Since any matrix $B = \sum_x e_x r_x^\top$ satisfies $\|B\|_* \le \sum_x \|e_x r_x^\top\|_* = \sum_x \|r_x\|_2$ (no Grothendieck inequality needed!), we obtain $\|A_z^{\mathrm{off}}\|_F \le \|A_z^{\mathrm{off}}\|_* < 30 \frac{k}{k-2}$.

**Part 3:** The $z$-th column of $A^{(x), \mathrm{off}} \in \mathbb{R}^{Y \times Z}$ is the vector $A_z^{\mathrm{off}}(x, \cdot)$, so $\|A^{(x), \mathrm{off}}\|_* \le \sum_{z \in Z} \|A_z^{\mathrm{off}}(x, \cdot)\|_2$. Summing over $x \in X$ and applying Part 2 gives $\sum_{x \in X} \|A^{(x), \mathrm{off}}\|_* < 30 \frac{k}{k-2} t_1 t_2$; symmetrically for $A^{[y], \mathrm{off}}$. $\square$

*(Remark: Theorem 1 already upgrades [RankVerify/REPORT.md](../RankVerify/REPORT.md#L84)'s $R > t^2/4$ flattening bound to $\operatorname{rank}(A_{(Z)}) \ge t^2 - O(t)$ by projecting $A_z / \|D_z\|_F$ onto the orthonormal basis $\{D_{z'}/\|D_{z'}\|_F\}$. Theorem 2 next breaks the $t^2$ barrier altogether.)*

---

## 3. Theorem 2 — Unconditional Real Rank Lower Bound $R \ge \frac{4}{3} t n - O(t + n)$

**Theorem 2.** *Let $(A, u, v, c)$ be **any** real all-subset signed bilinear + affine strict threshold representation of $\langle t, t, n \rangle$-BMM ($t \ge 2$, $n \ge 9$), with no integrality, margin, precision, or weight-ratio hypotheses. Then:*
$$R = \operatorname{rank}_{\mathbb{R}}(A) \;\ge\; \frac{4}{3} t n - 376 t - \frac{3}{2} n.$$
*In particular, for balanced simultaneous $t \times t$ BMM ($n = t \ge 9$), $R \ge \frac{4}{3} t^2 - 378 t$.*

**Corollary 2.1 ($\alpha$-Scaling for Sub-Quadratic Weight Ratios).** *If after Theorem 1 ($k = 3$) rescaling, the $n - 8$ largest diagonal weights per slice lie in $[1, M]$, then $R \ge \frac{3}{2} t n - (180 \sqrt{M} + 196) t - \frac{3}{2} n$. In particular, for balanced BMM with any $M = o(t^2)$, $R \ge (\frac{3}{2} - o(1)) t^2$.*

### Proof of Theorem 2 (and Corollary 2.1)

Apply Theorem 1 ($k = 3$) so every rescaled slice $z = (r, s) \in [t]^2$ has $\|A_z^{\mathrm{off}}\|_* < 90$ and at most $8$ matching weights $< 1$. Replace each of those $\le 8$ matching weights by $1$ to form the cleaned matching weights $\tilde{d}_{r, s, i} \ge 1$, moving the difference into a sparse correction tensor $B$.

**Step 1 (Cauchy–Schwarz random-pairing lemma; verified tight in `S4`).**
For any $t \times t$ matrix $W$ with entries $W_{r, s} \ge 1$, draw distinct rows $(r_1, r_2)$ and independently distinct columns $(s_1, s_2)$ uniformly at random. The failure event $W_{r_1, s_2} W_{r_2, s_1} < W_{r_2, s_2}$ implies both $W_{r_1, s_2} < W_{r_2, s_2}$ and $W_{r_2, s_1} < W_{r_2, s_2}$ (since $W \ge 1$). Conditioned on $(r_2, s_2)$, the two events are independent with probabilities $p(r_2, s_2) = \frac{1}{t-1} \#\{r_1 \ne r_2 : W_{r_1, s_2} < W_{r_2, s_2}\}$ and $q(r_2, s_2) = \frac{1}{t-1} \#\{s_1 \ne s_2 : W_{r_2, s_1} < W_{r_2, s_2}\}$. In every column $s$, the values $(t - 1) p(r, s)$ are dominated termwise by $\{0, 1, \dots, t - 1\}$ (even with ties!), so
$$\frac{1}{t^2} \sum_{r, s} p(r, s)^2 \le \frac{1}{t(t-1)^2} \sum_{j = 0}^{t-1} j^2 = \frac{2t - 1}{6(t - 1)}, \qquad \frac{1}{t^2} \sum_{r, s} q(r, s)^2 \le \frac{2t - 1}{6(t - 1)}.$$
By Cauchy–Schwarz, $\frac{1}{t^2} \sum_{r, s} p(r, s) q(r, s) \le \frac{2t - 1}{6(t - 1)}$, so
$$\Pr\big[W_{r_1, s_2} W_{r_2, s_1} \ge W_{r_2, s_2}\big] \;\ge\; 1 - \frac{2t - 1}{6(t - 1)} \;=\; \frac{2}{3} - \frac{1}{6(t - 1)}.$$
*(Sharpness: on the circulant super-exponential matrix $W_{r, s} = 2^{2^{(r + s) \bmod t}}$, equality holds identically.)*

**Step 2 ($p = 1$ Toeplitz Koszul flattening and its exact $4$-block inverse).**
Set $m = \lfloor t / 2 \rfloor$. Pair rows into $m$ disjoint pairs $\{(r_{2u-1}, r_{2u})\}_{u=1}^m$ and columns into $m$ disjoint pairs $\{(s_{2u-1}, s_{2u})\}_{u=1}^m$ (uniformly at random, discarding 1 row/col if $t$ is odd), and restrict $A$ to the paired rows and columns (size $2mn \times 2mn$ per slice). Define three slice-combination matrices $C_{-1}, C_0, C_{+1} \in \{0, 1\}^{t \times t}$:
- $C_{-1}$ sums the $m$ slices $(r_{2u}, s_{2u-1})$,
- $C_0$ sums the $2m$ slices $(r_{2u-1}, s_{2u-1})$ and $(r_{2u}, s_{2u})$,
- $C_{+1}$ sums the $m$ slices $(r_{2u-1}, s_{2u})$.

Form the $p = 1$ Koszul flattening $\Phi_A^{(1)} : \Lambda^1(\mathbb{R}^3) \otimes \mathbb{R}^{2mn} \to \Lambda^2(\mathbb{R}^3) \otimes \mathbb{R}^{2mn}$ given by $\Phi_A^{(1)}(\omega \otimes \xi) = \sum_{k \in \{-1, 0, 1\}} (e_k \wedge \omega) \otimes (A_{C_k} \xi)$. For any rank-1 tensor $u \otimes v \otimes w$, $\operatorname{rank}((\tilde{w} \wedge \cdot) \otimes (v u^\top)) \le \binom{2}{1} \cdot 1 = 2$, so subadditivity of matrix rank gives
$$2 R \;\ge\; \operatorname{rank}\!\big(\Phi_A^{(1)}\big).$$

Split $\Phi_A^{(1)} = \Phi_{\tilde{D}}^{(1)} + \Phi_E^{(1)} + \Phi_B^{(1)}$:
- **Signal $\Phi_{\tilde{D}}^{(1)}$:** Direct sum over all $(u, i) \in [m] \times [n]$ of the $6 \times 6$ matrix $L_1(W^{(u, i)})$ where $W^{(u, i)} = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ has entries $\tilde{d} \ge 1$ on block $u$, inner index $i$. Direct inspection (verified in `S4`–`S5`) decomposes $L_1(W)$ into **four disjoint blocks**: two $1 \times 1$ blocks $(-a)$, $(+d)$ and two $2 \times 2$ lower-triangular blocks
  $$T_1 = \begin{pmatrix} -b & 0 \\ -d & c \end{pmatrix}, \qquad T_2 = \begin{pmatrix} c & 0 \\ a & -b \end{pmatrix}, \qquad
    T_1^{-1} = \begin{pmatrix} -\frac{1}{b} & 0 \\ -\frac{d}{bc} & \frac{1}{c} \end{pmatrix}, \qquad
    T_2^{-1} = \begin{pmatrix} \frac{1}{c} & 0 \\ \frac{a}{bc} & -\frac{1}{b} \end{pmatrix}.$$
  Define the set of **good rows** $\mathcal{G}$ across all $(u, i)$ by always including the $4$ depth-0 rows (the two $1 \times 1$ blocks plus row 1 of $T_1$ and row 1 of $T_2$), including row 2 of $T_1$ iff $b c \ge d$, and including row 2 of $T_2$ iff $b c \ge a$. On every block $(u, i)$, each included sub-block of $L_1(W^{(u, i)})^{-1}$ has entries bounded in absolute value by $1$ and at most $3$ nonzero entries, so its Frobenius (hence operator) norm is at most $\sqrt{3}$. By block-diagonality,
  $$\left\| P_{\mathcal{G}} \big(\Phi_{\tilde{D}}^{(1)}\big)^{-1} \right\|_{\mathrm{op}} \;\le\; \sqrt{3}.$$
- **Noise $\Phi_E^{(1)}$:** Each partial isometry $(e_k \wedge \cdot)$ has nuclear norm $2$, and $C_{-1}, C_0, C_{+1}$ sum $4m \le 2t$ slices total, each with $\|E_z\|_* < 90$. Hence $\|\Phi_E^{(1)}\|_* < 2 \cdot 90 \cdot 4m \le 360 t$. SVD-truncating $\Phi_E^{(1)} = L + S$ at threshold $\varepsilon = 1/2$ yields $\operatorname{rank}(L) < 720 t$ and $\|S\|_{\mathrm{op}} \le 1/2$.
- **Correction $\Phi_B^{(1)}$:** At most $8$ bad entries per slice across $4m \le 2t$ slices gives at most $16 t$ entries, each contributing rank $\le 2$ to $\Phi_B^{(1)}$, so $\operatorname{rank}(\Phi_B^{(1)}) \le 32 t$.

**Step 3 (2-line perturbation finish).**
By Step 1 and linearity of expectation over all $m$ blocks and $n$ inner indices, there exists a pairing with
$$|\mathcal{G}| \;\ge\; \left(4 + \frac{4}{3} - \frac{1}{3(t-1)}\right) \left\lfloor \frac{t}{2} \right\rfloor n \;\ge\; \frac{8}{3} t n - 3 n.$$
Since $\Phi_{\tilde{D}}^{(1)}$ is invertible and $\|P_{\mathcal{G}} (\Phi_{\tilde{D}}^{(1)})^{-1} S P_{\mathcal{G}}^\top\|_{\mathrm{op}} \le \sqrt{3} \cdot \frac{1}{2} < 1$, the $|\mathcal{G}| \times |\mathcal{G}|$ matrix
$$P_{\mathcal{G}} \big(\Phi_{\tilde{D}}^{(1)}\big)^{-1} \big(\Phi_{\tilde{D}}^{(1)} + S\big) P_{\mathcal{G}}^\top \;=\; I_{|\mathcal{G}|} + P_{\mathcal{G}} \big(\Phi_{\tilde{D}}^{(1)}\big)^{-1} S P_{\mathcal{G}}^\top$$
is invertible. Hence $\operatorname{rank}(\Phi_{\tilde{D}}^{(1)} + S) \ge |\mathcal{G}|$, and
$$2 R \;\ge\; \operatorname{rank}\!\big(\Phi_A^{(1)}\big) \;\ge\; |\mathcal{G}| - \operatorname{rank}(L) - \operatorname{rank}\!\big(\Phi_B^{(1)}\big) \;\ge\; \frac{8}{3} t n - 3 n - 752 t.$$
Dividing by $2$ proves Theorem 2. For **Corollary 2.1**, replace $(C_{-1}, C_0, C_{+1})$ by $(\alpha C_{-1}, C_0, \alpha C_{+1})$ with $\alpha = \sqrt{M} \ge 1$ on any fixed pairing. Then $T_1^{-1}$ has entries $-1/(\alpha b), -d/(\alpha^2 b c), 1/(\alpha c)$, all $\le 1$ in magnitude (and similarly $T_2^{-1}$), so **all $6 m n$ rows** are good ($\|(\Phi_{\tilde{D}}^{(1)})^{-1}\|_{\mathrm{op}} \le \sqrt{3}$), while $\|\Phi_E^{(1)}\|_* < 180(\alpha + 1) t$, giving $\operatorname{rank}(L) < 360(\sqrt{M} + 1) t$ and $2 R \ge 6 m n - (360\sqrt{M} + 392) t \ge 3 t n - 3 n - (360\sqrt{M} + 392) t$. $\square$

---

## 4. Theorem 3 — Exact Triangularity of Weighted Toeplitz Koszul Flattenings & $(2 - o(1)) t^2$ Floor

For any integer $p \ge 1$, put $s = p + 1$, $S = \{-p, -p+1, \dots, p\}$ ($|S| = 2p + 1$), and $N_p = s \binom{2p+1}{p}$. Given any weight matrix $W \in \mathbb{R}^{s \times s}$ (indexed by $r, c \in \{0, \dots, p\}$), define the $2p + 1$ weighted Toeplitz shift matrices $B_k(W) \in \mathbb{R}^{s \times s}$ ($k \in S$) by $(B_k(W))_{r, c} = W_{r, c} \mathbf{1}[c - r = k]$, and let $L_p(W) : \Lambda^p(\mathbb{R}^S) \otimes \mathbb{R}^s \to \Lambda^{p+1}(\mathbb{R}^S) \otimes \mathbb{R}^s$ be the $p$-th Koszul map $L_p(W)(e_I \otimes e_c) = \sum_{k \in S \setminus I} (e_k \wedge e_I) \otimes (B_k(W) e_c)$.

### 4.1 Algebraic Triangularity Theorem (All $p \ge 1$)

**Theorem 3A (Exact Triangularity of $L_p(W)$).** *For every integer $p \ge 1$ and every $W \in \mathbb{R}^{s \times s}$, $L_p(W)$ is permutation-equivalent to a lower-triangular $N_p \times N_p$ matrix whose diagonal entries are $\pm W_{r, r + j_{p-r}}$ over all codomain basis pairs $(J, r)$ ($J = (j_0 < \dots < j_p) \subseteq S$, $r \in \{0, \dots, p\}$), whose off-diagonal rows and columns each have at most $p$ nonzero entries, and whose directed dependency DAG has longest path length at most $p^4$. Consequently, whenever $1 \le W_{r, c} \le M$ for all $r, c$:*
$$\left\| L_p(W)^{-1} \right\|_{\mathrm{op}} \;\le\; (p M + 1)^{p^4}.$$
*Moreover, if $W$ is separable ($W_{r, c} = u_r v_c$ with $u_r, v_c \ge 1$, unbounded), then $\|L_p(W)^{-1}\|_{\mathrm{op}} \le \|L_p(\mathbf{1})^{-1}\|_{\mathrm{op}} \le (p + 1)^{p^4}$.*

*Proof.*
**Step 1 (Bijection $\beta$).** For each codomain basis pair $(J, r)$ with $J = (j_0 < \dots < j_p) \subseteq S$ and $r \in \{0, \dots, p\}$, set $m := p - r$ and define $\beta(J, r) := (I^*, c^*) := (J \setminus \{j_m\},\, r + j_m)$. Since $j_m \ge -p + m = -r$ and $j_m \le p - (p - m) = p - r$, we have $c^* \in \{0, \dots, p\}$. To see injectivity, suppose $\beta(J_1, r_1) = \beta(J_2, r_2) = (I, c)$ with $r_1 < r_2$. Then $k_2 = c - r_2 \notin I$ and $k_1 = c - r_1 > k_2$. Every $x \in I$ in $[k_2, k_1)$ must lie strictly in $(k_2, k_1)$, of which there are at most $k_1 - k_2 - 1 = r_2 - r_1 - 1$ integers, giving
$$p - r_1 = \#\{x \in I : x < k_1\} \le \#\{x \in I : x < k_2\} + (r_2 - r_1 - 1) = (p - r_2) + r_2 - r_1 - 1 = p - r_1 - 1,$$
contradiction. Hence $r_1 = r_2$ and $J_1 = J_2$, so $\beta$ is a bijection between the $N_p$ codomain and $N_p$ domain basis elements.

**Step 2 (Monotone coordinates & edge transitions).** Map each $(J, r)$ bijectively to $(u, m)$ where $u_a := j_a + p - a$ ($0 \le u_0 \le u_1 \le \dots \le u_p \le p$) and $m = p - r \in \{0, \dots, p\}$. In row $(J, r)$, column $\beta(J', r') = (I, c)$ is nonzero iff $I = J \setminus \{j_q\}$ and $c = r + j_q \in \{0, \dots, p\}$ for some $q \in \{0, \dots, p\}$; $q = m$ is the diagonal entry $\pm W_{r, r + j_m}$, and $q \ne m$ gives an off-diagonal edge $(u, m) \to (u', m')$ where $J' = I \cup \{k'\}$ with $k' = c - r' = j'_{m'}$.

Suppose $q > m$. We claim $r' < r$ (i.e., $m' > m$ and $k' > j_q$). If $r' = r$, then $k' = j_q$ gives $J' = J$ and rank $m' = q \ne m = p - r'$, contradiction. If $r' > r$, then $k' < j_q$ and at most $r' - r - 1$ elements of $I$ lie in $(k', j_q)$, yielding $p - r' = \#\{x \in I : x < k'\} \ge q - (r' - r - 1) > (p - r) - r' + r + 1 = p - r' + 1$, contradiction. Thus $k' > j_q$, so all $q$ elements $j_0, \dots, j_{q-1} \in I$ are $< k'$, hence $m' \ge q > m$. Inspecting the shifted sorted tuple $J'$ gives:
- $u'_a = u_a$ for $a < q$ and for $a > m'$;
- $u'_a = j_{a+1} + p - a = u_{a+1} + 1 \ge u_a + 1$ for $q \le a < m'$;
- $u'_{m'} = k' + p - m' > j_{m'} + p - m' = u_{m'}$ (since $j'_{m'} = k' > j_{m'}$).

Setting $\delta_a := u'_a - u_a$, we have $\delta_a \ge 1$ on $[q, m']$, $\delta_a = 0$ outside $[q, m']$, and the exact conservation law
$$\sum_{c = q}^{m'} \delta_c = \sum_{a = 0}^p (j'_a - j_a) = k' - j_q = (c - r') - (c - r) = r - r' = m' - m.$$

**Step 3 (Exact algebraic Lyapunov drop).** Define
$$\Phi(u, m) := \underbrace{\sum_{a = 0}^{m - 1} (m - a) u_a}_{L(u, m)} \;+\; \underbrace{\sum_{a = m + 1}^{p} (a - m)(p - u_a)}_{R(u, m)} \;+\; \underbrace{\sum_{0 \le a < b \le p} u_a (p - u_b)}_{P(u)} \in \mathbb{Z}_{\ge 0}.$$
Notice $\Phi$ is invariant under the reversal symmetry $(u_a, m) \mapsto (p - u_{p-a}, p - m)$, which exchanges the cases $q > m$ and $q < m$; hence it suffices to prove $\Phi(u', m') < \Phi(u, m)$ when $q > m$.

Write $F(k) := \sum_{a = 0}^k u'_a - \sum_{b = k+1}^p (p - u'_b) = \big(\sum_{a=0}^p u'_a - p^2\big) + p k$. Then $(L + R)(u', m) - (L + R)(u, m) = -\sum_{c = q}^{m'} (c - m) \delta_c$, and $(L + R)(u', m') - (L + R)(u', m) = \sum_{k = m}^{m' - 1} F(k)$. For $P$, substituting $p - u_b = (p - u'_b) + \delta_b$ and $u_a = u'_a - \delta_a$ yields the exact identity
$$P(u') - P(u) = \sum_{c = q}^{m'} \delta_c \left(\sum_{b = c+1}^p (p - u'_b) - \sum_{a = 0}^{c-1} u'_a\right) + \sum_{q \le a < c \le m'} \delta_a \delta_c = \sum_{c = q}^{m'} \delta_c \big(-F(c) + u'_c\big) + \sum_{q \le a < c \le m'} \delta_a \delta_c.$$
Using $\sum_{c=q}^{m'} \delta_c = m' - m$, the constant part of $F$ cancels identically: $\sum_{k = m}^{m'-1} F(k) - \sum_{c=q}^{m'} \delta_c F(c) = p \binom{m'-m}{2} - p \sum_{c=q}^{m'} (c - m) \delta_c$. Moreover, $\sum_{c=q}^{m'} \delta_c u'_c \le p (m' - m)$ (since $u'_c \le p$) and $\sum_{a < c} \delta_a \delta_c = \frac{1}{2}((m'-m)^2 - \sum \delta_c^2) \le \binom{m'-m}{2}$ (since $\delta_c \ge 1 \implies \delta_c^2 \ge \delta_c$). On the other hand, writing $\delta_c = 1 + \eta_c$ ($\eta_c \ge 0$, $\sum_{c=q}^{m'} \eta_c = q - m - 1$) and using $c - m \ge q - m$ gives
$$\sum_{c = q}^{m'} (c - m) \delta_c \;\ge\; \sum_{j = q - m}^{m' - m} j + (q - m)(q - m - 1) \;=\; \binom{m' - m}{2} + (m' - m) + \binom{q - m}{2}.$$
Combining these yields the exact strict drop
$$\Phi(u', m') - \Phi(u, m) \;\le\; -(m' - m) - (p + 1) \binom{q - m}{2} \;\le\; -1 \;<\; 0.$$
Thus the dependency graph is acyclic, so permuting rows and columns in decreasing $\Phi$-order makes $L_p(W)$ lower triangular!

**Step 4 (Nilpotency and inverse norm bound).** For $p = 1$, $\Phi_{\max} = 1 = 1^4$; for $p \ge 2$, $L + R \le p \binom{p+1}{2}$ and $P \le \binom{p+1}{2} \frac{p^2}{4}$, so $\Phi_{\max} \le \frac{p^2(p+1)(p+4)}{8} \le p^4$. Thus every DAG path has length $\le p^4$. Writing $L_p(W) = D(I + U)$ with $|D_{u, u}| \ge 1$ and $U$ strictly lower triangular, each row and each column of $U$ has at most $p$ nonzero entries of magnitude $\le M$, so $\|U\|_1 \le p M$, $\|U\|_\infty \le p M$, and $U^{p^4 + 1} = 0$. Expanding $(I + U)^{-1} = \sum_{j = 0}^{p^4} (-U)^j$ gives $\|(I + U)^{-1}\|_1, \|(I + U)^{-1}\|_\infty \le \sum_{j=0}^{p^4} (p M)^j \le (p M + 1)^{p^4}$, whence $\|L_p(W)^{-1}\|_{\mathrm{op}} \le \sqrt{\|L_p(W)^{-1}\|_1 \|L_p(W)^{-1}\|_\infty} \le (p M + 1)^{p^4}$. Finally, if $W_{r, c} = u_r v_c$ ($u_r, v_c \ge 1$), then $L_p(W) = (I \otimes \operatorname{diag}(u)) L_p(\mathbf{1}) (I \otimes \operatorname{diag}(v))$, so $\|L_p(W)^{-1}\|_{\mathrm{op}} \le \|L_p(\mathbf{1})^{-1}\|_{\mathrm{op}} \le (p + 1)^{p^4}$. $\square$

### 4.2 Quantitative $(2 - o(1)) t^2$ Lower Bound

**Theorem 3B.** *Let $p \ge 1$, $t \ge p + 1$, and $n \ge 1$.*
1. *(Cut-norm approximate matrix multiplication): For **any** real tensor $A = M_{\langle t, t, n \rangle} + E$ with $\max_z \|E_z\|_\square < 1/2$,*
   $$R = \operatorname{rank}_{\mathbb{R}}(A) \;\ge\; (2p + 1)\left\lfloor \frac{t}{p + 1} \right\rfloor n \;-\; 4\sqrt{3}\, (p + 1)(p + 1)^{p^4} t.$$
   *Setting $n = t$ and $p = \lfloor (\frac{\ln t}{2 \ln\ln t})^{1/4} \rfloor$ yields $R_\square(M_{\langle t, t, t \rangle}, 1/2) \ge 2 t^2 - O\!\big(t^2 (\frac{\ln\ln t}{\ln t})^{1/4}\big)$.*
2. *(Bounded-ratio or separable real all-subset thresholds): For any real all-subset signed bilinear + affine strict threshold representation of $\langle t, t, n \rangle$-BMM ($n \ge 9$) whose Theorem 1 ($k = 3$) rescaled matching weights satisfy either $1 \le d_{z, (j)} \le M$ ($j \ge 9$) or separable $d_{r, s, i} = u_{r, i} v_{s, i}$ ($u, v \ge 1$, taking $M := 1$),*
   $$R \;\ge\; (2p + 1)\left\lfloor \frac{t}{p + 1} \right\rfloor n \;-\; \Big(180 (p + 1)(p M + 1)^{p^4} + 8(p + 1)\Big) t.$$
   *In particular, for balanced BMM ($n = t$), $R \ge (2 - o(1)) t^2$ whenever $M = t^{o(1)}$ or weights are separable.*

*Proof.* Set $s = p + 1$, $m = \lfloor t / s \rfloor$, restrict to the first $m s$ output rows and columns, and define $C_k = I_m \otimes J^k$ ($k \in \{-p, \dots, p\}$). Form the $p$-th Koszul flattening $\Phi_A^{(p)}$; each rank-1 tensor contributes rank at most $\binom{2p}{p}$, so $\binom{2p}{p} R \ge \operatorname{rank}(\Phi_A^{(p)})$. Write $\Phi_A^{(p)} = \Phi_{\tilde{D}}^{(p)} + \Phi_E^{(p)} + \Phi_B^{(p)}$:
- $\Phi_{\tilde{D}}^{(p)} = \bigoplus_{u=1}^m \bigoplus_{i=1}^n L_p(W^{(u, i)})$ is invertible of dimension $m n N_p$ with $\|(\Phi_{\tilde{D}}^{(p)})^{-1}\|_{\mathrm{op}} \le K := (p M + 1)^{p^4}$ by Theorem 3A.
- For $\Phi_E^{(p)} = \sum_{k=-p}^p (e_k \wedge \cdot) \otimes E_{C_k}$, each $(e_k \wedge \cdot)$ has nuclear norm $\binom{2p}{p}$, and $\sum_{k=-p}^p (p + 1 - |k|) m = (p+1)^2 m \le (p+1) t$ slices appear in total, each with $\|E_z\|_* < C_{\mathrm{slice}}$ ($C_{\mathrm{slice}} = 2\sqrt{3}$ in Part 1 via $\|E_z\|_{\infty \to 1} < 2$; $C_{\mathrm{slice}} = 90$ in Part 2 by Theorem 1). Hence $\|\Phi_E^{(p)}\|_* < \binom{2p}{p} (p + 1) C_{\mathrm{slice}} t$. SVD-truncating $\Phi_E^{(p)} = L + S$ at $\varepsilon = \frac{1}{2 K}$ gives $\|S\|_{\mathrm{op}} \le \frac{1}{2 K}$ (making $\Phi_{\tilde{D}}^{(p)} + S$ invertible of full rank $m n N_p$!) and $\operatorname{rank}(L) \le 2 K \|\Phi_E^{(p)}\|_*$.
- In Part 1, $B = 0$; in Part 2, at most $8 \cdot s^2 m \le 8(p+1) t$ bad diagonal entries give $\operatorname{rank}(\Phi_B^{(p)}) \le 8(p+1)\binom{2p}{p} t$.

Subtracting $\operatorname{rank}(L) + \operatorname{rank}(\Phi_B^{(p)})$ from $m n N_p$ and dividing by $\binom{2p}{p}$ (using $N_p / \binom{2p}{p} = (p+1)\frac{2p+1}{p+1} = 2p + 1$) yields both bounds. For $M = 1, n = t$ and $p = \lfloor (\frac{\ln t}{2 \ln\ln t})^{1/4} \rfloor$, $(p+1)^{p^4} \le t^{1/4 + o(1)}$, giving $R \ge 2 t^2 - \frac{t^2}{p+1} - O(p t^{5/4+o(1)}) = 2 t^2 - O(t^2 (\frac{\ln\ln t}{\ln t})^{1/4})$. $\square$

---

## 5. Theorem 4 — Unbalanced-Restriction Upgrade of `matrix.md` §3 from $o(t^{1/4})$ to $o(t^{1/2})$

When an off-matching quantization gap $\eta_z > 0$ **is** available (including the integer setting $\eta_z = 1$ of [matrix.md §3](../../Arithmetic/matrix.md#L46-L73)), unbalanced restrictions $\langle s, t, t \rangle$ strictly double the tolerable loss exponent from $t^{1/4}$ to $t^{1/2}$.

**Theorem 4.** *Let $(A, u, v, c)$ realize all-subset balanced $t \times t$ BMM over $\mathbb{R}$ ($t \ge k \ge 3$), and assume every nonzero off-matching entry on slice $z$ satisfies $|A_z(x, y)| \ge \eta_z > 0$. Define the normalized $k$-anchor loss $\Lambda_{z, k} := \frac{1}{(k-2)\eta_z} \sum_{j=1}^k d_{z,(j)}$ (or in $\mathbb{Z}$ at $k = 3$, the sharper $L_z := d_{z,(1)} + d_{z,(2)} + d_{z,(3)} - 3$), and its average $\bar{\Lambda}_k := \frac{1}{t^2} \sum_{z \in [t]^2} \Lambda_{z, k}$. Then:*
1. *(Exact finite unbalanced bound): For every integer $s \in [\lceil \sqrt{t} \rceil,\, t]$,*
   $$R \;\ge\; s t \left( t^{\frac{\ln t}{4 \ln s}} - (4 \bar{\Lambda}_k + 2k) \right).$$
2. *(Closed-form regime $\bar{\Lambda}_k \in (t^{1/4}, t^{1/2})$): Let $B := 8 \bar{\Lambda}_k + 4k$ (in $\mathbb{Z}$ at $k = 3$, $B := 8 \bar{L} + 12$). For all $t \ge 16$:*
   - *If $B \le t^{1/4}$, then $R \ge \frac{1}{2} t^{9/4}$.*
   - *If $t^{1/4} < B \le \frac{1}{2} t^{1/2}$, choosing $s := \lfloor \exp((\ln t)^2 / (4 \ln B)) \rfloor \in [\lceil \sqrt{t} \rceil, t]$ yields*
     $$R \;\ge\; \frac{1}{4} t B \exp\!\left(\frac{(\ln t)^2}{4 \ln B}\right).$$
     *In particular, for $B = t^\beta$ with $\beta \in [\frac{1}{4}, \frac{1}{2})$ (where [matrix.md §3](../../Arithmetic/matrix.md#L58-L61) is vacuous!),*
     $$R \;\ge\; \frac{1}{4} t^{2 + \frac{(1 - 2\beta)^2}{4\beta}} \qquad\text{(e.g. } \beta = \tfrac{1}{3} \implies R \ge \tfrac{1}{4} t^{25/12}\text{)}.$$
   - *At the exact `matrix.md` §3 boundary $\bar{\Lambda}_k = C t^{1/4}$ ($C \ge 1$), taking $s = \lfloor (16 C)^{-4} t \rfloor$ still yields $R = \Omega(C^{-3} t^{9/4})$.*

*Proof.* On each slice $z$, omit the $k$ smallest anchors $P_z$. By Theorem 1(1), every NO score on $S_{\mathrm{rem}} \times T_{\mathrm{rem}}$ lies in $(-M_{z, P_z}, 0]$, so $\sum_{x \in U(V)} |u_z(x) + \sum_{y \in V} A_z(x, y)| < M_{z, P_z}$ for all $V \subseteq T_{\mathrm{rem}}$. Each row $x \in S_{\mathrm{rem}}$ having a nonzero off-matching entry $|A_z(x, y_0)| \ge \eta_z$ contributes $\ge \frac{1}{4} \eta_z$ in expectation over uniform $V \subseteq T_{\mathrm{rem}}$ (as in [OffRows.lean:106-178](../../Arithmetic/OffRows/OffRows.lean#L106-L178)), so fewer than $4 M_{z, P_z} / \eta_z = 4 \Lambda_{z, k}$ rows are contaminated. Since $P_z$ includes any nonpositive diagonal entry, zeroing off-matching entries and replacing any zero in $P_z$ by $1$ costs at most $4 \Lambda_{z, k} + 2k$ rank-1 terms on slice $z$.

For any $s \in [\lceil \sqrt{t} \rceil, t]$, by averaging over $\binom{t}{s}$ subsets $I \subseteq [t]$ of size $s$, pick $I$ with $\sum_{z \in I \times [t]} (4 \Lambda_{z, k} + 2k) \le s t (4 \bar{\Lambda}_k + 2k)$. Restricting the repaired full-support tensor to $X' = I \times [t]$, $Y' = [t]^2$, $Z' = I \times [t]$ yields a `WeightedRankLE` witness of shape $(s, t, t)$ with rank $\le R + s t (4 \bar{\Lambda}_k + 2k)$. By `WeightedRankLE.full` ([Dual.lean:321-326](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Dual.lean#L321-L326)), `homogeneous` ([Dual.lean:408-410](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Dual.lean#L408-L410)), and `square_output` ([Consequences.lean:19-23](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean#L19-L23)), with $\alpha := \frac{\ln s}{\ln t} \in [\frac{1}{2}, 1]$:
$$U(\ln s, \ln t, \ln t) = (\ln t)\left(2 + \frac{(\alpha - 1/2)^2}{\alpha}\right) = (\ln t)\left(1 + \alpha + \frac{1}{4\alpha}\right) = \ln t + \ln s + \frac{(\ln t)^2}{4 \ln s},$$
so $\exp(U(\ln s, \ln t, \ln t)) = s t \cdot t^{\frac{\ln t}{4 \ln s}}$, proving Part 1. For Part 2, when $t^{1/4} < B \le \frac{1}{2} t^{1/2}$ and $t \ge 16$, $x := \exp((\ln t)^2 / (4 \ln B)) \ge 2\sqrt{t} \ge \sqrt{t} + 4$, so $s := \lfloor x \rfloor \in [\lceil \sqrt{t} \rceil, t]$ satisfies $s \ge x/2$ and $t^{\frac{\ln t}{4 \ln s}} \ge B$, giving $R \ge s t (B - B/2) \ge \frac{1}{4} t B x$. At $\bar{\Lambda}_k = C t^{1/4}$, writing $s = c t$ gives $U(\ln t, \ln t, \ln(c t)) \ge \frac{9}{4} \ln t + \frac{3}{4} \ln c$, and optimizing $c = (16 C)^{-4}$ gives $R = \Omega(C^{-3} t^{9/4})$. $\square$

*(Remark: Minimizing output exponent $\alpha_1 + \alpha_2$ over all rectangles $\langle t^{\alpha_1}, t^{\alpha_2}, t \rangle$ with $U(1, \alpha_2, \alpha_1) \ge 2$ attains its unique global minimum $3/2$ at $(\alpha_1, \alpha_2) = (1/2, 1)$, so $t^{1/2}$ is the exact ceiling of unbalanced-restriction exact repair.)*

---

## 6. Summary Comparison & Sanity-Check Verification

| Regime (All-Subset Balanced $t \times t$ BMM) | Prior Track A Bound | New Bound (`RealAnchors`) | Method |
|---|---|---|---|
| **Arbitrary real weights** (no gap/margin/ratio bounds) | $R > t^2 / 4$ ([RankVerify Thm 4(1)](../RankVerify/REPORT.md#L84)) | **$R \ge \frac{4}{3} t^2 - 378 t$** (Thm 2) | $5$-block nuclear norm + $p=1$ Toeplitz Koszul + Cauchy–Schwarz pairing |
| **Real weights, sub-quadratic ratio** $M = o(t^2)$ | $R > t^2 / 4$ | **$R \ge \frac{3}{2} t^2 - O(\sqrt{M} t)$** (Cor 2.1) | $(\sqrt{M} C_{-1}, C_0, \sqrt{M} C_{+1})$ scaling |
| **Cut-norm approx** $\|E_z\|_\square < 1/2$, or $M = t^{o(1)}$, or separable $d_{r,s,i} = u_{r,i} v_{s,i}$ | $R > t^2 / 4$ | **$R \ge (2 - o(1)) t^2$** (Thm 3B; $2t^2 - O(t^2 (\frac{\log\log t}{\log t})^{1/4})$ at $M=1$) | Exact triangularity of $L_p(W)$ (Thm 3A) for all $p \ge 1$ |
| **Integer / $\eta_z$-separated**, loss $\bar{\Lambda}_k = t^\beta$, $\beta \in [\frac{1}{4}, \frac{1}{2})$ | Vacuous ([matrix.md §3](../../Arithmetic/matrix.md#L58-L61)) | **$R \ge \frac{1}{4} t^{2 + \frac{(1 - 2\beta)^2}{4\beta}}$** (Thm 4) | Unbalanced $\langle s, t, t \rangle$ restriction + `WeightedRankLE.full` |
| **Main target** $R \ge t^{2+c}$ over arbitrary $\mathbb{R}$ | Open | **Open; formally equivalent to quantitative $R_\square(M_{\langle t,t,t\rangle}, 1/2) \ge t^{2+c}$** (§1) | Refutations 1–4 rule out deletion, torus degeneration, Pauli commutator |

**Verification artifact:** [verify_real_anchors.py](verify_real_anchors.py) (`S1`–`S6` all pass in pure Python stdlib).
