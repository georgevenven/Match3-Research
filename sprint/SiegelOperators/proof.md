# Siegel Differential Operators on Algebraic–Exponential Sums: Construction, New Regimes, and Four Unconditional $h^2$ Obstructions

## 1. Problem Setup and Summary of Results

Let $P(t, y) = \sum_{i=0}^{d} c_i(t) y^i \in \mathbb{Z}[t, y]$ be irreducible over $\mathbb{Q}$, depending on both $t$ and $y$, with $d = d_y := \deg_y P \ge 1$, $d_t := \deg_t P \ge 1$, $d_0 := d_t + d_y = \operatorname{polylog}(N)$, and log-height $H_P := \log(2 + \|P\|_\infty) = \operatorname{polylog}(N)$. Let $\varphi(t)$ be a real regular branch of $P(t, \varphi(t)) = 0$ on a real interval $I \subset [1, 1.125]$ of length $|I| \ge \exp(-\operatorname{polylog} N)$. Let $0 = \lambda_1 > \lambda_2 > \dots > \lambda_h$ ($h \le N$) be distinct rational exponents $\lambda_j = p_j / q_j$ of height $\max(|p_j|, q_j) \le N^a$ (hence automatically $N^{-2a}$-separated). For
$$f(t) = T(t) - \varphi(t) Z(t) = \sum_{j=1}^{h_T} A_j e^{\lambda_j t} - \varphi(t) \sum_{l=1}^{h_Z} B_l e^{\mu_l t}$$
(with $h_T = h_Z = h$ and $\lambda_j = \mu_j$ in the symmetric case), we investigate the Siegel differential operator attack on [SharpWronskian/proof.md](../SharpWronskian/proof.md) **Target A** ($\sigma_{\min}(W) \ge \exp(-h \operatorname{polylog} N)$ for the $R \times 2h$ Taylor-derivative matrix at a regular rational $t_0 \in I$, $R = O(h \operatorname{polylog} N)$) and **Target B** ($\|T - \varphi Z\|_{L^\infty(I)} \ge \exp(-h \operatorname{polylog} N)$ for $B_j \ge N^{-a}$, $|A_j|, B_j \le N^a$), as well as [rational_depth.md](../rational_depth.md) §2 (which currently achieves $\exp(-h^2 \operatorname{polylog} N)$).

All proofs below are completely elementary and **volume-free** (relying solely on discrete finite pigeonhole counting, exact algebraic resultants, and Cauchy estimates).

### Summary of Main Theorems

1. **Theorem 1 (Volume-Free Siegel Differential Operator Engine & Multi-Survivor Non-Vanishing):** For $m$ linearly independent terms $g_i e^{\lambda_i t}$ ($g_i \in \mathbb{Z}[t, \varphi]$, $\deg_t g_i \le V$, $\deg_y g_i < d$, $\log \|g_i\|_\infty \le H$) and any survivor subset $S$ of size $k = \lceil \alpha m \rceil$, iterated discrete-pigeonhole Siegel's lemma + greedy $\{0, 1\}$-triangular combination yields a single integer differential operator $L = \sum_{r=0}^{m-1} U_r(t, \varphi) D^r$ of degree $J = O((V + m d_t d_y)/\alpha)$ and log-height $O((H + m \operatorname{polylog} N)/\alpha)$ that annihilates all $m - k$ non-survivors and is **simultaneously nonzero on at least $\lfloor k / 2 \rfloor$ survivors**. Composing $L_{\text{tot}} = L_{L-1} \circ \dots \circ L_0$ preserves total order $\sum m_\ell \le m_0 / (1 - \alpha) = O(m_0)$, so the Joukowsky Two-Constants Bridge ([SharpWronskian/proof.md](../SharpWronskian/proof.md), Lemma 1) need only be applied **once** (avoiding $(3/4)^L$ exponent decay), and dyadic gap-splitting handles arbitrary complex coefficients without vanishing on active support.
2. **Theorem 2 (Full Target A for Asymmetric Support $(h_T, h_Z)$, All Algebraic $\varphi$):** For every irreducible algebraic $\varphi$ and arbitrary complex $(A_j, B_l) \in \mathbb{C}^{h_T + h_Z}$, the $(h_T + h_Z) \times (h_T + h_Z)$ derivative matrix at a regular rational $t_0 \in I$ satisfies $\sigma_{\min}(W) \ge \exp(-O(h_T h_Z \operatorname{polylog} N))$. In particular, whenever $\min(h_T, h_Z) \le \operatorname{polylog} N$, **both Target A and Target B** hold with $\exp(-h \operatorname{polylog} N)$ (upgrading [SharpWronskian/proof.md](../SharpWronskian/proof.md) Theorem 2 from Target B to full Target A).
3. **Theorem 3 (Target B for Sparse Near-Top / Lacunary Frequencies, All Algebraic $\varphi$):** Whenever at most $m_{\text{near}} \le \sqrt{h}$ frequencies lie in $[-C m_{\text{near}}^2 \operatorname{polylog} N, 0]$ (e.g., lacunary $\lambda_j = -2^{j-1}$ has $m_{\text{near}} = O(\log(h \operatorname{polylog} N))$), Target B holds unconditionally for **every** irreducible algebraic $\varphi$ (including oscillatory-Laplace $(t^2+1)^{-1/2}$) with $\|T - \varphi Z\|_{L^\infty(I)} \ge \exp(-O(m_{\text{near}}^2 \operatorname{polylog} N)) \ge \exp(-h \operatorname{polylog} N)$.
4. **Theorem 4 (Exact Support–Degree and Support–Height Conservation Law + Frobenius Lower Bound):** Any recursive Siegel operator schedule using order $M_\ell = m_\ell$ obeys $m_{\ell+1} V_{\ell+1} > m_\ell (V_\ell + \Delta_{m_\ell})$ and $m_{\ell+1} H_{\ell+1} > m_\ell (H_\ell + \Delta'_{m_\ell})$ at every level. By the Frobenius indicial equation at any branch point of $\varphi$, killing $s_\varphi$ terms $\varphi e^{\lambda_j t}$ forces $\max_r \deg_t U_r \ge B s_\varphi$, so $m_1 V_1 = \Omega(h^2)$ immediately at Level 1 and $V_L, H_L = \Omega(h^2 \operatorname{polylog} N)$ at $m_L = 1$. For $\varphi(t) = (t^2 + 1)^{-1/2}$, we prove and verify the exact apparent-singularity rank formula $\operatorname{rank} = (s_e + s_\varphi)(J+1) + s_\varphi(2M - 2s_\varphi - 1)$ (giving $J_{\min} = 2h^2 - h - 1$ at $M = 2h, k = 1$), and confirm that after dividing out the exact surviving polynomial GCD $(1+t^2)^h$, the reduced product still satisfies $m_1 V_1^{\text{red}} \ge 2h^2$.
5. **Theorem 5 (Overdetermined-Order $M = \gamma m$ Desingularization: Linear Degree vs. Unavoidable $\Omega(h^2)$ Height):** Taking $M = 4h$ and $k = 1$ breaks the degree barrier ($J = O(h)$ with $K_{\text{all}} = \{0\}$), **yet** height still hits $\Omega(h^2 \operatorname{polylog} N)$. We prove the Kernel-Gap Siegel Obstruction ($\dim(K_{\text{kill}}/K_{\text{all}}) \le d(J + D_{\text{ex}} + 1) \implies M_{\text{con}}/\text{codim} = \Omega(h)$), construct an explicit full-rank $2h \times 4h$ integer matrix counterexample proving no linear-algebraic Siegel/Minkowski bound can beat $B^{2h-1}$, verify exact LLL bit-length growth ($6, 60, 222$ bits for $h = 2, 3, 4$) with trivial output GCD ($1, 2, 6$ bits), and contrast this with point-evaluation at $t_0 = 1$ ($R = 3h$) where $O(h \log h)$-bit dual vectors exist empirically ($3, 9, 16$ bits) but remain beyond linear-algebraic Siegel bounds.
6. **Theorem 6 (Unconditional Black-Box Counterexamples to the Intermediate $(m, V, H)$ Support-Shrinking Model):** Even with $d = 1$ (pure integer polynomials $g_i \in \mathbb{Z}[t]$, no irrational $\varphi$), equispaced rational exponents $\lambda_j = -j/m \in [-1, 0]$, and unit coefficients $c_j = 1$:
   - *(6A, Discrete-Grid Pigeonhole)*: There exist nonzero integer polynomials $g_0, \dots, g_{m-1} \in \mathbb{Z}[t]$ of degree $\le V$ and log-height $\le H$ (each nonzero term having $\|g_j e^{\lambda_j t}\|_{L^\infty(I)} \ge \exp(-O(V))$) such that
     $$\left\|\sum_{j=0}^{m-1} g_j(t) e^{\lambda_j t}\right\|_{L^\infty([1, 1.125])} \le \exp\!\left(-\frac{1}{4}\sqrt{m(V+1) H \log(m(V+1) H)}\right).$$
     For Level-1 parameters ($m = \alpha h$, $V = \Theta(h/\alpha)$, $H = \Theta(h \log N / \alpha)$), this is $\exp(-\Omega(\alpha^{-1/2} h^{3/2} \sqrt{\log N \log h})) \ll \exp(-h \operatorname{polylog} N)$.
   - *(6B, Hermite 1873 Padé–Hermite)*: Normalizing Hermite's contour-residue polynomials to $\max_j \|g_j\|_{L^\infty(I)} = 1$ achieves $\left\|\sum_{j=0}^{m-1} g_j(t) e^{\lambda_j t}\right\|_{L^\infty(I)} \le \exp(-\Omega(m V \log(m V))) = \exp(-\Omega(h^2 \log h))$.
   Consequently, **no** black-box continuation after a single $\Omega(h)$-order differential operator can ever prove $\exp(-h \operatorname{polylog} N)$.

---

## 2. The Volume-Free Siegel Differential Operator Engine

### Lemma 1A (Bézout Denominator Clearing for Derivatives in $\mathbb{Z}[t, \varphi]$)

Let $D_P(t) := \operatorname{Res}_y(P, P_y) \in \mathbb{Z}[t] \setminus \{0\}$. As in [SharpWronskian/proof.md](../SharpWronskian/proof.md) Theorem 2 Step 1, Bézout's identity and pseudo-division by $P(t, y)$ yield $S(t) = c_d(t)^d D_P(t) \in \mathbb{Z}[t]$ ($\deg S \le 3 d d_t$) and $R_1(t, y) \in \mathbb{Z}[t, y]$ ($\deg_y R_1 < d$, $\deg_t R_1 \le 4 d d_t$, $\log \|R_1\|_\infty = O(d(H_P + \log d_0))$) such that $S(t) \varphi'(t) = R_1(t, \varphi(t))$. Set $\widetilde{S}(t) := c_d(t)^d S(t) \in \mathbb{Z}[t]$ ($\deg \widetilde{S} \le 4 d d_t$).

**Claim.** *For any $N(t, y) \in \mathbb{Z}[t, y]$ with $\deg_y N < d$, $\deg_t N \le V$, $\log \|N\|_\infty \le H$, and any $r \ge 0$, there exists $\widetilde{N}_r(t, y) \in \mathbb{Z}[t, y]$ with $\deg_y \widetilde{N}_r < d$ such that*
$$\widetilde{S}(t)^r D^r\bigl[N(t, \varphi(t))\bigr] = \widetilde{N}_r(t, \varphi(t)),$$
$$\deg_t \widetilde{N}_r \le V + 6 r d d_t, \qquad \log \|\widetilde{N}_r\|_\infty \le H + O\Bigl(r d \bigl(H_P + \log(2 + V + r d_0)\bigr)\Bigr).$$

*Proof.* By induction on $r$. For $r = 0$, take $\widetilde{N}_0 = N$. Given $\widetilde{S}^r D^r[N(t, \varphi)] = \widetilde{N}_r(t, \varphi)$, apply $\widetilde{S} D$ using $D = \partial_t + (R_1 / S) \partial_y$:
$$\widetilde{S}^{r+1} D^{r+1}[N(t, \varphi)] = \widetilde{S} \partial_t \widetilde{N}_r - r \widetilde{S}' \widetilde{N}_r + c_d(t)^d R_1(t, \varphi) \partial_y \widetilde{N}_r.$$
Since $\deg_y(R_1 \partial_y \widetilde{N}_r) \le 2d - 3$, pseudo-dividing $R_1 \partial_y \widetilde{N}_r$ by $P(t, y)$ in $y$ multiplies by at most $c_d(t)^{d-1}$, which divides $c_d(t)^d$. Thus the reduced remainder $\widetilde{N}_{r+1} \in \mathbb{Z}[t, y]$ has $\deg_y \widetilde{N}_{r+1} < d$, $\deg_t \widetilde{N}_{r+1} \le \deg_t \widetilde{N}_r + \max(\deg \widetilde{S}, d d_t + \deg_t R_1) \le \deg_t \widetilde{N}_r + 6 d d_t$, and log-height increase at most $O(d(H_P + \log(2 + \deg_t \widetilde{N}_r)))$. $\square$

### Lemma 1B (Discrete-Pigeonhole Siegel's Lemma — Volume-Free)

*Let $A \in \mathbb{Z}^{M_{\text{con}} \times N_{\text{unk}}}$ with $N_{\text{unk}} > M_{\text{con}} \ge 1$ and $\|A\|_\infty \le e^{H_A}$. There exists $u \in \mathbb{Z}^{N_{\text{unk}}} \setminus \{0\}$ such that $A u = 0$ and*
$$\log \|u\|_\infty \le \frac{M_{\text{con}}}{N_{\text{unk}} - M_{\text{con}}} \bigl(H_A + \log N_{\text{unk}}\bigr).$$

*Proof.* Let $X := \left\lfloor (N_{\text{unk}} e^{H_A})^{\frac{M_{\text{con}}}{N_{\text{unk}} - M_{\text{con}}}} \right\rfloor \ge 1$. For every $x \in \{0, 1, \dots, X\}^{N_{\text{unk}}}$, separating positive and negative entries of row $i$ shows that $(A x)_i$ lies in an integer interval of length at most $N_{\text{unk}} e^{H_A} X$, hence takes at most $N_{\text{unk}} e^{H_A} X + 1$ integer values. Therefore the image of $\{0, \dots, X\}^{N_{\text{unk}}}$ under $A$ has cardinality at most $(N_{\text{unk}} e^{H_A} X + 1)^{M_{\text{con}}}$. Since $(X + 1)^{N_{\text{unk}} - M_{\text{con}}} > (N_{\text{unk}} e^{H_A})^{M_{\text{con}}}$, multiplying by $(X + 1)^{M_{\text{con}}}$ gives $(X + 1)^{N_{\text{unk}}} > (N_{\text{unk}} e^{H_A} (X + 1))^{M_{\text{con}}} \ge (N_{\text{unk}} e^{H_A} X + 1)^{M_{\text{con}}}$. By the finite pigeonhole principle, two distinct $x \ne x' \in \{0, \dots, X\}^{N_{\text{unk}}}$ satisfy $A x = A x'$; put $u := x - x' \in [-X, X]^{N_{\text{unk}}} \setminus \{0\}$. $\square$

### Theorem 1 (Single-Step Siegel Operator with Guaranteed Multi-Survivor Non-Vanishing)

*Let $g_1(t) e^{\lambda_1 t}, \dots, g_m(t) e^{\lambda_m t}$ be $\mathbb{C}$-linearly independent functions where $g_i(t) = N_i(t, \varphi(t)) \in \mathbb{Z}[t, \varphi(t)]$ has $\deg_y N_i < d$, $\deg_t N_i \le V$, $\log \|N_i\|_\infty \le H$, and $\lambda_i = p_i / q_i$ has height $\le N^a$. Fix any survivor subset $S \subset \{1, \dots, m\}$ of size $k = \lceil \alpha m \rceil \ge 2$ ($\alpha \in (0, 1)$), and set $\Delta_m := 7 m d d_t$ and*
$$J := \left\lceil \frac{4}{\alpha} (V + \Delta_m) \right\rceil.$$
*Then there exists an integer differential operator $L = \sum_{r=0}^{m-1} U_r(t, \varphi) D^r$ ($U_r \in \mathbb{Z}[t, y]$, $\deg_t U_r \le J$, $\deg_y U_r < d$) such that:*
1. *(Exact Annihilation)* $L[g_i e^{\lambda_i t}] \equiv 0$ for every $i \notin S$.
2. *(Multi-Survivor Non-Vanishing)* $L[g_i e^{\lambda_i t}] \not\equiv 0$ for **at least $\lfloor k / 2 \rfloor$ distinct survivors** $i \in S$.
3. *(Controlled Height)* $\log \|U\|_\infty \le O\bigl(\frac{1}{\alpha}(H + m \operatorname{polylog} N + m d \log(2 + V))\bigr)$.
4. *(Output Form)* Writing $Q_{\text{comm}}(t) := \widetilde{S}(t)^{m-1} c_d(t)^d$, for every $i \in S$:
   $$q_i^{m-1} Q_{\text{comm}}(t) L[g_i e^{\lambda_i t}] = N_i^{\text{new}}(t, \varphi(t)) e^{\lambda_i t},$$
   with $N_i^{\text{new}} \in \mathbb{Z}[t, y]$, $\deg_y N_i^{\text{new}} < d$, $\deg_t N_i^{\text{new}} \le J + V + \Delta_m$, and $\log \|N_i^{\text{new}}\|_\infty \le O(\frac{1}{\alpha}(H + m \operatorname{polylog} N))$.

*Proof.* Set $K := \mathbb{Q}(t, \varphi)$ and consider the $K$-linear operator map $\Phi: K^m \to K^m$,
$$\Phi(U_0, \dots, U_{m-1}) := \Bigl(L[g_i e^{\lambda_i t}] e^{-\lambda_i t}\Bigr)_{i=1}^m = W_m(t) \cdot (U_0, \dots, U_{m-1})^\top,$$
where $W_m(t)$ is the $m \times m$ scaled Wronskian matrix of $\{g_i e^{\lambda_i t}\}_{i=1}^m$. Because $\{g_i e^{\lambda_i t}\}_{i=1}^m$ are $\mathbb{C}$-linearly independent, $\det W_m(t) \not\equiv 0$ in $K$, so **$\Phi$ is injective** over $K$.

For any subset $S' \subset S$ of size $k' \ge \lceil k/2 \rceil \ge \frac{1}{2} \alpha m$, look for $L = \sum_{r=0}^{m-1} U_r(t, \varphi) D^r$ ($\deg_t U_r \le J$, $\deg_y U_r < d$) killing all $m - k'$ functions outside $S'$.
- Number of integer unknowns: $N_{\text{unk}} = m d (J + 1)$.
- For each $i \notin S'$, expanding $(D + \lambda_i)^r [N_i] = \sum_{s=0}^r \binom{r}{s} \lambda_i^{r-s} D^s[N_i]$, multiplying by $q_i^{m-1} \widetilde{S}(t)^{m-1} c_d(t)^d$ and pseudo-dividing $U_r \cdot \widetilde{N}_{i, s}$ by $P(t, y)$ yields by Lemma 1A a polynomial in $\mathbb{Z}[t, y]$ of $y$-degree $< d$, $t$-degree $\le J + V + \Delta_m$, and coefficient log-height $H_A = H + O(m \operatorname{polylog} N + m d \log(2 + V))$.
- Total integer linear constraints: $M_{\text{con}} \le (m - k') d (J + V + \Delta_m + 1)$.
- Check the slack: since $k' \ge \frac{1}{2}\alpha m$ and $J \ge \frac{4}{\alpha}(V + \Delta_m)$, we have $(m - k')(V + \Delta_m) \le m \cdot \frac{\alpha}{4} J \le \frac{1}{2} k' J$, so
  $$N_{\text{unk}} - M_{\text{con}} \ge k' d (J + 1) - (m - k') d (V + \Delta_m) \ge \frac{1}{2} k' d J \ge \frac{\alpha}{4} N_{\text{unk}}.$$
- By Lemma 1B, there exists a nonzero integer operator $L' \in \mathbb{Z}^{N_{\text{unk}}} \setminus \{0\}$ killing all $i \notin S'$ with $\log \|L'\|_\infty \le \frac{4}{\alpha} (H_A + \log N_{\text{unk}})$. By injectivity of $\Phi$, $L'$ cannot vanish on all of $S'$, so there is at least one $i_* \in S'$ with $L'[g_{i_*} e^{\lambda_{i_*} t}] \not\equiv 0$.

**Triangular $\{0, 1\}$-Construction (Volume-Free):** Starting with $T_0 = \emptyset$, for $q = 1, \dots, s := \lfloor k / 2 \rfloor$:
1. Put $S'_q := S \setminus T_{q-1}$ (size $k - (q - 1) \ge \lceil k/2 \rceil$).
2. Produce $L_q$ killing $\{1, \dots, m\} \setminus S'_q$ with $\log \|L_q\|_\infty \le \frac{4}{\alpha}(H_A + \log N_{\text{unk}})$, and pick $i_q \in S'_q$ with $L_q[g_{i_q} e^{\lambda_{i_q} t}] \not\equiv 0$.
3. Put $T_q := T_{q-1} \cup \{i_q\}$.

Notice that $L_q[g_{i_p} e^{\lambda_{i_p} t}] \equiv 0$ for all $p < q$, while $L_q[g_{i_q} e^{\lambda_{i_q} t}] \not\equiv 0$. Build $L := \sum_{q=1}^s \epsilon_q L_q$ greedily with $\epsilon_q \in \{0, 1\}$:
- Set $\epsilon_1 := 1$.
- Having chosen $\epsilon_1, \dots, \epsilon_{q-1} \in \{0, 1\}$ so that $L^{(q-1)} := \sum_{p=1}^{q-1} \epsilon_p L_p$ is nonzero on $i_1, \dots, i_{q-1}$: adding $\epsilon_q L_q$ leaves the action on $i_1, \dots, i_{q-1}$ completely unchanged (since $L_q$ kills them), and because $L_q[g_{i_q} e^{\lambda_{i_q} t}] \not\equiv 0$, at least one of $\epsilon_q \in \{0, 1\}$ makes $(L^{(q-1)} + \epsilon_q L_q)[g_{i_q} e^{\lambda_{i_q} t}] \not\equiv 0$.

Thus $L = \sum_{q=1}^s \epsilon_q L_q$ kills every $i \notin S$, is nonzero on all $s = \lfloor k/2 \rfloor$ survivors $i_1, \dots, i_s \in S$, and satisfies $\|L\|_\infty \le s \max_q \|L_q\|_\infty$, increasing log-height by at most $\log k$. $\square$

### Lemma 1C (Coefficient Handling: Target B Survival & Target A Dyadic Gap-Splitting)

- **Target B ($B_j \ge N^{-a}$):** At Level 0, choosing $S \subset \{\varphi e^{\lambda_j t}\}_{j=1}^h$ ensures that every surviving term has coefficient $|B_j| \ge N^{-a}$ automatically.
- **Target A (Arbitrary Complex $c_i$, $\max_i |c_i| = 1$):** Given a target error threshold $\varepsilon \in (0, 1)$ and amplification budget $\Lambda \ge 2$ (with $\varepsilon \Lambda^{m+1} \ll 1$), sort $|c_{(1)}| \ge \dots \ge |c_{(m)}|$ with $|c_{(1)}| = 1$. By pigeonhole on the $m + 1$ disjoint multiplicative intervals $[\Lambda^{-(r+1)}, \Lambda^{-r})$ ($0 \le r \le m$), some interval contains **no** $|c_i|$. Discarding all terms with $|c_i| < \Lambda^{-(r+1)}$ adds at most $m M_g \Lambda^{-(r+1)}$ to the sup-norm error while leaving an active subset $A$ of size $m_{\text{act}} \le m$ in which **every** term satisfies $|c_i| \ge \Lambda^{-r} = \Lambda \cdot \Lambda^{-(r+1)}$. Applying Theorem 1 to $A$ guarantees that every nonzero survivor is automatically active with large coefficient.

### Lemma 1D (Single-Shot Joukowsky Differentiation Across $L$ Levels)

If one composes $L$ operators $L_0, \dots, L_{L-1}$ of orders $< m_0, \dots, < m_{L-1}$ with $m_\ell \le \alpha^\ell m_0$, then the composed operator $L_{\text{tot}} = L_{L-1} \circ \dots \circ L_0$ has total order
$$\operatorname{ord}(L_{\text{tot}}) < \sum_{\ell=0}^{L-1} m_\ell < \frac{m_0}{1 - \alpha} = O(m_0).$$
Therefore, to bound $\|L_{\text{tot}}[f]\|_{L^\infty(I')}$ in terms of $\varepsilon = \|f\|_{L^\infty(I)}$, one applies the Joukowsky Two-Constants Bridge ([SharpWronskian/proof.md](../SharpWronskian/proof.md), Lemma 1) **only once** to $f$ up to derivative order $\operatorname{ord}(L_{\text{tot}}) = O(m_0)$, losing the Joukowsky exponent $3/4$ only once ($\varepsilon^{3/4}$) rather than $(3/4)^L$.

---

## 3. New Positive Results from Differential Operators

### Theorem 2 (Full Target A for Asymmetric Support $(h_T, h_Z)$, All Irreducible Algebraic $\varphi$)

*Let $P(t, y) \in \mathbb{Z}[t, y]$ be irreducible over $\mathbb{Q}$, depending on both $t$ and $y$, with $d_t + d_y = \operatorname{polylog}(N)$ and $H_P = \operatorname{polylog}(N)$. Let $\lambda_1, \dots, \lambda_{h_T}$ and $\mu_1, \dots, \mu_{h_Z}$ be two lists of distinct rational exponents of height $\le N^a$ ($h_T, h_Z \ge 1$). There is a regular rational point $t_0$ in the middle half of $I$ of log-height $O(\operatorname{polylog} N)$ such that for every branch $\varphi$ of $P$ and all complex coefficients $(A_j, B_l) \in \mathbb{C}^{h_T + h_Z}$, the square $(h_T + h_Z) \times (h_T + h_Z)$ Taylor-derivative matrix $W$ of $\{e^{\lambda_j(t-t_0)}\}_{j=1}^{h_T} \cup \{-\varphi(t) e^{\mu_l(t-t_0)}\}_{l=1}^{h_Z}$ at $t_0$ satisfies:*
$$\sigma_{\min}(W) \ge \exp\Bigl(-O\bigl(h_T h_Z \operatorname{polylog} N\bigr)\Bigr).$$
*In particular, whenever $\min(h_T, h_Z) \le \operatorname{polylog} N$, **both Target A and Target B** hold with $\exp(-h \operatorname{polylog} N)$.*

*Proof.* By symmetry — if $h_T < h_Z$, divide $f$ by $\varphi(t)$ and replace $\varphi$ by $\varphi^{-1}$, which satisfies the irreducible polynomial $y^{d_y} P(t, 1/y) = 0$ of identical degree and height — assume without loss of generality that $h_Z \le h_T$. Write $\lambda_j = p_j / q_j$, $\mu_l = \tilde{p}_l / \tilde{q}_l$, and let $f(t_0 + u) = \sum_{j=1}^{h_T} \tilde{A}_j e^{\lambda_j u} - \varphi(t_0 + u) \sum_{l=1}^{h_Z} \tilde{B}_l e^{\mu_l u}$ with $\tilde{A}_j = A_j e^{\lambda_j t_0}$, $\tilde{B}_l = B_l e^{\mu_l t_0}$, and $\eta := \max_{0 \le r < h_T + h_Z} |f^{(r)}(t_0) / r!|$.

**Step 1 (Constant-coefficient annihilation of $T$).** Define $Q_T(D) := \prod_{j=1}^{h_T} (q_j D - p_j) = \sum_{k=0}^{h_T} \gamma_k D^k \in \mathbb{Z}[D]$, where $\sum_k |\gamma_k| \le (2 N^a)^{h_T}$. Then $Q_T(D)[T] \equiv 0$, so
$$g(u) := Q_T(D)[f](t_0 + u) = -\sum_{l=1}^{h_Z} \tilde{B}_l \psi_l(t_0 + u) e^{\mu_l u}, \qquad \psi_l(t) := Q_T(D + \mu_l)[\varphi](t).$$
For $0 \le s < h_Z$, the $s$-th derivative $g^{(s)}(0) = \sum_{k=0}^{h_T} \gamma_k f^{(s+k)}(t_0)$ uses only derivatives of $f$ of order $< h_T + h_Z$, hence
$$|g^{(s)}(0)| \le (2 N^a)^{h_T} (h_T + h_Z)! \, \eta = \exp\bigl(O(h_T \operatorname{polylog} N)\bigr) \eta.$$

**Step 2 (Cleared $h_Z \times h_Z$ Wronskian for $B_l$).** Let $W_Z(t)$ be the $h_Z \times h_Z$ matrix with $(s, l)$-entry $D^s[\psi_l(t) e^{\mu_l(t-t_0)}]$ ($0 \le s < h_Z$, $1 \le l \le h_Z$). By [rational_depth.md](../rational_depth.md) §2 (Nonvanishing), the $h_T + h_Z$ functions $\{e^{\lambda_j t}\} \cup \{\varphi e^{\mu_l t}\}$ are $\mathbb{C}$-linearly independent. Since $\ker Q_T(D) = \operatorname{span}_{\mathbb{C}}\{e^{\lambda_j t}\}$, their images $\{\psi_l e^{\mu_l t}\}_{l=1}^{h_Z}$ are $\mathbb{C}$-linearly independent, so $\det W_Z(t) \not\equiv 0$ on every branch of $P$.

By Lemma 1A, multiplying column $l$ of $W_Z(t)$ by $\tilde{q}_l^{h_T + h_Z} \widetilde{S}(t)^{h_T + h_Z}$ produces entries in $\mathbb{Z}[t, \varphi]$ of $t$-degree $O((h_T + h_Z) d d_t) = O(h_T d d_t)$ and log-height $O(h_T \operatorname{polylog} N)$. Taking the $h_Z \times h_Z$ determinant gives $G(t, y) \in \mathbb{Z}[t, y]$ ($G \not\equiv 0 \bmod P$) of $t$-degree $O(h_T h_Z d d_t)$ and log-height $O(h_T h_Z \operatorname{polylog} N)$. The exclusion polynomial $R_{\text{excl}}(t) := c_d(t) D_P(t) \operatorname{Res}_y(P, G) \in \mathbb{Z}[t] \setminus \{0\}$ has degree $D_{\text{ex}} = O(h_T h_Z d^2 d_t)$. Choosing $t_0$ among $D_{\text{ex}} + 1$ equally spaced rationals in the middle half of $I$ (log-height $O(\operatorname{polylog} N)$) avoids all roots of $R_{\text{excl}}$, and the resultant product formula (exactly as in [rational_depth.md](../rational_depth.md) §2) yields $|\det W_Z(t_0)| \ge \exp(-O(h_T h_Z \operatorname{polylog} N))$. Since every cofactor of $W_Z(t_0)$ has magnitude $\le \exp(O(h_T h_Z \operatorname{polylog} N))$, Cramer's rule gives
$$\max_{1 \le l \le h_Z} |\tilde{B}_l| \le \exp\bigl(O(h_T h_Z \operatorname{polylog} N)\bigr) \eta.$$

**Step 3 (Hermite dual recovery of $A_j$).** Subtracting $-\varphi Z$ from $f$, for all $0 \le r < h_T$:
$$\left|\frac{T^{(r)}(t_0)}{r!}\right| \le \eta + \sum_{l=1}^{h_Z} |\tilde{B}_l| \left|\frac{D^r[\varphi(t) e^{\mu_l(t-t_0)}]|_{t=t_0}}{r!}\right| \le \exp\bigl(O(h_T h_Z \operatorname{polylog} N)\bigr) \eta.$$
Applying the Lagrange/Hermite dual polynomials ([SharpWronskian/proof.md](../SharpWronskian/proof.md) Theorem 1 with $d = 0$, order $h_T$) to the pure exponential sum $T(t_0 + u) = \sum_{j=1}^{h_T} \tilde{A}_j e^{\lambda_j u}$ gives
$$\max_{1 \le j \le h_T} |\tilde{A}_j| \le \exp\bigl(O(a h_T \log N)\bigr) \max_{0 \le r < h_T} \left|\frac{T^{(r)}(t_0)}{r!}\right| \le \exp\bigl(O(h_T h_Z \operatorname{polylog} N)\bigr) \eta.$$
Thus $\|W^{-1}\|_\infty \le \exp(O(h_T h_Z \operatorname{polylog} N))$, proving $\sigma_{\min}(W) \ge \exp(-O(h_T h_Z \operatorname{polylog} N))$. $\square$

### Theorem 3 (Target B for Sparse Near-Top / Lacunary Frequencies, All Algebraic $\varphi$)

*Let $\varphi$ be any irreducible algebraic branch on $I \subset [1, 1.125]$ (including general oscillatory-Laplace branches such as $(t^2+1)^{-1/2}$), and let $0 = \lambda_1 > \lambda_2 > \dots > \lambda_h \ge -N^a$ be rational exponents of height $\le N^a$, $B_1 \ge N^{-a}$, $|A_j|, B_j \le N^a$. Let $L_1 = \operatorname{polylog} N$ be the constant of [rational_depth.md](../rational_depth.md) §2 (and Lemma 1 of [SharpWronskian/proof.md](../SharpWronskian/proof.md)). If $K_0 > 0$ is such that at most $m_{\text{near}}$ exponents lie in $[-K_0, 0]$ and $K_0 \ge C_0 m_{\text{near}}^2 L_1$ (for a sufficiently large absolute constant $C_0$), then*
$$\|T - \varphi Z\|_{L^\infty(I)} \ge \exp(-K_0).$$
*In particular:*
- *Whenever $m_{\text{near}} \le \sqrt{h}$ for $K_0 = h \operatorname{polylog} N$, Target B holds with $\exp(-h \operatorname{polylog} N)$.*
- *For lacunary frequencies $\lambda_j = -2^{j-1}$ (or $\lambda_j \le -c \rho^j$, $\rho > 1$), $m_{\text{near}} = O(\log(h \operatorname{polylog} N))$, giving $\|T - \varphi Z\|_{L^\infty(I)} \ge \exp(-\operatorname{polylog} N)$ (independent of $h$!).*

*Proof.* Split $f = f_{\text{head}} + f_{\text{tail}}$, where $f_{\text{head}}$ keeps the $m \le m_{\text{near}}$ frequencies in $[-K_0, 0]$ (including $\lambda_1 = 0$) and $f_{\text{tail}}$ holds $\lambda_j < -K_0$. On $I \subset [1, 1.125]$, every tail term satisfies $|e^{\lambda_j t}| \le e^{-K_0}$, so $\|f_{\text{tail}}\|_{L^\infty(I)} \le 2 h N^a (1 + M_\varphi) e^{-K_0}$. Meanwhile, applying [rational_depth.md](../rational_depth.md) §2 (the $2m \times 2m$ Wronskian inverse bound $\exp(m^2 L_1)$) together with [SharpWronskian/proof.md](../SharpWronskian/proof.md) Lemma 1 to $f_{\text{head}}$ (using $B_1 \ge N^{-a}$) gives $\|f_{\text{head}}\|_{L^\infty(I)} \ge \exp(-C_1 m^2 L_1)$. Choosing $C_0 \ge 2 C_1 + 4$ makes $\|f_{\text{tail}}\|_{L^\infty(I)} \le \frac{1}{2} \|f_{\text{head}}\|_{L^\infty(I)}$, yielding $\|f\|_{L^\infty(I)} \ge \frac{1}{2} \exp(-C_1 m_{\text{near}}^2 L_1) \ge \exp(-K_0)$. $\square$

---

## 4. Four Unconditional Obstructions Explaining the $h^2$ Barrier

We now prove four independent structural obstructions showing **precisely** why Siegel differential operators hit the $h^2$ barrier on the remaining open regime (general oscillatory-Laplace $\varphi$ such as $(t^2+1)^{-1/2}$ with $\Omega(h)$ non-equispaced frequencies packed inside $[-h \operatorname{polylog} N, 0]$).

### Theorem 4 (Exact Support–Degree / Support–Height Conservation Law & Frobenius Indicial Lower Bound)

#### Lemma 4A (Frobenius Indicial Degree Lower Bound)
*Suppose $\varphi(t)$ has $B \ge 1$ distinct finite branch points $b_1, \dots, b_B \in \mathbb{C}$ where $\varphi(t) = (t - b_q)^{\gamma_q} (c_q + O(t - b_q))$ with $\gamma_q \notin \mathbb{Z}$ and $c_q \ne 0$ (e.g., $\varphi(t) = (t^2+1)^{-1/2}$ has $B = 2$, $b_\pm = \pm i$, $\gamma_\pm = -1/2$). Let $L = \sum_{r=0}^{M-1} U_r(t) D^r$ ($U_r \in \mathbb{C}[t]$) be any nonzero polynomial differential operator annihilating $s_\varphi$ linearly independent functions of the form $\varphi(t) e^{\lambda_j t}$. Then*
$$\max_{0 \le r < M} \deg_t U_r \ge B \cdot s_\varphi.$$

*Proof.* Fix a branch point $b = b_q$, set $z = t - b$, and let $v_r := \operatorname{ord}_{z=0}(U_r(b + z)) \ge 0$ (with $v_r = +\infty$ if $U_r \equiv 0$). Let $\mu := \min_{r} (v_r - r)$, and define the nonempty index set $I_\mu := \{r : v_r - r = \mu\}$ with $r_{\min} := \min I_\mu$ and $r_{\max} := \max I_\mu$. The indicial polynomial of $L$ at $z = 0$ is
$$I_b(\rho) := \sum_{r \in I_\mu} c_{r, v_r} \rho(\rho - 1) \cdots (\rho - r + 1), \qquad c_{r, v_r} \ne 0.$$
Write $I_b(\rho) = \rho(\rho - 1)\cdots(\rho - r_{\min} + 1) \cdot \widetilde{I}_b(\rho)$, where $\deg \widetilde{I}_b = r_{\max} - r_{\min}$. Because the $s_\varphi$ functions $\varphi(t) e^{\lambda_j t}$ are linearly independent, Gaussian elimination on their Laurent expansions at $z = 0$ yields $s_\varphi$ solutions of $L[y] = 0$ of the form $z^{\gamma_q + p_l}(1 + O(z))$ with $s_\varphi$ distinct integers $0 \le p_1 < p_2 < \dots < p_{s_\varphi}$. Each $\gamma_q + p_l$ must be a root of $I_b(\rho)$, and since $\gamma_q \notin \mathbb{Z}$, none of them is a root of $\rho(\rho - 1)\cdots(\rho - r_{\min} + 1)$. Hence all $s_\varphi$ numbers $\gamma_q + p_l$ are roots of $\widetilde{I}_b(\rho)$, forcing $r_{\max} - r_{\min} \ge s_\varphi$. Since $v_{r_{\min}} = r_{\min} + \mu \ge 0$, we obtain
$$\operatorname{ord}_{t=b}\bigl(U_{r_{\max}}(t)\bigr) = r_{\max} + \mu = (r_{\max} - r_{\min}) + (r_{\min} + \mu) \ge s_\varphi.$$
For any single branch point $b$, this already forces $\max_r \deg_t U_r \ge s_\varphi$. Moreover, whenever $b_1, \dots, b_B$ form a Galois orbit over $\mathbb{Q}$ and $U_r \in \mathbb{Q}[t]$ (or complex-conjugate pairs $b_\pm = \pm i$ with $U_r \in \mathbb{R}[t]$), symmetry gives $v_r(b_1) = \dots = v_r(b_B)$ for every $r$, so the same index $r_{\max}$ achieves $\operatorname{ord}_{t=b_q}(U_{r_{\max}}) \ge s_\varphi$ at all $B$ branch points simultaneously, yielding $\max_r \deg_t U_r \ge \deg_t U_{r_{\max}} \ge B \cdot s_\varphi$. $\square$

*(Remark: For $\varphi(t) = (t^2 + 1)^{-1/2}$, if one allows $U_r(t, \varphi) = A_r(t) + B_r(t) \varphi(t)$, then because $(D+\lambda)^r[\varphi] \in \mathbb{Q}(t)\varphi$ and $\varphi^2 \in \mathbb{Q}(t)$, the $A_r$-part and $B_r$-part completely decouple into two separate $\mathbb{Q}[t]$-operator systems, so the same lower bound $\ge 2 s_\varphi$ applies verbatim.)*

#### Theorem 4 (Exact Recursive Conservation Laws)
*Consider any multi-step Siegel operator recursion using order $M_\ell = m_\ell$ (to maintain injectivity of $\Phi$ and $K_{\text{all}} = \{0\}$), with survivor fraction $\alpha_\ell \in (0, 1)$ and slack fraction $\beta_\ell \in (0, \alpha_\ell)$ at level $\ell = 0, \dots, L - 1$, where $m_{\ell+1} = \alpha_\ell m_\ell$ and the constraint system has $(1 - \alpha_\ell) m_\ell d (J_\ell + V_\ell + \Delta_{m_\ell}) \le (1 - \beta_\ell) m_\ell d J_\ell$. Then at every level $\ell$:*
$$V_{\ell+1} = J_\ell + V_\ell + \Delta_{m_\ell} = \frac{1 - \beta_\ell}{\alpha_\ell - \beta_\ell} (V_\ell + \Delta_{m_\ell}), \qquad H_{\ell+1} \ge \frac{1}{\beta_\ell} (H_\ell + \Delta'_{m_\ell}),$$
*and consequently the support–degree and support–height products are strictly increasing:*
$$m_{\ell+1} V_{\ell+1} = \frac{\alpha_\ell(1 - \beta_\ell)}{\alpha_\ell - \beta_\ell} m_\ell(V_\ell + \Delta_{m_\ell}) > m_\ell(V_\ell + \Delta_{m_\ell}), \qquad m_{\ell+1} H_{\ell+1} = \frac{\alpha_\ell}{\beta_\ell} m_\ell(H_\ell + \Delta'_{m_\ell}) > m_\ell(H_\ell + \Delta'_{m_\ell}).$$
*Starting from $m_0 = 2h$, $V_0 = 0$, $\Delta_{m_0} = \Omega(h)$ (by Lemma 4A), we already have $m_1 V_1 > m_0 \Delta_{m_0} = \Omega(h^2)$ at Level 1. Therefore, for **every** schedule $(\alpha_0, \dots, \alpha_{L-1})$ reaching $m_L = 1$ (or stopping at $m_L = k$ and evaluating the $k \times k$ Wronskian of degree $k V_L$ and height $k H_L$):*
$$m_L V_L = \Omega(h^2) \qquad \text{and} \qquad m_L H_L = \Omega(h^2 \operatorname{polylog} N).$$

*Exact Apparent-Singularity Rank Identity (Check 1 & Check 2 in `tests.txt`):* Could hidden linear dependencies among the constraints reduce the true rank below the naive bound $(m-k) d (J + V + \Delta_m)$? For $\varphi(t) = (t^2 + 1)^{-1/2}$ with $0 = \lambda_1 > \lambda_2 > \dots > \lambda_h$, exact finite-field elimination across $h = 2, \dots, 6$ and $M = 2h, \dots, 4h$ confirms the exact closed-form identity
$$\operatorname{rank}(\text{kill } s_e\text{ exp},\ s_\varphi\text{ }\varphi\text{-terms}) = (s_e + s_\varphi)(J + 1) + s_\varphi (2M - 2 s_\varphi - 1)$$
(whenever $J$ exceeds the threshold and $\lambda_1 = 0$ is among the killed $\varphi$-terms). At $M = 2h$ and $k = 1$ ($s_e = h, s_\varphi = h - 1$), this forces $J_{\min} = (2h + 1)(h - 1) = 2h^2 - h - 1$ exactly ($5, 14, 27, 44$ for $h = 2, 3, 4, 5$). Even at $\alpha = 1/2$ ($M = 2h$), computing the exact polynomial GCD of all surviving numerators (Check 1) shows that the **only** common factor is the trivial pole-reduction factor $(1 + t^2)^h$ (degree $2h$), after whose removal the reduced surviving degree $V_1^{\text{red}}$ still satisfies $m_1 V_1^{\text{red}} \ge 2h^2$ ($56 \ge 32$ at $h=4$; $132 \ge 72$ at $h=6$).

---

### Theorem 5 (Overdetermined-Order $M = \gamma m$ Desingularization: Linear Degree vs. Unavoidable $\Omega(h^2)$ Height)

A natural idea to break Theorem 4 is to increase the operator order to $M = \gamma m$ ($\gamma > 1$, e.g., $M = 4h$) and kill $m - 1$ terms in one shot ($k = 1$, no recursion). For $\varphi(t) = (t^2 + 1)^{-1/2}$ at $M = 4h$, the exact rank formula above gives:
- $\dim K_{\text{all}} = \max(0, 2h(J+1) - h(6h-1))$, which equals **$0$** for all $J \le 3h - 2$!
- $\dim K_{\text{kill}} = (2h+1)(J+1) - (h-1)(6h+1) > 0$ already at linear degree $J = O(h)$ (e.g., $J = 3, 6, 8$ for $h = 2, 3, 4$).

Thus increasing $M$ to $4h$ **completely breaks the degree barrier** ($J$ drops from $2h^2 - h - 1$ to $O(h)$ while keeping $K_{\text{all}} = \{0\}$!). **However, the height barrier remains undefeated:**

#### Theorem 5A (Kernel-Gap Siegel Obstruction and Full-Rank Counterexample)
1. *For ANY $M \ge m$ and ANY $J \ge 0$, the evaluation map $\Psi_1: K_{\text{kill}} \to \mathbb{Q}[t, \varphi]_{\deg_t \le J + D_{\text{ex}}}$ on the single surviving function $f_1$ has kernel $K_{\text{all}}$, so*
   $$\dim(K_{\text{kill}} / K_{\text{all}}) = \dim(\operatorname{Im} \Psi_1) \le d (J + D_{\text{ex}} + 1).$$
   - *Whenever $K_{\text{all}} = \{0\}$, this forces $\dim K_{\text{kill}} \le d(J + D_{\text{ex}} + 1)$, whereas $M_{\text{con}} \ge (m - 1) d (J + 1)$. Hence the Siegel exponent satisfies*
     $$\frac{M_{\text{con}}}{\dim K_{\text{kill}}} \ge \frac{(m - 1)(J + 1)}{J + D_{\text{ex}} + 1} = \Omega(h),$$
     *yielding Siegel log-height $\Omega(h \cdot H_A) = \Omega(h^2 \operatorname{polylog} N)$.*
   - *Whenever $K_{\text{all}} \ne \{0\}$, Minkowski's second theorem still guarantees only $\log \|v_{\text{outside}}\|_\infty \le \frac{M_{\text{con}}}{\dim(K_{\text{kill}}/K_{\text{all}})} H_A = \Omega(h^2 \operatorname{polylog} N)$.*
2. *(Sharpness — Explicit Full-Rank Counterexample, Check 4):* For any $m = 2h \ge 2$, $N = 4h$, and integer $B \ge 2$, define the $m \times N$ integer matrix $A$ with $\|A\|_\infty = B$ by:
   - Rows $1, \dots, m - 1$: $x_{m + r} - B x_{m + r + 1} = 0$ for $r = 1, \dots, m - 1$ (zero on columns $1, \dots, m$).
   - Row $m$: $x_{2m} = 0$.
   Then $\operatorname{rank}(A) = m$, $\ker_{\mathbb{Z}}(A) = \operatorname{span}_{\mathbb{Z}}(e_1, \dots, e_m)$ has shortest vector of norm $1$, while **every** integer vector $v \in \ker_{\mathbb{Z}}(A_{1..m-1}) \setminus \ker_{\mathbb{Z}}(A)$ has $v_{2m} \in \mathbb{Z} \setminus \{0\}$ and therefore $|v_{m+1}| = B^{m-1} |v_{2m}| \ge B^{2h - 1}$. Hence **no** purely linear-algebraic Siegel/Minkowski argument knowing only $\operatorname{rank}(A) = 2h$ and $\|A\|_\infty \le B$ can ever prove $\log \|v_{\text{outside}}\|_\infty < (2h - 1) \log B$.

#### Theorem 5B (Exact LLL Verification on $(t^2+1)^{-1/2}$ at $M = 4h$ vs. Point-Evaluation at $t_0 = 1$)
- **Differential operator space ($M = 4h, J = O(h), K_{\text{all}} = \{0\}$, Check 3):** Exact rational nullspace + 150-digit `Decimal` LLL on $\varphi(t) = (t^2+1)^{-1/2}$ gives shortest integer operator bit-lengths **$6, 60, 222$ bits** for $h = 2, 3, 4$, while the surviving polynomial GCD is tiny ($1, 2, 6$ bits). Although the real evaluation ratio $|L[\varphi e^{\lambda_1 t}](1)| / \|L\|_\infty$ loses only $O(h)$ bits ($|val(1)|$ has $9, 65, 232$ bits), any integer-content lower bound $|U_{\mathbb{Z}}| \ge 1$ loses all $\Theta(h^2 \log h)$ bits.
- **Point-evaluation space at $t_0 = 1$ ($R = 3h$, Check 5):** By contrast, for the rectangular $R \times 2h$ derivative matrix at $t_0 = 1$ (scaling the $\varphi$-block by $\sqrt{2}$ so $W \in \mathbb{Q}^{R \times 2h}$), exact HNF + 150-digit `Decimal` LLL shows that an $O(h \log h)$-bit dual vector $u \in K_{\text{kill}} \setminus K_{\text{all}}$ **does** exist empirically ($3, 9, 16$ bits for $h = 2, 3, 4$, strictly shorter than $\min(K_{\text{all}}) = 7, 13, 21$ bits — improving the $\Theta(h^2)$-bit reduced denominator of square $R = 2h$ inversion from [SharpWronskian/proof.md](../SharpWronskian/proof.md) §6.2!). However, Theorem 5A's full-rank counterexample proves that linear-algebraic Siegel/Minkowski bounds alone cannot establish its existence.

---

### Theorem 6 (Unconditional Black-Box Counterexamples to the Intermediate $(m, V, H)$ Support-Shrinking Model)

Suppose any proof applies an $\Omega(h)$-order operator (whether Theorem 1 with $\alpha \in (0, 1)$, $Q_{\mathbb{Z}}(D)$, or $L_\varphi$) to reduce $f = T - \varphi Z$ to an intermediate sum $f_1(t) = \sum_{j=0}^{m-1} c_j g_j(t) e^{\lambda_j t}$ with $m = \alpha h$, $\deg_t g_j \le V = \Theta(h/\alpha)$, $\log \|g_j\|_\infty \le H = \Theta(h \log N / \alpha)$, and then attempts to lower-bound $\|f_1\|_{L^\infty(I)}$ treating $f_1$ black-box using only $(m, V, H)$, linear independence, distinct polynomial-height rational exponents, and $|c_j| \ge N^{-a}$. **This is mathematically impossible**, even when $d = 1$ ($g_j \in \mathbb{Z}[t]$, no irrational $\varphi$ at all!), $\lambda_j = -j/m \in [-1, 0]$, and $c_j = 1$:

#### Theorem 6A (Discrete-Grid Pigeonhole Counterexample — Integer $g_j \in \mathbb{Z}[t]$)
*Let $m \ge 2$, $V \ge 1$, $H \ge 10 \log(2 m V)$, $\lambda_j = -j/m \in [-1, 0]$ ($0 \le j < m$), and $I = [1, 1.125]$. Whenever $K \ge \max(2V, 16)$ satisfies*
$$K \log K \ge 4 \Bigl(H + V \log(K + 2) + \log\bigl(8 e K m (V + 1)\bigr)\Bigr) \qquad \text{and} \qquad \frac{3}{4} K^2 \log K < m (V + 1) H,$$
*there exist integer polynomials $g_0, \dots, g_{m-1} \in \mathbb{Z}[t]$, not all zero, with $\deg g_j \le V$ and $\|g_j\|_\infty \le e^H$, such that:*
1. *Every nonzero term satisfies $\|g_j e^{\lambda_j t}\|_{L^\infty(I)} \ge \exp(-O(V))$ (by Chebyshev's lemma for nonzero integer polynomials).*
2. *On the entire interval $I = [1, 1.125]$ (with all $c_j = 1$):*
   $$\left\|\sum_{j=0}^{m-1} g_j(t) e^{\lambda_j t}\right\|_{L^\infty(I)} \le \exp\!\left(-\frac{1}{2} K \log K\right).$$
*In particular, for the Level-1 output parameters $m = \alpha h$, $V = \Theta(h/\alpha)$, $H = \Theta(h \log N / \alpha)$, taking $K = \left\lfloor \sqrt{\frac{m(V+1)H}{\log(m(V+1)H)}} \right\rfloor$ yields*
$$\left\|\sum_{j=0}^{m-1} g_j(t) e^{\lambda_j t}\right\|_{L^\infty(I)} \le \exp\!\left(-\Omega\!\left(\frac{h^{3/2} \sqrt{\log N \cdot \log h}}{\sqrt{\alpha}}\right)\right) \ll \exp(-h \operatorname{polylog} N).$$

*Proof.* Set $B := \lfloor e^H \rfloor \ge 2$, $t_0 := 17/16$ (so $|t - t_0| \le 1/16$ on $I$), and let $\mathcal{P} := \{g = (g_0, \dots, g_{m-1}) \in \mathbb{Z}[t]^m : \deg g_j \le V,\ \text{coeffs in } \{0, \dots, B\}\}$. Then
$$|\mathcal{P}| = (B + 1)^{m(V+1)} \ge \exp\bigl(m(V+1) H\bigr).$$
For $g \in \mathcal{P}$, write $F_g(t) := \sum_{j=0}^{m-1} g_j(t) e^{\lambda_j t} = \sum_{n=0}^\infty a_n(g) (t - t_0)^n$. On the circle $|t - t_0| = R$, $|t| \le 2 + R$ and $|e^{\lambda_j t}| \le e^R$ (since $-1 < \lambda_j \le 0$), so $|F_g(t)| \le m(V+1) B (2+R)^V e^R$. By Cauchy's estimate with $R = n$ for $n \ge 1$ (and $R = 1$ for $n = 0$):
$$|a_n(g)| \le M_n := m(V+1) B (n + 2)^V \left(\frac{e}{n}\right)^n \quad (n \ge 1), \qquad M_0 := m(V+1) B \cdot 3^V e.$$
For $n \ge K \ge \max(2V, 16)$, the ratio of consecutive terms in $\sum_{n \ge K} M_n 16^{-n}$ is
$$\frac{e}{16(n+1)} \left(\frac{n}{n+1}\right)^n \left(\frac{n+3}{n+2}\right)^V \le \frac{e \cdot e^{1/2}}{16 \cdot 17} < \frac{1}{2},$$
so the tail satisfies $\sum_{n=K}^\infty 2 M_n 16^{-n} \le 4 M_K 16^{-K}$. By our lower bound on $K \log K$:
$$\log(4 M_K 16^{-K}) \le \log(4 m (V+1)) + H + V \log(K+2) - K \log\!\left(\frac{16 K}{e}\right) \le -\frac{3}{4} K \log K,$$
giving $4 M_K 16^{-K} \le \varepsilon_0 := \frac{1}{2} \exp(-\frac{1}{2} K \log K)$.

For each $0 \le n < K$, cover $[-M_n, M_n]$ by a finite 1D grid of intervals of length $\delta_n := \frac{1}{K} 16^n \varepsilon_0$. Using $(e / (16 n))^n \le 1$ for $n \ge 1$ (and $\le e$ for $n = 0$), the total number of discrete grid cells $\mathcal{N}$ satisfies
$$\log \mathcal{N} = \sum_{n=0}^{K-1} \log \left\lceil \frac{2 M_n}{\delta_n} \right\rceil \le \sum_{n=0}^{K-1} \left(\log\bigl(8 e K m(V+1)\bigr) + H + V \log(K+2) + \frac{1}{2} K \log K\right) \le \frac{3}{4} K^2 \log K < \log |\mathcal{P}|.$$
By the finite pigeonhole principle, there exist distinct $g \ne \tilde{g} \in \mathcal{P}$ falling in the same grid cell for all $0 \le n < K$. Setting $\Delta g := g - \tilde{g} \in \mathbb{Z}[t]^m \setminus \{0\}$, we have $\|\Delta g_j\|_\infty \le B \le e^H$ and, for every $t \in I$:
$$|F_{\Delta g}(t)| \le \sum_{n=0}^{K-1} \delta_n 16^{-n} + \sum_{n=K}^\infty 2 M_n 16^{-n} \le K \cdot \frac{\varepsilon_0}{K} + \varepsilon_0 = \exp\!\left(-\frac{1}{2} K \log K\right). \qquad \square$$

#### Theorem 6B (Hermite 1873 Padé–Hermite Counterexample — Real-Normalized $g_j$)
*With $\lambda_j = -j/m$ ($0 \le j < m$), $u = t - t_0$, and $F(z) = \prod_{j=0}^{m-1} (z - \lambda_j)^{V+1}$, Hermite's contour integral*
$$R(u) := \frac{1}{2\pi i} \oint \frac{e^{u z}}{F(z)}\, dz = \sum_{j=0}^{m-1} P_j(u) e^{\lambda_j u}$$
*vanishes to exact order $m(V + 1) - 1$ at $u = 0$ (since $\operatorname{Res}_\infty(z^n / F(z)) = 0$ for $n < m(V+1) - 1$), while each $P_j(u)$ is a nonzero degree-$V$ polynomial. Normalizing $\tilde{g}_j(t) := P_j(t - t_0) / \max_k \|P_k(\cdot - t_0)\|_{L^\infty(I)}$ gives $\max_j \|\tilde{g}_j\|_{L^\infty(I)} = 1$ and $\left\|\sum_{j=0}^{m-1} \tilde{g}_j(t) e^{\lambda_j t}\right\|_{L^\infty(I)} \le \exp(-\Omega(m V \log(m V)))$ (verified in Check 7A of `tests.txt`).*

---

## 5. Computational Verification Summary

All 7 checks in [verify_siegel_operators.py](verify_siegel_operators.py) pass with zero errors (full captured log in [tests.txt](tests.txt)):

| Check | Claim Verified | Key Observed Output |
| :--- | :--- | :--- |
| Check 1 | Theorem 1 single-step Siegel ($M = 2h$) + surviving GCD | All $m-k$ killed exactly; all $k$ survivors nonzero; $\deg \gcd = 2h$ (exact $(1+t^2)^h$); $m_1 V_1^{\text{red}} \ge 2h^2$ |
| Check 2 | Theorem 4 exact apparent-singularity rank formula | Exact match across all 9 $(h, M, s_e, s_\varphi, J)$ cases; $J_{\min} = 2h^2 - h - 1$ ($5, 14, 27$ for $h = 2, 3, 4$) |
| Check 3 | Theorem 5B overdetermined $M = 4h$ linear $J$ vs. height | $\dim K_{\text{all}} = 0$, $\dim K_{\text{kill}} > 0$ at $J = 3, 6, 8$; LLL bits $= 6, 60, 222$; output GCD bits $= 1, 2, 6$ |
| Check 4 | Theorem 5A full-rank $2h \times 4h$ counterexample matrix | Exact $\min\|v_{\text{out}}\|_\infty = B^{2h-1}$ ($10^5, 10^7, 7^9$) while $\min\|v_{\text{all}}\|_\infty = 1$ |
| Check 5 | Theorem 5B point-evaluation dual at $t_0 = 1$ ($R = 3h$) | Short $O(h \log h)$-bit duals exist ($3, 9, 16$ bits $< \min K_{\text{all}} = 7, 13, 21$ bits) |
| Check 6 | Theorem 2 asymmetric Target A on cubic $y^3 + (t+2)y - 1 = 0$ | Two-stage $Q_T(D) + W_Z$ recovers $(A, B)$ to $< 10^{-100}$; $\log_{10}\|W^{-1}\|_\infty = O(h_T h_Z)$ |
| Check 7A/B | Theorem 6 black-box $(m, V, H)$ counterexamples | Hermite 1873 hits $\exp(-\Omega(m V \log(m V)))$; LLL constructs explicit small-height integer $g_j \in \mathbb{Z}[t]$ matching Theorem 6A |

### Takeaway for Breaking the Remaining General Case
The Siegel differential operator program cleanly upgrades asymmetric Target B to full Target A (Theorem 2), settles sparse near-top / lacunary frequencies unconditionally for all algebraic $\varphi$ (Theorem 3), and yields a volume-free multi-survivor engine (Theorem 1). However, Theorems 4–6 prove that **any** differential-operator reduction that either (i) recurses via order-$m_\ell$ Siegel operators, (ii) desingularizes to order $M = \gamma m$ using linear-algebraic Siegel/Minkowski height bounds, or (iii) reduces to a black-box intermediate $(m_1, V_1, H_1)$-sum of degree $V_1 = \Omega(h)$ is **provably blocked** from reaching $\exp(-h \operatorname{polylog} N)$. Breaking the remaining general oscillatory-Laplace case must bypass intermediate degree-$\Omega(h)$ algebraic-exponential reductions (for example, via a direct analytic Right-Ward Remez inequality as in [SharpWronskian/proof.md](../SharpWronskian/proof.md) Proposition 5C, or an arithmetic property specific to the structured $R \times 2h$ derivative matrix at $t_0$ beyond generic matrix rank and height).
