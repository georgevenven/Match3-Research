# The 3-Scale Exact Quotient Core of Two-Layer Attention: Positive Collapses, $q$-adic Torsion, and Decisive Obstructions

## 1. Executive Summary & Verdict

We analyze the exact 3-scale physical softmax core identified as **Barrier 4** in [`sprint/AB/A6/proof.md`](../A6/proof.md) (and sharpened arithmetically in [`sprint/AB/A10/proof.md`](../A10/proof.md) Theorems F3–F4), assuming **characteristic-free `PlaneData`** (`PlaneExists (AlgebraicClosure F)` for every field $F$, as in [`sprint/Geometry/Certificate.lean`](../../Geometry/Certificate.lean) and [`sprint/Geometry/face.md`](../../Geometry/face.md)). To prevent notation collision, we write **$p_{\mathrm{bits}}$** for first-layer rounding bit-precision and **$q$** for prime moduli.

**Bottom-line verdict on the central question.**
Under characteristic-free `PlaneData`, an **unconditional-of-height** $r(p_{\mathrm{bits}} + \log n) = n^{\Omega(1)}$ theorem for **arbitrary** three positive real scales $\lambda_1 > \lambda_2 > \lambda_3 > 0$ with **arbitrary positive/negative real values** $v_\alpha \in \mathbb{R}$ **cannot be obtained** by any of the three candidate mechanisms—(1) reduction modulo small primes via $q$-adic deformation, (2) affine/Fermat interpolation in mixed characteristic on a large disjoint subcube, or (3) a low-degree exact or approximate mask killing only rare entries. We prove **five new positive theorems** that resolve every non-rigid, irrational, torsion-free $v_q(\lambda_2-\lambda_3) > v_q(N\lambda_3)$ (including $q \mid N$), rare-hole, and quantitative-height regime—paired with **six decisive counterexamples and obstructions** pinpointing exactly where each mechanism breaks down at the rigid $v = 1$ / $q$-torsion core.

| Regime / Mechanism | Verdict | Core Quantitative Result / Exact Obstruction |
|---|---|---|
| **Two-level rare $(\lambda_1, \lambda_2)$** OR **non-rigid / irrational $\lambda_2/\lambda_3 \notin \mathbb{Q}$** (arbitrary real $v_\alpha$, no height bound) | **PROVED** (Thm 1, §3) | $r(p_{\mathrm{bits}} + \log n) + \log N = \Omega(n)$ under `PlaneData` over $\overline{\mathbb{Q}}$ (deforms $(a,b)\to(1,0)$ whenever $\dim W = 2$, automatic if $\lambda_2/\lambda_3 \notin \mathbb{Q}$) |
| **Extended mod-$q$ collapse when $q \mid N$ and $\lambda_2-\lambda_3$ has only prime factors in $N$** | **PROVED** iff $q \mid v$ & $e_q = 0$ (Thm 2, §4) | Dividing by $g=\gcd(N\lambda_3, \lambda_2-\lambda_3)$ gives $(u,v)$; whenever $v_q(\lambda_2-\lambda_3) > v_q(N\lambda_3)$ **and** $q$-adic torsion $e_q=0$, $r(p_{\mathrm{bits}}+\log n)+\log N = \Omega(n)$ over $\overline{\mathbb{F}}_q$ |
| **Rare-hole mixed-char Fermat interpolation** (even at $v = 1$, e.g. $\lambda_2=2, \lambda_3=1$) | **PROVED** (Thm 3, §5) | If $e_q = 0$ and $U^{\otimes k_1}(H_q) \le \frac{1}{2} 3^{-k_2}$, then $K_q\cdot(r(p_{\mathrm{bits}}+\log n)+\log N) = \Omega(k_2)$ ($K_q \le q-1$); $T$-copy OR amplification gives zero gain over $T=1$ |
| **Quantitative height fallback** ($v_\alpha \in \frac{1}{Q}\mathbb{Z}$ or $\lambda_1$-sum gap $\eta_1 > 0$, $|v_\alpha|\le V$; **explicitly restricted partial**) | **PROVED — COMPLETE FOR ALL 3 SCALES** (Thm 4, §6) | For **arbitrary** real $\lambda_1 > \lambda_2 > \lambda_3 > 0$ (incl. $v=1$, $q\mid N$, full rank $2^n$): $2r(p_{\mathrm{bits}}+\log_2(2n+2)) + \log_2(32 N^3 V^2/\eta_1) = \Omega(n)$ under `PlaneData` (removes both $\lambda_1 > NVQ\lambda_2$ and $\log(\lambda_2/\lambda_3)$ from `A10` Thm F4) |
| **Mechanism (1): $q$-adic deformation & naive rational-point mod-$q$** | **REFUTED** (Obs. 1–3, §7) | (i) Explicit $\{0,1\}$-row system with rigid $\dim W_{\mathbb{Q}_q} = 1$ blocks all $q$-adic scale deformations; (ii) explicit $r=1, p_{\mathrm{bits}}=1$ `RowRead` $PG(2,q)$ counterexample forces $q$-adic torsion $e_q = 1$ even when $q \mid v, q \nmid u$ (blocking `A10` F3 for real $v_\alpha$!); (iii) repeated-staircase $Z$ collapses $P \bmod q = Z \bmod q = 1[x=\bar{y}]$ ($\mathrm{Factors}_{\mathbb{F}_q}(1,1)$) simultaneously for all $q \mid Q_0$ at $v=1$ |
| **Mechanism (2): Mixed-char affine interpolation on a disjoint subcube** | **REFUTED** (Obs. 4, §7) | $Z_2 = |x| + 1[\mathrm{int}(x)\le\mathrm{int}(y)]$ hits a consecutive interval of length $\ge k'$ (hence $0 \bmod q$ for every $q \le k'$) on **100%** of $k'$-subcubes, while $q > k'$ makes degree $q-1$ vacuous; mixed-char $q$-division destroys $\mathbb{Z}_{(q)}$-integrality of `Factors` |
| **Mechanism (3): Low-degree exact or approximate mask killing rare entries** | **REFUTED** (Thm 5 & Obs. 5, §8) | For $Z_1 = |x \cap y|$ ($U^{\otimes n}(Z_1 \ge 1)=0$): every exact mask obeys $\gamma_2(M) \ge (2/\sqrt{3})^n \mathbb{E}[M]$; via an explicit positive-on-$\mathrm{DISJ}$ Sherstov pattern-matrix dual $W_{\mathrm{Sh}}$ ($\|W_{\mathrm{Sh}}\|_1=1$, $\gamma_2^*(W_{\mathrm{Sh}})\le 2^{-\Omega(\sqrt{n})}$), every $\varepsilon$-approximate mask obeys $\gamma_2(M) = 2^{\Omega(\sqrt{n})}$, matching Chebyshev degree $s=\Theta(\sqrt{N}\log(V\lambda_2/\lambda_3))$ in an exact $\sqrt{n}$ vs. $\sqrt{N}$ stalemate at $N=\Theta(n)$ |
| **3-Scale Compilation & Arbitrary Quotient Decoder Separation** | **PROVED** (Thm 6 & §9) | Any unbounded-coefficient table for $(2N+Z_2)(1-\mathrm{DISJ}_n)$ supported on $\mathrm{DISJ}_n=0$ compiles into 3-scale physical softmax ($\lambda_2=2,\lambda_3=1,|v_\alpha|\le 2$); arbitrary quotient decoders collapse to $r=0$ (1 scale) for $1[t=0]$, $r=1, p_{\mathrm{bits}}=1$ (3 scales) for $1[t>1/2]$, and $\mathsf{ETHR}\circ\mathsf{ETHR}$ for $1[t\neq 0]$ |

All eight exact rational/modular theorems, RREF nullspaces, $PG(2,q)$ torsion witnesses, exhaustive subcube checks, Sherstov Gram identities, and compilation instances are audited with 100% exact arithmetic in [`verify_three_scales.py`](verify_three_scales.py) (8/8 passing; full output in [`tests.txt`](tests.txt)).

---

## 2. Exact 3-Scale Quotient Model and Reduction to the Affine Core

Let $X = Y = \{0,1\}^n$, $N = O(n)$ rows with states $R_1, \dots, R_N : X \times Y \to \Sigma$ ($|\Sigma| \le 2 \cdot 2^{r p_{\mathrm{bits}}}$), and $M \le 4N \cdot 2^{2r p_{\mathrm{bits}}}$ pair-state indicators $I_\alpha = 1_{E_\alpha}$ ($\alpha = (j,\sigma,\tau) \in [M]$). By [`sprint/Geometry/Records.lean`](../../Geometry/Records.lean) (`RowRead.cell`, `read_cost`), every $I_\alpha$ admits a $\{0, 1, -1\}$-valued `Factors` factorization over $\mathbb{Z}$—hence over **every** field $\mathbb{F}$—of degree $(2n+2)^{2r}$, and any linear combination $\sum_{\alpha=1}^M c_\alpha I_\alpha$ over $\mathbb{F}$ satisfies $\mathrm{Factors}(\cdot, D, D)$ with
$$D := 4N \cdot (2^{p_{\mathrm{bits}}+1}(n+1))^{2r}, \qquad \log_2 D = O\big(r(p_{\mathrm{bits}} + \log n) + \log N\big).$$
In the **3-scale physical softmax** model, each $\alpha \in [M]$ is assigned a weight $w_\alpha \in \{\lambda_1, \lambda_2, \lambda_3\}$ ($\lambda_1 > \lambda_2 > \lambda_3 > 0$ arbitrary positive reals, partitioning $[M] = \mathcal{S}_1 \sqcup \mathcal{S}_2 \sqcup \mathcal{S}_3$) and an arbitrary real value $v_\alpha \in \mathbb{R}$ (positive or negative; we track explicitly whenever a bound $|v_\alpha| \le V$ is used). Setting $Z_t := \sum_{\alpha \in \mathcal{S}_t} I_\alpha \in \{0, 1, \dots, N\}$ ($Z_1 + Z_2 + Z_3 \equiv N$) and $f_\alpha := w_\alpha v_\alpha \in \mathbb{R}$, the exact quotient equation is:
$$Z = \lambda_1 Z_1 + \lambda_2 Z_2 + \lambda_3 Z_3, \qquad P = \sum_{\alpha=1}^M f_\alpha I_\alpha = Z \cdot \mathrm{DISJ}_n \qquad \text{EXACTLY on } X \times Y. \tag{1}$$

### Reduction to the 2-Parameter Affine Core on $\mathcal{C}_1$
Assume $|v_\alpha| \le V$ (only needed for Case 1 below; Case 2 needs no bound $V$). Set $k_1 := \lfloor 0.05 n \rfloor$ and $\delta_1 := \frac{1}{2 M \cdot 3^{k_1}}$.
- **Case 1 ($\lambda_1$ is $U^{\otimes n}$-common: $\exists \alpha^* \in \mathcal{S}_1$ with $U^{\otimes n}(E_{\alpha^*}) \ge \delta_1$).** By `A6` Theorem 4c Case 1, $\mathbb{E}_{U^{\otimes n}}[P] \ge \lambda_1 \delta_1$ while $\gamma_2(P) \le M V \lambda_1 (2n+2)^{2r}$; cancelling $\lambda_1$ yields $r(p_{\mathrm{bits}} + \log n) + \log(VN) = \Omega(n)$ **unconditionally** (no `PlaneData`, no height bound).
- **Case 2 ($\lambda_1$ is $U^{\otimes n}$-rare: $\forall \alpha \in \mathcal{S}_1,\, U^{\otimes n}(E_\alpha) < \delta_1$).** By `A6` Theorem 4b(1), there exists a disjointness-preserving coordinate restriction $\rho_1$ leaving $k_1 = \lfloor 0.05 n \rfloor$ free coordinates such that on $\mathcal{C}_1 := \mathcal{C}_{\rho_1} \cong \{0,1\}^{k_1} \times \{0,1\}^{k_1}$, $Z_1 \equiv 0$ on $\mathcal{C}_1 \cap \mathrm{DISJ}_{k_1}$. Thus $Z|_{\mathcal{C}_1 \cap \mathrm{DISJ}_{k_1}} = N \lambda_3 + (\lambda_2 - \lambda_3) Z_2$, giving the **affine core equation**:
  $$P|_{\mathcal{C}_1}(x, y) = \sum_{\alpha=1}^M f_\alpha I_\alpha(x, y) = \big(a^* + b^* Z_2(x, y)\big) \cdot \mathrm{DISJ}_{k_1}(x, y) \qquad \forall (x, y) \in \{0,1\}^{k_1} \times \{0,1\}^{k_1}, \tag{CORE}$$
  with $a^* = N\lambda_3 > 0$, $b^* = \lambda_2 - \lambda_3 > 0$, and arbitrary real $f_\alpha \in \mathbb{R}$ (since $\lambda_1$ may still fire and cancel on $\mathcal{C}_1 \cap \{\mathrm{DISJ}_{k_1} = 0\}$).

---

## 3. Theorem 1: Two-Level Rare Elimination & Non-Rigid / Irrational Scale Collapse

Define the homogeneous $\mathbb{Q}$-linear solution space of `(CORE)` in the $2 + M$ variables $(a, b, f_1, \dots, f_M)$:
$$\mathcal{V}_{\mathrm{core}} := \Big\{(a, b, f) \in \mathbb{R}^{2+M} : \sum_{\alpha=1}^M f_\alpha I_\alpha(x, y) = \big(a + b Z_2(x, y)\big)\mathrm{DISJ}_{k_1}(x, y)\ \ \forall (x, y) \in \mathcal{C}_1\Big\},$$
and let $W := \pi_{a,b}(\mathcal{V}_{\mathrm{core}}) \subseteq \mathbb{R}^2$ be its projection onto $(a, b)$. Because $I_\alpha, Z_2, \mathrm{DISJ}_{k_1}$ are integer-valued, $\mathcal{V}_{\mathrm{core}}$ and $W$ are **defined over $\mathbb{Q}$**, and $(a^*, b^*) \in W \setminus \{0\}$ gives $\dim W \in \{1, 2\}$.

### Theorem 1 (Two-Level Rare & Non-Rigid / Irrational Collapse, No Height Bound)
Assume `PlaneData` over $\overline{\mathbb{Q}}$ and `(CORE)` with **arbitrary real** $f_\alpha \in \mathbb{R}$ (positive and negative, no bound on $|v_\alpha|$ or arithmetic height). In either of the following two regimes:
1. **(Two-level rare $\lambda_2$):** On $\mathcal{C}_1$, every $\alpha \in \mathcal{S}_2$ satisfies $U^{\otimes k_1}(E_\alpha) < \frac{1}{2 M \cdot 3^{k_2}}$ where $k_2 := \lfloor 0.05 k_1 \rfloor = \lfloor 0.0025 n \rfloor$; or
2. **(Non-rigid core / irrational scale ratio):** $\dim W = 2$ — which holds **automatically whenever $\lambda_2 / \lambda_3 \notin \mathbb{Q}$**,

we have:
$$r\big(p_{\mathrm{bits}} + \log_2(2n+2)\big) + \log_2(2N) = \Omega(n).$$

**Proof.**
1. Apply `A6` Theorem 4b(1) a second time inside $\mathcal{C}_1$ to the family $\{E_\alpha : \alpha \in \mathcal{S}_2\}$, yielding a $k_2$-dimensional disjoint subcube $\mathcal{C}_2 \subseteq \mathcal{C}_1$ on which $Z_2 \equiv 0$ on $\mathcal{C}_2 \cap \mathrm{DISJ}_{k_2}$ (while $Z_1 \equiv 0$ persists from $\mathcal{C}_1$). Hence $Z|_{\mathcal{C}_2 \cap \mathrm{DISJ}_{k_2}} \equiv N\lambda_3$ is constant, so $(N\lambda_3)^{-1} P|_{\mathcal{C}_2} = \mathrm{DISJ}_{k_2}$ has $\mathrm{Factors}_{\mathbb{R}}(\mathrm{DISJ}_{k_2}, D, D)$. `Certificate.lean` (`degree_bound`) yields $\log_2 D = \Omega(k_2) = \Omega(n)$.
2. If $\lambda_2 / \lambda_3 \notin \mathbb{Q}$, then $a^*/b^* = N / (\lambda_2/\lambda_3 - 1) \notin \mathbb{Q}$. Every 1-dimensional $\mathbb{Q}$-rational subspace of $\mathbb{R}^2$ has rational slope, so $(a^*, b^*) \in W$ forces $\dim W = 2$, i.e., $W = \mathbb{R}^2$. Therefore $(1, 0) \in W$: there exists $f^{(0)} \in \mathbb{Q}^M$ such that $\sum_{\alpha=1}^M f_\alpha^{(0)} I_\alpha = \mathrm{DISJ}_{k_1}$ **exactly** on $\mathcal{C}_1$. (Equivalently, any $\mathbb{Q}$-linear functional $\psi : \mathbb{R} \to \mathbb{Q}$ with $\psi(a^*) = 1, \psi(b^*) = 0$ maps $P|_{\mathcal{C}_1}$ directly to $\mathrm{DISJ}_{k_1}$.) Thus $\mathrm{Factors}_{\mathbb{Q}}(\mathrm{DISJ}_{k_1}, D, D)$, and `degree_bound` over $\overline{\mathbb{Q}}$ yields $\log_2 D = \Omega(k_1) = \Omega(n)$. $\square$

*(Remark: Without even restricting to $\mathcal{C}_1$ or bounding $|v_\alpha|$, the same $\mathbb{Q}$-linearity argument on the full 3-scale space $W_3 = \pi_{\lambda_1,\lambda_2,\lambda_3}(\mathcal{V}_3) \subseteq \mathbb{R}^3$ gives $r(p_{\mathrm{bits}}+\log n)+\log N = \Omega(n)$ whenever $(1,1,1) \in W_3$, in particular whenever $1, \lambda_1/\lambda_3, \lambda_2/\lambda_3$ are $\mathbb{Q}$-linearly independent.)*

---

## 4. Theorem 2: Extended Mod-$q$ Collapse When $q \mid N$ and $\lambda_2-\lambda_3$ Has Only Prime Factors in $N$

When $\dim W = 1$, $W$ is a 1-dimensional $\mathbb{Q}$-rational line $W = \mathbb{R} \cdot (u, v)$ for a **unique coprime pair** $(u, v) \in \mathbb{Z}_{>0}^2$ ($\gcd(u, v) = 1$) satisfying
$$\frac{u}{v} = \frac{a^*}{b^*} = \frac{N \lambda_3}{\lambda_2 - \lambda_3}.$$
In particular, $\lambda_2 / \lambda_3 = p_2 / p_3 \in \mathbb{Q}_{>0}$ ($\gcd(p_2, p_3) = 1$), and writing $g := \gcd(N p_3, p_2 - p_3)$ gives
$$u = \frac{N p_3}{g}, \qquad v = \frac{p_2 - p_3}{g}.$$
Since $(u, v) \in W(\mathbb{Q})$, **rational-point reduction** guarantees that the affine fiber
$$\mathcal{F}(u, v) := \Big\{f \in \mathbb{Q}^M : \sum_{\alpha=1}^M f_\alpha I_\alpha = (u + v Z_2)\mathrm{DISJ}_{k_1} \text{ on } \mathcal{C}_1\Big\}$$
is nonempty. For each prime $q$, define the **$q$-adic torsion exponent** of the core:
$$e_q := \min_{f \in \mathcal{F}(u, v)} \max\Big(0,\; -\min_{\alpha \in [M]} v_q(f_\alpha)\Big) \in \mathbb{Z}_{\ge 0}.$$
Equivalently, $e_q = 0$ if and only if $(u + v Z_2)\mathrm{DISJ}_{k_1} \in \mathrm{span}_{\mathbb{Z}_{(q)}}\{I_1, \dots, I_M\}$ on $\mathcal{C}_1$.

### Theorem 2 (Extended Mod-$q$ Collapse — Valid Even When $q \mid N$ and $\mathrm{rad}(\lambda_2-\lambda_3) \mid N$)
Assume characteristic-free `PlaneData` and `(CORE)` in the rigid rational regime $\dim W = 1$ with coprime $(u, v)$. Suppose there exists a prime $q$ such that:
1. $v_q(p_2 - p_3) > v_q(N p_3)$ (equivalently $q \mid v$ and $q \nmid u$); **and**
2. $e_q = 0$ (no $q$-adic denominator torsion in $\mathcal{F}(u, v)$).

Then, **even if $q \mid N$ and every prime factor of $\lambda_2 - \lambda_3$ divides $N$** (and even for $q = 2$),
$$r\big(p_{\mathrm{bits}} + \log_2(2n+2)\big) + \log_2(2N) = \Omega(n).$$

**Proof.**
By $e_q = 0$, pick $f \in \mathcal{F}(u, v) \cap \mathbb{Z}_{(q)}^M$. Since every $I_\alpha$ has a $\{0, 1, -1\}$-valued `Factors` factorization over $\mathbb{Z}$ of degree $(2n+2)^{2r}$, the matrix $P_{\mathrm{red}} := \sum_{\alpha=1}^M f_\alpha I_\alpha$ has a $\mathbb{Z}_{(q)}$-valued `Factors` factorization of degree $D$. Reducing modulo $q$ gives $\mathrm{Factors}_{\mathbb{F}_q}(P_{\mathrm{red}} \bmod q, D, D)$ with
$$P_{\mathrm{red}} \bmod q \equiv (u + v Z_2)\mathrm{DISJ}_{k_1} \equiv u \cdot \mathrm{DISJ}_{k_1} \pmod q.$$
Since $\gcd(u, v) = 1$ and $q \mid v$, we have $u \not\equiv 0 \pmod q$; scaling by $u^{-1} \in \mathbb{F}_q^\times$ yields $\mathrm{Factors}_{\mathbb{F}_q}(\mathrm{DISJ}_{k_1}, D, D)$. Applying `Certificate.lean` (`degree_bound`, which natively handles both odd $q$ via `odd_bound` and $q = 2$ via `trit_slice`) gives $\log_2 D = \Omega(k_1) = \Omega(n)$. $\square$

*(Concrete example verified in `Test 3A`: $N = 6$, $\lambda_2 = 5$, $\lambda_3 = 1$. Here $\lambda_2 - \lambda_3 = 4$ has **only** the prime factor $2$, and $2 \mid N = 6$, so `A10` Theorem F3 Corollary fails as stated; yet $v_2(4) = 2 > 1 = v_2(6)$, so $g = 2$, $(u, v) = (3, 2)$, and $(P/2) \bmod 2 = \mathrm{DISJ}_{k_1}$ whenever $e_2 = 0$.)*

---

## 5. Theorem 3: Rare-Hole Mixed-Characteristic Affine/Fermat Interpolation & $T$-Copy Equivalence

What if $q \nmid v$ (which is forced for **every** prime $q$ when $v_q(p_2 - p_3) \le v_q(N p_3)$ for all $q$, i.e., $v = 1$, such as $\lambda_2 = 2, \lambda_3 = 1$)? For any prime $q$ with $e_q = 0$, define the **mod-$q$ hole set** on $\mathcal{C}_1$:
$$H_q := \Big\{(x, y) \in \mathcal{C}_1 \cap \mathrm{DISJ}_{k_1} : u + v Z_2(x, y) \equiv 0 \pmod q\Big\}.$$

### Theorem 3 (Rare-Hole Subcube Interpolation & $T$-Copy OR Non-Amplification)
Assume characteristic-free `PlaneData` and `(CORE)` with $e_q = 0$ for a prime $q$.
1. **(Positive Rare-Hole Bound.)** If $U^{\otimes k_1}(H_q) \le \frac{1}{2} 3^{-k_2}$ for some $k_2 \in \{1, \dots, k_1\}$, then there exists a $k_2$-dimensional disjointness-preserving subcube $\mathcal{C}_2 \subseteq \mathcal{C}_1$ avoiding $H_q$ completely ($H_q \cap \mathcal{C}_2 \cap \mathrm{DISJ}_{k_2} = \varnothing$). Letting $K_q := |\{(u + v Z_2) \bmod q \text{ on } \mathcal{C}_2 \cap \mathrm{DISJ}_{k_2}\}| \le q - 1$, we obtain:
   $$K_q \cdot \big(r(p_{\mathrm{bits}} + \log_2(2n+2)) + \log_2(2N)\big) = \Omega(k_2).$$
   In particular, taking $k_2 = \lfloor \log_3(1 / (2 U^{\otimes k_1}(H_q))) \rfloor$ yields $\log_2 D = \Omega\!\big(\frac{\log(1 / U^{\otimes k_1}(H_q))}{\min(q-1, K_q)}\big)$.
2. **(Exact Non-Amplification of $T$-Copy OR over $\mathbb{F}_q$.)** Let $A_q := (P_{\mathrm{red}} \bmod q) \odot (u + v Z_2)^{\odot (q-2)} = \mathbf{1}[u+vZ_2 \not\equiv 0 \pmod q]\cdot \mathrm{DISJ}_{k_1}$ over $\mathbb{F}_q$ (with $\mathrm{Factors}_{\mathbb{F}_q}(A_q, D^{q-1}, D^{q-1})$). If one embeds $T$ copies via disjointness-preserving restrictions $\rho_1, \dots, \rho_T$ of dimension $k'$, assuming uniform conditional hole probability $\le \eta$, covering all $3^{k'}$ disjoint pairs by $M_{\mathrm{OR}} := 1 - \prod_{t=1}^T (1 - A_q|_{\mathcal{C}_{\rho_t}})$ requires $T \ge \frac{k' \ln 3}{\ln(1/\eta)}$ and yields `Factors` degree $(2D)^{qT}$, giving the **identical** bound
   $$\log_2(2D) = \Omega\!\left(\frac{k'}{q T}\right) = \Omega\!\left(\frac{\ln(1/\eta)}{q}\right)$$
   — **zero asymptotic advantage** over $T = 1$ on dimension $k_2 = \lfloor \log_3(1/(2\eta)) \rfloor$.

**Proof.**
(1) Draw $\rho_2 \sim U^{\otimes (k_1 - k_2)}$ on $\mathcal{C}_1$; exactly as in `A6` Theorem 4b, $\mathbb{E}_{\rho_2}[|H_q \cap \mathcal{C}_{\rho_2} \cap \mathrm{DISJ}_{k_1}|] = 3^{k_2} U^{\otimes k_1}(H_q) \le \frac{1}{2} < 1$, so some $\mathcal{C}_2$ avoids $H_q$. Over $\mathbb{F}_q$, the degree-$(K_q - 1)$ Lagrange polynomial $g_q \in \mathbb{F}_q[t]$ with $g_q(z) = z^{-1}$ on the $K_q$ nonzero residues (or $t^{q-2}$ when $K_q = q-1$) satisfies $g_q(u + v Z_2) \odot (P_{\mathrm{red}} \bmod q) = \mathrm{DISJ}_{k_2}$ on $\mathcal{C}_2$ with `Factors` degree $\le 2 D^{K_q}$; `degree_bound` over $\overline{\mathbb{F}}_q$ gives $K_q \log_2 D = \Omega(k_2)$.
(2) Immediate by comparing $q T \log_2(2D) \ge c k'$ with $T = \lceil \frac{k' \ln 3}{\ln(1/\eta)} \rceil$. $\square$

---

## 6. Theorem 4: Complete 3-Scale Quantitative Height Fallback (Explicitly Restricted Partial)

We now show that adding **any** quantitative additive precision bound on $v_\alpha$ (such as a discrete grid $v_\alpha \in \frac{1}{Q}\mathbb{Z}$) completely resolves **all** three arbitrary real scales $\lambda_1 > \lambda_2 > \lambda_3 > 0$ under `PlaneData`—strictly eliminating both the $\lambda_1 > N V Q \lambda_2$ gap hypothesis and the $\log(\lambda_2/\lambda_3)$ loss of `A10` Theorem F4.

### Theorem 4 (Complete 3-Scale Quantitative Height Fallback under `PlaneData`)
Let $P = Z \cdot \mathrm{DISJ}_n$ be a 3-scale physical softmax instance with **completely arbitrary** positive real scales $\lambda_1 > \lambda_2 > \lambda_3 > 0$ (arbitrary dynamic range, full rank $2^n$, arbitrary prime factors including $v = 1$ and $q \mid N$) and $|v_\alpha| \le V$. Suppose the nonzero $\lambda_1$-sums $P_1(x,y) = \sum_{j : w_j(x,y)=\lambda_1} v_j(x,y)$ satisfy a minimum nonzero gap
$$\eta_1 := \min\big\{|P_1(x, y)| : (x, y) \in X \times Y,\ P_1(x, y) \neq 0\big\} > 0$$
(in particular, $\eta_1 \ge 1/Q$ whenever $v_\alpha \in \frac{1}{Q}\mathbb{Z}$). Then under `PlaneData` over $\overline{\mathbb{R}}$:
$$2r\big(p_{\mathrm{bits}} + \log_2(2n+2)\big) + \log_2\!\left(\frac{32 N^3 V^2}{\eta_1}\right) = \Omega(n).$$

**Proof.**
Set $k_1 := \lfloor 0.05 n \rfloor$, $\delta_1 := \frac{1}{2M \cdot 3^{k_1}}$, $k_2 := \lfloor 0.05 k_1 \rfloor = \lfloor 0.0025 n \rfloor$, and $\delta_2 := \frac{1}{2M \cdot 3^{k_2}}$.
- **Level 1 ($\lambda_1$ common on $\{0,1\}^n$):** If $\exists \alpha \in \mathcal{S}_1$ with $U^{\otimes n}(E_\alpha) \ge \delta_1$, `A6` Theorem 4c Case 1 gives $r(p_{\mathrm{bits}}+\log n) + \log(NV) = \Omega(n)$ unconditionally (exponent $(1 - 0.55\log_2 3) n > 0.1282 n$).
- **Level 2 ($\lambda_1$ rare on $\{0,1\}^n$):** Restrict to $\mathcal{C}_1$ of dimension $k_1$ where $Z_1 \equiv 0$ on $\mathcal{C}_1 \cap \mathrm{DISJ}_{k_1}$.
  - *Subcase 2a ($\lambda_2$ is $U^{\otimes k_1}$-common on $\mathcal{C}_1$: $\exists \alpha^* \in \mathcal{S}_2$ with $U^{\otimes k_1}(E_{\alpha^*}) \ge \delta_2$):*
    Then $\mathbb{E}_{U^{\otimes k_1}}[P|_{\mathcal{C}_1}] = \mathbb{E}_{U^{\otimes k_1}}[Z|_{\mathcal{C}_1}] \ge \lambda_2 \delta_2$. Now split on the magnitude of $\lambda_1$:
    - *If $\lambda_1 > \frac{N V \lambda_2}{\eta_1}$:* On $\mathcal{C}_1 \cap \{\mathrm{DISJ}_{k_1} = 0\}$, $0 = P = \lambda_1 P_1 + P_{\le \lambda_2}$ with $|P_{\le \lambda_2}| \le N V \lambda_2$, so $|P_1| \le N V \lambda_2 / \lambda_1 < \eta_1$, forcing $P_1 \equiv 0$ by definition of $\eta_1$. Since $Z_1 \equiv 0$ on $\mathcal{C}_1 \cap \mathrm{DISJ}_{k_1}$, $P_1 \equiv 0$ identically on all of $\mathcal{C}_1$, so $P|_{\mathcal{C}_1} = P_{\le \lambda_2}|_{\mathcal{C}_1}$ and $\gamma_2(P|_{\mathcal{C}_1}) \le M V \lambda_2 (2n+2)^{2r}$.
    - *If $\lambda_1 \le \frac{N V \lambda_2}{\eta_1}$:* Directly $\gamma_2(P|_{\mathcal{C}_1}) \le M V \lambda_1 (2n+2)^{2r} \le \frac{M N V^2 \lambda_2}{\eta_1} (2n+2)^{2r}$.

    In **both** sub-subcases, applying `zeros.md` eq. (1) on $\mathcal{C}_1$ and **cancelling $\lambda_2$** (with zero appearance of $\lambda_3$!) yields:
    $$\left(\frac{2}{\sqrt{3}}\right)^{k_1} 3^{-k_2} \le \frac{2 M^2 N V^2}{\eta_1} (2n+2)^{2r},$$
    whose left-hand side has $\log_2 \ge 0.1282 k_1 > 0.0064 n$, giving the stated bound unconditionally!
  - *Subcase 2b ($\lambda_2$ is $U^{\otimes k_1}$-rare on $\mathcal{C}_1$):* By Theorem 1(1), restricting to $\mathcal{C}_2 \subseteq \mathcal{C}_1$ of dimension $k_2$ makes $Z|_{\mathcal{C}_2 \cap \mathrm{DISJ}_{k_2}} \equiv N\lambda_3$ constant, and `PlaneData` gives $r(p_{\mathrm{bits}}+\log n) + \log N = \Omega(k_2) = \Omega(n)$ (with exponent $\frac{\sqrt{5}-2}{2}(\log_2 3) \cdot 0.0025 n > 0.000467 n$). $\square$

---

## 7. Decisive Counterexamples & Obstructions to Mechanisms (1) and (2)

We now prove four explicit obstructions demonstrating why **neither** $q$-adic deformation / mod-$q$ reduction **nor** mixed-characteristic subcube interpolation can establish an unconditional-of-height $r(p_{\mathrm{bits}}+\log n) = n^{\Omega(1)}$ bound on `(CORE)` when $v_\alpha \in \mathbb{R}$ are arbitrary.

### Obstruction 1 (Algebraic Rigidity $\dim W_{\mathbb{Q}_q} = 1$ Defeats $q$-adic Scale Deformation)
Because $\mathcal{V}_{\mathrm{core}}$ is defined by integer linear equations, for every prime $q$ the $q$-adic solution projection satisfies $\dim_{\mathbb{Q}_q}(W_{\mathbb{Q}_q}) = \dim_{\mathbb{Q}}(W_{\mathbb{Q}}) = \dim_{\mathbb{R}}(W)$. Whenever $\dim W = 1$ (e.g., $W = \mathrm{span}\{(u, v)\}$), **every** solution over $\mathbb{R}$, $\mathbb{Q}$, or $\mathbb{Q}_q$ satisfies $a / b = u / v$, so the $q$-adic valuation gap $v_q(b) - v_q(a) = v_q(v) - v_q(u)$ is **strictly invariant** under all deformations in $\mathcal{V}_{\mathrm{core}}(\mathbb{Q}_q)$.

**Explicit $\{0, 1\}$-Row Realization (`Test 2`):** Partition the domain into 6 disjoint regions $(A, B, C_1, C_2, C_3, C_4)$ with $\mathrm{DISJ} = (1,1,0,0,0,0)$ and $Z_2\cdot\mathrm{DISJ} = (0,1,0,0,0,0)$, and take the 6 binary row states $v_1 = (1,1,0,1,0,0)$, $v_2 = (1,0,1,1,0,0)$, $v_3 = (0,1,0,0,1,1)$, $v_4 = (0,0,1,0,1,1)$, $v_5 = (0,0,0,1,1,0)$, $v_6 = (0,0,0,1,0,1)$ together with all 6 complements $\mathbf{1} - v_j$ (12 state indicators). Every indicator is orthogonal to $n = (3, -2, -2, -1, 1, 1)$ (since $n \cdot \mathbf{1} = 0$). Exact RREF verifies:
$$2 v_1 + v_3 - v_5 - v_6 = (2, 3, 0, 0, 0, 0) = (2 + Z_2)\mathrm{DISJ}, \qquad n \cdot \mathrm{DISJ} = 1 \neq 0 \implies \mathrm{DISJ} \notin \mathrm{span}_{\mathbb{Q}}\{I_\alpha\},$$
hence $\dim W = 1$ with rigidly forced ratio $a : b = 2 : 1$ over every field of characteristic $0$.

### Obstruction 2 (Row-State $q$-adic Torsion $e_q \ge 1$ Defeats Naive Rational-Point Reduction Even When $q \mid v$!)
`A10` Theorem F3 assumed **integer** numerators $f_\alpha \in \mathbb{Z}$. When $v_\alpha \in \mathbb{R}$ are arbitrary reals, rational-point reduction yields $f \in \mathcal{F}(u, v) \subseteq \mathbb{Q}^M$—and **`RowRead` indicators are NOT totally unimodular**!

**Explicit `RowRead` Counterexample (`Test 3B`):** For any prime $q$, let $L_1, \dots, L_v$ ($v = q^2 + q + 1$) be the lines of the projective plane $PG(2, q)$ embedded in $\{0, 1\}^k \setminus \{0^k\}$ ($k = \lceil \log_2(v + 1) \rceil$). Define $v$ rows with $r = 1, p_{\mathrm{bits}} = 1$ monotone rounded means $R_j(x, y) := 1[x \in L_j]$ ($A_j(x) = 1[x \in L_j], B_j = 0, C_j = D_j = 1$) and receiver $R_{\mathrm{recv}}(x, y) = y$. For each fixed column $y$, the available indicators span $\mathcal{M} = \mathrm{span}_{\mathbb{Z}}\{\mathbf{1}, 1_{L_1}, \dots, 1_{L_v}\}$, whose $(v+1)\times(v+1)$ incidence matrix $G$ has $\det(G) = \pm (q+1) q^{(q^2+q)/2} \neq 0$. Thus every target $(u + v_{\mathrm{scale}} Z_2)\mathrm{DISJ}_k$ admits a **unique** rational solution $f \in \mathbb{Q}^M$, yet:
- For any point $P_1 \in PG(2, q)$, the unique expansion $e_{P_1} = \frac{1}{q+1}\sum_{P_1 \in L_j} 1_{L_j} - \frac{1}{q(q+1)}\sum_{P_1 \notin L_j} 1_{L_j}$ has forced $q$-adic valuation $-1$;
- Specifically at $k = 3$ ($PG(2, 2)$, Fano plane, $\det G = -24$), on column $y = 111$, $\mathrm{DISJ}_3(\cdot, 111) = e_{000} = \mathbf{1} - \frac{1}{3}\sum_{j=1}^7 1_{L_j}$ forces **$e_3 = 1$** for $(u, v) = (7, 3)$ ($3 \mid v, 3 \nmid u$); and on column $y = 110$, $\mathrm{DISJ}_3(\cdot, 110) = e_{000} + e_{001} = \mathbf{1} - \frac{1}{2}\sum_{P_1 \notin L_j} 1_{L_j}$ forces **$e_2 = 1$** for $(u, v) = (7, 2)$ ($2 \mid v, 2 \nmid u$).

Clearing denominators multiplies the right-hand side by $q^{e_q}$, collapsing $P_{\mathrm{red}} \bmod q$ identically to **$0 \equiv 0 \pmod q$**! Hence `A10` Theorem F3 does **not** extend to arbitrary real $v_\alpha$ via rational-point reduction without assuming $e_q = 0$. (The exact same obstruction blocks dividing integer numerators by $g = \gcd(N\lambda_3, \lambda_2 - \lambda_3)$ when $q \mid g$.)

### Obstruction 3 (Simultaneous Multi-Prime Collapse to $\mathrm{Factors}_{\mathbb{F}_q}(1, 1)$ at $v = 1$)
Take $\lambda_2 = 2, \lambda_3 = 1$ ($v = 1$), any primorial $Q_0 = \prod_{q \le B} q \le N/2$ with $Q_0 \mid N$, and the valid $r = 1, p_{\mathrm{bits}} = 2$ row-count denominator
$$Z(x, y) := N + 1[x = \bar{y}] + Q_0 \sum_{j=1}^m 1[\pi_j(x) \le \pi_j(y)] \qquad \big(m = \lfloor (N - 1)/Q_0 \rfloor\big).$$
Over $\mathbb{Q}$, $Z$ has full rank $2^k$ and $\gcd(N, 1) = 1$; yet simultaneously for **every** prime $q \mid Q_0$ (`Test 4` verifies $Q_0 = 6, q \in \{2, 3\}$ at $k = 3, 4$),
$$Z \bmod q = 1[x = \bar{y}], \qquad P \bmod q = 1[x = \bar{y}] \cdot \mathrm{DISJ}_k = 1[x = \bar{y}],$$
a permutation matrix with **$\mathrm{Factors}_{\mathbb{F}_q}(P \bmod q, 1, 1)$** and **$\mathrm{Factors}_{\mathbb{F}_q}(Z \bmod q, 1, 1)$**. No argument inspecting $(P \bmod q, Z \bmod q)$ over $\mathbb{F}_q$ for any single prime $q \mid Q_0$ can derive any nontrivial lower bound.

### Obstruction 4 (Universal Subcube Hole-Hitting & Mixed-Char Division Non-Integrality)
Take $Z_2(x, y) := |x| + 1[\mathrm{int}(x) \le \mathrm{int}(y)]$ ($N = k + 1$, $\lambda_2 = 2, \lambda_3 = 1$, $v = 1$). On **every** $k'$-dimensional disjointness-preserving coordinate subcube $\mathcal{C}_{\rho'}$ (with fixed $x$-weight $w_0$ and fixed $y$-base $y_0$), fixing the free bits of $y$ to $0^{k'}$ leaves all $x' \in \{0,1\}^{k'}$ disjoint from $y_0$. Along any monotone chain $0^{k'} = x^{(0)} < x^{(1)} < \dots < x^{(k')} = 1^{k'}$, $|x^{(t)}| = w_0 + t$ increases by $+1$ per step while $1[\mathrm{int}(x^{(t)}) \le \mathrm{int}(y_0)]$ is non-increasing (changes by $0$ or $-1$). Hence $Z_2(x^{(t)}, y_0)$ changes by $0$ or $+1$ at every step, hitting **every integer** in $\{w_0 + 1, \dots, w_0 + k'\}$—a consecutive interval of length $k'$ (`Test 5A` exhaustively verifies 100% of all $90, 540, 135$ subcubes for $(k,k') \in \{(5,3),(6,3),(6,4)\}$). Consequently:
- For **every** prime $q \le k'$, $N + Z_2 \equiv 0 \pmod q$ is hit on **every** $k'$-subcube (blocking Theorem 3);
- For **every** prime $q > k'$, Fermat interpolation $(P \bmod q) \odot (N + Z_2)^{\odot(q-2)}$ has degree $q - 1 \ge k'$, making $(q - 1)\log D = \Omega(k')$ vacuous;
- Attempting mixed-characteristic division $\frac{1 - (N+Z_2)^{q-1}}{q} P$ fails to pass to $\mathbb{F}_q$ because dividing a sum $\sum_\alpha f_\alpha I_\alpha$ divisible by $q$ does not preserve $\mathbb{Z}_{(q)}$-integrality of individual `Factors` terms (Obstruction 2).

---

## 8. Theorem 5 & Obstruction 5: Low-Degree Masks and the $\sqrt{n}$ vs. $\sqrt{N}$ Stalemate

We now settle Mechanism (3)—low-degree exact or approximate masks $M(x, y)$ killing the heavy/rare set $\{Z_1 \ge 1\}$ so that $Q := P_{\le \lambda_2} \cdot M$ approximates $Z \cdot \mathrm{DISJ}_n$.

### Theorem 5 (Positive-on-$\mathrm{DISJ}$ Sherstov Pattern-Matrix Dual $W_{\mathrm{Sh}}$)
Let $n = 8m$ and $d = \lfloor \frac{1}{4}\sqrt{m} \rfloor$. Embed Alice's $x \in \{0,1\}^{4m}$ into $X(x) \in \{0,1\}^{8m}$ via $b \mapsto (b, 1-b)$ and Bob's $(V, w) \in [4]^m \times \{0,1\}^m$ into $Y(V, w) \in \{0,1\}^{8m}$ by placing one $1$ per 8-bit block at slot $(V_j, w_j)$, so that $\mathrm{DISJ}_{8m}(X(x), Y(V, w)) = \mathrm{NOR}_m(x|_V \oplus w)$. Let $\psi : \{0, \dots, m\} \to \mathbb{R}$ be a dual polynomial for $\mathrm{NOR}_m$ of pure high degree $> d$ with $\|\psi\|_1 = 1$ and $\psi(0) > 1/3$, set $\Psi(z) := \psi(|z|)/\binom{m}{|z|}$, and define on the embedded submatrix ($|A| = 2^{4m}, |B| = 2^{3m}$):
$$W_{\mathrm{Sh}}(x, (V, w)) := \frac{1}{2^{6m}} \Psi(x|_V \oplus w).$$
Then:
1. $\|W_{\mathrm{Sh}}\|_1 = 1$, with $\sum_{\mathrm{DISJ}=0} |W_{\mathrm{Sh}}| = 1 - \psi(0) < \frac{2}{3}$;
2. **Constant strict positivity on $\mathrm{DISJ}_{8m} = 1$:** $W_{\mathrm{Sh}}(x, (V, w)) = \frac{\psi(0)}{2^{6m}} > 0$ identically on all disjoint pairs, with total mass $\psi(0) > \frac{1}{3}$;
3. **Exponential dual decay:** $\gamma_2^*(W_{\mathrm{Sh}}) \le \sqrt{|A||B|}\,\|W_{\mathrm{Sh}}\|_{\mathrm{op}} \le 2^{-(d+1)} = 2^{-\Omega(\sqrt{n})}$.

**Proof.**
For each $z \in \{0,1\}^m$, exactly $4^m \cdot 2^{4m} = 2^{6m}$ pairs $(x, (V,w))$ satisfy $x|_V \oplus w = z$, giving (1) and (2). Expanding $W_{\mathrm{Sh}} = 2^{-6m}\sum_{|S| > d} \widehat{\Psi}(S) P_S$ with $P_S(x, (V,w)) = (-1)^{\langle x|_V \oplus w, S \rangle}$ and $|\widehat{\Psi}(S)| \le 2^{-m}\|\Psi\|_1 = 2^{-m}$, distinct $P_S, P_{S'}$ have mutually orthogonal row and column spaces ($P_S P_{S'}^\top = 0$ and $P_S^\top P_{S'} = 0$), and $P_S P_S^\top = 2^m 4^{m-|S|} \sum_{T \in \mathcal{T}_S} \chi_T \chi_T^\top$ has nonzero eigenvalues identically equal to $2^{7m - 2|S|}$ (`Test 7` verifies both identities exactly at $m = 2$). Hence $\|W_{\mathrm{Sh}}\|_{\mathrm{op}} \le 2^{-6m} \cdot 2^{-m} \cdot 2^{\frac{7}{2}m - (d+1)} = 2^{-\frac{7}{2}m - (d+1)}$; multiplying by $\sqrt{|A||B|} = 2^{\frac{7}{2}m}$ proves (3). $\square$

### Obstruction 5 (Exact Mask Impossibility & Approximate Mask $\sqrt{n}$ vs. $\sqrt{N}$ Stalemate)
Take the maximally rare heavy count $Z_1(x, y) = |x \cap y| = \sum_{i=1}^n x_i y_i$ (`A6` Barrier 3: $U^{\otimes n}(Z_1 \ge 1) = 0$, $\{Z_1 \ge 1\} = \{\mathrm{DISJ}_n = 0\}$).
1. **Exact masks ($M = 0$ on $Z_1 \ge 1$):** Any exact mask $M$ is already supported on $\mathrm{DISJ}_n = 1$, hence obeys $\gamma_2(M) \ge (2/\sqrt{3})^n |\mathbb{E}_{U^{\otimes n}}[M]|$ unconditionally (and exponential `Factors` under `PlaneData` if $M \in \mathbb{F}_q^\times$ on $\mathrm{DISJ}_n = 1$).
2. **Approximate masks ($M = 1$ on $Z_1 = 0$, $|M| \le \varepsilon$ on $Z_1 \ge 1$):** For $Q_{\mathrm{approx}} := P_{\le \lambda_2} \cdot M$ to beat $\|W_{\mathrm{Sh}}\|_1 = 1$, we only need $\varepsilon = \frac{\lambda_3}{8 V \lambda_2}$ (polynomial, not exponential!). The degree-$s$ Chebyshev mask $g(Z_1) = T_s\!\big(\frac{N+1-2Z_1}{N-1}\big) / T_s\!\big(\frac{N+1}{N-1}\big)$ achieves $|g(t)| \le \varepsilon$ on $[1, N]$ at degree $s = \Theta\!\big(\sqrt{N} \log\frac{V\lambda_2}{\lambda_3}\big)$ with $\log_2 \gamma_2(g(Z_1)) = O(s \cdot r(p_{\mathrm{bits}} + \log n))$. Yet:
   - By Theorem 5 applied directly to $M$ (for $\varepsilon \le 1/4$), **every** $\varepsilon$-approximate mask for $Z_1 = |x \cap y|$ must satisfy $\gamma_2(M) \ge \frac{1/3 - 2\varepsilon/3}{\gamma_2^*(W_{\mathrm{Sh}})} = 2^{\Omega(\sqrt{n})}$;
   - Conversely, because Chebyshev $g(|x \cap y|)$ achieves $\gamma_2(g) = 2^{O(\sqrt{n})}$ (since $\gamma_2(\frac{n+1-2|x\cap y|}{n-1}) \le 3$), **no** constant-$\ell_1$ dual $W$ can achieve $\gamma_2^*(W) < 2^{-O(\sqrt{n})}$.
   - Thus comparing $\log \gamma_2(g(Z_1)) = \Theta(\sqrt{N} \log\frac{V\lambda_2}{\lambda_3}\cdot r(p_{\mathrm{bits}}+\log n))$ against $\log(1/\gamma_2^*(W_{\mathrm{Sh}})) = \Theta(\sqrt{n})$ hits an **exact $\sqrt{n}$ vs. $\sqrt{N}$ stalemate** whenever $N = \Theta(n)$! (And against the exact dual $W^{\otimes n}$ of `zeros.md`, $\|W^{\otimes n}\|_1 = (7/6)^n$ forces $\varepsilon \le (6/7)^n$, requiring Chebyshev degree $s = \Theta(n\sqrt{N}) = \Theta(n^{3/2}) \gg N$.)

---

## 9. Theorem 6 & Sharp Distinction: Rational-Point Reduction vs. Height Fallback vs. Arbitrary Quotient Decoder

### Theorem 6 (3-Scale Compilation Barrier at $v = 1$)
Suppose $h_1, \dots, h_N \in \{0,1\}^{2^n \times 2^n}$ are row-state indicators with $Z_2 = \sum_{j=1}^N h_j$, and suppose $(2N + Z_2)(1 - \mathrm{DISJ}_n) = -\sum_{j=1}^N c_j(R_{\mathrm{recv}}, R_j)$ holds exactly with arbitrary real $|c_j| \le C_{\max}$, where every nonzero table entry $c_j(\sigma, \tau) \neq 0$ occurs only on $\mathrm{DISJ}_n = 0$. Then there exists an exact **3-scale physical softmax** instance on $2N$ rows with scales $\lambda_1 = \max(3, C_{\max}),\, \lambda_2 = 2,\, \lambda_3 = 1$ ($v = 1$) and **bounded values $|v_j| \le 2$** satisfying $P = Z \cdot \mathrm{DISJ}_n$ exactly.

**Proof.** On rows $1, \dots, N$, assign $(w_j, v_j) = (2, 3/2)$ when $h_j = 1$ and $(1, 2)$ when $h_j = 0$, giving $Z^{(1)} = N + Z_2$ and $P^{(1)} = 2N + Z_2$. On rows $N+1, \dots, 2N$, assign $(w_{N+j}, v_{N+j}) = (1, 0)$ when $c_j = 0$ and $(\lambda_1, c_j/\lambda_1)$ when $c_j \neq 0$ ($|v_{N+j}| \le 1$). On $\mathrm{DISJ}_n = 1$, all $c_j = 0$, so $Z = P = 2N + Z_2$; on $\mathrm{DISJ}_n = 0$, $P = (2N + Z_2) + \sum_{j=1}^N c_j = 0$ (`Test 8A` verifies at $n = 3, C_{\max} = 10^{15}$, full rank $8$). $\square$

Note that in Theorem 6, $v_{N+j} = c_j / \lambda_1$ has precision gap $\eta_1 = O(1/\lambda_1)$—explaining why **Theorem 4** requires $\log(1/\eta_1) = o(n)$ and why removing $\eta_1$ reduces directly to ruling out unbounded-coefficient $\Theta(n)$-valued support-only representations of $(2N + Z_2)\mathrm{DISJ}_n$ (the exact frontier of [`sprint/SpectralSupport/REPORT.md`](../../SpectralSupport/REPORT.md) §6.3).

### Three-Way Structural Separation

| Framework | Hypothesis on $P, Z$ and Output | What It Proves (under `PlaneData`) | Exact Failure / Collapse Boundary |
|---|---|---|---|
| **1. Rational-Point Reduction** | Exact quotient $P = Z \cdot \mathrm{DISJ}_n$, arbitrary real $\lambda_1,\lambda_2,\lambda_3$ and arbitrary real $v_\alpha$ (no height bound) | Solves all non-rigid / irrational $\lambda_2/\lambda_3 \notin \mathbb{Q}$ (Thm 1), all torsion-free $v_q(\lambda_2-\lambda_3) > v_q(N\lambda_3)$ incl. $q \mid N$ (Thm 2), and rare-hole $H_q$ (Thm 3) with $\Omega(n)$ | Blocked at rigid $\dim W = 1$ when $v = 1$ (Obs. 1, 3, 4) or $e_q \ge 1$ for every $q \mid v$ (Obs. 2, $PG(2,q)$) |
| **2. Quantitative Height Fallback** *(explicitly restricted partial)* | Exact quotient $P = Z \cdot \mathrm{DISJ}_n$, $|v_\alpha| \le V$, discrete $\lambda_1$-sum gap $\eta_1 > 0$ (e.g. $v_\alpha \in \frac{1}{Q}\mathbb{Z}$) | **Completely solves ALL 3 arbitrary real scales** $\lambda_1 > \lambda_2 > \lambda_3 > 0$ (incl. $v=1$, $q \mid N$, full rank $2^n$) with $2r(p_{\mathrm{bits}}+\log n) + \log(N^3 V^2/\eta_1) = \Omega(n)$ (Thm 4) | Vacuous once $1/\eta_1 \ge 2^{\Omega(n)}$ (e.g. $O(1/\lambda_1)$ cancellation precision in Thm 6) |
| **3. Arbitrary Quotient Decoder** | $D(P(x,y)/Z(x,y)) = \mathrm{DISJ}_n(x,y)$ for a nonlinear decoder $D : \mathbb{R} \to \{0,1\}$ | **No general lower bound possible** (`Test 8B`): | (a) $D(t)=1[t=0]$: solved at **$r=0, p_{\mathrm{bits}}=0$, 1 scale** ($Z \equiv n, P = |x\cap y|$); (b) $D(t)=1[t>1/2]$: solved at **$r=1, p_{\mathrm{bits}}=1$, 3 scales**, $|v|\le 1$, error $\varepsilon$ arbitrary (`A6` CEx 1); (c) $D(t)=1[t\neq 0]$: **equivalent to unrestricted support-only $P$ / $\mathsf{ETHR}\circ\mathsf{ETHR}$** even at 1 scale $Z \equiv N$ |

---

## 10. Exact Audit Summary ([`verify_three_scales.py`](verify_three_scales.py) / [`tests.txt`](tests.txt))

Running `python3 sprint/AB/ThreeScales/verify_three_scales.py` passes **8/8** pure-stdlib exact rational/modular tests:
1. **Test 1:** Exact $\mathbb{Q}(\sqrt{2})$ arithmetic verifying $\dim W = 2$ and $\mathbb{Q}$-linear projection recovering $\mathrm{DISJ}_2$ (Theorem 1).
2. **Test 2:** Exact RREF on 12 $\{0,1\}$-row indicators over 6 regions verifying $\dim W = 1$, forced $a:b = 2:1$, $(2+Z_2)\mathrm{DISJ} \in \mathrm{span}_{\mathbb{Q}}$, $\mathrm{DISJ} \notin \mathrm{span}_{\mathbb{Q}}$ (Obstruction 1).
3. **Test 3:** (A) Exact mod-2 collapse $(P/2) \bmod 2 = \mathrm{DISJ}_3$ at $N=6, \lambda_2=5, \lambda_3=1$ ($q=2 \mid N$, $\mathrm{rad}(\lambda_2-\lambda_3)=\{2\} \subset \mathrm{rad}(N)$) with rank $8$ and $7$ real values (Theorem 2); (B) Exact unique solutions for $PG(2,2)$ (`RowRead`, $\det=-24$) at $q \in \{2, 3\}$ and $PG(2,5)$ ($32\times 32$) at $q=5$ verifying forced $e_q = 1$ and $0 \bmod q$ collapse (Obstruction 2).
4. **Test 4:** Exact verification at $k = 3, 4$ that $Z = 12 + 1[x=\bar{y}] + 6\cdot 1[x\le y]$ has full rank $2^k$ over $\mathbb{Q}$ yet collapses simultaneously to $Z \bmod q = P \bmod q = 1[x=\bar{y}]$ ($\mathrm{Factors}_{\mathbb{F}_q}(1,1)$) for both $q = 2$ and $q = 3$ (Obstruction 3).
5. **Test 5:** (A) Exhaustive check over all $90, 540, 135$ disjointness-preserving $k'$-subcubes for $(k,k') \in \{(5,3),(6,3),(6,4)\}$ confirming 100% hit $0 \bmod q$ for all primes $q \le k'$ (Obstruction 4); (B) Exact mod-3 rare-hole subcube witness ($U(H_3) = 1/81 < 1/18$) recovering $\mathrm{DISJ}_2 \bmod 3$ (Theorem 3).
6. **Test 6:** Exact verification of Theorem 4's threshold $NVQ\lambda_2$, $\lambda_3$-free cancellation ratio $NV^2 Q$, and two-level exponents ($0.12827 n$, $0.00641 n$, $0.000468 n$).
7. **Test 7:** Exact rational verification of $W_{\mathrm{Sh}}$ for $(m,d) \in \{(2,0),(2,1),(3,1),(4,1)\}$, including exact $P_S^\top P_{S'} = 0$ orthogonality and $(P_S^\top P_S)^2 = 2^{7m-2|S|} P_S^\top P_S$ at $m=2$, confirming $\|W_{\mathrm{Sh}}\|_1 = 1$, constant positivity on $\mathrm{DISJ}$, and $\gamma_2^*(W_{\mathrm{Sh}}) \le 2^{-(d+1)}$ (Theorem 5 & Obstruction 5).
8. **Test 8:** Exact 3-scale compilation at $n=3$ ($C_{\max} = 10^{15}$, scales $\{10^{15}, 2, 1\}$, $|v|\le 2$, rank $8$) and exact separation of the three arbitrary quotient decoders (Theorem 6 & §9).
