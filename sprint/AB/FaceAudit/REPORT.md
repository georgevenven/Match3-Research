# Adversarial Referee Report: `sprint/Geometry/face.md`

**Target:** [`sprint/Geometry/face.md`](../../Geometry/face.md) (Parts 1–3, Consequence / Uniform Dichotomy, and dependence on [`sprint/Geometry/Certificate.lean`](../../Geometry/Certificate.lean))  
**Independent Verification Suite:** [`audit_face.py`](audit_face.py) | **Full Execution Log:** [`tests.txt`](tests.txt)

---

## 1. Verdict

**Sound — no fatal errors found.** All three parts of the theorem and the uniform dichotomy $\log_2(2rab)=\Omega(n)$ hold over **every** field (including characteristic $2$), for small $m$, under partial rank-$r$ completions on $\operatorname{supp}(R_n)$, and with arbitrarily many vanishing intermediate rows $h(z)=0$ or $B(z,y)=0$. Notably, this unconditionally closes the non-annihilation gap (NA) left open in [`sprint/AB/A3/REPORT.md`](../A3/REPORT.md) §7 (including A3's Adversary 3).

However, we identify:
1. **Two strict quantitative improvements:**
   - **Eliminating $2^i$ from (2):** Direct $(S\setminus T)$-fiber compression tightens (2) to $\operatorname{Factors}(R_m,\, ar\sum_{i=0}^d\binom{m}{i},\, b)$, saving a $2^d$ factor in row degree (strictly realized on explicit instances) and improving the uniform dichotomy constant by **12.5%–13.0%**.
   - **Doubling the low-rank exponent ($2.00\times$):** For $\log_2 r = o(n)$, taking $m=\lfloor n/2\rfloor$ with Hoeffding $d = \lceil\sqrt{\frac{n}{2}\ln(r\sqrt{2(n+1)})}\rceil$ doubles $\liminf \frac{\log_2(ab)}{n}$ from $\gamma/4$ to $\gamma/2$ — which we prove is an **exact barrier** for this fiber-polynomial paradigm even at $r=2$.
2. **Exact `Certificate.lean` dependencies and caveats:** `Certificate.lean` is conditional on `A : PlaneData (AlgebraicClosure F)` (supplied externally in `Main.lean`), genuinely requires a field extension ($\ge \mathbb{F}_4$) in char $2$, relies critically on charging only the product $(a'b')^2$ for asymmetric $(a',b')$, and is vacuous at small $m \le 8$ (odd char) / $m \le 11$ (all char).
3. **Two minor editorial nitpicks:** notation collision on $m$ in line 66 (subset size vs. head width) and implicit $n \ge 4$ range for $m=\lfloor n/4\rfloor \ge 1$ in line 58.

---

## 2. Adversarial Audit of Parts 1–3

### Part 1 (One face with a common linear functional)
- **Witness independence:** For distinct $m$-sets $S \ne S'$, $x^S = [n]\setminus S \notin F_{S'}$. Hence bad-set witnesses $f_S \in \mathcal{L}$ satisfy $f_{S'}(x^S) = \delta_{S,S'} f_S(x^S)$ (diagonal and invertible over every field). Thus $\#\text{bad} \le \dim\mathcal{L} \le r\sum_{i=0}^{m-d-1}\binom{n}{i} < \binom{n}{m}$.
- **Extension over finite/arbitrary fields:** For a good $S$, $\ker(\rho|_{\mathcal{L}}) \subseteq \ker(\operatorname{ev}_{x^S})$ for restriction $\rho:\mathcal{L}\to \mathbb{F}^{\{0,1\}^n\setminus F_S}$. Factoring $\operatorname{ev}_{x^S}$ through $\rho$ and extending to $\mathbb{F}^{\{0,1\}^n\setminus F_S}$ works over every finite or infinite field with no genericity or field extension.
- **Edge cases & sharpness:**
  - Since $r\ge 1$ and $0\le d < m$, the LHS of (1) is $\ge 1$, automatically forcing $1 \le m \le n-1$.
  - Works cleanly at $d=0$ (forcing constant $h(z)\equiv u(x^S)$) and $m=1$ (condition $r < n$).
  - Only a rank-$r$ completion on $\operatorname{supp}(R_n)$ is used: $x^S \cap \iota(y) = \varnothing$ for all $y \subseteq S$, and $W$ is never queried on intersecting pairs in Part 2.
  - **Sharpness (Test 3C):** Taking $u_j(x) = 1 - x_j$ on a $(n,m,d+1)$-covering design makes **all** $\binom{n}{m}$ sets $S$ bad once (1) is violated (verified at $n=4, m=2, d=0, r=4$ over $\mathbb{F}_2$: $6/6$ bad sets).

### Part 2 (Low degree after grouping rows)
- **Möbius identity in all characteristics (incl. char 2):**
  $$\sum_{J\subseteq T}(-1)^{|T|-|J|} h(1_J) = (-1)^{|T|}\sum_x \lambda_x u(x)\prod_{i\in S\setminus T}(1-x_i)$$
  holds identically over every field, including $\mathbb{F}_2$ and $\mathbb{F}_4$ (since $1-1=0$ and $(1-x_i)=\mathbf{1}[x_i=0]$ in char 2). For $|T|>d$, $|S\setminus T| < m-d$, so expanding $\prod_{i\in S\setminus T}(1-x_i)$ lies in $\mathcal{L}$ and is annihilated by $\lambda$.
- **Sparse fiber compression & vanishing rows:** For each $z\subseteq S$, $h(z)\in\operatorname{span}\{u(x):x|_S=z\}\subseteq \mathbb{F}^r$ is a combination of $\le r$ fiber vectors $u(x)$ (or $0$ vectors if $h(z)=0$). Because $R_n(x,\iota(y)) = R_m(z,y)$ is constant on the fiber $\{x:x|_S=z\}$, replacing the sum by this $\le r$-term basis combination preserves $B(z,y) = R_m(z,y)\langle h(z), v(\iota(y))\rangle$ identically for all $y\subseteq S$, giving $\operatorname{Factors}(B, ra, b)$.

### Part 3 (Eliminate the polynomial)
- **Monomials intersecting $y$ & vanishing intermediate rows:** Restricting $p_y(z)=\langle h(z), v(\iota(y))\rangle$ to $z_y=0$ yields $q_y$ of degree $\le d$ with nonzero constant term $q_y(0)=W(x^S,\iota(y))\ne 0$. Hence an inclusion-maximal nonzero monomial $T(y)\subseteq S\setminus y$ ($|T(y)|\le d$) with $c_y\ne 0$ always exists — even if $h(z)=0$ for most $z\ne 0$, or even if $B(z,y)=0$ for **every** nonzero disjoint row $z$ in column $y$ (verified in Test 2B with $q_y = \prod_{i\in S\setminus y}(1-z_i)$ and simultaneous nonzero intersecting monomials).
- **Exact finite difference:** Since $T(y)\cap y=\varnothing$, $R_m((z\setminus T(y))\cup J, y) = R_m(z,y)$ is constant over $J\subseteq T(y)$; on $z\cap y=\varnothing$, $\sum_{J\subseteq T}(-1)^{|T|-|J|}(w\cup J)^A = w^{A\setminus T}\mathbf{1}[T\subseteq A]$ in every characteristic, leaving only $A=T(y)$ by maximality.

---

## 3. Strict Improvements to the Sparsity Bound and Exponents

### Improvement 1: Eliminating $2^i$ via direct $(S\setminus T)$-fiber compression
In `face.md`, Part 2 compresses each $S$-fiber to $\le r$ rows (forming $B$), and Part 3 then sums $2^{|T|}$ rows of $B$, yielding row degree $ar\sum_{i=0}^d 2^i \binom{m}{i}$. Instead, commute the difference past the fiber sum **before** basis compression. For each $T\subseteq S$ ($|T|\le d$) and $w\subseteq S\setminus T$:
$$g_{T,w} := \sum_{J\subseteq T}(-1)^{|T|-|J|} h(w\cup J) = (-1)^{|T|+|w|}\sum_{x:\, x|_{S\setminus T}=w} \lambda_x u(x) \in \operatorname{span}_{\mathbb{F}}\{u(x) : x|_{S\setminus T} = w\} \subseteq \mathbb{F}^r.$$
Choose a basis $\{u(x) : x\in P_{T,w}\}$ ($|P_{T,w}|\le r$) writing $g_{T,w} = \sum_{x\in P_{T,w}} \alpha_{T,w,x} u(x)$. For any column $y$ with $T(y)=T$, we have $\iota(y)\subseteq S\setminus T$, so $x\cap \iota(y) = (z\setminus T)\cap y = z\cap y$ is **still constant** across the entire $(S\setminus T)$-fiber! Stacking labels $(T,\ell)$ with
$$U'(z,(T,\ell)) = \sum_{x\in P_{T,z\setminus T}} \alpha_{T,z\setminus T,x} U(x,\ell), \qquad V'(y,(T,\ell)) = \mathbf{1}[T=T(y)]\, c_y^{-1} V(\iota(y),\ell)$$
recovers $R_m$ identically over every field (including char $2$) and proves:
$$\operatorname{Factors}\!\left(R_m,\ ar\sum_{i=0}^d \binom{m}{i},\ b\right). \tag{2'}$$
This eliminates the $2^d$ overhead ($2^{m H_2(\delta)}$ vs. $2^{m(H_2(\delta)+\delta)}$). Test 3A demonstrates a **strict realized separation** over $\mathbb{F}_5$ ($n=6,m=3,d=2,r=2,a=1$): original `face.md` uses `32` nonzeros (bound `38`), exceeding even our new theoretical upper bound `14` (realized `12`).

### Improvement 2: Doubling the low-rank exponent ($m=\lfloor n/2\rfloor$) & exact $r=2$ barrier
Let $\gamma_{\text{odd}} = \frac{\sqrt{5}-2}{2} \approx 0.118034$ (`odd_bound`) and $\gamma_{\text{all}} = \frac{(\sqrt{5}-2)\log_2 3}{4} \approx 0.093540$ (`degree_bound`, incl. char 2).
- **Low-rank ($\log_2 r = o(n)$):** `face.md` fixes $m=\lfloor n/4\rfloor$, losing $75\%$ of the bits ($\log_2(ab)/n \ge \gamma/4$). Taking $m=\lfloor n/2\rfloor$ and $d = \lceil\sqrt{\frac{n}{2}\ln(r\sqrt{2(n+1)})}\rceil$ satisfies (1) strictly by Hoeffding's inequality (verified for all $n\in[4,500]$ in Test 5B) with $d=o(n)$, **doubling** the rate to $\gamma/2$.
- **Exact barrier at $m > n/2$ (Test 3D):** Even for $r=2$, the Hamming-threshold weight $u(x)=e_1\mathbf{1}[|x|\le n/2]+e_2\mathbf{1}[|x|>n/2]$ forces any fiber combination $h(z)$ with $h(0)\in\operatorname{span}\{e_1\}\setminus\{0\}$ on any $m$-set $S$ ($m>n/2$) to vanish in its first coordinate on all $|z|>n/2$, forcing $\deg(h)\ge m-\lfloor n/2\rfloor$. Thus $\gamma/2$ is sharp for the fiber-polynomial method.

### Improvement 3: Uniform dichotomy constant $c$ in $\log_2(2rab)\ge cn$
With $\alpha = m/n$ and $\delta = d/m$, balancing $\rho_{\max}=H_2(\alpha)-H_2(\alpha(1-\delta))$ against $\alpha(\gamma-\text{loss}(\delta))$ gives:

| Regime | `face.md` ($\alpha=1/4$, with $2^i$) | Improved (no $2^i$, opt $\alpha$) | Gain |
|---|---|---|---|
| Low-rank $\log_2(ab)/n$ (odd char) | $0.029508$ | **$0.059017$** ($\alpha=1/2$) | **$2.000\times$** |
| Low-rank $\log_2(ab)/n$ (all char / char 2) | $0.023385$ | **$0.046770$** ($\alpha=1/2$) | **$2.000\times$** |
| Uniform $\log_2(2rab)/n$ (odd char) | $0.004468$ ($0.004455$ at $d=\lceil\log_3 r\rceil$) | **$0.005049$** ($\alpha\approx 0.2550$) | **$1.130\times$** |
| Uniform $\log_2(2rab)/n$ (all char / char 2) | $0.003405$ | **$0.003831$** ($\alpha\approx 0.2545$) | **$1.125\times$** |

Notice that $\alpha=1/4$ in `face.md` is already within $0.4\%$ of optimal for the uniform dichotomy; virtually the entire uniform gain ($+12.5\%$–$13.0\%$) comes from dropping $2^i$ via (2'). Furthermore, combining (2') with `degree_bound` and $\log_2(2rab)\ge 1$ certifies the explicit finite-$n$ universal bound $\log_2(2rab)\ge 0.003\,n$ for all $n\in[1,3999]$ (Test 5D; and asymptotically $0.003831\,n$).

---

## 4. Dependence on `Certificate.lean` and Minor Issues

1. **Conditional `PlaneData` hypothesis:** [`Certificate.lean`](../../Geometry/Certificate.lean) proves `odd_bound` and `degree_bound` conditionally on `A : PlaneData F` / `PlaneData (AlgebraicClosure F)`. Only [`Main.lean`](../../Geometry/Main.lean) discharges it via `OAI.LinearAlgebra.SpectralBooks.EveryField.matrix_spectral_plane` (and `Planar.olean`/`Main.olean` are not built in `sprint/Geometry/`). `face.md`'s Theorem (Parts 1–3) is completely unconditional; only its Consequence inherits `PlaneData`.
2. **Characteristic 2 & field extension:** Parts 1–3 of `face.md` work directly over $\mathbb{F}_2$ without field extension, whereas `Certificate.lean`'s `degree_bound` passes via `Factors.baseChange` to `AlgebraicClosure F` (genuinely required over $\mathbb{F}_2$ since $\mathbb{F}_2$ lacks a primitive cube root of unity for `Ternary.lean`, verified over $\mathbb{F}_4$ in Test 4A).
3. **Asymmetry compatibility:** `Sandwich.lean` / `Star.lean` charge only $(a'b')^2$ (with $0 < a'$ automatic from `R_left`), so `face.md`'s asymmetric blowup $(a,b)\mapsto(arL,b)$ incurs $1\cdot\log_2(rL)$ rather than $2\log_2(rL)$. In `log_2(2rab) = 1 + log_2(rab)`, the $+1$ cancels the $-1$ from the factor $4=2^2$ on the RHS of `Certificate.lean`.
4. **Small-$m$ vacuity:** `Certificate.lean` is vacuous ($4(a'b')^2 \ge \text{LHS}$ even at $a'b'=1$) for $m\le 8$ in odd char (`odd_bound`, $n\le 35$ at $m=\lfloor n/4\rfloor$) and $m\le 11$ in all char (`degree_bound`, $n\le 47$, with additional floor loss at odd $m$ from `m/2`). This does not break $\log_2(2rab)=\Omega(n)$ because $M(0,0)=W(0,0)\ne 0$ forces $a,b,r\ge 1\implies \log_2(2rab)\ge 1$.
5. **Minor nitpicks in `face.md`:**
   - Line 58: $m=\lfloor n/4\rfloor\ge 1$ requires $n\ge 4$; the strict bound $r\sum_{i=0}^{m-d-1}\binom{n}{i}<\frac{1}{2}\binom{n}{m}$ holds without exception for all $n\ge 4$ and $d=\lceil\log_3 r\rceil < m$ (verified on all $4950$ pairs for $n\le 200$ in Test 5A).
   - Line 66: `$m$` is reused for head width (clashing with subset size `$m$` in lines 5–58), and `Records.lean` has $2(n+1)$ where line 66 writes $\log(2n)$ (asymptotically equivalent for $n\ge 1$).

---

## 5. Summary of Independent Tests ([`audit_face.py`](audit_face.py), [`tests.txt`](tests.txt))

All 5 exact-arithmetic test suites pass (`exit 0`, ~11s):
- **Test 1:** 42 exact finite-field/rational runs ($\mathbb{F}_2, \mathbb{F}_4, \mathbb{F}_3, \mathbb{F}_5, \mathbb{Q}$) across $m\in\{1,2,3,4\}$, $d\in\{0,1,2,3\}$, tight Condition (1) ($\text{LHS}=\binom{n}{m}-1$), asymmetric sparse factorizations, verifying diagonal witness matrices, Möbius identities, and exact $R_m$ recovery for both (2) and (2').
- **Test 2:** Adversarial vanishing intermediate rows over $\mathbb{F}_2,\mathbb{F}_4,\mathbb{F}_5,\mathbb{Q}$ — both forced-vanishing $\lambda$ ($4/7$ rows $h(z)=0$) and extreme Part-3 columns vanishing on *all* nonzero disjoint rows with nonzero intersecting monomials.
- **Test 3:** Strict realized sparsity separation (`orig_nz=32 > imp_bound=14 >= imp_nz=12`), defeat of A3 Adversary 3, Part-1 covering-design sharpness ($6/6$ bad sets), and exhaustive verification of the $r=2$ barrier at $m>n/2$.
- **Test 4:** Independent check of `Ternary.lean` over $\mathbb{F}_4$ and `Certificate.lean` small-$m$ vacuity thresholds ($m\ge 9$ odd char, $m\ge 12$ char 2).
- **Test 5:** Exact verification of Condition (1) on $4950$ pairs ($m=\lfloor n/4\rfloor$) and $2931$ pairs ($m=\lfloor n/2\rfloor$), exact asymptotic exponent tables, and finite-$n$ certification of $\log_2(2rab)\ge 0.003\,n$ for $n\in[1,3999]$.
