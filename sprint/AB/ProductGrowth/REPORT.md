# Track A Algebraic Subproblem: Product Growth for Rank $r > 1$

**Directory:** `sprint/AB/ProductGrowth/`  
**Verification Scripts:** [`verify_all.py`](verify_all.py), [`probe_small.py`](probe_small.py), [`inspect_sols.py`](inspect_sols.py)

---

## Executive Summary

We investigate the matrix-subspace plus low-rank decomposition problem: for $T = [g]^2$ and $M_t = E_{a,b} \otimes I_k \in \mathbb{F}^{gk \times gk}$ ($t = (a,b) \in T$), suppose there exists a subspace $S \subseteq \mathbb{F}^{gk \times gk}$ of dimension $D$ such that $M_t = S_t + L_t$ with $S_t \in S$ and $\operatorname{rank}(L_t) \le r$ for all $t \in T$. We ask whether $D \ge g^{1+\delta}/\operatorname{poly}(r)$ holds for some absolute constant $\delta > 0$ when $k \ge \operatorname{poly}(r)$, or whether there is a counterexample or sharp structural barrier.

Our main findings establish both **genuine growing-$r$ lower bounds**, a **tight improvement of the $r=1$ bound**, **full $g^{4/3}/\operatorname{poly}(r)$ extensions in major rank-$r$ regimes**, and **four sharp barriers** pinpointing the exact algebraic obstruction for general $r \ge 2$ with $k = \operatorname{poly}(r)$:

| Regime / Result | Bound / Statement | Field & $k$ Requirement | Reference |
| :--- | :--- | :--- | :--- |
| **Tight $r = 1$ lower bound** (P2 & P1) | $D \ge \frac{1}{18} g^{4/3}$ (improves $\Omega(g^{5/4})$, eliminates $kD$ loss) | Any $\mathbb{F}$, $k \ge 3$ | Theorem 2.2 |
| **Sharp P2 upper bounds** (all $r \ge 1$) | $D = 2g-1$ for $k \le 2r$; $D \le 12 g^{4/3}$ for $k \le 4r$; $D \le (k/r)^2 g^{3/2}$ for all $k$ | Any $\mathbb{F}$ | Theorem 2.3 |
| **Unconditional growing-$r$ bound** (P2 & P1) | $D \ge \Omega\!\left(\min\!\left(\frac{g^2}{r}, \frac{k g}{r^3}\right)\right)$; for $r=1$: $D \ge \frac{g^2}{4 + g/(k-2)}$ | Any $\mathbb{F}$, $k \ge 500 r^2$ | Theorem 3.3 |
| **Slightly growing $k$** ($k \ge g^\delta r^3$) | $D \ge \Omega(g^{1+\delta})$ unconditionally for all $r \ge 1$ | Any $\mathbb{F}$, $k \ge g^\delta r^3$ | Cor. 3.4 |
| **Rank-1 collapse regime** ($\rho = 1$, all $r$) | $D \ge \Omega(g^{4/3} / r^{5/3})$ | Any $\mathbb{F}$, $k \ge 5000 r^2$ | Cor. 3.5 |
| **Monomial / character subspaces** (all $r$) | $D \ge \Omega\!\left(\min\!\left(\frac{g^2}{r^3}, \frac{g^{4/3}}{r^2}\right)\right)$ | Any abelian group $T$, $k \ge 64 r^3$ | Theorem 4.1 |
| **Constant-direction rank-2** (P1, arbitrary scalars) | $D \ge \Omega(g^{4/3})$ | Any $\mathbb{F}$, $r=2$, $k \ge 16$ | Theorem 4.2 |
| **Product ambient space $C = \{f(x)+h(y)\}$** (all $r$) | Impossible for $k' \ge 2r+1$ with any invertible $G \in M_r(C)$ | Any $\mathbb{F}$, $g \gg r^2 (k')^3$ | Theorem 4.3 |
| **Naive rank-2 Petridis & rank-1 splitting** | **Falsified** by $\mathbf{A}=\mathbf{B}=\{(f(x),f(y)):\deg f < d\}$ ($K<2$, outer growth $d$) | Any $\mathbb{F}$, $r=2$ | Theorem 5.1 |
| **Dual rank-support, Koszul flattening, $r\ge 3$ biclique** | Sharp barriers: $\le \frac{k}{r} g$; Koszul fails $r\ge 2$; Frankl-Rödl $2^{-\Omega(r)}$ | — | Section 5 |

**Bottom line on the main question:**
- No uniform $D = O_r(g)$ counterexample can exist for arbitrarily large $k$ (Theorem 3.3 forces $D \ge \Omega(k g / r^3)$ for all $k \ge 500 r^2$), and $D \ge \Omega(g^{1+\delta})$ holds unconditionally for all $r$ as soon as $k \ge g^\delta r^3$.
- For $k = \operatorname{poly}(r)$ (independent of $g$) and $r \ge 2$, the full general bound $D \ge g^{1+\delta}/\operatorname{poly}(r)$ remains **open in a tightly localized regime**: typical disjoint pairing rank $\rho \ge 2$ with non-product ambient space $C$ and genuinely $t$-varying coupled directions. Any proof extending Petridis into this regime **must bypass Barrier 1** (Theorem 5.1), which refutes both outer-product/wedge-product Petridis and pointwise-rank-1 splitting even when the dot-product doubling constant is $K < 2$.

---

## 1. Exact Algebraic Reformulations (P1 vs. P2)

Let $T = [g]^2$ ($|T| = g^2$) and let $\mathbb{F}$ be an arbitrary field. (Note: all subspace dimensions and matrix ranks are invariant under scalar extension $\mathbb{F} \hookrightarrow \overline{\mathbb{F}}$, so we may freely pass to an algebraically closed—hence infinite—extension whenever generic vectors or polynomial nonvanishing arguments are used.)

### Problem P1 (Exact Target Matrix Decomposition)
We seek the minimum $D = \dim(S)$ over subspaces $S \subseteq \mathbb{F}^{gk \times gk}$ such that for every $t = (a,b) \in T$,
$$M_t := E_{a,b} \otimes I_k = S_t + L_t, \qquad S_t \in S, \quad \operatorname{rank}(L_t) \le r.$$

**Proposition 1.1 (Three Exact Equivalences for P1).** The following four statements are equivalent for given $(g, k, r, D)$:
1. *(Matrix form)* $M_t = S_t + L_t$ with $\dim(\operatorname{span}\{S_t : t \in T\}) \le D$ and $\operatorname{rank}(L_t) \le r$.
2. *(Matrix multiplication tensor $\langle g, k, g \rangle$)* There exist $D$ bilinear forms $Q_1, \dots, Q_D : \mathbb{F}^{g \times k} \times \mathbb{F}^{k \times g} \to \mathbb{F}$, coefficient functions $c_1, \dots, c_D \in \mathbb{F}^T$, and vectors $u_{t,s} \in \mathbb{F}^{g \times k}, v_{t,s} \in \mathbb{F}^{k \times g}$ ($s \in [r]$) such that for all $X \in \mathbb{F}^{g \times k}, Y \in \mathbb{F}^{k \times g}$, and $(a,b) \in [g]^2$,
   $$(XY)_{a,b} = \sum_{d=1}^D c_d(a,b)\, Q_d(X,Y) + \sum_{s=1}^r \langle u_{(a,b),s}, X \rangle \langle v_{(a,b),s}, Y \rangle.$$
   In tensor terms, $\langle g, k, g \rangle = \mathcal{S} + \mathcal{L} \in \mathbb{F}^{g^2} \otimes \mathbb{F}^{gk} \otimes \mathbb{F}^{gk}$, where $\mathcal{S}$ has 1-mode flattening rank $\le D$ and every 1-slice $L_t$ of $\mathcal{L}$ has matrix rank $\le r$.
3. *(Pointwise dot-product alignment)* There exist a subspace $C \subseteq \mathbb{F}^T$ of dimension $\le D$ and vector-valued functions $u_{l,a}, v_{m,b} \in (\mathbb{F}^r)^T$ ($l,m \in [k]$, $a,b \in [g]$) such that
   $$\langle u_{l,a}, v_{m,b} \rangle \equiv \delta_{l,m} e_{(a,b)} \pmod{C} \qquad \forall l,m \in [k], \; a,b \in [g],$$
   where $\langle u, v \rangle(t) := \sum_{s=1}^r u_s(t) v_s(t)$ is the pointwise bilinear dot product and $e_{(a,b)} \in \mathbb{F}^T$ is the standard basis vector.
4. *(Dual annihilator form)* There exist a subspace $\mathcal{N} \subseteq \mathbb{F}^{g \times g}$ of dimension $\ge g^2 - D$ and matrices $L_{(a,b)} \in \mathbb{F}^{gk \times gk}$ of rank $\le r$ such that
   $$\sum_{a,b \in [g]} \Lambda_{a,b} L_{(a,b)} = \Lambda \otimes I_k \qquad \forall \Lambda \in \mathcal{N}.$$

*Proof.*
$(1) \Leftrightarrow (2)$: Identify $\mathbb{F}^{gk} \cong \mathbb{F}^{g \times k}$ and contract $M_{(a,b)} = S_{(a,b)} + L_{(a,b)}$ with $\operatorname{vec}(X)^T$ and $\operatorname{vec}(Y)$, noting $\operatorname{vec}(X)^T (E_{a,b} \otimes I_k) \operatorname{vec}(Y) = (XY)_{a,b}$.  
$(1) \Leftrightarrow (3)$: Write $S_t = \sum_{d=1}^D c_d(t) B_d$ and $L_t = \sum_{s=1}^r u_{t,s} v_{t,s}^T$; set $C = \operatorname{span}\{c_1, \dots, c_D\} \subseteq \mathbb{F}^T$, $(u_{l,a}(t))_s = (u_{t,s})_{(a,l)}$, and $(v_{m,b}(t))_s = (v_{t,s})_{(b,m)}$. Reading the $((a,l),(b,m))$ entry of $L_t = M_t - S_t$ as a function of $t \in T$ gives $\langle u_{l,a}, v_{m,b} \rangle = \delta_{l,m} e_{(a,b)} - \sum_{d=1}^D (B_d)_{(a,l),(b,m)} c_d \equiv \delta_{l,m} e_{(a,b)} \pmod C$. Conversely, any $C$ of dim $\le D$ with basis $c_1, \dots, c_D$ uniquely determines $B_1, \dots, B_D$ from the remainders in $C$.  
$(1) \Leftrightarrow (4)$: Let $\mathcal{N} = \{\Lambda \in \mathbb{F}^{g \times g} : \sum_{a,b} \Lambda_{a,b} S_{(a,b)} = 0\} = C^\perp$. Then $\dim(\mathcal{N}) = g^2 - \dim(\operatorname{span}\{S_t\}) \ge g^2 - D$, and $\sum_{a,b} \Lambda_{a,b}(M_{(a,b)} - L_{(a,b)}) = 0 \iff \Lambda \otimes I_k = \sum_{a,b} \Lambda_{a,b} L_{(a,b)}$. $\blacksquare$

### Problem P2 (Abstract Dot-Product Subspace Relaxation)
Forgetting the exact coordinate alignment $e_{(a,b)}$ in (3)—which is precisely the abstraction used in the $r=1$ Petridis proof—yields **Problem P2**:

> Let $|T| = g^2$. Suppose $C \subseteq \mathbb{F}^T$ has $\dim(C) = D$, and $\mathbf{U}_1, \dots, \mathbf{U}_k, \mathbf{V}_1, \dots, \mathbf{V}_k \subseteq (\mathbb{F}^r)^T$ are subspaces of dimension $\le g$ such that:
> - *(Diagonal)* $\langle \mathbf{U}_l, \mathbf{V}_l \rangle + C = \mathbb{F}^T$ for all $l \in [k]$ (where $\langle \mathbf{U}, \mathbf{V} \rangle := \operatorname{span}\{\langle u,v \rangle : u \in \mathbf{U}, v \in \mathbf{V}\}$),
> - *(Off-diagonal)* $\langle \mathbf{U}_l, \mathbf{V}_m \rangle \subseteq C$ for all $l \ne m \in [k]$.

Clearly **P1 $\implies$ P2** (taking $\mathbf{U}_l = \operatorname{span}\{u_{l,a} : a \in [g]\}$, $\mathbf{V}_m = \operatorname{span}\{v_{m,b} : b \in [g]\}$). Note also that P2 has an exact **pointwise gauge symmetry**: for any $R : T \to GL_r(\mathbb{F})$, replacing $u(t) \mapsto R(t) u(t)$ and $v(t) \mapsto R(t)^{-T} v(t)$ preserves all dimensions and all pointwise dot products $\langle u, v \rangle$.

---

## 2. Tight Resolution of $r = 1$ and Exact P2 Upper-Bound Landscape

### 2.1 Weighted Linear-Algebraic Petridis Lemma & Tight $D \ge \frac{1}{18} g^{4/3}$ Bound for $r = 1$

The prompt's $r=1$ proof obtained $D \ge \Omega(g^{5/4})$ because Step 2 applied symmetric Petridis to $A' = U_i + V_i$ even though $\dim(U_i U_l|_\Omega) \le O(D^2/g)$ and $\dim(V_i U_l|_\Omega) \le D$ have asymmetric growth factors. An asymmetric weighted Petridis lemma closes this gap to the exact optimal exponent $4/3$.

**Lemma 2.1 (Weighted Linear-Algebraic Petridis Lemma).** *Let $\mathcal{A}$ be a commutative algebra over a field $\mathbb{F}$. Let $A, B, C_0 \subseteq \mathcal{A}$ be finite-dimensional subspaces with $C_0 \ne \{0\}$, and let $\alpha, \beta > 0$. Choose a nonzero subspace $X \subseteq C_0$ minimizing*
$$\mu := \frac{\alpha \dim(AX) + \beta \dim(BX)}{\dim(X)}.$$
*Then for every finite-dimensional subspace $E \subseteq \mathcal{A}$,*
$$\alpha \dim(AEX) + \beta \dim(BEX) \le \mu \dim(EX).$$
*In particular, if $L := \frac{\dim(AC_0)}{\dim(C_0)} > 0$ and $K := \frac{\dim(BC_0)}{\dim(C_0)} > 0$, choosing $\alpha = L^{-1}, \beta = K^{-1}$ yields $\mu \le 2$, $\dim(AX) \le 2L \dim(X)$, and (setting $E = A$)*
$$\dim(ABX) \le 4 K L \dim(X).$$

*Proof.* We induct on $\dim(E)$. The base case $\dim(E) = 0$ is trivial. For $\dim(E) \ge 1$, write $E = E_1 + \mathbb{F} e$ with $\dim(E_1) = \dim(E) - 1$, and define $W := \{x \in X : ex \in E_1 X\} \subseteq X$.
The linear map $X \to (EX)/(E_1 X)$ given by $x \mapsto ex \pmod{E_1 X}$ is surjective with kernel $W$, so
$$\dim(EX) = \dim(E_1 X) + \dim(X) - \dim(W).$$
Next, if $w \in W$ then $ew \in E_1 X$, so by commutativity $e(aw) = a(ew) \in A E_1 X$ for all $a \in A$, i.e., $e(AW) \subseteq A E_1 X$. Hence in the quotient $(AEX)/(A E_1 X)$, the image of $e(AX)$ kills $AW$, giving
$$\dim(AEX) \le \dim(A E_1 X) + \dim(AX) - \dim(AW).$$
Analogously, $\dim(BEX) \le \dim(B E_1 X) + \dim(BX) - \dim(BW)$. Taking $\alpha$ times the first inequality plus $\beta$ times the second, applying the induction hypothesis to $E_1$, and using minimality of $X$ (so $\alpha \dim(AW) + \beta \dim(BW) \ge \mu \dim(W)$, trivially true if $W=\{0\}$):
$$\begin{aligned}
\alpha \dim(AEX) + \beta \dim(BEX) &\le \mu \dim(E_1 X) + \mu \dim(X) - \mu \dim(W) = \mu \dim(EX).
\end{aligned}$$
When $\alpha = L^{-1}, \beta = K^{-1}$, evaluating at $X = C_0$ gives $\mu \le 1 + 1 = 2$. Thus $L^{-1} \dim(AX) \le \mu \dim(X) \le 2 \dim(X)$, so $\dim(AX) \le 2L \dim(X)$. Taking $E = A$ gives $K^{-1}\dim(BAX) \le \mu \dim(AX) \le 4L \dim(X)$, hence $\dim(ABX) \le 4KL \dim(X)$. $\blacksquare$

**Theorem 2.2 (Tight $r = 1$ Lower Bound).** *For $r = 1$, $k \ge 3$, and any field $\mathbb{F}$, every solution to Problem P2 (and hence Problem P1) satisfies*
$$D \ge \frac{1}{18} g^{4/3}.$$

*Proof.* Extend scalars to $\overline{\mathbb{F}}$ (preserving all dimensions). Assume $D < g^2/12$ (otherwise $D \ge g^2/12 \ge \frac{1}{18} g^{4/3}$ for all $g \ge 1$). For each $l \in \{1, 2, 3\}$, since $U_l V_l + C = \overline{\mathbb{F}}^T$ we have $\dim(U_l V_l) \ge g^2 - D$, so choosing a row basis gives a subset $T_l \subseteq T$ of size $|T_l| \ge g^2 - D$ with $(U_l V_l)|_{T_l} = \overline{\mathbb{F}}^{T_l}$. Set $T_0 := T_1 \cap T_2 \cap T_3$; then $|T_0| \ge g^2 - 3D > \frac{3}{4} g^2$ (note no $kD$ loss). On every subset $S \subseteq T_0$ and each $l \in \{1, 2, 3\}$,
$$|S| = \dim((U_l V_l)|_S) \le \dim(U_l|_S) \dim(V_l|_S) \le g \min(\dim(U_l|_S), \dim(V_l|_S)),$$
so $\dim(U_l|_S), \dim(V_l|_S) \ge |S|/g$.

*Step 1 (peeling $V_2$):* Set $S_0 = T_0$. While $|S_m| \ge \frac{1}{3} g^2$, we have $\dim(V_2|_{S_m}) \ge g/3$. Apply standard Petridis (Lemma 2.1 with $A = B = (U_1 + U_3)|_{S_m}$, noting $(U_1+U_3)V_2 \subseteq C$ has dim $\le D$) to find nonzero $X_m \subseteq V_2|_{S_m}$ with ratio $K_m \le D/(g/3) = 3D/g$ and $\dim(((U_1+U_3)^2 X_m)|_{S_m}) \le K_m^2 \dim(X_m) \le \frac{9D^2}{g^2} \dim(X_m)$. Since $\overline{\mathbb{F}}$ is infinite, there exists $x_0 \in X_m$ nonvanishing on $\Omega_m := \operatorname{supp}(X_m) \subseteq S_m$, whence
$$\dim((U_1 U_3)|_{\Omega_m}) = \dim((U_1 U_3)|_{\Omega_m} \cdot x_0) \le \dim(((U_1+U_3)^2 X_m)|_{S_m}) \le \frac{9D^2}{g^2} \dim(X_m).$$
Set $S_{m+1} := S_m \setminus \Omega_m$. Because $X_m \subseteq \ker(V_2|_{S_m} \to V_2|_{S_{m+1}})$, we have $\dim(V_2|_{S_{m+1}}) \le \dim(V_2|_{S_m}) - \dim(X_m)$. When the loop terminates at $|S_M| < \frac{1}{3} g^2$, $\Omega := \bigsqcup_{m=0}^{M-1} \Omega_m = T_0 \setminus S_M$ has size $|\Omega| > \frac{3}{4} g^2 - \frac{1}{3} g^2 = \frac{5}{12} g^2$, $\sum_m \dim(X_m) \le \dim(V_2|_{T_0}) \le g$, and by subadditivity
$$\dim((U_1 U_3)|_\Omega) \le \sum_{m=0}^{M-1} \dim((U_1 U_3)|_{\Omega_m}) \le \frac{9 D^2}{g}.$$

*Step 2 (weighted peeling of $U_3|_\Omega$):* Set $S'_0 = \Omega$. While $|S'_m| \ge \frac{1}{6} g^2$, we have $\dim(U_3|_{S'_m}) \ge g/6$. Apply Weighted Petridis (Lemma 2.1) to $A = U_1|_{S'_m}$, $B = V_1|_{S'_m}$, $C_0 = U_3|_{S'_m}$:
$$L_m \le \frac{9 D^2/g}{g/6} = \frac{54 D^2}{g^2}, \qquad K_m \le \frac{D}{g/6} = \frac{6D}{g}.$$
We obtain nonzero $X'_m \subseteq U_3|_{S'_m}$ with
$$\dim((U_1 V_1)|_{\Omega'_m}) \le \dim((U_1 V_1 X'_m)|_{S'_m}) \le 4 K_m L_m \dim(X'_m) \le \frac{1296 D^3}{g^3} \dim(X'_m),$$
where $\Omega'_m = \operatorname{supp}(X'_m)$. Peeling until $|S'_{M'}| < \frac{1}{6} g^2$ produces $\Omega' := \bigsqcup_m \Omega'_m \subseteq \Omega \subseteq T_0$ of size $|\Omega'| > \frac{5}{12} g^2 - \frac{1}{6} g^2 = \frac{1}{4} g^2$, with $\sum_m \dim(X'_m) \le \dim(U_3|_\Omega) \le g$, whence
$$\frac{1}{4} g^2 < |\Omega'| = \dim((U_1 V_1)|_{\Omega'}) \le \frac{1296 D^3}{g^3} \cdot g = \frac{1296 D^3}{g^2}.$$
Hence $D^3 > \frac{1}{5184} g^4$, so $D > 5184^{-1/3} g^{4/3} > \frac{1}{18} g^{4/3}$. $\blacksquare$

### 2.2 Matching P2 Upper Bounds (All $r \ge 1$) and P1 Contrast

**Theorem 2.3 (Exact P2 Upper Bounds for All $r \ge 1$).** *For any field $\mathbb{F}$ and any $r \ge 1$, Problem P2 admits explicit constructions with:*
1. *($k \le 2r$ — sharp threshold)* $D = 2g - 1$ for every $g \ge 1$.
2. *($2r < k \le 4r$ — matches $g^{4/3}$ sharply, independent of $r$)* $D \le 12 g^{4/3}$ along all $g = m^3$ ($m \ge 2$).
3. *(Arbitrary $k$ — $\delta \le 1/2$ ceiling for P2)* Let $2d = 2^{\lceil \log_2 \lceil k/r \rceil \rceil}$. Along $g = m^d$, $D \le \min\!\left(g^2, \left(\lceil k/r \rceil\right)^2 g^{3/2}\right)$.

*Proof.* Partition $[k]$ into $r$ blocks of size $\le \lceil k/r \rceil$ living in mutually orthogonal standard basis coordinates $e_1, \dots, e_r$ of $\mathbb{F}^r$. Cross-coordinate dot products vanish identically, so it suffices to construct a single scalar family of size $s = \lceil k/r \rceil$ inside a common subspace $C \subseteq \mathbb{F}^T$ (which is then reused identically across all $r$ coordinates, incurring zero factor of $r$ in $D$!).
1. For $s = 2$ on $T = [g]^2$: set $U_1 = V_2 = \{f(x)\}$ and $V_1 = U_2 = \{h(y)\}$. Then $U_1 V_1 = U_2 V_2 = \mathbb{F}^T$, while $U_1 V_2 + U_2 V_1 = \{f(x)+h(y)\}$ has dimension $2g - 1$.
2. For $s = 4$ on $T = [m]^6$ ($g = m^3$, $|T| = g^2$): choose the four 3-subsets $A_1 = \{1,2,3\}, A_2 = \{1,4,5\}, A_3 = \{2,4,6\}, A_4 = \{3,5,6\} \subset [6]$. Every pair satisfies $|A_l \cap A_{l'}| = 1$, so $|A_l \cup A_{l'}^c| = 3 + |A_l \cap A_{l'}| = 4$. Setting $U_l = \{\text{functions of } A_l\}$ and $V_l = \{\text{functions of } A_l^c\}$ gives $\dim(U_l) = \dim(V_l) = m^3 = g$, $U_l V_l = \mathbb{F}^T$, and $U_l V_{l'} = \{\text{functions of } A_l \cup A_{l'}^c\}$ of dimension $m^4 = g^{4/3}$. There are 12 ordered off-diagonal pairs, so $\dim(\sum_{l \ne l'} U_l V_{l'}) \le 12 g^{4/3}$. (Verified explicitly in `verify_all.py` Test 1: e.g. $m=2,3,4$ give $D = 54, 425, 1666$, all $< 7 g^{4/3}$.)
3. For general $s$: let $2d$ be the least power of $2$ with $2d \ge s$, and take the $s$ rows of a $2d \times 2d$ Sylvester Hadamard matrix (skipping the all-ones row if needed, taking $2d \ge s+1$). Each non-constant row defines a $d$-subset $A_l \subset [2d]$ with $|A_l \cap A_{l'}| = d/2$ for $l \ne l'$, so $|A_l \cup A_{l'}^c| = \frac{3}{2} d$. On $T = [m]^{2d}$ ($g = m^d$), each $U_l V_{l'}$ has dimension $m^{3d/2} = g^{3/2}$, so $D \le s^2 g^{3/2}$. $\blacksquare$

**Remark 2.4 (Separation between P2 and P1).** The $k=2, r=1$ construction in Theorem 2.3(1) produces $E_{a,b}$ in block $(1,1)$ and the transpose $E_{b,a}$ in block $(2,2)$, which does *not* satisfy P1. Indeed, any attempt to match $E_{a,b}$ with $f_{2,a}(y) h_{2,b}(x)$ fails by $\Omega(g^2)$ because for all $F, H \in \mathbb{F}^{g \times g}$,
$$\operatorname{rank}(F \otimes H - P_{\text{swap}}) \ge \binom{g}{2}.$$
(*Proof sketch:* Passing to $\overline{\mathbb{F}}$, if $W = \{Z \in \overline{\mathbb{F}}^{g \times g} : F Z H^T = Z^T\}$, then for singular $F$ of rank $s < g$, $Z \in W$ has row space inside $\operatorname{col}(F)$ so $\dim W \le s g$, wait—even better, if $F, H$ are invertible, transposing gives $M Z M^T = Z$ with $M = H F$; decomposing $\overline{\mathbb{F}}^g$ into generalized eigenspaces $V_\lambda$ of $M$, $M Z M^T = Z$ kills all blocks $V_\lambda \otimes V_\mu$ with $\lambda \mu \ne 1$, and on $\lambda = \pm 1$ forces symmetry/skew-symmetry of $FZ$, yielding $\dim W \le \frac{g(g+1)}{2}$, so $\operatorname{rank}(F\otimes H - P_{\text{swap}}) \ge g^2 - \frac{g(g+1)}{2} = \binom{g}{2}$. If $F$ or $H$ has rank $s \le g-1$, $\operatorname{rank}(F \otimes H) \le sg$, wait: since $Z^T = F Z H^T$ implies BOTH $\operatorname{col}(Z^T) \subseteq \operatorname{col}(F)$ and $\operatorname{col}(Z) \subseteq \operatorname{col}(H)$, we have $Z \in \operatorname{col}(H) \otimes \operatorname{col}(F)$, and restricting $F, H$ to $\operatorname{col}(H), \operatorname{col}(F)$ gives $\dim W \le \frac{s(s+1)}{2} \le \frac{g(g-1)}{2}$ whenever $s \le g-1$! Verified in `verify_all.py` Test 5.)

For P1 itself, the best explicit constructions we found come from the dual annihilator form (Proposition 1.1(4)): partitioning $[g]^2$ into disjoint rank-1 row/column subsets of size $\lceil k/r \rceil$, each supporting a rank-1 annihilator $\Lambda_B$ with $\operatorname{rank}(\Lambda_B \otimes I_k) = k \le r |B|$, yields exact rational solutions with $D = g^2 - g \lfloor g / \lceil k/r \rceil \rfloor$ (and slightly better packings for small $g$, e.g. $g=3, k=2, r=1 \implies D = 5$; verified over $\mathbb{Q}$ in `verify_all.py` Test 5 and matching the alternating-projection probe `probe_small.py`).

---

## 3. Genuine Growing-$r$ General Lower Bounds (All $r \ge 1$)

### 3.1 Baseline P1 Bound ($D \ge g(1 - r/k)$)
**Proposition 3.1.** *For Problem P1 over any field $\mathbb{F}$ and any $k > r$, $D \ge g(1 - r/k)$.*

*Proof.* In Proposition 1.1(2), let $\mathcal{X} := \{\mathbf{1}_g x^T : x \in \mathbb{F}^k\} \subseteq \mathbb{F}^{g \times k}$ ($\dim \mathcal{X} = k$), and set $\mathcal{Y} := \{Y \in \mathbb{F}^{k \times g} : Q_d(X,Y) = 0 \ \forall X \in \mathcal{X}, d \in [D]\}$. Then $\operatorname{codim}(\mathcal{Y}) \le k D$. On $\mathcal{X} \times \mathcal{Y}$, $(XY)_{a,b} = \langle x, Y_{\cdot, b} \rangle$ equals the rank-$\le r$ bilinear form $\sum_{s=1}^r \langle u_{(a,b),s}, X \rangle \langle v_{(a,b),s}, Y \rangle$, so the projection of $\mathcal{Y}$ onto column $b$ of $Y$ has dimension $\le r$ for every $b \in [g]$. Hence $\operatorname{codim}(\mathcal{Y}) \ge g(k - r)$, so $k D \ge g(k - r)$. $\blacksquare$

### 3.2 Sharp $k = 2r + 1$ Disjoint-Basis / Schur-Complement Lemma

**Lemma 3.2 (Disjoint-Basis / Schur-Complement Lemma).** *Let $A_1, \dots, A_k$ and $B_1, \dots, B_k$ be subspaces of $\mathbb{F}^r$ such that $A_l \not\perp B_l$ for all $l \in [k]$. If $k \ge 2r + 1$, there exist disjoint subsets $I, J \subseteq [k]$ with $|I|, |J| \le \rho \le r$ and an index $i \in [k] \setminus (I \cup J)$ such that*
$$\operatorname{rank}(A_I \times B_J) = \rho = \operatorname{rank}((A_I + A_i) \times (B_J + B_i)) \ge 1,$$
*where $A_I := \sum_{l \in I} A_l$, $B_J := \sum_{m \in J} B_m$, and $\operatorname{rank}(U \times V)$ denotes the rank of the bilinear pairing $\langle \cdot, \cdot \rangle|_{U \times V}$. Moreover, $k = 2r + 1$ is sharp.*

*Proof.* Choose disjoint $I, J \subseteq [k]$ maximizing $\rho := \operatorname{rank}(A_I \times B_J)$, and shrink $I, J$ to minimal subsets attaining rank $\rho$, so $|I| \le \rho$ and $|J| \le \rho$. Let $R := [k] \setminus (I \cup J)$, so $|R| \ge k - 2\rho \ge 2(r - \rho) + 1$.
Pick $A_0 \in \mathbb{F}^{r \times \rho}$ with columns in $A_I$ and $B_0 \in \mathbb{F}^{r \times \rho}$ with columns in $B_J$ such that $G := A_0^T B_0 \in GL_\rho(\mathbb{F})$. For any $u, v \in \mathbb{F}^r$, define the Schur-complement projections
$$\tilde{u} := u - A_0 G^{-T} B_0^T u \in B_0^\perp, \qquad \tilde{v} := v - B_0 G^{-1} A_0^T v \in A_0^\perp.$$
Then $\langle \tilde{u}, \tilde{v} \rangle = \langle u, v \rangle - (u^T B_0) G^{-1} (A_0^T v)$ vanishes identically on $A_l \times B_m$ iff adding $(l, m)$ to $(I, J)$ does not increase the pairing rank above $\rho$.
- If $\rho = r$, then $|R| \ge 1$ and $B_0^\perp = \{0\}$, so any $i \in R$ satisfies the conclusion.
- If $\rho < r$: by maximality of $\rho$, for all distinct $l, m \in R$, adding $l$ to $I$ and $m$ to $J$ (which remain disjoint) cannot increase the rank, so $\tilde{A}_l \perp \tilde{B}_m$. Suppose for contradiction that $\tilde{A}_l \not\perp \tilde{B}_l$ for every $l \in R$. Choosing $a_l \in \tilde{A}_l \subseteq B_0^\perp$ and $b_l \in \tilde{B}_l \subseteq A_0^\perp$ with $\langle a_l, b_l \rangle = 1$ gives an $|R| \times |R|$ Gram matrix $I_{|R|}$ of rank $|R|$ factoring through $B_0^\perp$ of dimension $r - \rho$, contradicting $|R| \ge 2(r - \rho) + 1 > r - \rho$. Hence some $i \in R$ (in fact at least $k - r - \rho$ indices) satisfies $\tilde{A}_i \perp \tilde{B}_i$, which forces $\rho \ge 1$ (since $A_i \not\perp B_i$) and $\operatorname{rank}((A_I + A_i) \times (B_J + B_i)) = \rho$.

Sharpness at $k = 2r$ is witnessed by $r$ orthogonal blocks of $J_2$: $A_{2s-1} = B_{2s-1} = A_{2s} = B_{2s} = \mathbb{F} e_s$ for $s \in [r]$ (verified exhaustively in `verify_all.py` Test 3). $\blacksquare$

### 3.3 Main Unconditional Growing-$r$ Lower Bound

We now bypass exponential-in-$r$ pigeonholing over $\binom{k}{r}^2$ disjoint pairs by taking a **random 3-way partition** and combining Schur-complement gauge fixing with a **direct-sum complement bound** inside $(C|_S)^\rho$.

**Lemma 3.3a (Direct-Sum Complement Lemma).** *Let $W$ be a vector space and let $U_1, \dots, U_q \subseteq W$ be subspaces. For each $l \in [q]$, define $Z_l := U_l \cap \sum_{m \ne l} U_m$ and choose a complement $Y_l$ with $U_l = Z_l \oplus Y_l$. Then the subspaces $Y_1, \dots, Y_q$ are in direct sum inside $W$, so $\sum_{l=1}^q \dim(Y_l) \le \dim(W)$.*

*Proof.* If $\sum_{l=1}^q y_l = 0$ with $y_l \in Y_l$, then for every $l$, $y_l = -\sum_{m \ne l} y_m \in U_l \cap \sum_{m \ne l} U_m = Z_l$, so $y_l \in Y_l \cap Z_l = \{0\}$. $\blacksquare$

**Theorem 3.3 (Unconditional Growing-$r$ Lower Bound for P2 and P1).** *Let $\mathbb{F}$ be any field.*
1. *For $r = 1$ and every $k \ge 3$, every solution to P2 satisfies*
   $$D \ge \frac{g^2}{4 + \frac{g}{k - 2}} = \Omega(\min(g^2, k g)).$$
2. *For every $r \ge 1$ and every $k \ge 500 r^2$, every solution to P2 (and hence P1) satisfies*
   $$D \ge \Omega\!\left(\min\!\left(\frac{g^2}{r}, \, \frac{k g}{r^3}\right)\right).$$

*Proof.* Extend scalars to $\overline{\mathbb{F}}$.

**Part 1 ($r = 1, k \ge 3$).** For each $l \in [k]$, let $T_l \subseteq T$ have $|T_l| \ge g^2 - D$ with $(U_l V_l)|_{T_l} = \overline{\mathbb{F}}^{T_l}$. Set $S_0 := T_1 \cap T_2$ ($|S_0| \ge g^2 - 2D$). Since $U_1(t) \ne \{0\}$ and $V_2(t) \ne \{0\}$ for all $t \in S_0$, generic $u_0 \in U_1$ and $v_0 \in V_2$ are nonvanishing on all of $S_0$. For each $l \in \{3, \dots, k\}$, define $\tilde{U}_l := (v_0 \cdot U_l)|_{S_0} \subseteq C|_{S_0}$ and $\tilde{V}_l := (u_0 \cdot V_l)|_{S_0} \subseteq C|_{S_0}$. Applying Lemma 3.3a to $\{\tilde{U}_l : l = 3, \dots, k\}$ inside $C|_{S_0}$ gives $\sum_{l=3}^k \dim(Y_l) \le D$, so some $i \in \{3, \dots, k\}$ has $\dim(Y_i) \le D/(k-2)$. On $S_i := S_0 \cap T_i$ ($|S_i| \ge g^2 - 3D$), every $z \in Z_i$ has $z = \sum_{m \ne i} v_0 u_m$ ($u_m \in U_m$), so $z \cdot (u_0 v) = (u_0 v_0) \sum_{m \ne i} u_m v \in (u_0 v_0) C$ for all $v \in V_i$. Thus
$$g^2 - 3D \le |S_i| = \dim(((u_0 v_0) U_i V_i)|_{S_i}) = \dim((\tilde{U}_i \tilde{V}_i)|_{S_i}) \le \dim(((u_0 v_0) C)|_{S_i}) + \dim(Y_i) \dim(\tilde{V}_i) \le D + \frac{D g}{k-2},$$
yielding $D \ge g^2 / (4 + g/(k-2))$.

**Part 2 (General $r \ge 1$, $k \ge 500 r^2$).** Assume $D \le g^2/20$ (else we are done). For each $l \in [k]$, pick $T_l \subseteq T$ of size $\ge g^2 - D$ with $\langle \mathbf{U}_l, \mathbf{V}_l \rangle|_{T_l} = \overline{\mathbb{F}}^{T_l}$. For $t \in T$, let $A(t) := \{l \in [k] : t \in T_l\}$, and define $T_{\text{good}} := \{t \in T : |A(t)| \ge \frac{9}{10} k\}$. Since $\sum_{t \in T} |A(t)| \ge k(g^2 - D)$,
$$k(g^2 - D) \le |T_{\text{good}}| k + (g^2 - |T_{\text{good}}|) \frac{9}{10} k \implies |T_{\text{good}}| \ge g^2 - 10 D \ge \frac{1}{2} g^2.$$
Set $m := \lfloor k/3 \rfloor$ and $s := \lfloor k / (40 r) \rfloor \ge 12 r$. Choose a uniformly random disjoint triple $(I, J, K''')$ of subsets of $[k]$ with $|I| = |J| = m$ and $|K'''| = s$. For $t \in T_{\text{good}}$, let $\rho(t) := \operatorname{rank}(\mathbf{U}_I(t) \times \mathbf{V}_J(t)) \in \{0, 1, \dots, r\}$. Call a pair $(t, i) \in T_{\text{good}} \times K'''$ **good** if:
- (a) $i \in A(t)$,
- (b) $\operatorname{rank}(\mathbf{U}_{I \cup (K''' \setminus \{i\})}(t) \times \mathbf{V}_{J \cup \{i\}}(t)) = \rho(t)$,
- (c) $\operatorname{rank}(\mathbf{U}_{I \cup \{i\}}(t) \times \mathbf{V}_{J \cup (K''' \setminus \{i\})}(t)) = \rho(t)$,
- (d) $\operatorname{rank}(\mathbf{U}_{I \cup \{i\}}(t) \times \mathbf{V}_{J \cup \{i\}}(t)) = \rho(t)$.

Fix $t \in T_{\text{good}}$ and a random $i \in K'''$. We bound the failure probabilities:
- *(a):* Since $i$ is uniform in $[k]$ and $|A(t)| \ge \frac{9}{10} k$, $\Pr[\neg\text{(a)}] \le 0.10$.
- *(b) and (c):* In (b), $I_1 := I \cup (K''' \setminus \{i\})$ (size $m + s - 1$) and $J_1 := J \cup \{i\}$ (size $m+1$) are uniformly random disjoint sets, and $K''' \setminus \{i\} \subset I_1$, $\{i\} \subset J_1$ are uniformly random subsets. Because $\operatorname{rank}(\mathbf{U}_{I_1}(t) \times \mathbf{V}_{J_1}(t)) \le r$, this rank is witnessed by at most $r$ indices in $I_1$ and at most $r$ indices in $J_1$. Deleting $K''' \setminus \{i\}$ from $I_1$ and $i$ from $J_1$ drops the rank only if one of these $\le r$ basis indices is hit, so
  $$\Pr[\neg\text{(b)}] \le \frac{r(s-1)}{m+s-1} + \frac{r}{m+1} \le \frac{r(s+1)}{m}.$$
  Symmetrically $\Pr[\neg\text{(c)}] \le \frac{r(s+1)}{m}$. For $k \ge 500 r^2$, $\frac{2r(s+1)}{m} \le 0.17$.
- *(d):* Let $R := [k] \setminus (I \cup J)$ ($|R| = k - 2m \ge k/3$), and let $B_t^* \subseteq R \cap A(t)$ be the set of $l \in R \cap A(t)$ whose Schur complements (relative to $\mathbf{U}_I(t) \times \mathbf{V}_J(t)$) satisfy $\tilde{\mathbf{U}}_l(t) \not\perp \tilde{\mathbf{V}}_l(t)$. On $B_t^*$, the undirected graph $H_t$ with edge $\{l, l'\}$ iff $\tilde{\mathbf{U}}_l(t) \not\perp \tilde{\mathbf{V}}_{l'}(t)$ or $\tilde{\mathbf{U}}_{l'}(t) \not\perp \tilde{\mathbf{V}}_l(t)$ has independence number $\alpha(H_t) \le r - \rho(t) \le r$ (an independent set gives a diagonal submatrix of nonzero entries in dimension $r - \rho(t)$). By Caro-Wei, $H_t$ has at least $\frac{|B_t^*|^2}{2r} - \frac{|B_t^*|}{2}$ edges, so at least $\frac{|B_t^*|^2}{2r} - \frac{|B_t^*|}{2}$ ordered pairs $(l, l') \in R^2$ ($l \ne l'$) satisfy $\tilde{\mathbf{U}}_l(t) \not\perp \tilde{\mathbf{V}}_{l'}(t)$, hence $\operatorname{rank}(\mathbf{U}_{I \cup \{l\}}(t) \times \mathbf{V}_{J \cup \{l'\}}(t)) > \rho(t)$. For any fixed ordered pair $(l, l')$, by the same basis-avoidance symmetry, $\Pr[\operatorname{rank}(\mathbf{U}_{I \cup \{l\}} \times \mathbf{V}_{J \cup \{l'\}}) > \rho(t)] \le \frac{2r}{m+1}$. Taking expectation and applying Jensen's inequality gives
  $$\frac{(\mathbb{E}|B_t^*|)^2}{2r} - \frac{\mathbb{E}|B_t^*|}{2} \le |R|^2 \frac{2r}{m+1} \implies \mathbb{E}|B_t^*| \le r + \frac{2r |R|}{\sqrt{m+1}}.$$
  Since $i$ is uniform in $R$, $\Pr[\text{(a)} \wedge \neg\text{(d)}] = \frac{\mathbb{E}|B_t^*|}{|R|} \le \frac{r}{|R|} + \frac{2r}{\sqrt{m+1}} \le 0.17$ for $k \ge 500 r^2$.

Summing gives $\Pr[(t,i) \text{ is good}] \ge 1 - (0.10 + 0.17 + 0.17) > \frac{1}{2}$. By linearity of expectation, fix a deterministic triple $(I, J, K''')$ with at least $\frac{1}{2} |T_{\text{good}}| s$ good pairs $(t, i)$. Partition $T_{\text{good}} = \bigsqcup_{\rho=0}^r S_\rho$ by $\rho(t) = \rho$, and set $S_{\rho, i} := \{t \in S_\rho : (t,i) \text{ is good}\}$. Notice $S_{0, i} = \emptyset$ because (a) gives $\mathbf{U}_i(t) \not\perp \mathbf{V}_i(t)$, contradicting (d) when $\rho(t) = 0$. Therefore,
$$\sum_{\rho=1}^r \left(\sum_{i \in K'''} |S_{\rho, i}| - \frac{1}{4} |S_\rho| s\right) \ge \frac{1}{2} |T_{\text{good}}| s - \frac{1}{4} |T_{\text{good}}| s = \frac{1}{4} |T_{\text{good}}| s \ge \frac{g^2 s}{8}.$$
Pick $\rho \in \{1, \dots, r\}$ maximizing the summand:
$$\sum_{i \in K'''} |S_{\rho, i}| \ge \frac{1}{4} |S_\rho| s + \frac{g^2 s}{8r}.$$
Define $K_{\text{good}} := \{i \in K''' : |S_{\rho, i}| \ge \frac{1}{4} |S_\rho|\}$. Since $|S_{\rho, i}| \le |S_\rho|$ for all $i \in K'''$,
$$\frac{1}{4} |S_\rho| s + \frac{g^2 s}{8r} \le \sum_{i \in K'''} |S_{\rho, i}| \le |K_{\text{good}}| |S_\rho| + \frac{1}{4} |S_\rho| s \implies |K_{\text{good}}| \cdot |S_\rho| \ge \frac{g^2 s}{8r}.$$

Now choose generic $A_\rho = [u^{(1)}, \dots, u^{(\rho)}] \in (\mathbf{U}_I)^\rho$ and $B_\rho = [v^{(1)}, \dots, v^{(\rho)}] \in (\mathbf{V}_J)^\rho$. Because $\operatorname{rank}(\mathbf{U}_I(t) \times \mathbf{V}_J(t)) = \rho$ at every $t \in S_\rho$ and $\overline{\mathbb{F}}$ is infinite, $G(t) := A_\rho(t)^T B_\rho(t)$ is invertible at *every* $t \in S_\rho$. For every $l \in K_{\text{good}}$, define the gauge-fixed subspaces
$$\tilde{\mathbf{U}}_l := \{ B_\rho^T u : u \in \mathbf{U}_l \}|_{S_\rho} \subseteq (C|_{S_\rho})^\rho, \qquad \tilde{\mathbf{V}}_l := \{ A_\rho^T v : v \in \mathbf{V}_l \}|_{S_\rho} \subseteq (C|_{S_\rho})^\rho$$
(all entries lie in $C$ because $I, J, K'''$ are pairwise disjoint). Applying Lemma 3.3a to $\{\tilde{\mathbf{U}}_l : l \in K_{\text{good}}\}$ inside $(C|_{S_\rho})^\rho$ (of dimension $\le \rho D$), there exists $i \in K_{\text{good}}$ with $\tilde{\mathbf{U}}_i = \mathbf{Z}_i \oplus \mathbf{Y}_i$ and $\dim(\mathbf{Y}_i) \le \frac{\rho D}{|K_{\text{good}}|}$.

Restrict to $S_{\rho, i} \subseteq S_\rho$ (which has size $\ge \frac{1}{4}|S_\rho|$). For every $t \in S_{\rho, i}$:
- By (d), $\operatorname{rank}(\mathbf{U}_{I \cup \{i\}}(t) \times \mathbf{V}_{J \cup \{i\}}(t)) = \rho = \operatorname{rank}(A_\rho(t)^T B_\rho(t))$, so the $(\rho+1) \times (\rho+1)$ bordered matrix is singular, yielding $\langle u(t), v(t) \rangle = (B_\rho(t)^T u(t))^T G(t)^{-1} (A_\rho(t)^T v(t))$ for all $u \in \mathbf{U}_i, v \in \mathbf{V}_i$.
- By (b), the same identity holds for all $u \in \mathbf{U}_m$ ($m \in K_{\text{good}} \setminus \{i\}$) and all $v \in \mathbf{V}_i$. Hence for every $z = \sum_{m \ne i} B_\rho^T u_m \in \mathbf{Z}_i$ and every $v \in \mathbf{V}_i$,
  $$z(t)^T G(t)^{-1} (A_\rho(t)^T v(t)) = \sum_{m \in K_{\text{good}} \setminus \{i\}} \langle u_m(t), v(t) \rangle \in C|_{S_{\rho, i}}.$$
- By (a), $S_{\rho, i} \subseteq T_i$, so $\langle \mathbf{U}_i, \mathbf{V}_i \rangle|_{S_{\rho, i}} = \overline{\mathbb{F}}^{S_{\rho, i}}$.

Consequently,
$$\frac{1}{4} |S_\rho| \le |S_{\rho, i}| = \dim\big((\tilde{\mathbf{U}}_i^T G^{-1} \tilde{\mathbf{V}}_i)|_{S_{\rho, i}}\big) \le \dim(C|_{S_{\rho, i}}) + \dim(\mathbf{Y}_i) \dim(\tilde{\mathbf{V}}_i) \le D + \frac{\rho D g}{|K_{\text{good}}|}.$$
Multiplying by $|K_{\text{good}}|$ and using $|K_{\text{good}}| |S_\rho| \ge \frac{g^2 s}{8r}$, $|K_{\text{good}}| \le s$, and $\rho \le r$:
$$\frac{g^2 s}{32 r} \le \frac{1}{4} |K_{\text{good}}| |S_\rho| \le D |K_{\text{good}}| + \rho D g \le D s + r D g.$$
Dividing by $s = \lfloor k/(40r) \rfloor$ yields
$$\frac{g^2}{32 r} \le D \left(1 + \frac{r g}{s}\right) \implies D \ge \Omega\!\left(\min\!\left(\frac{g^2}{r}, \, \frac{k g}{r^3}\right)\right). \quad \blacksquare$$

**Corollary 3.4 (Slightly Growing $k$).** *If $k \ge g^\delta r^3$ for any $\delta \in (0, 1]$ (and $k \ge 500 r^2$), then $D \ge \Omega(\min(g^2/r, g^{1+\delta}))$ unconditionally for all $r \ge 1$. In particular, for fixed $r$, no $D = O_r(g)$ construction exists uniformly in $k$.*

**Corollary 3.5 (Rank-1 Collapse Regime $\rho = 1$).** *If we strengthen the parameters in Theorem 3.3 to $k \ge 5000 r^2$ and $s = \lfloor k/(120r) \rfloor$ (making the pointwise failure probability $< 0.10$ and setting the threshold in $K_{\text{good}}$ to $|S_{\rho,i}| \ge \frac{3}{4}|S_\rho|$), and the winning rank satisfies $\rho = 1$, then any three distinct indices $i_1, i_2, i_3 \in K_{\text{good}}$ satisfy $|S^*| := |S_{1,i_1} \cap S_{1,i_2} \cap S_{1,i_3}| \ge \frac{1}{4}|S_1| \ge \frac{g^2}{32r}$. On $S^*$, the scalar subspaces $U'_p = \langle \mathbf{U}_p, v^{(1)} \rangle|_{S^*}$ and $V'_q = \langle u^{(1)}, \mathbf{V}_q \rangle|_{S^*}$ ($p,q \in \{i_1,i_2,i_3\}$) satisfy the $r=1$ hypotheses (with $U'_p V'_q \subseteq (u^{(1)T} v^{(1)}) C$ for $p \ne q$ and full rank on $S^*$ for $p = q$). Applying Weighted Petridis (Theorem 2.2) on $S^*$ with $|S^*| \ge c g^2/r$ yields*
$$D \ge \Omega\!\left(\frac{g^{4/3}}{r^{5/3}}\right).$$
*Thus any hypothetical counterexample to $D \ge g^{1+\delta}/\operatorname{poly}(r)$ with $k = \operatorname{poly}(r)$ must remain genuinely in the high-rank regime $\rho \ge 2$.*

---

## 4. Genuine $g^{4/3}/\operatorname{poly}(r)$ Extensions in Structured Rank-$r$ Regimes

We next establish full $g^{4/3}/\operatorname{poly}(r)$ lower bounds (and exact impossibility at $D = O(g)$) across three natural structured rank-$r$ families.

### 4.1 Monomial / Character Subspaces on Any Abelian Group (All $r \ge 1$)

**Theorem 4.1 (Monomial / Character Subspaces — Exact $g^{4/3}/r^2$ Bound for All $r$).** *Let $T$ be any finite abelian group of order $g^2$, let $\mathbb{F} = \mathbb{C}$, and let $C = \operatorname{span}\{\chi_\gamma : \gamma \in \Gamma\}$ for a subset $\Gamma \subseteq \widehat{T}$ of size $D$. Suppose $\mathbf{U}_l = \operatorname{span}\{\alpha_{l,a} \chi_a : a \in A_l\}$ and $\mathbf{V}_m = \operatorname{span}\{\beta_{m,b} \chi_b : b \in B_m\}$ with $|A_l|, |B_m| \le g$ and $\alpha_{l,a}, \beta_{m,b} \in \mathbb{C}^r$ solve P2. If $k \ge 64 r^3$, then*
$$D \ge \Omega\!\left(\min\!\left(\frac{g^2}{r^3}, \, \frac{g^{4/3}}{r^2}\right)\right).$$

*Proof.* Assume $D \le g^2/100$. For each $l \in [k]$, $\dim(\langle \mathbf{U}_l, \mathbf{V}_l \rangle) \ge g^2 - D$ implies that the pairs $(a,b) \in A_l \times B_l$ with $\langle \alpha_{l,a}, \beta_{l,b} \rangle \ne 0$ hit at least $g^2 - D$ distinct sums $a + b \in \widehat{T}$. In particular, $|A_l||B_l| \ge g^2 - D$, at most $D$ pairs in $A_l \times B_l$ are orthogonal, and the total excess sum-multiplicity satisfies $\sum_{s \in \widehat{T}} \max(n_l(s) - 1, 0) = |A_l||B_l| - |A_l + B_l| \le D$.

Independently draw uniform random pairs $(a_l, b_l) \in A_l \times B_l$ for each $l \in [k]$, and form the $k \times k$ matrix $M_{l,m} := \langle \alpha_{l,a_l}, \beta_{m,b_m} \rangle$ ($\operatorname{rank}(M) \le r$). Let $L_{\text{good}} := \{l \in [k] : M_{l,l} \ne 0\}$. Since $\Pr[l \notin L_{\text{good}}] \le \frac{D}{g^2 - D} \le 0.02$, Markov's inequality gives $\Pr[|L_{\text{good}}| \ge k/2] \ge 0.96$.

Condition on $|L_{\text{good}}| =: q \ge k/2 \ge 32 r^3$. Consider the directed graph $G$ on $L_{\text{good}}$ with edge $u \to v$ iff $M_{u,v} \ne 0$ ($u \ne v$). Every independent set of $G$ induces a diagonal submatrix of $M$ with nonzero diagonal, so $\alpha(G) \le r$. By Caro-Wei on the undirected symmetrization, $|E(G)| \ge \frac{q^2}{2r} - \frac{q}{2} \ge \frac{q^2}{4r}$. By Cauchy-Schwarz, $\sum_{l \in L_{\text{good}}} d^+(l)^2 \ge \frac{|E(G)|^2}{q} \ge \frac{q^3}{16 r^2}$. Inside each out-neighborhood $N^+(l)$, we again have $\alpha(G[N^+(l)]) \le r$, so Caro-Wei gives at least $\frac{d^+(l)^2}{2r} - \frac{d^+(l)}{2}$ directed edges $i \to j$ inside $N^+(l)$, each forming a transitive triple $(l \to i, l \to j, i \to j)$. Summing over $l \in L_{\text{good}}$ yields at least
$$\sum_{l \in L_{\text{good}}} \left(\frac{d^+(l)^2}{2r} - \frac{d^+(l)}{2}\right) \ge \frac{q^3}{32 r^3} - \frac{q^2}{2} \ge \frac{q^3}{64 r^3} \ge \frac{k^3}{512 r^3}$$
transitive triples. Taking expectation over the random draw $(a_l, b_l)$, there exists a fixed triple of distinct indices $(i, j, l)$ such that the set $Q \subseteq A_i \times B_i \times B_j \times A_l$ of 4-tuples with $\langle \alpha_{i,a_i}, \beta_{j,b_j} \rangle, \langle \alpha_{l,a_l}, \beta_{j,b_j} \rangle, \langle \alpha_{l,a_l}, \beta_{i,b_i} \rangle$ all nonzero has density $\ge \eta := \frac{1}{1024 r^3}$, hence $|Q| \ge \eta (g^2 - D)^2 \ge \frac{\eta}{2} g^4$.

Let $H := \{(a_i, b_i) \in A_i \times B_i : |\{(b_j, a_l) : (a_i, b_i, b_j, a_l) \in Q\}| \ge \frac{\eta}{4} g^2\}$. By averaging, $|H| \ge \frac{\eta}{4} g^2$. By the excess-multiplicity bound on $A_i + B_i$, $S_{\text{hit}} := \{a_i + b_i : (a_i, b_i) \in H\}$ has size $|S_{\text{hit}}| \ge |H| - D \ge \frac{\eta}{4} g^2 - D$. For each $s \in S_{\text{hit}}$, fix one representative $(a_i(s), b_i(s)) \in H$ with $a_i(s) + b_i(s) = s$. For each of its $\ge \frac{\eta}{4} g^2$ witnesses $(b_j, a_l)$, the three sums
$$\gamma_1 = a_i(s) + b_j, \qquad \gamma_2 = a_l + b_j, \qquad \gamma_3 = a_l + b_i(s)$$
all lie in $\Gamma$ (since nonzero dot products produce single characters lying in $C = \operatorname{span}(\Gamma)$). Crucially, the map $(s, b_j, a_l) \mapsto (\gamma_1, \gamma_2, \gamma_3) \in \Gamma^3$ is **injective**: $s = \gamma_1 - \gamma_2 + \gamma_3$ is recovered first, fixing $(a_i(s), b_i(s))$, which then uniquely recovers $b_j = \gamma_1 - a_i(s)$ and $a_l = \gamma_3 - b_i(s)$. Therefore,
$$D^3 = |\Gamma|^3 \ge |S_{\text{hit}}| \cdot \frac{\eta}{4} g^2 \ge \left(\frac{\eta}{4} g^2 - D\right) \frac{\eta}{4} g^2.$$
If $D \le \frac{\eta}{8} g^2$, this gives $D^3 \ge \frac{\eta^2}{32} g^4 \implies D = \Omega(\eta^{2/3} g^{4/3}) = \Omega(g^{4/3}/r^2)$. $\blacksquare$

### 4.2 Constant-Direction Rank-2 Decompositions of P1 (Arbitrary Scalar Functions)

**Theorem 4.2 (Constant-Direction Rank-2 Bound for P1).** *Let $\mathbb{F}$ be any field, $r = 2$, and $k \ge 16$. Suppose a solution to P1 in Proposition 1.1(3) has constant directions per coordinate, i.e., $u_{l,a}(t) = \alpha_{l,a} f_{l,a}(t)$ and $v_{m,b}(t) = \beta_{m,b} h_{m,b}(t)$ with $\alpha_{l,a}, \beta_{m,b} \in \mathbb{F}^2$ independent of $t$ and completely arbitrary scalar functions $f_{l,a}, h_{m,b} \in \mathbb{F}^T$. Then $D \ge \Omega(g^{4/3})$.*

*Proof.* Restrict to $l \in [16]$. For each $l$, let $Z_l := \{(a,b) \in [g]^2 : \langle \alpha_{l,a}, \beta_{l,b} \rangle = 0\}$. For $(a,b) \in Z_l$, the diagonal alignment $\langle \alpha_{l,a}, \beta_{l,b} \rangle (f_{l,a} \odot h_{l,b}) \equiv e_{(a,b)} \pmod C$ forces $e_{(a,b)} \in C$, so $|Z_l| \le D$. Set $T_{\text{nz}} := [g]^2 \setminus \bigcup_{l=1}^{16} Z_l$, so $|T_{\text{nz}}| \ge g^2 - 16 D$. At every $(a,b) \in T_{\text{nz}}$ and $l \in [16]$, $\langle \alpha_{l,a}, \beta_{l,b} \rangle \ne 0$, so the projective lines $\operatorname{line}(\alpha_{l,a})$ and $\operatorname{line}(\beta_{l,b})^\perp$ in $\mathbb{P}(\mathbb{F}^2)$ are well-defined and distinct.

Color each line $L \in \mathbb{P}(\mathbb{F}^2)$ independently and uniformly as `U` or `V`. Set $A'_l := \{a \in [g] : \alpha_{l,a} \ne 0, \; \operatorname{line}(\alpha_{l,a}) = \text{`U'}\}$ and $B'_l := \{b \in [g] : \beta_{l,b} \ne 0, \; \operatorname{line}(\beta_{l,b})^\perp = \text{`V'}\}$. For each $(a,b) \in T_{\text{nz}}$ and $l \in [16]$, $\Pr[a \in A'_l \wedge b \in B'_l] = \frac{1}{4}$, so $\mathbb{E}[\sum_{l=1}^{16} \mathbf{1}_{A'_l \times B'_l}(a,b)] = 4$. Since the sum is $\le 16$, Markov gives $\Pr[\sum_{l=1}^{16} \mathbf{1}_{A'_l \times B'_l}(a,b) \ge 3] \ge \frac{4 - 2}{16} = \frac{1}{8}$. Fixing a coloring achieving at least this expectation and pigeonholing over $\binom{16}{3} = 560$ triples yields distinct $i, j, l \in [16]$ and $S_0 \subseteq T_{\text{nz}}$ of size $|S_0| \ge \frac{g^2 - 16D}{4480}$ such that $S_0 \subseteq (A'_i \cap A'_j \cap A'_l) \times (B'_i \cap B'_j \cap B'_l)$.

Define scalar subspaces $U'_p := \operatorname{span}\{f_{p,a} : a \in A'_p\}$ and $V'_p := \operatorname{span}\{h_{p,b} : b \in B'_p\}$ for $p \in \{i, j, l\}$ ($\dim \le g$).
- For $p \ne q$: every $(a,b) \in A'_p \times B'_q$ has $\operatorname{line}(\alpha_{p,a}) = \text{`U'} \ne \text{`V'} = \operatorname{line}(\beta_{q,b})^\perp$, so $\langle \alpha_{p,a}, \beta_{q,b} \rangle \ne 0$, forcing $f_{p,a} \odot h_{q,b} \in C$; hence $U'_p V'_q \subseteq C$.
- For $p \in \{i,j,l\}$: every $(a,b) \in S_0$ lies in $A'_p \times B'_p$ with $\langle \alpha_{p,a}, \beta_{p,b} \rangle \ne 0$, so $e_{(a,b)} \in U'_p V'_p + C$, whence $\dim((U'_p V'_p)|_{S_0}) \ge |S_0| - D$.

Passing to $T^* = T_i \cap T_j \cap T_l \subseteq S_0$ of size $|T^*| \ge |S_0| - 3D = \Omega(g^2)$ (for $D \le 10^{-5} g^2$) and applying Weighted Petridis (Theorem 2.2) on $T^*$ yields $D \ge \Omega(g^{4/3})$. $\blacksquare$

### 4.3 Complete Impossibility for Product Ambient Space $C = \{f(x) + h(y)\}$ (All $r \ge 1$)

After the Schur-complement gauge reduction (Section 3.3), every $\tilde{\mathbf{U}}_l, \tilde{\mathbf{V}}_m$ lives in $C^r$ with pairing $G^{-1}$ for some invertible $G \in M_r(C)$. The canonical $D = O(g)$ subspace with full square $\dim(C \cdot C) = g^2$ is $C = \{f(x) + h(y)\} \subseteq \mathbb{F}^{[g]^2}$. We prove that *no* invertible $G(x,y) = P(x) + Q(y) \in M_r(C)$ can sustain $k' \ge 2r + 1$ pairs.

**Theorem 4.3 (Product-Space Impossibility for Arbitrary $r$ and $G \in M_r(C)$).** *Let $C = \{f(x) + h(y) : f, h \in \mathbb{F}^g\} \subseteq \mathbb{F}^{[g]^2}$ ($\dim C = 2g - 1$), let $G(x,y) = P(x) + Q(y) \in M_r(C)$ be invertible everywhere on $[g]^2$, and suppose $\tilde{\mathbf{U}}_l, \tilde{\mathbf{V}}_l \subseteq C^r$ ($l \in [k']$, $\dim \le g$) satisfy $\tilde{\mathbf{U}}_l^T G^{-1} \tilde{\mathbf{V}}_m \subseteq C$ for all $l \ne m$ and $\tilde{\mathbf{U}}_l^T G^{-1} \tilde{\mathbf{V}}_l + C = \mathbb{F}^{[g]^2}$ for all $l \in [k']$. If $g > C_1 r^2 (k')^3$ (for an absolute constant $C_1$), then $k' \le 2r$.*

*Proof.* Fix $(x_0, y_0) \in [g]^2$. Normalize every $u(x,y) = a(x) + b(y) \in \tilde{\mathbf{U}}_l$ by $b(y_0) = 0$ and pass to the codimension-$\le r$ subspace $W_l^{(0)} := \{u \in \tilde{\mathbf{U}}_l : a(x_0) = 0\}$ (so $a(x_0) = b(y_0) = 0$); similarly define $\tilde{W}_m^{(0)} \subseteq \tilde{\mathbf{V}}_m$ ($c(x_0) = d(y_0) = 0$). For $u \in W_l^{(0)}$ and $v \in \tilde{W}_m^{(0)}$ ($l \ne m$), $F(x,y) := u(x,y)^T G(x,y)^{-1} v(x,y) \in C$ satisfies $F(x,y) = F(x, y_0) + F(x_0, y) - F(x_0, y_0) = a(x)^T G(x, y_0)^{-1} c(x) + b(y)^T G(x_0, y)^{-1} d(y)$. Evaluating at any $(x_1, y_1) \in [g]^2$ for $u \in W_l^{(0)}$ with $b(y_1) = 0$ and $v \in \tilde{W}_m^{(0)}$ with $c(x_1) = 0$ forces
$$a(x_1)^T G(x_1, y_1)^{-1} d(y_1) = 0,$$
and symmetrically $b(y_1)^T G(x_1, y_1)^{-1} c(x_1) = 0$ when $a(x_1) = 0$ and $d(y_1) = 0$.

Now perform a $y$-peeling to decouple $a(x_1)$ from $b(y_1)$ on almost all pairs $(x_1, y_1)$. For any subspace $W \subseteq W_l^{(0)}$, let $E_x : W \to \mathbb{F}^r$ be $u \mapsto a(x)$ and $F_y : W \to \mathbb{F}^r$ be $u \mapsto b(y)$. Notice $E_x(\ker F_y) = E_x(W)$ iff $\operatorname{im}(E_x^*) \cap \operatorname{im}(F_y^*) = \{0\}$ in $W^*$. Set $\epsilon := \frac{1}{100 (k')^2}$ and define the potential $\Phi(W) := \sum_{x=1}^g \dim(E_x(W)) \le r g$. While at least $\epsilon g^2$ pairs $(x, y) \in [g]^2$ satisfy $\operatorname{im}(E_x^*) \cap \operatorname{im}(F_y^*) \ne \{0\}$, by averaging there exists $y^*$ such that $\operatorname{im}(F_{y^*}^*)$ ($\dim \le r$) meets $\operatorname{im}(E_x^*)$ for at least $\epsilon g$ values of $x$. Replacing $W \leftarrow W \cap \ker(F_{y^*})$ drops $\dim(W)$ by at most $r$ while dropping $\Phi(W)$ by at least $\epsilon g$. Thus this loop terminates in $\le r/\epsilon$ steps, yielding $W_l^* \subseteq W_l^{(0)}$ of codimension $\le r^2/\epsilon = O(r^2 (k')^2)$ such that $E_x(\ker F_y|_{W_l^*}) = E_x(W_l^*)$ and $F_y(\ker E_x|_{W_l^*}) = F_y(W_l^*)$ hold on at least $(1 - 2\epsilon) g^2$ pairs $(x, y)$. Perform the same peeling on each $\tilde{W}_m^{(0)}$ to get $\tilde{W}_m^*$ of codimension $O(r^2 (k')^2)$.

Let $A_l(x) := E_x(W_l^*)$, $B_l(y) := F_y(W_l^*)$, $C_m(x) := E'_x(\tilde{W}_m^*)$, $D_m(y) := F'_y(\tilde{W}_m^*)$. On the common good set $E_{\text{dec}} \subseteq [g]^2$ of size $\ge (1 - 4 k' \epsilon) g^2$, the decoupling gives for all $l \ne m$:
$$A_l(x) \perp_{G(x,y)^{-1}} D_m(y) \qquad \text{and} \qquad B_l(y) \perp_{G(x,y)^{-1}} C_m(x).$$
On the other hand, for each fixed $l \in [k']$, let $E_l^{\text{null}} \subseteq [g]^2$ be the set of points $(x,y)$ where *both* $A_l(x) \perp_{G(x,y)^{-1}} D_l(y)$ and $B_l(y) \perp_{G(x,y)^{-1}} C_l(x)$ hold. On $E_l^{\text{null}}$, for all $u \in W_l^*, v \in \tilde{W}_l^*$,
$$u(x,y)^T G(x,y)^{-1} v(x,y) = a(x)^T G(x,y)^{-1} c(x) + b(y)^T G(x,y)^{-1} d(y).$$
For each fixed $x$, as $a, c$ vary, $a(x) c(x)^T$ spans a space of dimension $\le r^2$, so the span of $\{(x,y) \mapsto a(x)^T G(x,y)^{-1} c(x)\}$ has dimension $\le r^2 g$; similarly the second term has dimension $\le r^2 g$. Thus $\dim\big(((W_l^*)^T G^{-1} \tilde{W}_l^*)|_{E_l^{\text{null}}}\big) \le 2 r^2 g$. Meanwhile, because $\operatorname{codim}(W_l^*), \operatorname{codim}(\tilde{W}_l^*) = O(r^2 (k')^2)$, we have $\dim((W_l^*)^T G^{-1} \tilde{W}_l^*) \ge g^2 - O(r^2 (k')^2 g)$, so $|E_l^{\text{null}}| \le O(r^2 (k')^2 g)$.

For $g > C_1 r^2 (k')^3$, there exists a point $(x_1, y_1) \in E_{\text{dec}} \setminus \bigcup_{l=1}^{k'} E_l^{\text{null}}$. At $(x_1, y_1)$, every $l \in [k']$ satisfies either $A_l(x_1) \not\perp_{G^{-1}} D_l(y_1)$ (with $A_l(x_1) \perp_{G^{-1}} D_m(y_1)$ for $m \ne l$) or $B_l(y_1) \not\perp_{G^{-1}} C_l(x_1)$ (with $B_l(y_1) \perp_{G^{-1}} C_m(x_1)$ for $m \ne l$). Each of the two bilinear pairings lives on $\mathbb{F}^r \times \mathbb{F}^r$ and can support at most $r$ biorthogonal indices, so $k' \le r + r = 2r$. $\blacksquare$

---

## 5. Sharp Obstructions & Structural Barriers for General $r > 1$

We identify four precise mathematical barriers explaining why direct extensions of $r=1$ methods stall for $r \ge 2$ with $k = \operatorname{poly}(r)$.

### Barrier 1: Failure of Naive Rank-2 Petridis & Pointwise-Rank-1 Splitting

First, Petridis *does* generalize cleanly to any **associative** (non-commutative) algebra—and in particular to $\mathbb{F}^S$-bilinear pairings:

**Proposition 5.1a (Associative & Module Petridis Lemma).** *Let $\mathcal{R}$ be any associative $\mathbb{F}$-algebra and $\mathcal{A}, \mathcal{B} \subseteq \mathcal{R}$ finite-dimensional subspaces ($\mathcal{B} \ne \{0\}$). If $\mathcal{X} \subseteq \mathcal{B}$ minimizes $K = \dim(\mathcal{A}\mathcal{X})/\dim(\mathcal{X})$, then for every finite-dimensional $\mathcal{C}' \subseteq \mathcal{R}$,*
$$\dim(\mathcal{A}\mathcal{X}\mathcal{C}') \le K \dim(\mathcal{X}\mathcal{C}').$$
*In particular, for $\mathbf{A}, \mathbf{B} \subseteq (\mathbb{F}^r)^S$ and $\mathbf{X} \subseteq \mathbf{B}$ minimizing $K = \dim(\langle \mathbf{A}, \mathbf{X} \rangle)/\dim(\mathbf{X})$, every $\mathbf{C}' \subseteq (\mathbb{F}^q)^S$ satisfies*
$$\dim(\mathbf{C}' \odot \langle \mathbf{A}, \mathbf{X} \rangle) \le K \dim(\mathbf{C}' \otimes \mathbf{X}).$$

*Proof.* Identical to Lemma 2.1: for $\mathcal{C}' = \mathcal{C}_1 + \mathbb{F} c$ and $\mathcal{W} = \{x \in \mathcal{X} : x c \in \mathcal{X} \mathcal{C}_1\}$, associativity gives $(a w) c = a (w c) \in (\mathcal{A}\mathcal{X}) \mathcal{C}_1$ for all $a \in \mathcal{A}, w \in \mathcal{W}$. The module version follows by embedding row vectors $u^T$, column vectors $v$, and outer products $v c^T$ into block matrices. (Verified exhaustively over $M_2(\mathbb{F}_3)^4$ in `verify_all.py` Test 4.) $\blacksquare$

However, the right-hand side $\dim(\mathbf{C}' \otimes \mathbf{X})$ involves the **outer product** rather than the dot product $\langle \mathbf{C}', \mathbf{X} \rangle$. One might hope for a dichotomy: whenever $\dim(\langle \mathbf{A}, \mathbf{B} \rangle) \le K \dim(\mathbf{B})$, some nonzero $\mathbf{X} \subseteq \mathbf{B}$ either has small outer product $\dim(\mathbf{A} \otimes \mathbf{X}) \le \operatorname{poly}(K) \dim(\mathbf{X})$ or drops to pointwise rank $1$ with dot-product growth $\le \operatorname{poly}(K)$. **Theorem 5.1 falsifies both halves simultaneously by a full factor of $\Theta(g)$:**

**Theorem 5.1 (Sharp Counterexample to Rank-2 Petridis Dichotomy).** *Let $T = [g]^2$, $d \le g/2$ (with $\operatorname{char}(\mathbb{F}) = 0$ or $> g$), and define*
$$\mathbf{A} = \mathbf{B} := \big\{ (f(x), \, f(y)) : f \in \mathbb{F}[z], \; \deg f < d \big\} \subseteq (\mathbb{F}^2)^T.$$
*Then $\dim(\mathbf{A}) = \dim(\mathbf{B}) = d$, and:*
1. *(Small dot-product doubling)* $\dim(\langle \mathbf{A}, \mathbf{B} \rangle) = 2d - 1$, so $K = \frac{2d-1}{d} < 2$.
2. *(Maximal outer-product growth for every subspace)* For **every** nonzero subspace $\mathbf{X} \subseteq \mathbf{B}$, the $(1,2)$ entry of $\mathbf{A} \otimes \mathbf{X}$ is $\{f(x) h(y) : \deg f < d, \, h \in \mathbf{X}\}$, which has dimension $d \cdot \dim(\mathbf{X})$. Hence
   $$\dim(\mathbf{A} \otimes \mathbf{X}) \ge d \cdot \dim(\mathbf{X}) \qquad \forall \mathbf{X} \subseteq \mathbf{B}.$$
3. *(Large wedge product)* $\dim(\mathbf{A} \wedge \mathbf{B}) = \binom{d}{2}$, and $\dim(\mathbf{A} \wedge \mathbf{X}) \ge \frac{d}{2} \dim(\mathbf{X})$ for every $\mathbf{X} \subseteq \mathbf{B}$ with $\dim(\mathbf{X}) \le d/2$.
4. *(No low-growth pointwise-rank-1 subspace, even on dense subsets)* On any subset $S \subseteq [g]^2$ of size $> 2 d g$, if $h_1, h_2 \in \mathbf{B}$ are pointwise linearly dependent on $S$, then the degree-$\le 2d$ polynomial $h_1(x) h_2(y) - h_1(y) h_2(x)$ vanishes on $> 2dg$ points of $[g]^2$ and must vanish identically by Schwartz-Zippel, forcing $h_1 \parallel h_2$. Thus every pointwise-rank-1 subspace $\mathbf{X} \subseteq \mathbf{B}|_S$ has $\dim(\mathbf{X}) \le 1$; and for every 1D subspace $\mathbf{X} = \mathbb{F}(h_0(x), h_0(y))$, $\langle \mathbf{A}, \mathbf{X} \rangle = \{f(x) h_0(x) + f(y) h_0(y) : \deg f < d\}$ has dimension $d$, i.e. dot-product growth factor $d$ (not $\operatorname{poly}(K)$).
5. *(Failure of $\Lambda^2$ scalarization)* For any fixed $u^{(2)} \in \mathbf{A}, v^{(2)} \in \mathbf{B}$, the Cauchy-Binet determinant $\det[u, u^{(2)}] \det[v, v^{(2)}] = \langle u^{(2)}, v^{(2)} \rangle \langle u, v \rangle - \langle u, v^{(2)} \rangle \langle u^{(2)}, v \rangle$ has second term $\{p(x)+p(y)\} \cdot \{q(x)+q(y)\}$ of dimension $\Theta(d^2)$, destroying scalar $r=1$ doubling.

*(Verified exactly over $\mathbb{F}_{10007}$ in `verify_all.py` Test 2.)*

### Barrier 2: Sharp Thresholds and Exponent Ceilings in P2
By Theorem 2.3, any proof working solely within the abstract subspace framework P2:
- **must require $k \ge 2r + 1$** (since $D = 2g - 1$ is attained at $k = 2r$),
- **cannot prove $\delta > 1/3$** for $k \le 4r$ (since $D \le 12 g^{4/3}$), and
- **cannot prove $\delta > 1/2$** for any $k = \operatorname{poly}(r)$ (since $D \le (k/r)^2 g^{3/2}$).

### Barrier 3: Dual Rank-Support and Tensor / Koszul Flattening Barriers
1. **Dual rank-support barrier:** From Proposition 1.1(4), every nonzero $\Lambda \in \mathcal{N}$ satisfies $k \operatorname{rank}(\Lambda) \le r \|\Lambda\|_0$, i.e., $\|\Lambda\|_0 \ge \frac{k}{r} \operatorname{rank}(\Lambda)$. To obtain a contradiction via a test subspace $\mathcal{V} \subseteq \mathbb{F}^{g \times g}$ of dimension $D + 1$ (forcing $\mathcal{V} \cap \mathcal{N} \ne \{0\}$), every nonzero $\Lambda \in \mathcal{V}$ must have $\|\Lambda\|_0 < \frac{k}{r} \operatorname{rank}(\Lambda) \le \frac{k}{r} g$. However, by Gaussian elimination (RREF pivots: a generic combination of $d$ basis vectors is nonzero on all $d$ pivot coordinates), any subspace $\mathcal{V}$ whose nonzero vectors all have Hamming weight $\le w$ satisfies $\dim(\mathcal{V}) \le w$. Thus dual rank-support bounds can **never exceed $D \ge \frac{k}{r} g$**.
2. **Koszul flattening barrier:** For the mode-2 Koszul flattening $F_p(\mathcal{T}) : \Lambda^p(\mathbb{F}^N) \otimes (\mathbb{F}^{g^2})^* \to \Lambda^{p+1}(\mathbb{F}^N) \otimes \mathbb{F}^N$ ($N = gk$), we have $\operatorname{rank}(F_p(\mathcal{S})) \le D \binom{N}{p}$ and $\operatorname{rank}(F_p(\mathcal{L})) \le r g^2 \binom{N-1}{p} = r (1 - \frac{p}{N}) g^2 \binom{N}{p}$. For $\operatorname{rank}(F_p(\mathcal{L}))$ to stay strictly below $\min(\dim(\text{domain}), \dim(\text{codomain})) = \min\!\left(g^2, \frac{N(N-p)}{p+1}\right)\binom{N}{p}$, we need simultaneously $r(1 - \frac{p}{N}) < 1$ (hence $p > (1 - 1/r) N$) and $r \frac{N-p}{N} < \frac{N(N-p)}{g^2(p+1)}$ (hence $p + 1 < k^2 / r$). For $r \ge 2$ and $g \gg k$, $(1 - 1/r) g k \gg k^2 / r$, so these intervals are completely disjoint. (Even at $r = 1$, $p \approx k^2/2$ yields only $D \ge \frac{p}{N} g^2 = O(kg)$.)

### Barrier 4: Exponential Biclique Loss for Constant-Direction $r \ge 3$
Theorem 4.2 succeeded for $r = 2$ because a rank-2 non-orthogonality pattern $\langle \alpha_a, \beta_b \rangle \ne 0$ has zero-free rectangles of constant relative size via random 2-coloring of $\mathbb{P}(\mathbb{F}^2)$. For $r \ge 3$, extracting a zero-free rectangle from a dense rank-$r$ matrix hits a sharp combinatorial wall:
- Over $\mathbb{F}_2$, the rank-$r$ inner-product matrix $(\langle x, y \rangle \bmod 2)_{x,y \in \mathbb{F}_2^r}$ has density $1/2$, yet by **Lindsey's Lemma** every all-ones submatrix has size at most $2^{r/2} \times 2^{r/2}$ ($2^{-r/2}$ fraction).
- Over $\mathbb{R}$, by the **Frankl-Rödl Theorem (1987)**, the rank-$r$ matrix $(\langle x, y \rangle)_{x,y \in \{-1,+1\}^r}$ ($4 \mid r$) has nonzero density $1 - O(r^{-1/2})$, yet every zero-free submatrix $A \times B$ satisfies $|A| |B| \le (2 - \epsilon)^{2r}$, exponentially small in $r$.

Thus extending Theorem 4.2 to growing $r$ with $\operatorname{poly}(r)$ loss requires an argument (like Theorem 4.1's triple-counting) that avoids passing to zero-free bicliques.

---

## 6. Verification Summary & Open Frontier

### Light Verification Suite (`verify_all.py`, `probe_small.py`, `inspect_sols.py`)
All exact algebraic tests in [`verify_all.py`](verify_all.py) pass in `0.31s` (pure Python 3, exact $\mathbb{F}_{10007}$, $\mathbb{F}_3$, and $\mathbb{Q}$ arithmetic):
1. **P2 upper bounds:** $D = 2g-1$ verified for $(r,k)=(1,2),(2,4),(3,6)$; $D \le 12 g^{4/3}$ verified for $(r,k)=(2,8)$ at $m=2,3,4$ ($D = 54, 425, 1666$).
2. **Rank-2 Petridis counterexample:** Verified for $(g=12, d=5)$ that $\dim(\langle \mathbf{A}, \mathbf{B}\rangle) = 9 = 2d-1$, $\dim(\mathbf{A} \otimes \mathbf{B}) = 25 = d^2$, $\dim(\mathbf{A} \wedge \mathbf{B}) = 10 = \binom{d}{2}$, and random $1,2,3$-dimensional $\mathbf{X} \subseteq \mathbf{B}$ have outer growth $d$ and (for 1D) dot growth $d$.
3. **Disjoint-Basis Lemma:** Exhaustive failure confirmed at $k = 2r$ ($r = 1,2,3$); constructive success in $40/40$ trials each for $k = 2r+1$ ($r = 1,2,3,4$).
4. **Petridis generalizations:** Exhaustive subspace verification of Associative Petridis over $M_2(\mathbb{F}_3)^4$ ($10/10$) and Weighted Commutative Petridis over $\mathbb{F}_3^8$ ($15/15$).
5. **Exact P1 rational solutions & $P_{\text{swap}}$ bound:** Exact $\mathbb{Q}$ verification of $(g,k,r,D) = (2,2,1,2), (2,4,2,2), (3,2,1,5), (3,3,1,6), (3,5,2,6)$, and $\min \operatorname{rank}(F \otimes H - P_{\text{swap}}) = \binom{g}{2}$ for $g = 2,3,4$.
6. **Transitive triples & direct-sum complement lemma:** Verified positive transitive-triple density on adversarial block-diagonal and random rank-$r$ matrices ($r=2,3$), and nontrivial direct-sum independence ($\sum \dim(Y_l) = 10$ inside $\mathbb{F}_p^{15}$).

Additionally, [`probe_small.py`](probe_small.py) and [`inspect_sols.py`](inspect_sols.py) ran small numerical alternating projections on P1 for $g=2,3$, independently discovering the disjoint row/column rank-1 annihilator structure and exhibiting the exact threshold jump from $D=2$ at $k=2r$ to $D=3$ at $k=2r+1$ for $g=2$ ($r=1,2$).

### Exact Open Frontier
Proving (or refuting) $D \ge g^{1+\delta}/\operatorname{poly}(r)$ for $r \ge 2$ when $k = \operatorname{poly}(r)$ (independent of $g$) reduces via Theorem 3.3 and Corollary 3.5 to the following clean core question:

> **Core Open Problem (Gauge-Fixed Rank-$\rho$ Growth, $\rho \ge 2$):** Given $C \subseteq \mathbb{C}^S$ ($|S| = \Omega(g^2/r)$, $\dim C = D$), an invertible $G \in M_\rho(C)$ ($\rho \ge 2$), and $k' = \operatorname{poly}(r)$ pairs $(\tilde{\mathbf{U}}_l, \tilde{\mathbf{V}}_l)$ in $C^\rho$ of dimension $\le g$ satisfying $\tilde{\mathbf{U}}_l^T G^{-1} \tilde{\mathbf{V}}_l = \mathbb{C}^S$ and $\tilde{\mathbf{U}}_l^T G^{-1} \tilde{\mathbf{V}}_m \subseteq C$ ($l \ne m$), must $D \ge g^{1+\delta}/\operatorname{poly}(r)$?

Our results rule out $C = \{f(x)+h(y)\}$ (Theorem 4.3), monomial/character spaces (Theorem 4.1), constant-direction rank-2 spaces (Theorem 4.2), and any $\rho = 1$ collapse (Corollary 3.5), while Theorem 5.1 shows that resolving the general $\rho \ge 2$ case requires a multi-component inverse/growth lemma that works *without* bounding $\dim(\mathbf{A} \otimes \mathbf{X})$ or splitting $\mathbf{X}$ into pointwise-rank-1 subspaces (or else exploiting the exact $e_{(a,b)}$ alignment of P1 beyond P2).
