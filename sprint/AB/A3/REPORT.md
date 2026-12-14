# Weighted Spectral Bridges for Two-Layer `PosFree.outputGrid` Match3 (Track A / A3)

## 1. Executive Summary & Main Results

We investigate weighted spectral bridges for **two-layer Match3 modulo $N^4$** with arbitrary `nn.Embedding`, arbitrary score spread, logarithmic precision ($p = O(\log N)$), and external output quantization (`PosFree.outputGrid`), building on:
- [`sprint/Geometry/Fiber.lean`](../../Geometry/Fiber.lean) (`erase_weight`: eliminating a partial rank-$r$ nonzero weight on $r$ blocks of a relation $E$, losing a factor $r$ in the number of bits),
- [`sprint/Geometry/Comparison.lean`](../../Geometry/Comparison.lean) & [`sprint/comparison_wires.md`](../../comparison_wires.md) (exact sparse factorizations `Factors` for `PosFree.outputGrid` Layer 1), and
- [`sprint/SpectralSupport/REPORT.md`](../../SpectralSupport/REPORT.md) (wire lower bounds for unweighted $R_n$, monotone $5^{n/2}$ bound, and support-only / $\mathsf{ETHR}\circ\mathsf{ETHR}$ barriers).

Throughout, let $R_n(x, y) = \mathbf{1}[x \cap y = \emptyset]$ on $\{0,1\}^n \times \{0,1\}^n$ ($n = \lfloor (N-1)/2 \rfloor$), let `Factors(M, a, b)` denote a depth-2 factorization $M(x, y) = \sum_{i \in I} u(x, i) v(y, i)$ over a field $\mathbb{F}$ with $\operatorname{nz}(u(x)) \le a$ and $\operatorname{nz}(v(y)) \le b$, and assume the unweighted wire lower bound:
$$\text{Factors}(R_m, a', b') \implies \log_2(a' b') \ge \gamma m - o(m) \qquad (\text{for an absolute } \gamma > 0). \tag{WLB}$$
For Layer 1 (`PosFree.outputGrid`, $H$ heads, width $m_1$, $p$-bit monotone quantization), [`Comparison.lean`](../../Geometry/Comparison.lean) gives `Factors` degree $B = 2(2^p \cdot 2(n+1))^{Hm_1} = 2^{O(J)}$ where $J := H m_1 (p + \log_2(2N))$, so every Layer-2 numerator $N_{h,o}$ and denominator $Z_h = \sum_{j=1}^N e^{s_h(Z_t, Z_j)}$ has `Factors(..., N B^2, N B^2)`.

| Result | Regime for Weight $W$ (with $W \neq 0$ on $\operatorname{supp}(R_n)$) | Reduction / Lower Bound | Improvement over `Fiber.lean` ($m = n/r$) |
|---|---|---|---|
| **Theorem 1** (Zero-Bit-Loss Low-Degree Elimination) | Multilinear $x$-degree $\le d$ (monomial family $\mathcal{F} \subseteq \binom{[n]}{\le d}$, arbitrary rank up to $\binom{n}{\le d}$) over **every** field $\mathbb{F}$ (incl. $\mathbb{F}_2$) | $\text{Factors}(R_n \odot W, a, b) \implies \text{Factors}\!\big(R_n,\, (\sum_{T \in \mathcal{F}} 2^{|T|}) a,\, b\big) \le ((2n+1)^d a, b)$ | **Zero bit loss ($m=n$)**; retains $\Omega(\gamma n)$ bits even at rank $2^{\Theta(n)}$ ($d = c\gamma n/\log n$), where `Fiber.lean` fails at $d=1$ |
| **Theorem 2(a)** (Linear Pajor Inequality) | Arbitrary $u : \{0,1\}^n \to \mathbb{F}^r \setminus \{0\}$ over **every** field $\mathbb{F}$ | $\sum_{S \subseteq [n]} \dim I_u(S) \ge 2^n \implies \exists S$ of size $m \ge H_2^{-1}(1 - \frac{\log_2 r}{n}) n$ with $I_u(S) \neq \{0\}$ | Replaces factor $r$ by **$\log_2 r$** (additive $\sqrt{n \log r}$ loss) |
| **Theorem 2(b)** (Projective-Class / Coloring Elimination) | $u(x)$ lies in $\le T$ projective lines ($W(x, y) = \alpha(x) v_{c(x)}(y)$) | $\text{Factors}(R_m, a, b)$ with $m \ge H_2^{-1}(1 - \frac{\log_2 T}{n}) n$ (**zero** degree overhead!) | Beats both `Fiber.lean` and row-partitioning `Factors(R_n, a, Tb)`; exponent $1$ up to $T = 2^{(1-\varepsilon)n}$ |
| **Theorem 2(c)** (Non-Degenerate Rank-$r$ Elimination) | Rank-$r$ $W = \langle u, v \rangle$ satisfying non-annihilation $I_u(S) \not\subseteq \ker(v(y_S, 0^{\bar{S}}))$ on a Pajor witness $S$ | $\text{Factors}(R_m, r a, b)$ over $\mathbb{K} \supseteq \mathbb{F}$ with $m \ge H_2^{-1}(1 - \frac{\log_2 r}{n}) n$ | Beats factor $r$ to **additive $\log_2 r$**; gives **exponent $1$** ($J = \Omega(\gamma N)$) even when $r = 2^{O(J)}$ |
| **Theorem 2(d)** (Block-Splitting Conservation Law) | Grassmannian transversality halving & two-sided rank-1 pairing on $E^{\otimes k}$ | Both schemes exist and preserve nonvanishing, but obey $f(r) = f(t) + f(r-t) = r$ | Explains why block-level recursion cannot beat $r$ blocks |
| **Theorem 3** (Unconditional Cramer–$\gamma_2$ Bridge) | Arbitrary real-weight sum $F = \sum_{\ell=1}^K c_\ell B_\ell$ of integer matrices ($\|B_\ell\|_\infty \le M, \gamma_2(B_\ell) \le \Gamma$), **unbounded spread, no WLB** | Positive-on-support: $K \log_2(M\sqrt{K}) + \log_2(K\Gamma) \ge 0.2075\, n$ ($K = \Omega(n/\log n)$ for blocky). Arbitrary signs: $K = \Omega(\sqrt{n/\log n})$ | **Unconditional** (no Hypothesis F, no algebraicity/precision on Layer 2); gives $|\mathcal{S}_1| = \Omega(\sqrt{n/\log n})$ ($pHm_1 = \Omega(\log N)$) |
| **Theorem 4** (Two-Layer Exact-Mean Match3 Corollaries) | Exact-mean Layer 2 ($N/Z = R_n$ or $\sum_h N_h/Z_h = R_n$) under structural hypotheses | Positive exponents: $J = \Omega(\sqrt{N}/\log N)$ ($v \ge 0$ or $v \le 1$, unconditional); $J = \Omega(\gamma N)$ (low-degree, projective-finite, or non-annihilating rank-$r$ $Z$); $J = \Omega(N)$ (monotone, unconditional) | Positive exponents ($1/2$ to $1$) for every covered regime |
| **Adversaries 1–5** (Sharp Obstructions) | Abstract $r-1$ blocks; covering codes; annihilation & conic failure; multi-scale blocky; rounded `outputGrid` threshold collapse | Five explicit counterexamples ruling out overly broad bridges | Pinpoints exact boundary of what is provable |

All 9 theorem and adversary tests are verified in [`verify_a3.py`](verify_a3.py) (9/9 passing, log in [`verify_a3.txt`](verify_a3.txt)).

---

## 2. Theorem 1: Zero-Bit-Loss Elimination of Low-Degree and Local Weights

### Theorem 1 (Column-Partitioned Discrete Derivative Elimination)
Let $\mathbb{F}$ be **any** field (including $\operatorname{char}\mathbb{F} = 2$), let $\mathcal{F} \subseteq 2^{[n]}$ be any collection of subsets, and let
$$W(x, y) = \sum_{T \in \mathcal{F}} c_T(y) \prod_{i \in T} x_i \qquad (x, y \in \{0, 1\}^n)$$
with completely arbitrary coefficient functions $c_T : \{0, 1\}^n \to \mathbb{F}$ such that $W(x, y) \neq 0$ whenever $x \cap y = \emptyset$. If $\text{Factors}(R_n \odot W, a, b)$, then
$$\text{Factors}\!\left(R_n,\, \left(\sum_{T \in \mathcal{F}} 2^{|T|}\right) a,\, b\right).$$
In particular:
1. **(Bounded multilinear degree $d$):** If $\mathcal{F} = \binom{[n]}{\le d}$ (where $\operatorname{rank}(W)$ can reach $\sum_{k=0}^d \binom{n}{k}$), then $\text{Factors}(R_n, (2n+1)^d a, b)$ (since $\sum_{k=0}^d \binom{n}{k} 2^k \le (2n+1)^d$), and under (WLB):
   $$\log_2(a b) + d \log_2(2n + 1) \ge \gamma n - o(n).$$
2. **(Sums of $d$-local functions):** If $W(x, y) = \sum_{\ell=1}^L f_\ell(x|_{S_\ell}, y)$ with $|S_\ell| \le d$ and arbitrary $f_\ell$, then $|\mathcal{F}| \le L \cdot 2^d$ with $|T| \le d$ for all $T \in \mathcal{F}$, giving $\text{Factors}(R_n, L \cdot 4^d \cdot a, b)$.
3. **(Symmetry):** The identical result holds for $y$-degree $\le d$, yielding $\text{Factors}(R_n, a, (2n+1)^d b)$.

### Proof
Since $0^n \cap y = \emptyset$ for every $y \in \{0, 1\}^n$, evaluating $W(0^n, y) \neq 0$ forces $\emptyset \in \mathcal{F}$ and $c_\emptyset(y) = W(0^n, y) \neq 0$ for every $y$.

For each column $y \in \{0, 1\}^n$, define the nonempty set of active disjoint monomials
$$\mathcal{A}(y) := \{ T \in \mathcal{F} : T \cap y = \emptyset \text{ and } c_T(y) \neq 0 \} \ni \emptyset,$$
and fix a **maximum-cardinality** element $T^*(y) \in \arg\max_{T \in \mathcal{A}(y)} |T|$. This partitions $\{0, 1\}^n$ into pairwise disjoint column sets $Y_T := \{y : T^*(y) = T\}$ indexed by $T \in \mathcal{F}$.

For any $T \subseteq [n]$, $x \in \{0, 1\}^n$, and $z \in \{0, 1\}^T$, write $\pi_T^z(x) \in \{0, 1\}^n$ for the vector obtained from $x$ by setting coordinates in $T$ to $z$ and keeping coordinates in $[n] \setminus T$ unchanged. Define the discrete derivative along $T$:
$$\Delta_T M(x, y) := \sum_{z \in \{0, 1\}^T} (-1)^{|T| - |z|} M(\pi_T^z(x), y), \qquad M := R_n \odot W.$$

Fix $y \in Y_T$ (so $T \cap y = \emptyset$ and $c_T(y) \neq 0$) and any $x \in \{0, 1\}^n$. Because $T \cap y = \emptyset$, for every $z \in \{0, 1\}^T$ we have $\pi_T^z(x) \cap y = (x \setminus T) \cap y = x \cap y$, hence $R_n(\pi_T^z(x), y) = R_n(x, y)$. Therefore:
- If $x \cap y \neq \emptyset$, then every term vanishes, so $\Delta_T M(x, y) = 0 = c_T(y) R_n(x, y)$.
- If $x \cap y = \emptyset$, then expanding $W(\pi_T^z(x), y)$ yields
  $$\Delta_T M(x, y) = \sum_{S \in \mathcal{F}} c_S(y) \left(\prod_{i \in S \setminus T} x_i\right) \underbrace{\sum_{z \in \{0, 1\}^T} (-1)^{|T| - |z|} \prod_{j \in S \cap T} z_j}_{\prod_{j \in T} \big(\sum_{z_j \in \{0,1\}} (-1)^{1 - z_j} z_j^{\mathbf{1}[j \in S]}\big)}.$$
  Over **every** field $\mathbb{F}$ (including $\operatorname{char}\mathbb{F} = 2$, where $(-1)+1 = 0$), the inner factor at $j \in T$ equals $0$ if $j \notin S$ and $1$ if $j \in S$, so the sum over $z$ equals $\mathbf{1}[T \subseteq S]$. Moreover, for any $S \supseteq T$:
  - If $S \cap y \neq \emptyset$, pick $i \in S \cap y$; since $T \cap y = \emptyset$, $i \in S \setminus T$, and $x \cap y = \emptyset$ forces $x_i = 0$, killing $\prod_{i' \in S \setminus T} x_{i'}$.
  - If $S \cap y = \emptyset$ and $S \supsetneq T$, then $|S| > |T| = |T^*(y)|$, so maximality of $T^*(y)$ forces $c_S(y) = 0$.
  Hence only $S = T$ survives, giving $\Delta_T M(x, y) = c_T(y) = c_T(y) R_n(x, y)$.

Now let $M(x, y) = \sum_{\ell \in I} u(x, \ell) v(y, \ell)$ witness $\text{Factors}(M, a, b)$. Define the new middle index set $I' := \mathcal{F} \times I$ and factors:
$$u'\big(x, (T, \ell)\big) := \sum_{z \in \{0, 1\}^T} (-1)^{|T| - |z|} u(\pi_T^z(x), \ell), \qquad v'\big(y, (T, \ell)\big) := \mathbf{1}[T^*(y) = T]\, c_T(y)^{-1}\, v(y, \ell).$$
Then $\sum_{(T, \ell) \in I'} u'(x, (T, \ell)) v'(y, (T, \ell)) = c_{T^*(y)}(y)^{-1} \Delta_{T^*(y)} M(x, y) = R_n(x, y)$. For every $x$, $\operatorname{nz}(u'(x)) \le \sum_{T \in \mathcal{F}} 2^{|T|} a$. For every $y$, only $T = T^*(y)$ is nonzero, so $\operatorname{nz}(v'(y)) \le \operatorname{nz}(v(y)) \le b$. $\blacksquare$

**Comparison with `Fiber.lean`:** At $d = 1$ ($\operatorname{rank}(W) = n + 1$), `Fiber.lean` splits $n$ bits into $n+1$ blocks and becomes vacuous ($m = \lfloor n/(n+1) \rfloor = 0$). Theorem 1 loses **zero bits** and only multiplies row degree by $2n+1$. Even at $d = \lfloor \frac{\gamma n}{4 \log_2(2n+1)} \rfloor$, where $\operatorname{rank}(W) = 2^{\Theta(n)}$, Theorem 1 still proves $\log_2(ab) \ge \frac{3}{4}\gamma n - o(n)$.

---

## 3. Theorem 2: Linear Pajor Fiber-Intersection Theorem & Block-Splitting Conservation Law

### Theorem 2(a) (Linear Pajor Inequality for Hypercube Fibers)
Let $\mathbb{F}$ be any field, $V$ a vector space of dimension $r$ over $\mathbb{F}$, and $u : \{0, 1\}^n \to V \setminus \{0\}$ an arbitrary map. For each subset $S \subseteq [n]$ and $x_S \in \{0, 1\}^S$, define the fiber span and common fiber intersection:
$$L_S(x_S) := \operatorname{span}_{\mathbb{F}}\!\left\{ u(x_S, z) : z \in \{0, 1\}^{[n] \setminus S} \right\}, \qquad I_u(S) := \bigcap_{x_S \in \{0, 1\}^S} L_S(x_S) \subseteq V.$$
Then
$$\sum_{S \subseteq [n]} \dim_{\mathbb{F}} I_u(S) \ge 2^n.$$
Consequently, there exists a subset $S \subseteq [n]$ of size $m = |S|$ satisfying
$$r \sum_{k=0}^{m-1} \binom{n}{k} \ge 2^n \qquad \left(\text{hence } m \ge H_2^{-1}\!\left(1 - \frac{\log_2 r}{n}\right) n \ge \frac{n}{2} - \sqrt{\frac{\ln 2}{2} n \log_2 r} \text{ for } \log_2 r < n\right)$$
such that $I_u(S) \neq \{0\}$.

### Proof
By induction on $n$. For $n = 0$, the unique subset is $S = \emptyset$, and $I_u(\emptyset) = \operatorname{span}\{u()\}$ has dimension $1 = 2^0$ since $u() \neq 0$.

For $n \ge 1$, split $u$ on the last coordinate into $u_0, u_1 : \{0, 1\}^{n-1} \to V \setminus \{0\}$ via $u_b(x') := u(x', b)$. Fix any $S \subseteq [n - 1]$.
1. For $S \cup \{n\}$, the fibers are $(x_S, 0)$ and $(x_S, 1)$, whose spans are $L_S^{(u_0)}(x_S)$ and $L_S^{(u_1)}(x_S)$ respectively; hence
   $$I_u(S \cup \{n\}) = I_{u_0}(S) \cap I_{u_1}(S).$$
2. For $S$, each fiber $\{x_S\} \times \{0, 1\}^{[n] \setminus S}$ is the union of the $u_0$-fiber and $u_1$-fiber, so
   $$L_S^{(u)}(x_S) = L_S^{(u_0)}(x_S) + L_S^{(u_1)}(x_S) \supseteq I_{u_0}(S) + I_{u_1}(S) \qquad \forall x_S \in \{0, 1\}^S.$$
   Intersecting over all $x_S \in \{0, 1\}^S$ gives $I_u(S) \supseteq I_{u_0}(S) + I_{u_1}(S)$.
3. By Grassmann's dimension formula,
   $$\dim I_u(S) + \dim I_u(S \cup \{n\}) \ge \dim\!\big(I_{u_0}(S) + I_{u_1}(S)\big) + \dim\!\big(I_{u_0}(S) \cap I_{u_1}(S)\big) = \dim I_{u_0}(S) + \dim I_{u_1}(S).$$

Summing over all $S \subseteq [n - 1]$ yields $\sum_{S \subseteq [n]} \dim I_u(S) \ge \sum_{S \subseteq [n-1]} \dim I_{u_0}(S) + \sum_{S \subseteq [n-1]} \dim I_{u_1}(S) \ge 2^{n-1} + 2^{n-1} = 2^n$.

Finally, if $I_u(S) = \{0\}$ for every $S$ with $|S| \ge m$, then $2^n \le \sum_{|S| < m} \dim I_u(S) \le r \sum_{k=0}^{m-1} \binom{n}{k}$, proving the existence of $S$ with $|S| \ge m$ and $I_u(S) \neq \{0\}$. $\blacksquare$

### Theorem 2(b) (Projective-Class / Coloring Elimination with Zero Degree Loss)
Suppose $W(x, y) = \langle u(x), v(y) \rangle \neq 0$ on $\operatorname{supp}(R_n)$ where $u(x)$ takes at most $T$ distinct projective lines (equivalently $W(x, y) = \alpha(x) v_{c(x)}(y)$ for a coloring $c : \{0, 1\}^n \to [T]$ and $\alpha(x) \neq 0$). If $\text{Factors}(R_n \odot W, a, b)$, then there exists $m$ with $T \sum_{k=0}^{m-1} \binom{n}{k} \ge 2^n$ (so $m \ge H_2^{-1}(1 - \frac{\log_2 T}{n}) n$) such that
$$\text{Factors}(R_m, a, b).$$

**Proof.** Apply Sauer–Shelah (or Theorem 2(a) to $x \mapsto e_{c(x)} \in \mathbb{F}^T$): the largest color class $A_{j^*} = c^{-1}(j^*)$ has size $\ge 2^n / T$, hence shatters some $S \subseteq [n]$ of size $m$. For each $x_S \in \{0, 1\}^S$, pick a single completion $z(x_S) \in \{0, 1\}^{\bar{S}}$ with $c(x_S, z(x_S)) = j^*$. Setting $y_{\bar{S}} = 0^{\bar{S}}$, we have $(x_S, z(x_S)) \cap (y_S, 0^{\bar{S}}) = \emptyset \iff x_S \cap y_S = \emptyset$. Scaling row $x_S$ by $\alpha(x_S, z(x_S))^{-1}$ and column $y_S$ by $v_{j^*}(y_S, 0^{\bar{S}})^{-1}$ (nonzero since $(0^S, z(0^S))$ is disjoint from $(y_S, 0^{\bar{S}})$) recovers exact $R_m$ via `relabel` and `scale` with **zero** increase in $(a, b)$. $\blacksquare$

*Remark:* Naive row partitioning by color gives $\text{Factors}(R_n, a, T b)$, which fails once $T \ge 2^{\gamma n}$. Theorem 2(b) has **zero** $T$-dependence in $(a, b)$ and yields $\log_2(ab) = \Omega(\gamma n)$ all the way up to $T = 2^{(1 - \varepsilon) n}$.

### Theorem 2(c) (Non-Degenerate Rank-$r$ Elimination with $\log_2 r$ Loss)
Let $W(x, y) = \langle u(x), v(y) \rangle \neq 0$ on $\operatorname{supp}(R_n)$ with $\dim \operatorname{span}(\operatorname{range} u) \le r$, and suppose $\text{Factors}(R_n \odot W, a, b)$ over $\mathbb{F}$. Let $S \subseteq [n]$ ($|S| = m$) be any Linear-Pajor witness ($I_u(S) \neq \{0\}$) satisfying the **non-annihilation condition**:
$$\forall y_S \in \{0, 1\}^S, \qquad I_u(S) \not\subseteq \ker\!\big(v(y_S, 0^{\bar{S}})\big). \tag{NA}$$
(Note: (NA) holds automatically whenever $I_u(S)$ contains any vector of the form $u(0^S, z_0)$, or whenever $v$ is generic.) Then over any infinite field extension $\mathbb{K} \supseteq \mathbb{F}$ (via `Factors.baseChange`),
$$\text{Factors}(R_m, r \cdot a, b).$$
In particular, if a witness $S$ from Theorem 2(a) satisfies (NA), then under (WLB):
$$\log_2(a b) + \log_2 r \ge \gamma \cdot H_2^{-1}\!\left(1 - \frac{\log_2 r}{n}\right) n - o(n).$$

**Proof.** Over an infinite field $\mathbb{K}$, the finite union $\bigcup_{y_S \in \{0,1\}^S} \big(I_u(S) \cap \ker(v(y_S, 0^{\bar{S}}))\big)$ of proper subspaces cannot cover $I_u(S)$. Pick $w^* \in I_u(S)$ outside this union. For each $x_S \in \{0, 1\}^S$, since $w^* \in L_S(x_S)$, `fiber_combo` expresses $w^* = \sum_{z \in p(x_S)} c(x_S, z) u(x_S, z)$ with $|p(x_S)| \le r$. Applying `mixRows` on columns $(y_S, 0^{\bar{S}})$ and scaling column $y_S$ by $\langle w^*, v(y_S, 0^{\bar{S}}) \rangle^{-1} \neq 0$ recovers exact $R_m$ with `Factors(R_m, r*a, b)`. $\blacksquare$

### Theorem 2(d) (Grassmannian Dimension-Halving, Two-Sided Rank-1 Pairing, and the Block-Splitting Conservation Law)
On an abstract tensor power $E^{\otimes k}$ (where $E$ has universal $x_0, y_0$) with $\dim V \le r$ and $\mathbb{F}$ infinite (via `Factors.baseChange`):
1. **(Grassmannian Transversality Halving):** Split $k = A + B$ blocks and pick any $t \in \{1, \dots, r - 1\}$. Either some $x_L \in X^A$ has $\dim L(x_L) \le t$ (fixing $(x_L, y_0^A)$ reduces to $B$ blocks of rank $\le t$), **or** every $x_L \in X^A$ has $\dim L(x_L) \ge t + 1$. In the latter case, for each $x_L$ pick a generic $(t+1)$-subspace $L'(x_L) \subseteq L(x_L)$ not contained in any $\ker(v(y_L, y_0^B))$ for $E^{\otimes A}(x_L, y_L)$ (possible since $v(y_L, y_0^B)$ is nonvanishing on $L(x_L)$). Then $\dim(L'(x_L) \cap \ker(v(y_L, y_0^B))) = t$. A generic $(r - t)$-dimensional subspace $H \in \operatorname{Gr}(r - t, V)$ meets every $L'(x_L) \cap \ker(v(y_L, y_0^B))$ trivially (since $(r - t) + t = r$) while meeting every $L'(x_L)$ nontrivially (since $(r - t) + (t + 1) = r + 1 > r$). Choosing $w(x_L) \in H \cap L'(x_L) \setminus \{0\}$ and mixing $\le r$ rows per $x_L$ produces a nonvanishing weight on $E^{\otimes A}$ of rank $\le r - t$ with `Factors(..., r*a, b)`.
2. **(Two-Sided Rank-1 Pairing):** Split $k = 1 + A + B$ blocks and pick $t_X + t_Y = r - 1$. If $\dim L_X(x_L) \ge t_X + 1$ for all $x_L$ and $\dim L_Y(y_L) \ge t_Y + 1$ for all $y_L$, choose a dual pair $(e, f)$ with $\langle e, f \rangle = 1$, $V = \mathbb{F} e \oplus U$, and generic $W_X \subseteq U$ ($\dim = r - t_X - 1$), $W_Y \subseteq W_X^\perp \subseteq U^*$ ($\dim = r - t_Y - 1$, feasible since $(r - t_X - 1) + (r - t_Y - 1) = r - 1 = \dim U$). Setting $H_X = \mathbb{F} e \oplus W_X$, $H_Y = \mathbb{F} f \oplus W_Y$, the pairing $\langle \cdot, \cdot \rangle|_{H_X \times H_Y}$ has **rank 1**, and generic transversality guarantees $w_X(x_L) \notin W_X$, $w_Y(y_L) \notin W_Y$, recovering $E$ in a single two-sided mixing step (`Factors(E, r*a, r*b)`).
3. **(Exact Conservation Law):** Both recursions obey $f(r) = \min_{1 \le t < r} (f(t) + f(r-t)) = r$ and $g(r) = \min_{t_X + t_Y = r-1} (1 + g(t_X) + g(t_Y)) = r$. Thus the ratio $\text{blocks}/\text{rank}$ is an exact invariant of all block-splitting fiber recursions — proving structurally why coordinate-level combinatorics (Theorems 1 and 2(a)–(c)) is necessary to beat factor $r$.

---

## 4. Theorem 3: Unconditional Cramer–$\gamma_2$ Bridge for Arbitrary-Spread Real Blocky Sums

This theorem eliminates **arbitrary real score/coefficient spread** without Hypothesis F, without algebraicity (Lindemann–Weierstrass), and without any precision bound on Layer 2.

### Theorem 3 (Unconditional LP-Vertex Compression + $\gamma_2$ Spectral Bound)
Let $B_1, \dots, B_K \in \mathbb{Z}^{2^n \times 2^n}$ be arbitrary integer matrices with $\|B_\ell\|_\infty \le M$ and $\gamma_2(B_\ell) \le \Gamma$ for all $\ell \in [K]$. Suppose there exist **arbitrary real** scalars $c_1, \dots, c_K \in \mathbb{R}$ (arbitrary magnitude and spread) such that $F := \sum_{\ell=1}^K c_\ell B_\ell$ satisfies:
1. **(Positive-on-support):** $F(x, y) = 0$ for all $x \cap y \neq \emptyset$, and $F(x, y) > 0$ for all $x \cap y = \emptyset$. Then
   $$K \log_2(M \sqrt{K}) + \log_2(K \Gamma) \ge n \log_2\!\left(\frac{2}{\sqrt{3}}\right) \approx 0.207519\, n.$$
   In particular, for blocky matrices ($M = 1, \Gamma = 1$): $K \ge (0.415 - o(1)) \frac{n}{\log_2 n}$ **unconditionally**.
2. **(Arbitrary-sign support-only):** $F(x, y) \neq 0 \iff x \cap y = \emptyset$. Then applying (1) to $F^{\odot 2}$ ($K' = \binom{K+1}{2}$, $M' = M^2$, $\Gamma' = \Gamma^2$) gives
   $$\binom{K+1}{2} \log_2\!\left(M^2 \sqrt{\binom{K+1}{2}}\right) + \log_2\!\left(\binom{K+1}{2} \Gamma^2\right) \ge 0.207519\, n.$$
   In particular, for blocky matrices ($M = 1, \Gamma = 1$): $K \ge (0.91 - o(1)) \sqrt{\frac{n}{\log_2 n}}$ **unconditionally**.

### Proof
For (1), rescale $c$ by $1 / \min_{x \cap y = \emptyset} F(x, y) > 0$ so that $c$ is feasible for the linear program:
$$c_\ell = c_\ell^+ - c_\ell^-, \quad c_\ell^+, c_\ell^- \ge 0, \qquad \sum_{\ell=1}^K c_\ell B_\ell(x, y) = 0 \;\; (\forall x \cap y \neq \emptyset), \qquad \sum_{\ell=1}^K c_\ell B_\ell(x, y) \ge 1 \;\; (\forall x \cap y = \emptyset).$$
Because the feasible polyhedron lies in $\mathbb{R}_{\ge 0}^{2K}$, it is pointed and nonempty, hence possesses a vertex (extreme point) $(c^{*+}, c^{*-})$. At any vertex, at most one of $c^{*+}_\ell, c^{*-}_\ell$ is nonzero for each $\ell$ (otherwise subtracting $\varepsilon > 0$ from both contradicts extremality). Dropping the zero variables leaves $k \le K$ nonzero variables $\tilde{c}$ determined uniquely by a $k \times k$ invertible tight subsystem $A \tilde{c} = b$, where $A \in (\mathbb{Z} \cap [-M, M])^{k \times k}$ and $b \in \{0, 1\}^k$. Since $A$ is integral and nonsingular, $|\det A| \ge 1$. By Cramer's rule and Hadamard's inequality, every coordinate satisfies
$$|c^*_\ell| = \frac{|\det A_\ell|}{|\det A|} \le |\det A_\ell| \le (M \sqrt{k})^k \le (M \sqrt{K})^K.$$
Hence $F^* := \sum_{\ell=1}^K c^*_\ell B_\ell$ vanishes on $x \cap y \neq \emptyset$, satisfies $F^*(x, y) \ge 1$ on $x \cap y = \emptyset$, and obeys
$$\gamma_2(F^*) \le \sum_{\ell=1}^K |c^*_\ell| \gamma_2(B_\ell) \le K (M \sqrt{K})^K \Gamma.$$
Finally, by the spectral witness of [`sprint/zeros.md`](../../zeros.md) eq. (3): with $U = \frac{1}{3}\begin{pmatrix}1&1\\1&0\end{pmatrix}$, $W_1 = \frac{1}{6}\begin{pmatrix}2&2\\2&-1\end{pmatrix}$, $\mu = (2/3, 1/3)$, and $D = \operatorname{diag}(\sqrt{\mu})$, $W_1$ agrees with $U$ on $\operatorname{supp}(R_1)$ and $D^{-1} W_1 D^{-1} = \begin{pmatrix}1/2 & 1/\sqrt{2} \\ 1/\sqrt{2} & -1/2\end{pmatrix}$ has exact operator norm $\sqrt{3}/2$. Therefore
$$1 \le \mathbb{E}_{U^{\otimes n}}[F^*] = \langle W_1^{\otimes n}, F^* \rangle \le \|D^{-1} W_1 D^{-1}\|_{\text{op}}^n \cdot \|D^{\otimes n} F^* D^{\otimes n}\|_* \le \left(\frac{\sqrt{3}}{2}\right)^n \gamma_2(F^*).$$
Substituting the $\gamma_2(F^*)$ bound and taking $\log_2$ yields (1). For (2), $F^{\odot 2} = \sum_{1 \le i \le j \le K} d_{ij} (B_i \odot B_j)$ is positive on $x \cap y = \emptyset$, zero on $x \cap y \neq \emptyset$, with $\|B_i \odot B_j\|_\infty \le M^2$ and $\gamma_2(B_i \odot B_j) \le \Gamma^2$ by Schur submultiplicativity of $\gamma_2$. $\blacksquare$

### Corollary 3.1 (Unconditional Exact-Mean Two-Layer `PosFree.outputGrid` Match3 Bound)
In a two-layer `PosFree.outputGrid` network on the disjointness cube with Layer-1 state alphabet $\mathcal{S}_1$ ($|\mathcal{S}_1| \le 2 \cdot 2^{pHm_1}$), every Layer-2 numerator-denominator linear residual $N_{h,o} - \theta Z_h$ has the form $\sum_{u, v \in \mathcal{S}_1} \alpha_{u, v} C_{u, v}(x, y)$ where $C_{u, v}(x, y) := \mathbf{1}[Z_t = u] \cdot \#\{j \in [N] : Z_j = v\} \in \{0, \dots, N\}$ has $M = N$ and $\gamma_2(C_{u, v}) \le N \cdot (2(n+2))^{2Hm_1}$ (via [`Comparison.lean`](../../Geometry/Comparison.lean) and $\gamma_2(\mathrm{GT}) \le n + 2$). If $N_{h,o} - \theta Z_h$ is support-only on $R_n$ (even with completely arbitrary real scores and values in Layer 2), Theorem 3 gives **unconditionally**:
$$|\mathcal{S}_1|^4 \log_2(N |\mathcal{S}_1|) + Hm_1 \log_2(2n+4) = \Omega(n) \implies p H m_1 = \Omega(\log N)$$
(and $|\mathcal{S}_1|^2 \log_2(N |\mathcal{S}_1|) = \Omega(n)$ when positive-on-support).

---

## 5. Theorem 4: Positive-Exponent Bridges for Two-Layer `PosFree.outputGrid` Match3

Consider a two-layer `PosFree.outputGrid` network solving Match3 mod $N^4$ on the disjointness cube ($n = \lfloor (N-1)/2 \rfloor$), with arbitrary `nn.Embedding`, arbitrary score spread, $H$ heads, width $m_1$, $p$-bit quantization, and Layer-1 cost $J := H m_1 (p + \log_2(2N))$.

### Theorem 4 (Exact-Mean Layer-2 Bridges Yielding Positive Exponents)
Assume (WLB) for items (2)–(4); items (1) and (5) are **unconditional**.
1. **(One-sided value range, exact single-head mean $N/Z = R_n$ or $1 - R_n$):** If the Layer-2 value map $v(Z_j)$ satisfies $v(Z_j) \ge 0$ for all $j$ (or $v(Z_j) \le 1$ for all $j$), then $N/Z = 0 \iff \forall j, v(Z_j) = 0$ (resp. $N/Z = 1 \iff \forall j, v(Z_j) = 1$). Thus $R_n$ (or $1 - R_n$) is computed by an OR of single-row predicates $g(Z_t, Z_j)$, whence [`sprint/paired_cells.md`](../../paired_cells.md) yields **$J = \Omega(\sqrt{N} / \log N)$ unconditionally**. (Therefore any nontrivial exact-mean Layer 2 *must* use signed cancellation on both YES and NO.)
2. **(Low-degree / $d$-local normalizer $Z$):** If $N = R_n \odot Z$ where $Z$ has multilinear $x$-degree (or $y$-degree) $\le d$ (arbitrary rank up to $\binom{n}{\le d}$), Theorem 1 gives
   $$J + d \log_2(2N) = \Omega(\gamma N),$$
   achieving **exponent $1$** ($J = \Omega(\gamma N)$) whenever $d \le c \gamma N / \log N$.
3. **(Projective-finite normalizer $Z$):** If $N = R_n \odot Z$ where $Z(x, y) = \langle u(x), v(y) \rangle$ has at most $T$ projective row (or column) classes, Theorem 2(b) gives **$J = \Omega(\gamma N)$ (exponent $1$)** for every $T \le 2^{(1 - \varepsilon) n}$.
4. **(Non-annihilating rank-$r$ normalizer $Z$, or $H$-head exact sum $\sum_{h=1}^H N_h/Z_h = R_n$):** Clearing denominators yields $M = R_n \odot W$ with $W = \prod_{h=1}^H Z_h$ and $\text{Factors}(M, H(NB^2)^H, H(NB^2)^H)$. If $\operatorname{rank}(W) \le r$ and $W$ satisfies (NA) on a Theorem 2(a) witness $S$, then Theorem 2(c) gives
   $$H J + \log_2 r = \Omega(\gamma N) \quad \text{(for } \log_2 r \le c n\text{)},$$
   yielding **exponent $1$** for $H = 1$ (even when $r = 2^{O(J)}$!) and **exponent $1/2$** ($J = \Omega(\sqrt{\gamma N})$) for $H \le J$ when $\log_2 r \le c \gamma N$.
5. **(Monotone Layer-2 factorization):** If $M = R_n \odot Z$ admits a nonnegative depth-2 factorization ($U, V \ge 0$), [`SpectralSupport/REPORT.md`](../../SpectralSupport/REPORT.md) Theorem 3 yields $J = \Omega(N)$ **unconditionally** (exponent $1$, rate $\frac{1}{2}\log_2 5 - 1 \approx 0.16096$).

---

## 6. Five Sharp Adversaries Ruling Out Overly Broad Statements

Each adversary below is machine-verified in [`verify_a3.py`](verify_a3.py) (Tests 6–9).

### Adversary 1 (Strict Sharpness of $r$ Blocks in Abstract `Fiber.lean`)
Take $k = r - 1$ blocks of $E$ (with universal $x_0, y_0$ and $|X|, |Y| \ge 2$) and set
$$W(x, y) = 1 + \sum_{i=1}^{r-1} \alpha_i(x_i) \beta_i(y_i)$$
with $\alpha_i(x_0) = \beta_i(y_0) = 0$ and $\alpha_i, \beta_i > 0$ elsewhere. Then $\operatorname{rank}(W) = r$ and $W \ge 1 > 0$ everywhere. For **every** block $j \in [r - 1]$, setting $y_i = y_0$ for all $i \neq j$ collapses $W(x, (y_j, y_0^{\neq j})) = 1 + \alpha_j(x_j) \beta_j(y_j)$, which is **completely independent of all fiber variables $(x_i)_{i \neq j}$** and retains rank $2 > 1$ on block $j$. Thus `erase_weight` cannot be improved from $r$ blocks to $r - 1$ blocks in the abstract setting of [`Fiber.lean`](../../Geometry/Fiber.lean).

### Adversary 2 (Covering-Code Tightness of Linear Pajor / Sauer–Shelah)
Let $C = \{c_1, \dots, c_r\} \subseteq \{0, 1\}^n$ be a covering code of radius $m - 1$ (so $r \sum_{k=0}^{m-1} \binom{n}{k} \ge 2^n$), and define $u(x) = e_{j(x)} \in \mathbb{F}^r$ where $j(x) = \arg\min_j d_H(x, c_j)$. For **every** $S \in \binom{[n]}{m}$ and every $j \in [r]$, the fiber $\{\overline{c_j}|_S\} \times \{0, 1\}^{\bar{S}}$ lies at Hamming distance $\ge m > m - 1$ from $c_j$, so $e_j \notin L_S(\overline{c_j}|_S)$. Hence $I_u(S) = \{0\}$ for every $|S| \ge m$. Explicitly verified at $n = 6, r = 4, m = 3$ with $C = \{000000, 111111, 111000, 000111\}$: all $\binom{6}{3} = 20$ subsets of size $3$ have $I_u(S) = \{0\}$, while $\sum_{|S| \le 2} \dim I_u(S) = 64 = 2^6$ hits Theorem 2(a) with **exact equality**.

### Adversary 3 (Annihilation & Failure of Conic Non-Annihilation)
1. **Complete annihilation of $I_u(S)$ by $K_v(S)$:** For even $n = 2k$, set $W(x, y) = 1 + \sum_{t=1}^k (x_{2t-1} y_{2t} + x_{2t} y_{2t-1})$ (rank $r = n + 1$, $W \ge 1$ everywhere). For every nonempty union $S$ of pairs, $I_u(S) = \operatorname{span}\{e_j : j \notin S\}$ has dimension $n - |S| > 0$, yet $\langle w, v(y_S, 0^{\bar{S}}) \rangle = 0$ **identically** for every $w \in I_u(S)$ and every $y_S \in \{0, 1\}^S$ (i.e., $I_u(S) \subseteq K_v(S)^\perp$). Thus Theorem 2(a) alone cannot guarantee non-annihilation without an additional structural step (note that Theorem 1 *does* eliminate this $W$ with zero bit loss since its $x$-degree is $1$).
2. **Nonnegative $u, v$ do not force nonnegative $I_u(S)$:** In $\mathbb{R}^3$, the two planes $P_1 = \operatorname{span}\{(1,0,1), (0,1,0)\}$ and $P_2 = \operatorname{span}\{(1,0,2), (0,1,1)\}$ are each spanned by nonnegative vectors, yet $P_1 \cap P_2 = \operatorname{span}\{(1, -1, 1)\}$ has mixed signs and is annihilated by the strictly positive vector $v = (1, 2, 1) \in \mathbb{R}_{>0}^3$. Thus even $u \ge 0, v > 0$ does not automatically guarantee (NA) in Theorem 2(c).

### Adversary 4 (Multi-Scale Blocky Spectrum Defeating Heavy/Light Sparsification)
Encode a scale $k \in \{0, \dots, K-1\}$ ($K = 2^t$) in the first $t = \log_2 K$ bits of $x$, and define $f(x) = (k, x_{t+1}, \dots, x_{t+k})$, $g(y) = (k', y_{t+1}, \dots, y_{t+k'})$, and the single blocky matrix $B(x, y) = \mathbf{1}[f(x) = g(y)]$. At every dyadic scale $k$, there are $2^k$ labels each of exact probability $\frac{1}{K} 2^{-k}$. On any random independent-padding embedding of $R_m$ ($\phi(a) = (a, x_A, 0^s)$, $\psi(b) = (b, 0^s, y_B)$), splitting labels at any cutoff $k_{\text{cut}}$ satisfies the exact uncertainty relation
$$\operatorname{rank}(B^{\text{heavy}}) \cdot \mathbb{E}\big[\operatorname{nnz}(B^{\text{light}}|_{R_m})\big] \ge \frac{4^m}{2 K^2}.$$
Thus no single heavy/light threshold $\tau$ can simultaneously force $\operatorname{rank}(B^{\text{heavy}}) = 2^{o(m)}$ and $\mathbb{E}[\operatorname{nnz}(B^{\text{light}}|_{R_m})] \ll 2^{(1+\gamma)m}$. Taking $L = n$ independent copies with weights $2^\ell$ yields a sum of $n$ positive blocky terms with $2^n$ distinct values and full multi-scale spectrum.

### Adversary 5 (Threshold / Output-Rounding Collapse of Abstract `Factors`)
Let $Z(x, y) \equiv 1$ (`Factors(Z, 1, 1)`, rank $1$, constant!) and $N(x, y) = \sum_{i=1}^n x_i y_i$ (`Factors(N, n, n)`, rank $n$, nonnegative sum of $n$ rank-1 blocky terms!). For any grid scale $S \ge 1$, the `PosFree.outputGrid` quantization $Q_S(N(x, y) / Z(x, y)) = \lfloor S \sum_i x_i y_i \rfloor / S$ equals $0$ **if and only if** $x \cap y = \emptyset$!
**Consequence:** Any bridge that abstracts Layer 1 + Layer 2 solely as "`Factors(N, a, b)` and `Factors(Z, a, b)` with a rounded threshold $Q_S(N/Z)$ computing $R_n$" is **provably refuted** (cannot prove even $a, b = \omega(n)$). Overcoming this for genuinely rounded `PosFree.outputGrid` Layer 2 requires keeping the **row-separation** constraint (that $x_i$ and $y_i$ live on distinct rows, as in [`paired_cells.md`](../../paired_cells.md)).

---

## 7. Exact Unresolved Gap

To obtain a positive exponent $H m_1 p = \Omega(N^\alpha)$ ($\alpha > 0$) for **unrestricted** two-layer `PosFree.outputGrid` Match3 mod $N^4$ (with arbitrary `nn.Embedding`, arbitrary score spread, and log precision), three sharp gaps remain:

1. **Unrestricted rank-$r$ weight elimination (closing (NA) in Theorem 2(c)):** Theorem 2(a) finds $S$ of size $m \ge H_2^{-1}(1 - \frac{\log_2 r}{n}) n$ with $I_u(S) \neq \{0\}$, and Theorem 1 eliminates all low-degree weights with zero bit loss. What remains open is eliminating an arbitrary rank-$r$ weight $W = \langle u, v \rangle$ (with $r = 2^{O(J)}$ and arbitrary multilinear degree) when $I_u(S) \subseteq \bigcup_{y_S} \ker(v(y_S, 0^{\bar{S}}))$ on every Pajor witness $S$, without losing a factor $r$ in bits.
2. **Large-rank positive blocky sums $Z = \sum_{\ell=1}^L w_\ell B_\ell$ (exact-mean Layer 2):** Even at **zero score spread** ($w_\ell = 1$, so $Z(x, y) \in \{1, \dots, N\}$ takes $N$ integer values), proving $\text{Factors}(R_n \odot Z, a, b) \implies \log_2(ab) = \Omega(n^\alpha)$ without a coefficient-norm bound sits at the exact boundary of the $T = \Theta(n)$ one-sided-error / weak-equality-rank ($\mathsf{ETHR}\circ\mathsf{ETHR}$) barrier ([`SpectralSupport/REPORT.md`](../../SpectralSupport/REPORT.md) Thm 5.2 & §6.3). Theorem 3 gives $K = \Omega(n / \log n)$ (i.e., $p H m_1 = \Omega(\log N)$) unconditionally, but lifting $K = \Omega(n / \log n)$ to $\log K = \Omega(n^\alpha)$ requires bypassing Cramer's $K^{O(K)}$ determinant blowup.
3. **Genuine output rounding (`PosFree.outputGrid` thresholds at Layer 2):** By Adversary 5, a pure `Factors(N), Factors(Z)` bridge cannot handle rounded thresholds $Q_S(N/Z)$ at all. Obtaining a positive exponent for rounded Layer 2 with arbitrary score spread requires extending the row-separated signed-threshold lower bound of [`paired_cells.md`](../../paired_cells.md) (§"A dense signed threshold with controlled cancellation", currently $b = \widetilde{\Omega}(n^{1/3} / C^{4/3})$) to **unbounded $L_1$/$L_2$ cancellation $C$** — or showing how arbitrary-spread softmax normalization prevents unbounded cancellation on the Match3 distribution.
