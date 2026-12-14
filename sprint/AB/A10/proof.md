# Restricted-Row Face Elimination, Mixed-Row Compression Refutations, and Sparse Positive Denominators

## 1. Executive Summary & Verdict

We analyze the restricted-row generalization of [`sprint/Geometry/Face.lean`](../../Geometry/Face.lean) ([`FaceMix.lean`](../../Geometry/FaceMix.lean), [`FaceSum.lean`](../../Geometry/FaceSum.lean), [`face.md`](../../Geometry/face.md)) aimed at proving $\log(ab) \ge n^c$ for every characteristic-$0$ support-only matrix $F(X,Y)$ ($F(X,Y)\neq 0 \iff Y\subseteq X$) with $\mathrm{Factors}(F,a,b)$, together with the weaker objective where $F = R_n \odot Z$ and $Z > 0$ is a sparse (non-low-rank) exact denominator with $O(N)$ local terms (cf. [`sprint/SpectralSupport/REPORT.md`](../../SpectralSupport/REPORT.md) and [`sprint/AB/A6/proof.md`](../A6/proof.md)).

| Component / Mechanism | Verdict | Core Quantitative Result |
|---|---|---|
| **Step 1: Rank-free cancellation** on $X \in \binom{[n]}{m}$, $m = \lfloor n^\alpha \rfloor$ | **PROVED** (§2) | $\sum_{i=0}^{m-d-1}\binom{n}{i}2^i < \binom{n}{m}$ at $d = \lceil m / ((1-\alpha)\log_2 n) \rceil = O(m/\log n)$; `byColumn` cost $2^{O(m\log\log n / \log n)} = 2^{o(m)}$; `exact_slice` holds verbatim with **no rank assumption** |
| **Key Step (Route 1a): Per-fiber `mixRows` compression** ($T_{A,z} \subseteq P_A(z)$) | **REFUTED** (Thm A, §3) | Explicit Cauchy matrix $F_{\mathrm{Cauchy}}$: for **every** $S, c, d$, $\max_{z}|T_{A^*,z}| \ge 2^{m-o(m)}$ and total lifted count $\sum_A 2^{|S\setminus A|}\sum_z |T_{A,z}| \ge \frac{3^m}{2m+1}$ |
| **Key Step (Route 1b): Low-degree fiber & same-$V$ label compression** | **REFUTED** (Thm B, §4) | Explicit $\mathrm{Factors}(2,2)$ fiber $J_K + I_K$ ($K=2^{|z|}$): `mixRows` of $\mathbf{1}$ needs all $K$ rows; same-$V$ compression $\hat u_z V^\top = w_z$ (even after $H_c^{-1}$ column scaling) needs $\mathrm{nz}(\hat u_z) = K$ for distinct $w_z$ |
| **Key Step (Routes 1c & 2): Unrestricted cross-cover witnesses & $y$-paddings** | **REFUTED** (Thm C, §5) | Generic $F$ on $A=S$: unrestricted $T_z \subseteq \binom{[n]}{m}$ needs $R \ge \min(2^{|z|}, 2^{m-1}+1)$; fixed/variable/witness $y$-paddings reduce directly back to Thm A |
| **Key Step (Routes 3 & 4): Direct `Price.sandwich` spectral charge & $K$ simultaneous faces** | **REFUTED** (Thm A + §6) | `Price.sandwich` needs average lifted $|\mathrm{supp}(c_t)| \ll 2^{\frac{\sqrt{5}}{2}m} \approx 2^{1.1180m}$; Thm A proves every face obeys $\ge \frac{3^m}{2m+1} = 2^{1.5850m - o(m)}$ **parameter-free** for all $d \in [0,m]$ and all $K \ge 1$ |
| **Global complexity barrier** (arbitrary support-only $F$ over char $0$) | **BARRIER** (§6.3) | Proving $\log(ab) \ge n^c$ resolves $2^{\Omega(n^c)}$ weak equality rank and $\mathsf{ETHR}\circ\mathsf{ETHR}$ lower bounds for $\mathrm{NDISJ}_n$ (`SpectralSupport/REPORT.md` Thm 5.2) |
| **Weaker objective: general sparse positive $Z$** ($F = R_n \odot Z$, $O(n)$ nonnegative local terms) | **EQUIVALENCE BARRIER** (Thm E, §7) | $F := F_0^{\odot 2}$, $Z := F_0^{\odot 2} + \sum_{i=1}^n x_i y_i > 0$ ($\mathrm{rank}(Z) \ge 2^n - n$, $\mathrm{Factors}(Z, a^2+n, b^2+n)$) is **polynomially equivalent** to unrestricted support-only $F_0$ |
| **Weaker objective: structured sparse positive $Z$** (extending `Face.lean` & `A6`) | **PROVED** (Thm F, §8) | Four new results: (F1) low-rank $\times$ few-value hybrid; (F2) row-sparse full-rank perturbation $Z = W + E$; (F3) modular collapse of `A6` Barrier 4 whenever $\exists p \mid (\lambda_2-\lambda_3),\, p \nmid N\lambda_3$; (F4) unconditional discrete-grid gap for `A6` Barrier 4 |

All exact rational/modular identities, RREF nullspaces, Cauchy bounds, exhaustive cross-cover checks, equivalence reductions, and Barrier-4 collapses are verified in [`test_a10.py`](test_a10.py) (6/6 passing; full log in [`tests.txt`](tests.txt)).

---

## 2. Step 1: Rank-Free Cancellation on Restricted Rows $\binom{[n]}{m}$ (PROVED)

Let $G = [n]$, let $F : \binom{[n]}{m} \times 2^{[n]} \to \mathbb{F}$ be **any** matrix over **any** field $\mathbb{F}$ (no rank bound, any characteristic) satisfying $F(X,Y) \neq 0 \iff Y \subseteq X$. For $c : \binom{[n]}{m} \to \mathbb{F}$ and $Y, T \subseteq [n]$, define the upper sum
$$H_c(Y, T) := \sum_{\substack{X \in \binom{[n]}{m} \\ T \subseteq X}} c(X) F(X, Y).$$

### Proposition 2.1 (Rank-Free Cancelling Functional)
Let $0 \le d < m \le n$ satisfy
$$E(n, m, d) := \sum_{i=0}^{m-d-1} \binom{n}{i} 2^i < \binom{n}{m}. \tag{1}$$
Then there exist $c : \binom{[n]}{m} \to \mathbb{F}$ and a face $S \in \binom{[n]}{m}$ with $c(S) \neq 0$ such that:
1. $H_c(Y, T) = 0$ for all $Y \subseteq T \subseteq [n]$ with $|T| < m - d$, and $H_c(Y, S) = c(S) F(S, Y) \neq 0$ for every $Y \subseteq S$.
2. For each $Y \subseteq S$, there is a minimal $A(Y)$ with $Y \subseteq A(Y) \subseteq S$ such that $|A(Y)| \ge m - d$ (so $|S \setminus A(Y)| \le d$), $H_c(Y, A(Y)) \neq 0$, and $H_c(Y, T) = 0$ for all $Y \subseteq T \subsetneq A(Y)$.
3. Partitioning $2^S = \bigsqcup_{A \subseteq S} \mathcal{Y}_A$ via $\mathcal{Y}_A := \{Y \subseteq S : A(Y) = A\}$, for every $A \subseteq S$, every $z \subseteq A$, and every $Y \in \mathcal{Y}_A$, letting $P_A(z) := \{X \in \binom{[n]}{m} : X \cap A = z\}$:
   $$M_A(z, Y) := \sum_{X \in P_A(z)} c(X) F(X, Y) = (-1)^{|A \setminus z|} H_c(Y, A) \cdot [Y \subseteq z]. \tag{2}$$

**Proof.** The linear map $\Phi : \mathbb{F}^{\binom{[n]}{m}} \to \mathbb{F}^{\mathcal{E}}$ sending $c \mapsto \big(H_c(Y, T)\big)_{(T, Y) \in \mathcal{E}}$, where $\mathcal{E} = \{(T, Y) : Y \subseteq T \subseteq [n],\, |T| < m - d\}$, has codomain dimension $|\mathcal{E}| = E(n, m, d) < \binom{n}{m}$, hence a nonzero kernel vector $c$. Pick $S$ with $c(S) \neq 0$; since $S$ is the unique $m$-subset containing $S$, $H_c(Y, S) = c(S) F(S, Y) \neq 0$ for all $Y \subseteq S$. Parts (2) and (3) follow verbatim from `select` (`FaceMix.lean:43`) and `exact_slice` (`FaceSum.lean:109`), neither of which uses any rank hypothesis. $\square$

### Corollary 2.2 (Sub-Exponential `byColumn` Overhead at $m = n^\alpha$)
Fix $\alpha \in (0, 1)$ and set $m = \lfloor n^\alpha \rfloor$ (with $m \le n/4$). For $i \le m - 1$, consecutive terms of $E(n, m, d)$ satisfy $\frac{\binom{n}{i-1} 2^{i-1}}{\binom{n}{i} 2^i} = \frac{i}{2(n-i+1)} \le \frac{1}{6}$, so
$$E(n, m, d) \le \frac{6}{5} \binom{n}{m-d-1} 2^{m-d-1} \le \frac{6}{5} \cdot 2^{m-d-1} \left(\frac{m}{n-m}\right)^{d+1} \binom{n}{m}.$$
Hence (1) holds whenever $(d+1)\log_2\!\big(\frac{n-m}{m}\big) + d > m - 1 + \log_2(6/5)$, i.e.,
$$d = \left\lceil \frac{m}{(1-\alpha)\log_2 n} \right\rceil (1 + o(1)) = O\!\left(\frac{m}{\log n}\right).$$
The number of possible sets $A \subseteq S$ with $|S \setminus A| \le d$ is therefore
$$L(m, d) := \sum_{i=0}^d \binom{m}{i} \le \left(\frac{em}{d}\right)^d = 2^{O\left(\frac{m \log\log n}{\log n}\right)} = 2^{o(m)}.$$
*(Note: $m \ll n$ is essential here; for $m = \Theta(n)$, (1) forces $d = \Omega(m)$ and $L(m, d) = 2^{\Omega(m)}$.)*

Thus **Step 1 succeeds completely**: `byColumn` only multiplies row degree by $L(m, d) = 2^{o(m)}$, leaving the entire problem on **compressing the mixed rows $M_A(z, \cdot)$** (naively costing $2^{|z|}$ rows in $P_A(z)$) down to $2^{o(m)}$.

---

## 3. Theorem A: Universal Parameter-Free Cauchy Refutation of Fiber Compression and Spectral Charging

We refute per-fiber `mixRows` compression ($T_{A,z} \subseteq P_A(z)$), direct `Price.sandwich` spectral charging via $C_A U$, every $d \in [0, m]$ tradeoff, and averaging over $K$ simultaneous faces—all from a single explicit rational support-only matrix.

### Definition (Support-Only Cauchy Matrix)
Fix distinct positive integers $\{a_X : X \in \binom{[n]}{m}\}$ and $\{b_Y : Y \subseteq [n]\}$, and define over $\mathbb{Q}$:
$$F_{\mathrm{Cauchy}}(X, Y) := [Y \subseteq X] \cdot \frac{1}{a_X + b_Y}.$$
Clearly $F_{\mathrm{Cauchy}}(X, Y) \neq 0 \iff Y \subseteq X$, and every square submatrix of $\big(\frac{1}{a_X + b_Y}\big)$ is nonsingular by Cauchy's determinant identity.

### Theorem A (Universal Cauchy Compression & Support Lower Bound)
Let $F = F_{\mathrm{Cauchy}}$ on $\binom{[n]}{m} \times 2^{[n]}$ ($n \ge m \ge 1$). Let $d \in \{0, 1, \dots, m\}$, $S \in \binom{[n]}{m}$, and $c : \binom{[n]}{m} \to \mathbb{Q}$ be **arbitrary** with $c(S) \neq 0$ and $H_c(Y, T) = 0$ for all $Y \subseteq T \subseteq S$ with $|T| < m - d$, with partition $2^S = \bigsqcup_{A \subseteq S} \mathcal{Y}_A$ as in Proposition 2.1. For each $A \subseteq S$ ($\mathcal{Y}_A \neq \emptyset$) and $z \subseteq A$, let $T_{A, z} \subseteq P_A(z)$ be **any** subset of fiber rows whose linear span contains the target row $M_A(z, \cdot)|_{\mathcal{Y}_A}$. Then:

1. **(Two-Fiber Pairwise Bound.)** For every $A \subseteq S$, every $e \in A$, and every $z \subseteq A \setminus \{e\}$ with $\mathcal{Y}_A \cap 2^z \neq \emptyset$,
   $$|T_{A, z}| + |T_{A, z \cup \{e\}}| \ge |\mathcal{Y}_A \cap 2^z| + 1. \tag{3}$$
2. **(Worst-Case Fiber Blowup.)** If $d = o(m)$ (so $L(m, d) = 2^{o(m)}$), then for the majority set $A^* = \arg\max_A |\mathcal{Y}_A|$ (which has $|\mathcal{Y}_{A^*}| \ge 2^m / L(m, d) = 2^{m - o(m)}$), there exist $i_1 \neq i_2 \in A^*$ such that with $z_1 = A^* \setminus \{i_1\}$, $z_2 = A^* \setminus \{i_2\}$:
   $$\max\big(|T_{A^*, z_1}|,\, |T_{A^*, z_2}|\big) \ge \left\lceil \frac{|\mathcal{Y}_{A^*} \cap 2^{z_1 \cap z_2}| + 1}{2} \right\rceil \ge \left(\frac{1}{8} - o(1)\right) |\mathcal{Y}_{A^*}| = 2^{m - o(m)}. \tag{4}$$
3. **(Parameter-Free Lifted Wire & Support Lower Bound.)** Independently of $n, d, S, c$:
   $$\sum_{\substack{A \subseteq S \\ \mathcal{Y}_A \neq \emptyset}} 2^{|S \setminus A|} \sum_{z \subseteq A} |T_{A, z}| \ge \frac{3^m}{2m + 1}, \qquad \text{and in particular} \qquad \sum_{\substack{A \subseteq S \\ \mathcal{Y}_A \neq \emptyset}} 2^{|S \setminus A|} |\operatorname{supp}(c)| \ge \frac{3^m}{2m + 1}. \tag{5}$$
   *(At $d = 0$, $A = S$ identically and $|T_{S, z}| \ge 2^{|z|}$ for every $z \subsetneq S$, giving $|\operatorname{supp}(c)| \ge 3^m - 2^m + 1$.)*

**Proof.**
**(1)** Fix $A \subseteq S$, $e \in A$, and $z \subseteq A \setminus \{e\}$ with $\mathcal{Y}_A \cap 2^z \neq \emptyset$. By (2) and the hypothesis on $T_{A,z}, T_{A, z \cup \{e\}}$, there exist coefficients $\beta_1, \beta_2$ supported on $T_{A,z}, T_{A, z \cup \{e\}}$ such that for every $Y \in \mathcal{Y}_A \cap 2^z$:
$$\sum_{X \in T_{A,z}} \beta_1(X) F(X, Y) = (-1)^{|A \setminus z|} H_c(Y, A) \neq 0, \qquad \sum_{X \in T_{A, z \cup \{e\}}} \beta_2(X) F(X, Y) = (-1)^{|A \setminus (z \cup \{e\})|} H_c(Y, A).$$
Because $|A \setminus z|$ and $|A \setminus (z \cup \{e\})|$ have opposite parity, adding the two identities yields
$$\sum_{X \in T_{A,z}} \beta_1(X) \frac{1}{a_X + b_Y} + \sum_{X \in T_{A, z \cup \{e\}}} \beta_2(X) \frac{1}{a_X + b_Y} = 0 \qquad \forall Y \in \mathcal{Y}_A \cap 2^z,$$
since $Y \subseteq z \subseteq X \cap A \subseteq X$ for all $X \in P_A(z) \cup P_A(z \cup \{e\})$. Because $P_A(z) \cap P_A(z \cup \{e\}) = \emptyset$ and $\beta_1 \not\equiv 0$, this is a nontrivial linear dependence among $|T_{A,z}| + |T_{A, z \cup \{e\}}|$ distinct rows of a Cauchy matrix on $|\mathcal{Y}_A \cap 2^z|$ columns. Cauchy nonsingularity forces $|T_{A,z}| + |T_{A, z \cup \{e\}}| > |\mathcal{Y}_A \cap 2^z|$, proving (3).

**(2)** Since $|\mathcal{Y}_{A^*}| = 2^{|A^*| - o(m)}$, Chernoff's bound on $2^{A^*}$ implies that at least $(1 - o(1))|\mathcal{Y}_{A^*}|$ sets $Y \in \mathcal{Y}_{A^*}$ have $|Y| \le (\frac{1}{2} + o(1))|A^*|$, each missing at least $(\frac{1}{4} - o(1))\binom{|A^*|}{2}$ unordered pairs $\{i_1, i_2\} \subseteq A^*$. Averaging over pairs gives $i_1 \neq i_2 \in A^*$ with $K := |\mathcal{Y}_{A^*} \cap 2^{z_1 \cap z_2}| \ge (\frac{1}{4} - o(1))|\mathcal{Y}_{A^*}|$. Because $|A^* \setminus z_1| = |A^* \setminus z_2| = 1$ (same sign), subtracting the representations of $M_{A^*}(z_1, \cdot)$ and $M_{A^*}(z_2, \cdot)$ on $\mathcal{Y}_{A^*} \cap 2^{z_1 \cap z_2}$ yields a nontrivial Cauchy dependence among $|T_{A^*, z_1}| + |T_{A^*, z_2}|$ distinct rows (as $P_{A^*}(z_1) \cap P_{A^*}(z_2) = \emptyset$), so $|T_{A^*, z_1}| + |T_{A^*, z_2}| \ge K + 1$, giving (4).

**(3)** Fix $A \subseteq S$ with $\mathcal{Y}_A \neq \emptyset$. First, if $A \in \mathcal{Y}_A$, then $M_A(A, A) = H_c(A, A) \neq 0$, so $|T_{A, A}| \ge 1$ and hence
$$2^{|S \setminus A|} \sum_{z \subseteq A} |T_{A, z}| \ge 2^{m - |A|} \cdot 1[A \in \mathcal{Y}_A]. \tag{6}$$
If $|A| = 0$, then $A = \emptyset$ and $\mathcal{Y}_\emptyset = \{\emptyset\}$, so (6) already gives $(2m+1) 2^{|S\setminus A|}\sum_z |T_{A,z}| \ge \sum_{Y \in \mathcal{Y}_A} 2^{m-|Y|}$. If $|A| \ge 1$, summing (3) over all $z \subseteq A \setminus \{e\}$ (which partitions $2^A$ into pairs $\{z, z \cup \{e\}\}$) gives, for every $e \in A$,
$$\sum_{z \subseteq A} |T_{A, z}| \ge \sum_{z \subseteq A \setminus \{e\}} |\mathcal{Y}_A \cap 2^z| = \sum_{\substack{Y \in \mathcal{Y}_A \\ e \notin Y}} 2^{|A| - 1 - |Y|}.$$
Summing over all $e \in A$:
$$|A| \sum_{z \subseteq A} |T_{A, z}| \ge \sum_{Y \in \mathcal{Y}_A} (|A| - |Y|) 2^{|A| - 1 - |Y|} \ge \sum_{Y \in \mathcal{Y}_A \setminus \{A\}} 2^{|A| - 1 - |Y|}.$$
Multiplying by $2 \cdot 2^{m - |A|}$ (using $|A| \le m$) and adding (6) yields
$$(2m + 1) \cdot 2^{|S \setminus A|} \sum_{z \subseteq A} |T_{A, z}| \ge \sum_{Y \in \mathcal{Y}_A} 2^{m - |Y|}.$$
Summing over all $A \subseteq S$ with $\mathcal{Y}_A \neq \emptyset$ (since $\{\mathcal{Y}_A\}$ partitions $2^S$) yields
$$(2m + 1) \sum_{\substack{A \subseteq S \\ \mathcal{Y}_A \neq \emptyset}} 2^{|S \setminus A|} \sum_{z \subseteq A} |T_{A, z}| \ge \sum_{Y \subseteq S} 2^{m - |Y|} = 3^m,$$
proving the first bound in (5). Taking $T_{A, z} := \operatorname{supp}(c) \cap P_A(z)$ gives $\sum_{z \subseteq A} |T_{A, z}| = |\operatorname{supp}(c)|$, proving the second bound. (For $d = 0$, $A = S$ and $M_S(z, Y) = (-1)^{|S\setminus z|} c(S) F(S, Y)$ on $2^z$; since $S \notin P_S(z)$ for $z \subsetneq S$, Cauchy nonsingularity directly forces $|T_{S, z}| \ge 2^{|z|}$.) $\square$

---

## 4. Theorem B: Refutation at Constant Degree $\mathrm{Factors}(2, 2)$ (Both `mixRows` and Same-$V$ Compression)

One might object that $F_{\mathrm{Cauchy}}$ has large global `Factors` degree, and hope that small $\mathrm{Factors}(F, a, b)$ forces either sparse `mixRows` compression or sparse middle-layer reweighting $\hat u_z V^\top = \widetilde u_z V^\top$ modulo $\ker(V^\top|_{2^z})$. The explicit fiber model $M = J_K + I_K$ refutes **both** at the minimum nontrivial degree $a = b = 2$.

### Theorem B (Extremal $\mathrm{Factors}(2, 2)$ Fiber Refutation)
Let $K = 2^{|z|} \ge 2$ and let $M = J_K + I_K \in \mathbb{Q}^{K \times K}$ (all entries in $\{1, 2\} \subset \mathbb{Q}^\times$, modeling $F|_{P_A(z) \times 2^z}$). Then:
1. $M = U V^\top$ has **constant degree** $\mathrm{Factors}(M, 2, 2)$ over $\mathbb{Z}$ with $K + 1$ middle labels $\{0, 1, \dots, K\}$: $U_{i,0} = V_{j,0} = 1$ and $U_{i,j} = V_{i,j} = \delta_{i,j}$ ($1 \le i,j \le K$).
2. **(`mixRows` Fails Even on Constant Target $\mathbf{1}$.)** Although $\mathbf{1} = \frac{1}{K+1} \sum_{i=1}^K r_i$ lies in the row span of $M$, **no** proper subset $T \subsetneq [K]$ of rows of $M$ spans $\mathbf{1}$; every `mixRows` representation of $\mathbf{1}$ requires **all $K = 2^{|z|}$ rows**.
3. **(Same-$V$ Middle-Layer Compression Fails Even Modulo $\ker(V^\top)$ and After Column Scaling.)** Suppose the target row $w_z = (H_c(Y, A))_{Y \subseteq z} \in (\mathbb{Q}^\times)^K$ has $K$ distinct nonzero entries (realizable with $\mathrm{Factors}(2, 2)$ on $X \supseteq A$ via $F(X, Y) = 1 + \delta_{\psi(X), Y}$ whenever $|X \supseteq A| \ge K$). Then **every** vector $\hat u_z \in \mathbb{Q}^{K+1}$ satisfying $\hat u_z V^\top = w_z$—equivalently, $\hat u_z (\operatorname{diag}(w_z)^{-1} V)^\top = \mathbf{1}$ after column-scaling $V$ by $H_c(Y, A)^{-1}$—has
   $$\operatorname{nz}(\hat u_z) \ge K = 2^{|z|}.$$

**Proof.**
**(1)** Immediate: $(U V^\top)_{ij} = 1 + \delta_{ij}$, with exactly $2$ nonzeros per row of $U$ and $V$.
**(2)** Suppose $\sum_{i \in T} \alpha_i (\mathbf{1} + e_i) = \mathbf{1}$ for $T \subsetneq [K]$. Pick $j_0 \notin T$: coordinate $j_0$ gives $\sum_{i \in T} \alpha_i = 1$. Then for every $i \in T$, coordinate $i$ gives $\alpha_i + \sum_{k \in T} \alpha_k = \alpha_i + 1 = 1$, forcing $\alpha_i = 0$ for all $i \in T$, contradicting $\sum_{i \in T} \alpha_i = 1$.
**(3)** Write $\hat u_z = (t, u_1, \dots, u_K)$. The equation $\hat u_z V^\top = w_z$ (identical to $\hat u_z (\operatorname{diag}(w_z)^{-1} V)^\top = \mathbf{1}$) states $t + u_j = w_j$ for all $j = 1, \dots, K$, so $u_j = w_j - t$.
- If $t = 0$, then $u_j = w_j \neq 0$ for all $j$, so $\operatorname{nz}(\hat u_z) = K$.
- If $t \neq 0$, then since $w_1, \dots, w_K$ are pairwise distinct, at most one $j$ has $w_j - t = 0$, so $\operatorname{nz}(\hat u_z) \ge 1 + (K - 1) = K$. $\square$

---

## 5. Theorem C: Refutation of Unrestricted Cross-Cover Witnesses and $y$-Paddings

### Theorem C (Cross-Cover Witnesses & $y$-Paddings)
1. **(Unrestricted Cross-Cover Compression $T_z \subseteq \binom{[n]}{m}$.)** Let $F(X, Y) = [Y \subseteq X] \cdot Z(X, Y)$ where $\{Z(X, Y) : Y \subseteq X\}$ are algebraically independent over $\mathbb{Q}$ (hence a Zariski-open dense subset of rational support-only matrices). Fix $S \in \binom{[n]}{m}$, $A = S$, and any proper $z \subsetneq S$. For **any** subset $T_z \subseteq \binom{[n]}{m}$ (even allowing rows $X \notin P_S(z)$ with $X \cap S \not\subseteq z$ and arbitrary cross-cover cancellation), if $M_S(z, \cdot)|_{2^S} = (-1)^{|S\setminus z|} c(S) \big(F(S, Y) [Y \subseteq z]\big)_{Y \subseteq S}$ lies in $\operatorname{span}\{F(X, \cdot)|_{2^S} : X \in T_z\}$, then
   $$|T_z| \ge \min\big(2^{|z|},\; 2^{m-1} + 1\big).$$
2. **($y$-Paddings.)** Let columns $Y \subseteq S$ be padded to $Y' = Y \cup P(Y)$ with $P(Y) \subseteq [n] \setminus S$.
   - *Fixed padding* $P(Y) \equiv P$ ($|P| = p$): Requiring $P \subseteq X$ shrinks the ambient slice from $\binom{[n]}{m}$ to $\binom{[n] \setminus P}{m - p}$, reproducing the exact barrier $\frac{3^{m-p}}{2(m-p)+1}$ of Theorem A on the remaining $m - p$ coordinates.
   - *Variable padding* $P(Y)$ taking $L_P$ distinct values: `byColumn` charges a multiplicative factor $L_P$ on the row side, forcing $L_P = 2^{o(m)}$; by pigeonhole, some single pair $(A^*, P^*)$ serves $|\mathcal{Y}_{A^*, P^*}| \ge 2^{m - o(m)}$ columns, reducing directly back to Theorem A(2).
   - *Witness-only padded columns* $Y \cup P$ ($P \neq \emptyset$): In $F_{\mathrm{Cauchy}}$, each column $Y \cup P$ has an independent denominator $b_{Y \cup P}$ and creates zero linear relations among rows of $F_{\mathrm{Cauchy}}$ restricted to $2^S$, leaving Theorem A completely untouched.

**Proof of (1).** Write $\sum_{X \in T_z} \beta(X) F(X, Y) = (-1)^{|S \setminus z|} c(S) F(S, Y) [Y \subseteq z]$ for all $Y \subseteq S$ with $\beta(X) \neq 0$ on $T_z$.
- *Case $S \notin T_z$:* Restricting to $Y \subseteq z$ ($2^{|z|}$ coordinates) expresses the row $(Z(S, Y))_{Y \subseteq z}$ as a linear combination of $|T_z|$ rows indexed by $X \in T_z \subseteq \binom{[n]}{m} \setminus \{S\}$. Since the entries $Z(S, Y)$ are algebraically independent of $\{Z(X, Y) : X \neq S\}$, no subspace of dimension $< 2^{|z|}$ spanned by rows $X \neq S$ contains $(Z(S, Y))_{Y \subseteq z}$; hence $|T_z| \ge 2^{|z|}$.
- *Case $S \in T_z$:* Pick $e \in S \setminus z$. Restricting to the $2^{m-1}$ columns $\{Y \subseteq S : e \in Y\}$ (where $[Y \subseteq z] = 0$) gives $\beta(S) Z(S, Y) = -\sum_{X \in T_z \setminus \{S\}} \beta(X) [Y \subseteq X] Z(X, Y)$ with $\beta(S) \neq 0$, expressing $(Z(S, Y))_{e \in Y}$ in the span of $|T_z| - 1$ rows $X \neq S$; by algebraic independence, $|T_z| - 1 \ge 2^{m-1}$, so $|T_z| \ge 2^{m-1} + 1$. $\square$

---

## 6. Refutation of Direct Spectral Charge & Many Simultaneous Faces (Routes 3 & 4)

We now analyze bypassing fiber compression altogether and directly applying the local sandwich inequality for the OpenAI planar spectral prices (`Price.sandwich` in [`sprint/Geometry/Sandwich.lean`](../../Geometry/Sandwich.lean), `Spectrum.lean`, `Gadget.lean`) to the uncompressed mixed matrix $M_A = C_A F = (C_A U) V^\top$, both on a single face and across $K$ simultaneous faces.

### 6.1 Exact `Price.sandwich` Bound for Uncompressed $M_A$ and $K$ Simultaneous Faces

Given $F = U V^\top$ with $\mathrm{Factors}(F, a, b)$ ($U : \binom{[n]}{m} \times I \to \mathbb{F}$, $V : 2^{[n]} \times I \to \mathbb{F}$):
1. For a fixed face $S \in \binom{[n]}{m}$ and $A \subseteq S$, the partition-sum operator $(C_A u)(z) := \sum_{X \in P_A(z \cap A)} c(X) u(X)$ ($z \subseteq S$) maps each $X \in \operatorname{supp}(c)$ to its unique fiber $z' = X \cap A \subseteq A$, which lifts to **exactly $2^{|S \setminus A|}$** rows $z \subseteq S$. Hence for every label $i \in I$,
   $$\operatorname{nz}(C_A U_{\cdot, i}) \le 2^{|S \setminus A|} \cdot \#\{X \in \operatorname{supp}(c) : U(X, i) \neq 0\},$$
   and summing over $i \in I$ gives $\operatorname{nnz}(C_A U) \le 2^{|S \setminus A|} |\operatorname{supp}(c)| \cdot a$.
2. Stacking over active $A \subseteq S$ ($\mathcal{Y}_A \neq \emptyset$) via `byColumn` with label set $\mathcal{I}_S = \{(A, i) : \mathcal{Y}_A \neq \emptyset,\, i \in I\}$, row factor $L_S(z, (A, i)) = (-1)^{|A \setminus z|} (C_A U)(z, i)$, and column factor $\widetilde V_S(Y, (A, i)) = 1[A = A(Y)] H_c(Y, A)^{-1} V(Y, i)$:
   - $W_{L_S} := \operatorname{nnz}(L_S) \le \Big(\sum_{A : \mathcal{Y}_A \neq \emptyset} 2^{|S \setminus A|} |\operatorname{supp}(c)|\Big) \cdot a$,
   - Every column $Y \subseteq S$ still touches at most $b$ labels of $\mathcal{I}_S$, so the Walsh–Fourier Gram matrix $G_S = \widetilde V_S^\top \operatorname{diag}(w) \widetilde V_S$ (`Gadget.lean:135`) satisfies $W_{G_S} := \operatorname{nnz}(G_S) \le 2^m b^2$.
3. More generally, for $K$ simultaneous faces $S_1, \dots, S_K \in \binom{[n]}{m}$ with cancelling vectors $c_1, \dots, c_K$, forming the block-diagonal Fourier matrix $H_m^{\oplus K} = L G L^\top$ (tagging labels by $t \in [K]$ to zero out off-diagonal blocks $t \neq t'$) gives $P(H_m^{\oplus K})^3 = K^3 (2^m)^{1 + \sqrt{5}}$ (`Spectrum.lean:90`), $W_G \le K \cdot 2^m b^2$, and $W_L \le \sum_{t=1}^K \Big(\sum_{A \subseteq S_t : \mathcal{Y}_A \neq \emptyset} 2^{|S_t \setminus A|} |\operatorname{supp}(c_t)|\Big) \cdot a$.
4. Applying `P.stars` (`Sandwich.lean:47`):
   $$K^3 (2^m)^{1 + \sqrt{5}} \le 4 W_L^2 W_G \le 4 \left(\sum_{t=1}^K \sum_{\substack{A \subseteq S_t \\ \mathcal{Y}_A \neq \emptyset}} 2^{|S_t \setminus A|} |\operatorname{supp}(c_t)|\right)^2 a^2 \cdot K \cdot 2^m b^2,$$
   which simplifies to
   $$2^{\frac{\sqrt{5}}{2} m} \le 2 \cdot \left(\frac{1}{K} \sum_{t=1}^K \sum_{\substack{A \subseteq S_t \\ \mathcal{Y}_A \neq \emptyset}} 2^{|S_t \setminus A|} |\operatorname{supp}(c_t)|\right) \cdot ab. \tag{7}$$

### 6.2 Refutation of (7) and of the Reversed Sandwich

- **Direct sandwich refutation:** Extracting **any** lower bound on $ab$ from (7) requires the average over $t \in [K]$ to be $\ll 2^{\frac{\sqrt{5}}{2} m} \approx 2^{1.118034\, m}$. Yet Theorem A(3) proves that on $F_{\mathrm{Cauchy}}$, **every** term in the average is at least
  $$\frac{3^m}{2m + 1} = 2^{\log_2(3)\, m - O(\log m)} \approx 2^{1.584963\, m - O(\log m)} \gg 2^{1.118034\, m},$$
  **for every $d \in \{0, 1, \dots, m\}$, every face $S_t$, every cancelling vector $c_t$, and every $K \ge 1$!**
  *(Intuitively, for $d = \beta m$, lifting costs $f(\beta) m$ and cancellation costs $f(1-\beta) m$ where $f(x) = H_2(x)+x$ for $x \le 2/3$ and $\log_2 3$ for $x \ge 2/3$; $\min_{\beta \in [0,1]} [f(\beta) + f(1-\beta)] = \log_2 3 \approx 1.5850$, attained at the endpoints $\beta \in \{0, 1\}$ and strictly larger inside $(0, 1)$.)*
- **Reversed sandwich refutation:** Putting $Y_1, Y_2$ on the outside ($W_L = W_R \le 2^m b$) and $z$ in the middle requires $\operatorname{nnz}(G_{\mathrm{rev}}) \ll 2^{(\sqrt{5}-1)m} \approx 2^{1.236068\, m}$ where $G_{\mathrm{rev}} = \widetilde U_A^\top \operatorname{diag}(w) \widetilde U_A$. However, even in the $\mathrm{Factors}(2,2)$ model of Theorem B, $\sum_{z \subseteq A} \operatorname{nz}(\hat u_z)^2 \ge \sum_{z \subseteq A} 4^{|z|} = 5^{|A|} = 2^{2.3219\, m} \gg 2^{1.2361\, m}$ (and $G_{\mathrm{rev}}$ on the active label set $\Lambda(A)$ of size $\Theta(2^m)$ is dense with $\Theta(4^m)$ nonzeros).

### 6.3 Complexity-Theoretic Root Cause

As proved in [`sprint/SpectralSupport/REPORT.md`](../../SpectralSupport/REPORT.md) Theorem 5.2, any proof of $\log(ab) \ge n^c$ for all real support-only $F$ immediately implies $2^{\Omega(n^c)}$ **weak equality rank** and **$\mathsf{ETHR}\circ\mathsf{ETHR}$ circuit lower bounds** for $\mathrm{NDISJ}_n$ (an open frontier flagged beyond the rank barrier in Tomar [v4, Section 6.6](https://hexagonmath.org/pdf/2612.00225v4#page=72) and [Section 9](https://hexagonmath.org/pdf/2612.00225v4#page=136)). Theorems A–C explain precisely how that barrier manifests inside the `Face` framework: rank-free cancellation succeeds at $d = O(m/\log n)$, but compressing the resulting fibers or charging them through `Price.sandwich` hits an inescapable $3^m$ vs. $2^{\frac{\sqrt{5}}{2}m}$ wall.

---

## 7. Weaker Objective: Exact Equivalence Barrier for General Sparse Positive $Z$

We now turn to the weaker objective: $F = R_n \odot Z$ where $Z > 0$ is **itself** sparse (not low-rank), strictly positive, and built from $O(N)$ local terms ($N = O(n)$).

### Theorem E (Exact Polynomial Equivalence to Unrestricted Support-Only $F_0$)
Let $F_0 : \{0, 1\}^n \times \{0, 1\}^n \to \mathbb{R}$ be **any** real support-only disjointness matrix ($F_0(x, y) \neq 0 \iff x \cap y = \emptyset$) with $\mathrm{Factors}(F_0, a, b)$. Define
$$F(x, y) := F_0(x, y)^2, \qquad Z(x, y) := F_0(x, y)^2 + \sum_{i=1}^n x_i y_i.$$
Then:
1. $Z(x, y) > 0$ **strictly** for every $(x, y) \in \{0, 1\}^n \times \{0, 1\}^n$.
2. $F = R_n \odot Z$ **exactly** on $\{0, 1\}^n \times \{0, 1\}^n$.
3. $\mathrm{rank}(Z) \ge 2^n - n$ (so $Z$ is **not low-rank**; it has essentially full rank).
4. $Z = w_0 + \sum_{i=1}^n w_i$ is a sum of $n + 1 = O(n)$ nonnegative local terms ($w_0 = F_0^{\odot 2} \ge 0$, $w_i = x_i y_i \ge 0$), with
   $$\mathrm{Factors}(F, a^2, b^2) \qquad \text{and} \qquad \mathrm{Factors}(Z, a^2 + n, b^2 + n).$$

**Proof.** On $x \cap y = \emptyset$, $F_0(x, y) \neq 0$ and $\sum_i x_i y_i = 0$, so $Z(x,y) = F_0(x,y)^2 > 0$ and $R_n(x,y) Z(x,y) = F(x,y)$. On $x \cap y \neq \emptyset$, $F_0(x, y) = 0$ and $\sum_i x_i y_i = |x \cap y| \ge 1$, so $Z(x,y) = |x \cap y| > 0$ and $R_n(x,y) Z(x,y) = 0 = F(x,y)$. Since $F = F_0^{\odot 2}$ is triangular with nonzero diagonal after column complementation, $\mathrm{rank}(F) = 2^n$; subtracting the rank-$\le n$ matrix $\sum_{i=1}^n x_i y_i$ gives $\mathrm{rank}(Z) \ge 2^n - n$. The `Factors` bounds follow directly from `Factors.mul` and `Factors.add` (`Incidence.lean:103,126`). $\square$

**Consequence.** Proving $\log(ab + a_Z b_Z) \ge n^c$ for general pairs $(F, Z)$ with $F = R_n \odot Z$, $Z > 0$ sparse (not low-rank) with $O(n)$ nonnegative local terms is **polynomially equivalent** to proving $\log(ab) \ge n^c$ for arbitrary real support-only $F_0$—and thus **still implies $2^{\Omega(n^c)}$ $\mathsf{ETHR}\circ\mathsf{ETHR}$ lower bounds for $\mathrm{NDISJ}_n$**. (To bypass the $\mathsf{ETHR}\circ\mathsf{ETHR}$ barrier, one must use additional structure on $Z$, such as individually positive local terms $w_j > 0$, row-sparsity, or arithmetic structure.)

---

## 8. Theorem F: New Positive Results for Structured Sparse Positive $Z$ (Beyond `Face.lean` & `A6`)

Building on [`sprint/Geometry/Face.lean`](../../Geometry/Face.lean), [`sprint/Geometry/Certificate.lean`](../../Geometry/Certificate.lean), and [`sprint/AB/A6/proof.md`](../A6/proof.md) (Theorems 3 and 4a–4c), we establish four new positive theorems—three conditional on `PlaneData` (`PlaneExists (AlgebraicClosure F)`) and one unconditional—that push strictly past both low-rank $Z$ (`Face.lean`) and 2-scale / $K$-valued $Z$ (`A6`) into `A6` Barrier 4.

### Theorem F1 (Hybrid Low-Rank $\times$ Few-Value + Rare-Entry Elimination, under `PlaneData`)
Suppose $F = R_n \odot Z$ with $\mathrm{Factors}(F, a, b)$, and suppose on some $k$-dimensional disjointness-preserving subcube $\mathcal{C}_\rho$ (e.g., $\mathcal{C}_{\rho^*}$ of dimension $k = \lfloor 0.05 n \rfloor$ after `A6` Theorem 4b deletes all $U^{\otimes n}$-rare terms), $Z|_{\mathcal{C}_\rho \cap \mathrm{DISJ}_k} = W \odot U$, where $W$ has partial rank $\le r$ on $\mathrm{DISJ}_k = 1$ (nonvanishing there) and $U$ has $\mathrm{Factors}(U, D_U, D_U)$ taking at most $K$ distinct nonzero values on $\mathcal{C}_\rho \cap \mathrm{DISJ}_k$. Then under `PlaneData`:
$$K \log_2(2 D_U) + \log_2(2 r a b) = \Omega(k).$$

**Proof.** Let $q \in \mathbb{R}[z]$ be the degree-$(K-1)$ Lagrange polynomial satisfying $q(u) = 1/u$ on the $\le K$ values of $U$ on $\mathcal{C}_\rho \cap \mathrm{DISJ}_k$. Then $(q(U) \odot F)|_{\mathcal{C}_\rho} = (R_k \odot W)|_{\mathcal{C}_\rho}$ exactly, with $\mathrm{Factors}(q(U) \odot F, 2 D_U^K a, 2 D_U^K b)$. Applying `Face.remove` (`Face.lean:98`) with $m = \lfloor k/4 \rfloor$, $d = \lceil \log_3 r \rceil$ and `Certificate.lean` (`degree_bound`) yields the bound. $\square$

### Theorem F2 (Full-Rank Row-Sparse Perturbations of Low-Rank $Z$, under `PlaneData`)
Suppose $F = R_n \odot Z$ with $\mathrm{Factors}(F, a, b)$ over any field $\mathbb{F}$, where $Z = W + E$ on $\mathrm{DISJ}_n = 1$:
- $W$ has partial rank $\le r$ and never vanishes on $\mathrm{DISJ}_n = 1$,
- $E$ has at most $S$ nonzero entries per row on $\mathrm{DISJ}_n = 1$ (e.g., $E = \sum_{j=1}^S \alpha_j \delta_{\phi_j(x), y}$—which can give $Z$ **full rank $2^n$**, **unbounded dynamic range**, and **$2^n$ distinct values** on $\mathrm{DISJ}_n = 1$!).

Then under `PlaneData`:
$$\log_2\!\big(2 r (a + S)(b + 1)\big) = \Omega(n).$$

**Proof.** Because $R_n \odot E$ has at most $S$ nonzeros per row, its trivial identity factorization $(R_n \odot E) = (R_n \odot E) \cdot I$ satisfies $\mathrm{Factors}(R_n \odot E, S, 1)$. Subtracting gives $R_n \odot W = F - (R_n \odot E)$, which satisfies $\mathrm{Factors}(R_n \odot W, a + S, b + 1)$ by `Factors.sub` (`Incidence.lean:122`). Applying `Face.remove` and `degree_bound` (as in `face.md` §Consequence) gives $\log_2(2r(a+S)(b+1)) = \Omega(n)$. $\square$

### Theorem F3 (Modular / $p$-adic Collapse into `A6` Barrier 4, under `PlaneData`)
Consider the exact 2-layer attention model of [`sprint/AB/A6/proof.md`](../A6/proof.md) with $N$ rows, $r$ monotonically rounded $p_{\mathrm{bits}}$-bit means, $D = 4N (2^{p_{\mathrm{bits}}+1}(n+1))^{2r}$, and **integer** table weights $w_\alpha \in \mathbb{Z}_{>0}$, integer numerators $f_\alpha \in \mathbb{Z}$, satisfying $P = Z \cdot \mathrm{DISJ}_n$ exactly. Let $\mathcal{C}_{\rho^*}$ ($k = \lfloor 0.05 n \rfloor$) be the rare-entry-free subcube of `A6` Theorem 4b, and let $S_{\mathcal{C}} := Z(\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k) \subset \mathbb{Z}_{>0}$. If there exists **any prime $p$** (arbitrarily large) such that
$$0 \notin (S_{\mathcal{C}} \bmod p) \qquad \text{and} \qquad K_p := |S_{\mathcal{C}} \bmod p|,$$
then under `PlaneData` over $\overline{\mathbb{F}}_p$:
$$K_p \cdot \big(r(p_{\mathrm{bits}} + \log_2(2n+2)) + \log_2(2N)\big) = \Omega(n).$$

**Corollary (Partial Resolution of `A6` Barrier 4).** In the **3-scale physical softmax** frontier of `A6` Barrier 4 ($\lambda_1 \gg \lambda_2 > \lambda_3 > 0$ integral, $\lambda_1$ rare on $\mathrm{DISJ}_n = 1$, $Z|_{\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k} = N \lambda_3 + (\lambda_2 - \lambda_3) Z_2$ with full rank $2^k$ and $N + 1 = \Theta(n)$ distinct real values): whenever there exists **any** prime $p$ with $p \mid (\lambda_2 - \lambda_3)$ and $p \nmid N \lambda_3$, we have $Z \equiv N \lambda_3 \not\equiv 0 \pmod p$ ($K_p = 1$), yielding
$$r\big(p_{\mathrm{bits}} + \log_2(2n+2)\big) + \log_2(2N) = \Omega(n)$$
**regardless of $\lambda_1$, $\mathrm{rank}(Z) = 2^k$, or $N + 1 = \Theta(n)$ distinct real values!**

**Proof.** By `SpectralSupport/REPORT.md` Lemma 3.1, every monotone threshold indicator $I_\alpha$ has a $\{0, 1\}$-valued `Factors` factorization over $\mathbb{Z}$; reducing modulo $p$ preserves $\mathrm{Factors}(P \bmod p, D, D)$ and $\mathrm{Factors}(Z \bmod p, D, D)$ over $\mathbb{F}_p$. Since $0 \notin (S_{\mathcal{C}} \bmod p)$, the degree-$(K_p - 1)$ Lagrange polynomial $q_p \in \mathbb{F}_p[z]$ with $q_p(z) = z^{-1}$ on $S_{\mathcal{C}} \bmod p$ satisfies $(q_p(Z) \odot P)|_{\mathcal{C}_{\rho^*}} = \mathrm{DISJ}_k$ over $\mathbb{F}_p$ with $\mathrm{Factors}(\mathrm{DISJ}_k, 2D^{K_p}, 2D^{K_p})$. Because `Certificate.lean` (`degree_bound`) holds over $\overline{\mathbb{F}}_p$ with **zero dependence on $p$**, we obtain $K_p \log_2 D = \Omega(k) = \Omega(n)$. $\square$

*(This sharpens `A6` Barrier 4 to its exact arithmetic core: consecutive-integer scales such as $\lambda_2 = 2, \lambda_3 = 1$, where every prime $p \le N$ hits $0 \pmod p$ in $\{N, \dots, 2N\}$.)*

### Theorem F4 (Unconditional Discrete-Grid Precision Gap for `A6` Barrier 4)
In the 3-scale physical softmax model of `A6` Barrier 4 on $\mathcal{C}_{\rho^*}$ ($k = \lfloor 0.05 n \rfloor$, $P = \lambda_1 P_1 + P_{\mathrm{rest}} = Z \cdot \mathrm{DISJ}_k$, where $\lambda_1$ is inactive on $\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k$, $|v_\alpha| \le V$, and $Z|_{\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k} \in [N\lambda_3, N\lambda_2]$): if the table values $v_\alpha$ lie on a discrete grid $\frac{1}{Q} \mathbb{Z}$ and $\lambda_1 > N V Q \lambda_2$, then **unconditionally**:
$$2r\big(p_{\mathrm{bits}} + \log_2(2n+2)\big) + \log_2\!\left(\frac{4 N V \lambda_2}{\lambda_3}\right) \ge k \log_2\!\left(\frac{2}{\sqrt{3}}\right) = \Omega(n).$$

**Proof.** On $\mathcal{C}_{\rho^*} \cap \{\mathrm{DISJ}_k = 0\}$, $P = \lambda_1 P_1 + P_{\mathrm{rest}} = 0$ with $|P_{\mathrm{rest}}(x, y)| \le N V \lambda_2$. Hence $|P_1(x, y)| \le N V \lambda_2 / \lambda_1 < 1/Q$. Since $P_1(x, y) \in \frac{1}{Q}\mathbb{Z}$, $P_1 \equiv 0$ identically on $\mathcal{C}_{\rho^*} \cap \{\mathrm{DISJ}_k = 0\}$ (and on $\mathcal{C}_{\rho^*} \cap \mathrm{DISJ}_k$ by Theorem 4b). Thus $P|_{\mathcal{C}_{\rho^*}} = P_{\mathrm{rest}}|_{\mathcal{C}_{\rho^*}}$, giving $\gamma_2(P|_{\mathcal{C}_{\rho^*}}) \le M V \lambda_2 (2n+2)^{2r}$ while $\mathbb{E}_{U^{\otimes k}}[P|_{\mathcal{C}_{\rho^*}}] \ge N \lambda_3$. Applying `zeros.md` eq. (3) on $\mathcal{C}_{\rho^*}$ finishes the proof. $\square$

*(Thus `A6` Barrier 4 genuinely requires $O(1/\lambda_1)$ cancellation precision on $v_\alpha$, matching `A6` Barrier 1.)*

---

## 9. Lightweight Exact Audit Summary

Running `python3 sprint/AB/A10/test_a10.py` (log in [`tests.txt`](tests.txt)) verifies all six components with exact rational/modular arithmetic:
1. **Tests 1–2:** Asymptotic threshold $E(n, m, d) < \binom{n}{m}$ at $m = \lfloor n^{1/2} \rfloor$; exact RREF nullspace solutions for $F_{\mathrm{Cauchy}}$ at $(n,m,d) \in \{(6,2,0), (7,3,1)\}$; exact verification of `exact_slice`, Theorem A(1) pairwise Cauchy inequality, Theorem A(3) universal bound $\ge \frac{3^m}{2m+1}$, and the exponent gap $\min_\beta [f(\beta) + f(1-\beta)] = \log_2 3 > \sqrt{5}/2$.
2. **Test 3:** Exact $\mathrm{Factors}(2, 2)$ verification of $J_K + I_K$ ($K = 4, 8$), exhaustive check that no $K-1$ rows span $\mathbf{1}$, and exact verification that $\min \operatorname{nz}(\hat u_z) = K$ for distinct $w_z$ both before and after column-rescaling.
3. **Test 4:** Exhaustive check over all $\binom{10}{3} = 120$ unrestricted triples $T \subseteq \binom{[5]}{3}$ (including $S$) for $m = 3, |z| = 2$, confirming Theorem C(1).
4. **Test 5:** Exact check of Theorem E ($Z > 0$, $F = R_n \odot Z$, $\mathrm{rank}(Z) \ge 2^n - n$) for $n = 3, 4$.
5. **Test 6:** Exact verification of Theorem F2 (full-rank $Z = W + E$ reduced to rank 2), Theorem F3 (3-scale Barrier-4 instance with $\lambda_1 = 10^{20}, \lambda_2 = 8, \lambda_3 = 1$, full rank $8$, $4$ real values, collapsing to $P \bmod 7 \equiv 3 \cdot \mathrm{DISJ}_3$), and Theorem F4 (discrete-grid gap).
