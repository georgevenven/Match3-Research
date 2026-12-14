# Inverse Tail Decay for Low-Dimensional Exponential Softmax Sign Matrices

## 1. Problem Setup and Coordinate Normalization

Let $A \in \mathbb{R}^{N \times N}$ be an exponential sign-factor matrix of dimension $d$:
$$A_{ij} = a_i b_j \exp(q_i \cdot k_j)(v_j - t_i), \qquad q_i, k_j \in \mathbb{R}^d, \quad |q_i \cdot k_j| \le B = O(\log N),$$
with **arbitrary** real scalings $a_i, b_j \in \mathbb{R}$ and arbitrary $v_j, t_i \in \mathbb{R}$.
We study the **Inverse Tail Decay (ITD)** question:
> Does $\sigma_{h+1}(A) \le 1$ imply $\sigma_{\operatorname{poly}(h, \log N)}(A) \le N^{-10}$ for $d = 1$, $d = 2$, or any fixed $d$?

We also study the **unsigned** specialization $M_{ij} = a_i b_j \exp(q_i \cdot k_j)$ and the **general rank-$r_0$ prefactor** form $A = C \circ E$ where $\operatorname{rank}(C) \le r_0$ and $E_{ij} = \exp(q_i \cdot k_j)$ (note that $C_{ij} = a_i b_j (v_j - t_i)$ is exactly the rank-$\le 2$ case).

### Lemma 1.1 (John-Ellipsoid Normalization and Shift to $[0, L]$)
1. **Any fixed $d$:** Restricting to $\operatorname{span}\{q_i\}$, by John's theorem on the symmetric convex hull $K = \operatorname{conv}\{\pm q_i\}$ there exists $T \in GL_d(\mathbb{R})$ such that $B_2^d \subseteq T(K) \subseteq \sqrt{d}\, B_2^d$. Since $|q_i \cdot k_j| \le B$ for all $i, j$, replacing $q_i \mapsto T q_i$ and $k_j \mapsto T^{-T} k_j$ preserves $q_i \cdot k_j$ and achieves $\|q_i\|_2 \le d^{1/4}\sqrt{B}$ and $\|k_j\|_2 \le d^{1/4}\sqrt{B}$ (after scalar rescaling).
2. **Scalar case $d = 1$:** Rescaling $q_i \mapsto c q_i, k_j \mapsto c^{-1} k_j$ gives $|q_i|, |k_j| \le \sqrt{B}$. Shifting $q_i \mapsto q_i + \sqrt{B}$ and $k_j \mapsto k_j + \sqrt{B}$ multiplies $E_{ij}$ by $e^{\sqrt{B} q_i} e^{\sqrt{B} k_j} e^B$, which can be absorbed into $a_i, b_j$ without changing $A$. Thus WLOG for $d = 1$:
   $$q_i, k_j \in [0, L], \qquad L := 2\sqrt{B}.$$
3. **Sign invariance:** Multiplying rows/columns by $\pm 1$ preserves singular values; in the unsigned case we may take $a_i, b_j \ge 0$.

---

## 2. Theorem 1: Sharp Inverse Tail Decay for Unsigned $d = 1$ (All $h$)

We prove a bound strictly stronger than $\operatorname{poly}(h, \log N)$: the tail rank overhead is $O(B + \log(N/\epsilon))$, **completely independent of $h$**.

### Lemma 2.1 (Max-Volume Schur Complement Bound — 3-Line Proof)
Let $M \in \mathbb{R}^{N \times N}$ be any matrix with $\operatorname{rank}(M) \ge h$, and let $M_{I_0, J_0}$ be an $h \times h$ submatrix maximizing $|\det M_{I_0, J_0}| > 0$. Then the Schur complement
$$S_{ij} := M_{ij} - M_{i, J_0} M_{I_0, J_0}^{-1} M_{I_0, j}$$
satisfies $|S_{ij}| \le (h + 1)\, \sigma_{h+1}(M)$ for all $i, j \in [N]$.
Conversely, for any $k \ge 1$ there exists a $k \times k$ submatrix $M_{I, J}$ with $\sigma_k(M_{I, J}) \ge \frac{\sigma_k(M)}{N k}$.

**Proof.** Fix $(i, j) \notin I_0 \times J_0$ with $S_{ij} \neq 0$, and set $B := M_{I_0 \cup \{i\}, J_0 \cup \{j\}}$. By Schur's determinant identity, $|\det B| = |\det M_{I_0, J_0}| \cdot |S_{ij}|$. By Cramer's rule and max-volume optimality of $M_{I_0, J_0}$, every cofactor of $B$ has magnitude at most $|\det M_{I_0, J_0}|$, so every entry of $B^{-1}$ satisfies
$$|(B^{-1})_{pq}| = \frac{|\det B_{\setminus q, \setminus p}|}{|\det B|} \le \frac{|\det M_{I_0, J_0}|}{|\det M_{I_0, J_0}| \cdot |S_{ij}|} = \frac{1}{|S_{ij}|}.$$
Hence $\|B^{-1}\|_{op} \le \|B^{-1}\|_F \le \frac{h + 1}{|S_{ij}|}$. By Cauchy interlacing, $\sigma_{h+1}(B) \le \sigma_{h+1}(M)$, so
$$|S_{ij}| \le (h + 1)\, \sigma_{h+1}(B) \le (h + 1)\, \sigma_{h+1}(M).$$
For the converse, apply the same argument with $h = k - 1$: $\sigma_k(M) \le \|S\|_{op} \le N |S_{i^*, j^*}|$ for a maximal entry $(i^*, j^*)$ of $S$, and $B = M_{I_0 \cup \{i^*\}, J_0 \cup \{j^*\}}$ satisfies $\sigma_k(B) \ge |S_{i^*, j^*}|/k \ge \sigma_k(M)/(N k)$. $\square$

### Lemma 2.2 (Differential Annihilator & Iterated Rolle Bound for $\Phi$)
Fix distinct $q_1, \dots, q_h \in [0, L]$ and distinct $k_1, \dots, k_h \in [0, L]$. Define the normalized Schur kernel
$$K^{(h)}(q, k) := \frac{\det E_{(I_0 \cup \{q\}), (J_0 \cup \{k\})}}{\det E_{I_0, J_0}}, \qquad \Phi(q, k) := \frac{K^{(h)}(q, k)}{\prod_{r=1}^h (q - q_r) \prod_{s=1}^h (k - k_s)},$$
where $E(q, k) = e^{q k}$. Then:
1. **Non-negative Taylor series:** $\Phi(q, k) = \sum_{m, n \ge 0} c_{m, n} q^m k^n$ is entire with $c_{m, n} \ge 0$ for all $m, n \ge 0$. In particular, $\Phi(q, k) \ge \Phi(0, 0) > 0$ on $[0, L]^2$.
2. **$h$-independent exponential growth:** For all $q, k \ge 0$, there exist $\xi \in [0, \max(q, L)]$ and $\eta \in [0, L]$ such that
   $$\Phi(q, k) = \Phi(0, 0)\, e^{k \xi + q \eta}.$$
   In particular, for every $R \ge L$,
   $$\frac{\Phi(R, R)}{\Phi(0, 0)} \le e^{R^2 + R L}.$$

**Proof.**
1. By Cauchy-Binet on $e^{q k} = \sum_{n=0}^\infty \frac{q^n k^n}{n!}$, for any $m$-tuples $x, y$:
   $$\det\big(e^{x_r y_s}\big)_{r,s=1}^m = V(x) V(y)\, \Psi_m(x; y), \qquad \Psi_m(x; y) := \sum_{0 \le \nu_0 \le \dots \le \nu_{m-1}} \frac{s_\nu(x)\, s_\nu(y)}{\prod_{r=0}^{m-1} (\nu_r + r)!},$$
   where $V(x) = \prod_{r < s} (x_s - x_r)$ and $s_\nu$ is the Schur polynomial (whose coefficients in the variables are non-negative). Thus
   $$\Phi(q, k) = \frac{\Psi_{h+1}(q, q_1, \dots, q_h;\; k, k_1, \dots, k_h)}{\Psi_h(q_1, \dots, q_h;\; k_1, \dots, k_h)}.$$
   Since $q_r, k_s \ge 0$, the denominator is strictly positive ($\ge \prod_{r=0}^{h-1} (r!)^{-1}$) and the numerator is a power series in $(q, k)$ with non-negative coefficients.
2. Consider the constant-coefficient linear differential operator
   $$\mathcal{L}_K := \prod_{s=1}^h \left(\frac{d}{dq} - k_s\right).$$
   For fixed $k$, $u_k(q) := K^{(h)}(q, k) = e^{q k} - \sum_{s=1}^h c_s(k) e^{q k_s}$ vanishes at $q_1, \dots, q_h$ and satisfies $\mathcal{L}_K u_k(q) = \big(\prod_{s=1}^h (k - k_s)\big) e^{q k}$ because $\mathcal{L}_K$ annihilates every $e^{q k_s}$ ($s \in [h]$).
   Define $v(q) := \Phi(q, 0) \prod_{r=1}^h (q - q_r) = \lim_{k \to 0} \frac{u_k(q)}{\prod_{s=1}^h (k - k_s)}$. Then $v(q_1) = \dots = v(q_h) = 0$ and $\mathcal{L}_K v(q) \equiv 1$. Moreover $v(q) \neq 0$ for $q \notin \{q_1, \dots, q_h\}$ (otherwise $h$ applications of Rolle's theorem to $t \mapsto e^{-k_s t} (\cdot)$ would produce a zero of $\mathcal{L}_K v \equiv 1$).
   Now fix $q \notin \{q_1, \dots, q_h\}$, $k \notin \{k_1, \dots, k_h\}$, and let $c := \Phi(q, k)/\Phi(q, 0)$. The function $w(t) := \frac{u_k(t)}{\prod_s (k - k_s)} - c\, v(t)$ vanishes at all $h + 1$ points $q_1, \dots, q_h, q$. By $h$ applications of Rolle's theorem (multiplying by $e^{-k_1 t}$, differentiating, multiplying by $e^{(k_1 - k_2)t}$, etc.), there exists $\xi \in \operatorname{conv}\{q_1, \dots, q_h, q\} \subseteq [0, \max(q, L)]$ with $\mathcal{L}_K w(\xi) = 0$. Since $\mathcal{L}_K w(t) = e^{k t} - c$, we obtain $\Phi(q, k) = \Phi(q, 0)\, e^{k \xi}$.
   By continuity this extends to all $q, k \ge 0$. Applying the identical argument in the $k$-variable to $\Phi(q, 0)$ (with $k = 0$) gives $\Phi(q, 0) = \Phi(0, 0)\, e^{q \eta}$ for some $\eta \in \operatorname{conv}\{k_1, \dots, k_h, 0\} \subseteq [0, L]$. Multiplying the two identities yields $\Phi(q, k) = \Phi(0, 0) e^{k \xi + q \eta}$. $\square$

### Theorem 1 (Unsigned $d = 1$ Inverse Tail Decay)
Let $M_{ij} = a_i b_j \exp(q_i k_j)$ ($N \times N$) with $|q_i k_j| \le B$ and arbitrary real $a_i, b_j$. If $\sigma_{h+1}(M) \le 1$, then for every $\epsilon > 0$,
$$\sigma_{h + D + 1}(M) \le \epsilon \qquad \text{with } D = \left\lceil 4(e^2 + e) B + \log\frac{N(h + 1)}{\epsilon} \right\rceil.$$
In particular, when $B = O(\log N)$ and $\epsilon = N^{-10}$, $\sigma_{h + O(\log N)}(M) \le N^{-10}$.

**Proof.** If $\operatorname{rank}(M) \le h$, $\sigma_{h+1}(M) = 0$ and the bound is trivial. Otherwise shift $q_i, k_j \in [0, L]$ ($L = 2\sqrt{B}$) by Lemma 1.1 and let $M_{I_0, J_0}$ be a max-volume $h \times h$ submatrix. By Lemma 2.1, its Schur complement $S_{ij}$ satisfies $|S_{ij}| \le h + 1$. Because $M_{I_0, J_0} = D_{a, I_0} E_{I_0, J_0} D_{b, J_0}$, the pivot scalings cancel and
$$S_{ij} = \tilde{a}_i \tilde{b}_j\, \Phi(q_i, k_j), \qquad \tilde{a}_i := a_i \prod_{r \in I_0} (q_i - q_r), \quad \tilde{b}_j := b_j \prod_{s \in J_0} (k_j - k_s).$$
By Lemma 2.2(1), $\Phi(q_i, k_j) \ge \Phi(0, 0) > 0$, so for all $i, j$:
$$|\tilde{a}_i \tilde{b}_j| = \frac{|S_{ij}|}{\Phi(q_i, k_j)} \le \frac{h + 1}{\Phi(0, 0)}.$$
Let $P_D(q, k) := \sum_{m + n < D} c_{m, n} q^m k^n$. Since $P_D(q, k) = \sum_{m=0}^{D-1} q^m \big(\sum_{n=0}^{D-1-m} c_{m, n} k^n\big)$, the matrix $\widehat{S}_{ij} := \tilde{a}_i \tilde{b}_j P_D(q_i, k_j)$ has $\operatorname{rank}(\widehat{S}) \le D$. Taking $R = e L$ in Lemma 2.2(2) and using $c_{m, n} \ge 0$:
$$0 \le \Phi(q_i, k_j) - P_D(q_i, k_j) = \sum_{m + n \ge D} c_{m, n} q_i^m k_j^n \le \left(\frac{L}{R}\right)^D \Phi(R, R) \le e^{-D} e^{(e^2 + e) L^2} \Phi(0, 0).$$
Since $L^2 = 4B$, we get $|S_{ij} - \widehat{S}_{ij}| \le (h + 1) e^{4(e^2 + e) B - D}$, hence $\|S - \widehat{S}\|_{op} \le N (h + 1) e^{4(e^2 + e) B - D} \le \epsilon$. Because $M - S$ has rank $h$, $M - S + \widehat{S}$ has rank $\le h + D$, so $\sigma_{h + D + 1}(M) \le \epsilon$. $\square$

---

## 3. Theorem 2: Two-Sided $\Psi$ Bound and Cross-Block Product Inequality

### Lemma 3.1 (Two-Sided Bound on Normalized Determinants)
For every $m \ge 1$ and every $q_1, \dots, q_m, k_1, \dots, k_m \in [0, L]$,
$$\frac{1}{0! 1! \cdots (m - 1)!} \;\le\; \Psi_m(q; k) = \frac{\det(e^{q_r k_s})_{r,s=1}^m}{V(q)\, V(k)} \;\le\; \frac{e^{m L^2}}{0! 1! \cdots (m - 1)!}.$$

**Proof.** Every Schur polynomial $s_\nu$ has non-negative coefficients, so $\Psi_m(q; k)$ is coordinatewise non-decreasing on $[0, L]^{2m}$:
$$\Psi_m(0; 0) \le \Psi_m(q; k) \le \Psi_m(L \mathbf{1}; L \mathbf{1}).$$
Here $\Psi_m(0; 0) = \prod_{r=0}^{m-1} (r!)^{-1}$. For the confluent limit $q_r = L + u_r, k_s = L + w_s$ ($u_r, w_s \to 0$), we have $e^{q_r k_s} = e^{L^2} e^{L u_r} e^{L w_s} e^{u_r w_s}$ and $V(q) = V(u), V(k) = V(w)$, giving
$$\Psi_m(L \mathbf{1}; L \mathbf{1}) = e^{m L^2} \Psi_m(0; 0). \qquad \square$$

### Corollary 3.2 (Uniform $\Phi$ Bounds)
For any $h \ge 0$, any $q_{I_0}, k_{J_0} \in [0, L]^h$, and any $q, k \in [0, L]$:
$$\frac{e^{-h L^2}}{h!} \;\le\; \Phi(0, 0) \;\le\; \Phi(q, k) \;\le\; \frac{e^{(h + 3) L^2}}{h!}.$$

**Proof.** $\Phi(0, 0) = \frac{\Psi_{h+1}(0, q_{I_0}; 0, k_{J_0})}{\Psi_h(q_{I_0}; k_{J_0})}$; apply Lemma 3.1 to numerator and denominator, and Lemma 2.2(2) for $\Phi(q, k) \le e^{2 L^2} \Phi(0, 0)$. $\square$

### Theorem 2 (Cross-Block Product Inequality for Unsigned $d = 1$)
Let $X_{ij} = r_i s_j e^{q_i k_j}$ ($q_i, k_j \in [0, L]$, $L = 2\sqrt{B}$). For **any** row subsets $I_1, I_2 \subseteq [N]$, column subsets $J_1, J_2 \subseteq [N]$, and any $h \ge 0$:
$$\sigma_{h+1}(X_{I_1, J_1}) \cdot \sigma_{h+1}(X_{I_2, J_2}) \;\le\; N^2 (h + 1)^2 e^{(16 h + 24) B} \cdot \sigma_{h+1}(X_{I_1, J_2}) \cdot \sigma_{h+1}(X_{I_2, J_1}).$$

**Proof.** Drop zero rows/columns. If $|\{q_i : i \in I_1\}| < h$ or $|\{k_j : j \in J_1\}| < h$, then $\sigma_{h+1}(X_{I_1, J_1}) = 0$ and the inequality is trivial; similarly for $(I_2, J_2)$. Otherwise both $X_{I_1, J_2}$ and $X_{I_2, J_1}$ have rank $\ge h$ (since $E$ is strictly totally positive). Let $(I_1^0, J_2^0)$ be a max-volume $h \times h$ submatrix of $X_{I_1, J_2}$ and $(I_2^0, J_1^0)$ a max-volume $h \times h$ submatrix of $X_{I_2, J_1}$. By Lemma 2.1 and Lemma 2.2(1), for all $i_1 \in I_1, j_2 \in J_2, i_2 \in I_2, j_1 \in J_1$:
$$\left|r_{i_1} \prod_{p \in I_1^0} (q_{i_1} - q_p)\right| \left|s_{j_2} \prod_{l \in J_2^0} (k_{j_2} - k_l)\right| \le \frac{(h + 1) \sigma_{h+1}(X_{I_1, J_2})}{\Phi^{(12)}(0, 0)},$$
$$\left|r_{i_2} \prod_{p \in I_2^0} (q_{i_2} - q_p)\right| \left|s_{j_1} \prod_{l \in J_1^0} (k_{j_1} - k_l)\right| \le \frac{(h + 1) \sigma_{h+1}(X_{I_2, J_1})}{\Phi^{(21)}(0, 0)}.$$
Now form the Schur complements $S^{(11)}$ of $X_{I_1, J_1}$ on pivots $(I_1^0, J_1^0)$ and $S^{(22)}$ of $X_{I_2, J_2}$ on pivots $(I_2^0, J_2^0)$ (both pivot blocks are nonsingular because $q_{I_1^0}, q_{I_2^0}, k_{J_1^0}, k_{J_2^0}$ each have $h$ distinct points). Multiplying the two inequalities above and using $S^{(11)}_{i_1 j_1} = r_{i_1} \prod_{p \in I_1^0} (q_{i_1} - q_p)\, s_{j_1} \prod_{l \in J_1^0} (k_{j_1} - k_l)\, \Phi^{(11)}(q_{i_1}, k_{j_1})$ (and similarly for $S^{(22)}$) yields
$$|S^{(11)}_{i_1 j_1}| \cdot |S^{(22)}_{i_2 j_2}| \le (h + 1)^2 \sigma_{h+1}(X_{I_1, J_2}) \sigma_{h+1}(X_{I_2, J_1}) \cdot \frac{\Phi^{(11)}(q_{i_1}, k_{j_1})\, \Phi^{(22)}(q_{i_2}, k_{j_2})}{\Phi^{(12)}(0, 0)\, \Phi^{(21)}(0, 0)}.$$
By Corollary 3.2, the $\Phi$-ratio is at most $e^{(4h + 6) L^2} = e^{(16h + 24) B}$. Finally, $\sigma_{h+1}(X_{I_1, J_1}) \le \|S^{(11)}\|_{op} \le N \|S^{(11)}\|_{\max}$ and $\sigma_{h+1}(X_{I_2, J_2}) \le N \|S^{(22)}\|_{\max}$. $\square$

---

## 4. Theorem 3 & Theorem 4: Hadamard Duality and Complete Boundary Regimes

### Theorem 3 (Exact $(r_0, h) \leftrightarrow (h, r_0)$ Duality in Any Fixed Dimension $d$)
Let $E_{ij} = \exp(q_i \cdot k_j)$ ($|q_i \cdot k_j| \le B$) in dimension $d$, and let $A = C \circ E$ with $\operatorname{rank}(C) \le r_0$ satisfy $\sigma_{h+1}(A) \le 1$. Write $A = R + \Delta$ with $\operatorname{rank}(R) \le h$ and $\|\Delta\|_{op} \le 1$, and define the dual matrix $A' := R \circ E^{-1}$ (where $(E^{-1})_{ij} = e^{-q_i \cdot k_j}$). Then:
1. $A'$ has prefactor rank $\le h$ and satisfies $\sigma_{r_0 + 1}(A') \le N e^B$.
2. Conversely, if $A'$ admits a rank-$r'$ approximation $\widehat{A'}$ with $\|A' - \widehat{A'}\|_{op} \le \delta$, then $A$ admits a rank-$\big(h + (r' + r_0)\binom{D + d}{d}\big)$ approximation with operator norm error at most $N e^B \delta + N^2 e^{2B} \varepsilon_D$, where $\varepsilon_D$ is the uniform error of a degree-$D$ polynomial approximation to $e^z$ on $[-B, B]$ ($\varepsilon_D \le e^{-\Omega(D)}$ for $D \ge 4eB$).

**Proof.** Multiplying $A - R = \Delta$ entrywise by $E^{-1}$ gives $C - A' = \Delta \circ E^{-1}$. Since $|\Delta_{ij}| \le 1$, $\|\Delta \circ E^{-1}\|_{\max} \le e^B$, so $\|\Delta \circ E^{-1}\|_{op} \le N e^B$ and $\sigma_{r_0 + 1}(A') \le N e^B$. For (2), set $\widehat{T} := C - \widehat{A'}$ (rank $\le r' + r_0$), so $\|T - \widehat{T}\|_{\max} \le \delta$ where $T := \Delta \circ E^{-1}$. Let $P$ be a degree-$D$ polynomial with $|e^z - P(z)| \le \varepsilon_D$ on $[-B, B]$; then $\operatorname{rank}(P(q_i \cdot k_j)) \le \binom{D+d}{d}$ and $\Delta = E \circ T$ is approximated by $P(q \cdot k) \circ \widehat{T}$ (rank $\le (r' + r_0)\binom{D+d}{d}$) with entrywise error $\le e^B \delta + (e^B + \delta) \varepsilon_D$. Adding back $R$ (rank $h$) completes the proof. $\square$

### Theorem 4 (Completely Solved Boundary Regimes)
1. **Signed $h = 0$, any fixed $d$:** If $\|A\|_{op} \le 1$, then $|a_i b_j (v_j - t_i)| = |A_{ij}| e^{-q_i \cdot k_j} \le e^B$. Hadamard-multiplying $C_{ij} = a_i b_j (v_j - t_i)$ (rank $\le 2$) by a degree-$D$ polynomial approximation to $e^{q_i \cdot k_j}$ ($D = O(B + \log(N/\epsilon))$) gives $\sigma_{2\binom{D+d}{d} + 1}(A) \le \epsilon$.
2. **Unsigned $h = 1$, any fixed $d$:** Let $(i_0, j_0) = \arg\max |M_{ij}|$. Shift $q_i \mapsto q_i - q_{i_0}$, $k_j \mapsto k_j - k_{j_0}$ (so $|q_i \cdot k_j| \le 4B$). The rank-1 Schur complement satisfies $|S_{ij}| \le 2$ (Lemma 2.1) and factors as
   $$S_{ij} = \big[\tilde{a}_i \tilde{b}_j (q_i \cdot k_j)\big] \cdot \frac{e^{q_i \cdot k_j} - 1}{q_i \cdot k_j}.$$
   Since $g(z) := \frac{e^z - 1}{z} \ge \frac{1 - e^{-4B}}{4B} \ge \frac{1}{8B}$ on $[-4B, 4B]$, the rank-$\le d$ matrix $C'_{ij} := \tilde{a}_i \tilde{b}_j (q_i \cdot k_j)$ satisfies $|C'_{ij}| \le 16 B$. Hadamard-multiplying $C'$ by a degree-$D$ polynomial approximation to $g(z)$ ($D = O(B + \log(N/\epsilon))$) gives $\sigma_{d\binom{D+d}{d} + 2}(M) \le \epsilon$.
3. **Signed $h = 1$, $d = 1$ (and any rank-$r_0$ prefactor with $h = 1$, $d = 1$):** By Theorem 3, $\sigma_2(C \circ E) \le 1$ reduces to $\sigma_{r_0 + 1}(u w^T \circ E^{-1}) \le N e^B$, which is **unsigned $d = 1$** with $h' = r_0$. Applying Theorem 1 gives
   $$\sigma_{O\big((r_0 + B + \log(N/\epsilon))(B + \log(N/\epsilon))\big)}(C \circ E) \le \epsilon.$$
   For the signed case ($r_0 = 2$, $B = O(\log N)$), $\sigma_{O(\log^2 N)}(A) \le N^{-10}$.

---

## 5. Theorem 5: Full Reduction of Signed $d = 1$ (All $h$) to the Zero-Free Well-Separated Factor Conjecture

Write $x_i := (a_i, a_i t_i)^T = r_i (\cos\phi_i, \sin\phi_i)^T \in \mathbb{R}^2$ and $y_j := (b_j, b_j v_j)^T = s_j (\cos\theta_j, \sin\theta_j)^T \in \mathbb{R}^2$ with $\phi_i, \theta_j \in \mathbb{RP}^1 = [0, \pi)$ (absorbing signs into $\text{diag}(\pm 1)$). Then
$$A_{ij} = \det[x_i, y_j]\, e^{q_i k_j} = r_i s_j \sin(\theta_j - \phi_i)\, e^{q_i k_j}, \qquad X_{ij} := r_i s_j e^{q_i k_j}.$$
For any angle $\theta^* \in \mathbb{RP}^1$ with $u = (\cos\theta^*, \sin\theta^*)$, $u^\perp = (-\sin\theta^*, \cos\theta^*)$, we have the $SL_2(\mathbb{R})$ splitting into two unsigned matrices:
$$A = M(\theta^*) - M(\theta^{*\perp}), \qquad M(\theta^*)_{ij} := (x_i \cdot u)(y_j \cdot u^\perp) e^{q_i k_j}.$$

### Conjecture WSF (Zero-Free Well-Separated Factor Conjecture, $d = 1$)
Let $X_{ij} = r_i s_j e^{q_i k_j}$ ($q_i, k_j \in [0, L]$, $L = 2\sqrt{B}$) and let $u_i \in [-1, 1]$, $w_j \in [-1/2, 1/2]$ (so $1 - u_i w_j \in [1/2, 3/2]$ everywhere — strictly positive and uniformly bounded away from zero). If $A_{ij} = (1 - u_i w_j) X_{ij}$ satisfies $\sigma_{h+1}(A) \le 1$, then
$$\sigma_{h' + 1}(X) \le C(N, B, h)$$
for some $h' = \operatorname{poly}(h, \log N)$ and $\log C(N, B, h) = \operatorname{poly}(h, \log N)$.

### Theorem 5 (Reduction of Signed $d = 1$ to Conjecture WSF)
If Conjecture WSF holds with parameters $(h', C)$, then for **every** signed $d = 1$ matrix $A_{ij} = a_i b_j (v_j - t_i) e^{q_i k_j}$ ($|q_i k_j| \le B$) with $\sigma_{h+1}(A) \le 1$, there exists $\theta^* \in \mathbb{RP}^1$ such that
$$\sigma_{O(h') + 1}\big(M(\theta^*)\big) \le O\big(N(h' + 1) e^{(8h' + 12)B} C\big),$$
and consequently (via Weyl's inequality on $A = M(\theta^*) - M(\theta^{*\perp})$ and Theorem 1 on both unsigned pieces)
$$\sigma_{O(h') + h + O(B + \log(N C / \epsilon))}(A) \le \epsilon.$$

**Proof.**
**Step 1 (Well-separated arcs on $\mathbb{RP}^1$).** If two arcs $U_1, U_2 \subset \mathbb{RP}^1$ have $\operatorname{diam}(U_1), \operatorname{diam}(U_2) \le \frac{1}{8} \delta$ where $\delta = \operatorname{dist}(U_1, U_2) = \min_{\phi \in U_1, \theta \in U_2} |\sin(\theta - \phi)|$, then in tangent coordinates around their centers, $\sin(\theta_j - \phi_i) = \alpha_i \beta_j (1 - u_i w_j)$ with $|\alpha_i \beta_j| = \Theta(\delta)$ and $|u_i| \le 1, |w_j| \le 1/2$. Applying Conjecture WSF to $A_{I(U_1), J(U_2)}$ yields $\sigma_{h' + 1}(X_{I(U_1), J(U_2)}) \le O(C/\delta)$.

**Step 2 (Unique hot angle $\theta^*$ via Theorem 2).** Set $M_{\text{cold}} := c_0 N (h' + 1) e^{(8h' + 12)B} C$ (for a sufficiently large absolute constant $c_0$). At dyadic scale $2^{-k}$ ($k \ge 3$), partition $\mathbb{RP}^1$ into $2^k$ equal arcs of length $\pi 2^{-k}$. Call an arc $U$ *hot* if $\sigma_{h'+1}(X_{I(U), J(U)}) > M_{\text{cold}} 2^k$. Any two non-adjacent arcs $U_a, U_b$ are separated by $\ge \pi 2^{-k}$, so Step 1 gives $\sigma_{h'+1}(X_{I(U_a), J(U_b)}), \sigma_{h'+1}(X_{I(U_b), J(U_a)}) \le O(C \cdot 2^k)$. By Theorem 2 (Cross-Block Product Inequality), at most one of $U_a, U_b$ can be hot. Hence all hot arcs at level $k$ are pairwise adjacent (at most $2$ arcs, diameter $\le 2\pi 2^{-k}$). Taking the nested intersection as $k \to \infty$ yields a unique point $\theta^* \in \mathbb{RP}^1$ such that every Whitney arc $U$ with $\operatorname{diam}(U) \le \frac{1}{4}\operatorname{dist}(U, \theta^*)$ is cold:
$$\sigma_{h' + 1}\big(X_{I(U), J(U)}\big) \le O\big(M_{\text{cold}} / \operatorname{dist}(U, \theta^*)\big).$$
Multiplying columns $j \in J(U)$ by $\sin(\theta_j - \theta^*) = O(\operatorname{dist}(U, \theta^*))$ cancels $\operatorname{dist}(U, \theta^*)^{-1}$ exactly, giving $\sigma_{h'+1}(M(\theta^*)_{I(U), J(U)}) \le O(M_{\text{cold}})$.

**Step 3 (Scale-transition covering of $M(\theta^*)$).** Let $d_i := |\sin(\phi_i - \theta^*)|$ and $e_j := |\sin(\theta_j - \theta^*)|$. For any two sets with $d_i \le \tau, e_j \ge 2\tau$ (or $d_i \ge 2\tau, e_j \le \tau$), changing to tangent coordinates around $\theta^*$ gives $A_{ij} = (1 - t_i / v_j) M(\theta^*)_{ij}$ (with $|t_i/v_j| \le 1/2$) on $\{d_i \le \tau\} \times \{e_j \ge 2\tau\}$, and $A_{ij} = (v_j/t_i - 1) M(\theta^{*\perp})_{ij}$ with $M(\theta^*)_{ij} = (v_j/t_i) M(\theta^{*\perp})_{ij}$ ($|v_j/t_i| \le 1/2$) on $\{d_i \ge 2\tau\} \times \{e_j \le \tau\}$. Thus Conjecture WSF gives $\sigma_{h'+1}(M(\theta^*)) \le O(C)$ on **both** factor-2 separated cross-blocks, uniformly in $\tau$.

Now let $\tau_0 \in \{d_i, e_j\}$ be the largest threshold where $M(\theta^*)_{\{d_i \ge \tau_0\}, \{e_j \ge \tau_0\}}$ has $\sigma_{h'+1} > M_{\text{cold}}$ (if none exists, then $M(\theta^*)_{\{d_i > 0\}, \{e_j > 0\}}$ is cold, $M(\theta^*)_{:, \{e_j = 0\}} = 0$, and on $\{d_i = 0\} \times \{e_j > 0\}$ we have $M(\theta^*) = A$ exactly, so we are done). By choice of $\tau_0$:
- $\{d_i > \tau_0\} \times \{e_j > \tau_0\}$ is cold ($\sigma_{h'+1} \le M_{\text{cold}}$).
- Applying Theorem 2 to $\{d_i \ge \tau_0\} \times \{e_j \ge \tau_0\}$ (hot) and $\{d_i \le \tau_0/2\} \times \{e_j \le \tau_0/2\}$ (whose cross-blocks are factor-2 separated, hence $\sigma_{h'+1} \le O(C)$) forces $\{d_i \le \tau_0/2\} \times \{e_j \le \tau_0/2\}$ to be cold ($\sigma_{h'+1} \le M_{\text{cold}}$).

Partition $[0, 1]$ into 5 bands: $B_1 = (2\tau_0, 1]$, $B_2 = (\tau_0, 2\tau_0]$, $B_3 = (\tau_0/2, \tau_0]$, $B_4 = (\tau_0/4, \tau_0/2]$, $B_5 = [0, \tau_0/4]$. Every block $(B_a, B_b)$ of $M(\theta^*)$ falls into one of four cold types:
1. $a, b \in \{1, 2\}$: inside $\{d_i > \tau_0\} \times \{e_j > \tau_0\}$ (cold).
2. $a, b \in \{4, 5\}$: inside $\{d_i \le \tau_0/2\} \times \{e_j \le \tau_0/2\}$ (cold).
3. $|a - b| \ge 2$: factor-2 separated (cold by Conjecture WSF).
4. Remaining pairs $(2, 3), (3, 2), (3, 3), (3, 4), (4, 3)$: all inside the bounded annulus $[\tau_0/4, 2\tau_0]^2$, which is covered by $O(1)$ Whitney arcs away from $\theta^*$ (each diagonal arc cold by Step 2, each off-diagonal pair cold by Step 1).

Summing the $O(1)$ cold blocks gives $\sigma_{O(h') + 1}(M(\theta^*)) \le O(M_{\text{cold}})$. Applying Weyl's inequality to $M(\theta^{*\perp}) = M(\theta^*) - A$ and Theorem 1 to both unsigned matrices finishes the proof. $\square$

---

## 6. Theorem 6: Exact-Rank Rigidity for Signed $d = 1$ (All $h$, No Exceptions)

As strong theoretical support for Conjecture WSF, we prove that **exact** rank drop cannot persist beyond $N = h(h+1)^2$:

### Theorem 6 (Exact-Rank Rigidity)
Let $A_{ij} = a_i b_j (v_j - t_i) e^{q_i k_j}$ ($N \times N$) with $a_i, b_j \neq 0$, distinct $q_1 < \dots < q_N$, and distinct $k_1 < \dots < k_N$. If $\operatorname{rank}(A) \le h$ and $N > h(h + 1)^2$, then there exists a unique $c^* \in \mathbb{R}$ such that $t_i = c^*$ for all but at most $h$ rows and $v_j = c^*$ for all but at most $h$ columns. In particular, if $v_j - t_i \neq 0$ for all $i, j$, then $\operatorname{rank}(A) \ge h + 1$ whenever $N > h(h + 1)^2$.

**Proof.** Let $r = \operatorname{rank}(A) \le h$, let $B \subseteq [N]$ ($|B| = r$) be a column basis of $A$, and pick any $(h+1)$-subset $J_1 \supseteq B$. Take a nonzero $c \in \mathbb{R}^{h+1}$ with $A_{:, J_1} c = 0$; then for all $i \in [N]$,
$$Q_1(q_i) = t_i P_1(q_i), \qquad P_1(q) := \sum_{m \in J_1} c_m b_m e^{q k_m} \not\equiv 0, \quad Q_1(q) := \sum_{m \in J_1} c_m b_m v_m e^{q k_m}.$$
For any column $j \in [N]$, write $A_{:, j} = \sum_{s \in B} d_{j, s} A_{:, s}$. Multiplying row $i$ by $P_1(q_i)$ and substituting $t_i P_1(q_i) = Q_1(q_i)$ gives
$$e^{q_i k_j}\big(v_j P_1(q_i) - Q_1(q_i)\big) - \sum_{s \in B} d_{j, s} e^{q_i k_s}\big(v_s P_1(q_i) - Q_1(q_i)\big) = 0 \qquad \forall i \in [N].$$
This is an exponential sum in $q$ of at most $(r + 1)(h + 1) \le (h + 1)^2$ terms having $N > h(h+1)^2 \ge (h+1)^2 - 1$ distinct real zeros. By Descartes' rule of signs for exponential sums (Pólya-Szegő), it vanishes identically in $q$. Hence for every $j \in [N]$,
$$L_j(q) := e^{q k_j}\big(v_j P_1(q) - Q_1(q)\big) \in W := \operatorname{span}_{\mathbb{R}}\Big\{e^{q k_s}\big(v_s P_1(q) - Q_1(q)\big) : s \in B\Big\}.$$
Every function in $W$ is supported on the fixed frequency set $\Lambda_W \subseteq \{k_s + k_m : s \in B, m \in J_1\}$ of size $|\Lambda_W| \le h(h+1)$. Whenever $v_j P_1 - Q_1 \not\equiv 0$, the support of $L_j$ contains some $k_j + \mu_j \in \Lambda_W$ with $\mu_j \in \{k_m : m \in J_1\}$. Since $k_j \mapsto (k_j + \mu_j, \mu_j)$ is injective, at most $|\Lambda_W| \cdot |J_1| \le h(h+1)^2$ distinct $k_j$'s can have $v_j P_1 - Q_1 \not\equiv 0$. Since $N > h(h+1)^2$, some $j^*$ satisfies $v_{j^*} P_1 \equiv Q_1$. Setting $c^* := v_{j^*}$, we get $t_i = c^*$ whenever $P_1(q_i) \neq 0$ (all but at most $h$ rows, since $P_1$ has $\le h$ real zeros). On those $\ge N - h$ rows, $A_{ij} = a_i b_j (v_j - c^*) e^{q_i k_j}$; by strict total positivity of $e^{q_i k_j}$, at most $h$ columns can have $v_j \neq c^*$. $\square$

---

## 7. Sharp Counterexamples to Naive Intermediate Lemmas

All four counterexamples below are verified in [`verify_all.py`](verify_all.py) (200-digit Decimal arithmetic):

1. **Refutation of $h' < 2h$ in Conjecture WSF (Gaussian-Pair Counterexample):**
   Take $h$ pairs of points $q_{2r-1} = k_{2r-1} = r\Delta$, $q_{2r} = k_{2r} = r\Delta + d_0$ ($r = 1, \dots, h$) with $e^{-d_0^2/2} = \sqrt{3}/2$, $v = (2, 1, \dots, 2, 1)$, $t = (-1, 0, \dots, -1, 0)$, and $X_{ij} = e^{-(q_i - k_j)^2/2} = e^{-q_i^2/2} e^{-k_j^2/2} e^{q_i k_j}$. Each $2 \times 2$ diagonal block of $A_{ij} = (v_j - t_i) X_{ij}$ has exact rank $1$, while off-block entries are $O(e^{-(\Delta - d_0)^2/2})$. Thus $\sigma_{h+1}(A) = O(e^{-(\Delta - d_0)^2/2})$ while $\sigma_{2h}(X) = 1 - \sqrt{3}/2 \approx 0.134$ (verified for $h = 3, \Delta = 8$: $\sigma_4(A) = 9.55 \times 10^{-13}$, $\sigma_6(X) = 0.134$, ratio $1.40 \times 10^{11}$). Hence any valid Conjecture WSF **must** have $h' \ge 2h$.

2. **Refutation of $h' = h$ in 1-Parameter Splitting ($(h-1, 1)$-Padé Counterexample):**
   Let $A_{ij} = \Lambda (1 - \frac{\epsilon x_i y_j}{h}) e^{\epsilon x_i y_j}$ with $\Lambda = \epsilon^{-(h+1)} h (h+1)!$. By the $(h-1, 1)$-Padé cancellation of the $m = h$ Taylor term, $\sigma_{h+1}(A) = O(1)$, whereas the unsigned piece $M^{(2)}(0)_{ij} = \Lambda e^{\epsilon x_i y_j}$ has $\sigma_{h+1}(M^{(2)}(0)) = \Theta(h^2 / \epsilon) \to \infty$ as $\epsilon \to 0$ (verified for $h = 2, \epsilon = 10^{-8}$: ratio $1.96 \times 10^8$), while $\sigma_{h+2}(M^{(2)}(0)) = O(h)$ (ratio $0.03$).

3. **Refutation of Pure Sylvester-Equation Proofs (Cauchy Matrix Counterexample):**
   For a non-exponential matrix $X_{ij} = \Lambda / (v_j - t_i)$ with $v_j \in [0.05, 1.05]$, $t_i \in [-1.05, -0.05]$, $A = X D_v - D_t X = \Lambda \mathbf{1}\mathbf{1}^T$ has **exact rank $1$** ($\sigma_2(A) = 0$), yet $\sigma_k(X) \gg 1$ for all $k \ll \log \Lambda$ (verified: $\sigma_2(A)/\sigma_1(A) = 4.96 \times 10^{-17}$, $\sigma_{10}(X) = 2.69 \times 10^9$). Thus Conjecture WSF cannot be proved from the Sylvester equation $X D_v - D_t X = R_h + \Delta$ alone; it strictly requires the exponential structure of $X$.

4. **Failure of Non-Vanishing Schur Kernels in Signed $d = 1$ and Unsigned $d \ge 2$ ($h \ge 2$):**
   Unlike unsigned $d = 1$ where $\Phi(q, k) > 0$ globally, both signed $d = 1$ ($h \ge 1$) and unsigned $d = 2$ ($h \ge 2$, where $K^{(2)}((x, y), (u, v)) = e^{x u}(e^{y v} - 1) + K^{(2)}_{1D}(x, u)$) vanish along codimension-1 hypersurfaces, blocking direct entrywise division by the Schur kernel.

---

## 8. High-Precision Numerical Evidence and Exact Open Frontier

Across 60-digit Decimal exact-Schur-complement optimizations ([`highprec_search.py`](highprec_search.py), [`probe_deep.py`](probe_deep.py), [`test_splitting.py`](test_splitting.py), [`test_well_separated.py`](test_well_separated.py)):
- **No counterexample to ITD was found** in signed $d = 1$ ($h = 2, 3, 4$), unsigned $d = 2$ ($h = 2, 3, 4$), or signed $d = 2$ ($h = 2, 3, 4$); in all cases the exact Schur complement singular values decay super-exponentially ($\sigma_7(S)/\sigma_1(S) \le 1.4 \times 10^{-15}$ for signed $d = 1, h = 2$; $\le 1.2 \times 10^{-7}$ for unsigned $d = 2, h = 2$).
- **Conjecture WSF ($d = 1$)** holds strongly numerically at $h' = 2h$: for $n = 10, B = 2$, optimized $\max s(X, 2h)/s(A, h)$ is $0.34$ ($h=1$), $1.59 \times 10^{-5}$ ($h=2$), and $9.63 \times 10^{-8}$ ($h=3$).

**Open Frontier:**
1. **Signed $d = 1$, $h \ge 2$:** Completely reduced by Theorem 5 to proving **Conjecture WSF** (quantitative version of Theorem 6 for $1 - u_i w_j \in [1/2, 3/2]$ with $h' \ge 2h$).
2. **Unsigned & Signed $d \ge 2$, $h \ge 2$:** Open (for $h = 0$ signed and $h = 1$ unsigned, proved for all fixed $d$ in Theorem 4).
