# Analytic Kernel Rank-Tail Bounds for Exponential and Signed Exponential Matrices

## Problem Statement and Summary of Results

Fix $N \ge 2$, a target exponent $c > 0$ (e.g. $c = 10$), and a score-product bound $B \ge 0$ (in the intended regime, $B = O(\log N)$). Let $m, n \le N$ be arbitrary dimensions (covering both $N \times N$ matrices and arbitrary rectangular submatrices). We study matrices of two forms:

1. **Pure exponential kernel:**
   $$E_{ij} = a_i b_j \exp(q_i k_j), \qquad a \in \mathbb{R}^m,\; b \in \mathbb{R}^n,\; q \in \mathbb{R}^m,\; k \in \mathbb{R}^n,\; \max_{i,j}|q_i k_j| \le B.$$
2. **Signed exponential kernel** (and more generally, rank-$s$ prefactor $A = F \circ \exp(q k^T)$ with $\operatorname{rank}(F) \le s$, where $s = 2$ for the signed kernel):
   $$A_{ij} = a_i b_j (v_j - t_i) \exp(q_i k_j), \qquad a, t, q \in \mathbb{R}^m,\; b, v, k \in \mathbb{R}^n,\; \max_{i,j}|q_i k_j| \le B.$$

Given $\sigma_{h+1}(A) \le 1$, we ask whether there exists $r = \operatorname{poly}(h, \log N)$ (with degree and exponent $-c$ independent of $h$) such that $\sigma_r(A) \le N^{-c}$, uniformly over all real parameters and all $m \times n$ rectangular submatrices ($m, n \le N$).

### Summary Table

| Setting | Status | Rank $r$ for $\sigma_r \le N^{-c}$ (with $\tilde{B}=\max(B,1)$) | Reference |
| :--- | :--- | :--- | :--- |
| Pure exponential ($E_{ij}=a_i b_j e^{q_i k_j}$), all $h \ge 0$, arbitrary reals | **Proved (full)** | $h + 1 + \lceil(8e^3 + 4(h+1))\tilde{B} + (c+2)\ln N\rceil = O((h+1)\log N)$ | Theorem 3.1 |
| Signed ($A_{ij}=a_i b_j(v_j-t_i)e^{q_i k_j}$) / rank-$s$ $F$, $h = 0$, arbitrary reals | **Proved (full)** | $s \lceil e^2 \tilde{B} + 2\tilde{B} + c\ln N + 1\rceil + 1 = O(s\log N)$ | Theorem 4.2 |
| Signed / rank-$s$ $F$, $h = 1$, arbitrary reals | **Proved (full)** | $O\big((s+1)(\tilde{B} + c\ln N)^2\big)$ | Theorem 4.3 |
| Signed / rank-$s$ $F$, all $h \ge 0$, $\|A\|_2 \le e^M$ (or after deleting $r_0$ rows/cols) | **Proved (restricted)** | $h + O\big((s + h(\tilde{B} + M + c\ln N))(\tilde{B} + c\ln N)\big)$ (sharper $M/\ln(2+M/\tilde{B})$); covers all $\|A\|_2 \le \exp(\operatorname{poly}(h,\log N))$ | Theorem 4.4 |
| Rational/displacement analog $A_{ij} = F_{ij}/Q(q_i k_j)$, $\deg Q = D$, all $s, h \ge 0$, arbitrary reals | **Proved (full)** | $h + O\big(((D+1)h + s)(\tilde{B} + c\ln N)\big)$ | Theorem 4.5 |
| Signed, exact rank ($\sigma_{h+1}(A) = 0$), all $h \ge 0$, arbitrary reals | **Proved (rigidity)** | $\exists c_0 \in \mathbb{R}$ with $\operatorname{rank}(E^{(1)}(c_0)) \le \max(2h, h^2+2)$ | Theorem 5.2 |
| Naive shift reduction $\min_c \sigma_{h+1}(E^{(1)}(c)) \le \operatorname{poly}(N)\sigma_{h+1}(A)$ ($h'=h$) | **Disproved** | Fails at every $h \ge 1$ even with $v_j - t_i > 0$ everywhere ($\sigma_{h+1}(A)=0$, $\min_c \sigma_{h+1}(E^{(1)}(c))=\Omega(M)$) | Proposition 5.1 |
| Signed, all $h \ge 0$, unbounded $v_j, t_i$, $\delta$-separated distinct $q, k$, bounded dynamic range $\kappa_a, \kappa_b$ | **Proved (restricted)** | $O\big(h^2(\tilde{B} + \ln(h+2) + \ln\frac{1}{\min(\delta,1)}) + \ln(\kappa_a\kappa_b) + c\ln N\big)$ | Theorem 5.3 |
| Signed, $h \ge 2$, arbitrary unbounded reals ($\log\|A\|_2$ unbounded, arbitrary $q,k,a,b$) | **Open** | Equivalent via exact duality $\mathcal{P}(s,h)\iff\mathcal{P}(h,s)$ to self-dual $\mathcal{P}(2,2)$ when $h=2$; numerical probes show rapid decay | Remark 5.4 |

All guarantees below hold for arbitrary rectangular $m \times n$ matrices with $m, n \le N$ and have decay exponent $-c$ completely independent of $h$. Notice that in the motivating setting of [curvature.md](../curvature.md), values and weights satisfy polynomial range bounds ($\|A\|_2 \le N^{O(1)}$, i.e. $M = O(\log N)$), for which Theorem 4.4 already delivers $\sigma_{O(h\log^2 N)}(A) \le N^{-c}$ for every $h \ge 0$ and every rectangular submatrix.

---

## 1. Preliminaries: Max-Vol Schur Complements

We first recall the elementary max-vol Schur complement inequality of Goreinov and Tyrtyshnikov (2001), proved in full here for arbitrary rectangular matrices.

**Lemma 1.1 (Max-Vol Schur Complement and Singular Value Tail).**
Let $M \in \mathbb{R}^{m \times n}$ be any matrix and let $h \ge 0$ be an integer. If $\operatorname{rank}(M) \le h$, then $\sigma_r(M) = 0$ for all $r > h$. Otherwise, let $(I_0, J_0)$ ($|I_0| = |J_0| = h$) maximize $|\det(M_{I_0, J_0})|$ over all $h \times h$ submatrices of $M$ (for $h = 0$, take $I_0 = J_0 = \emptyset$ and $\det(M_{\emptyset,\emptyset}) = 1$). Define the Schur complement $S \in \mathbb{R}^{(m-h) \times (n-h)}$ on $([m]\setminus I_0) \times ([n]\setminus J_0)$ by
$$S_{i, j} := M_{i, j} - M_{i, J_0} (M_{I_0, J_0})^{-1} M_{I_0, j},$$
and the row interpolation coefficients $\gamma_{i, \cdot} := M_{i, J_0}(M_{I_0, J_0})^{-1} \in \mathbb{R}^{1 \times h}$ for $i \notin I_0$. Then:
1. *(Coefficient bound)* $|\gamma_{i, \alpha}| \le 1$ for all $i \notin I_0$ and $\alpha \in I_0$.
2. *(Entrywise Schur bound)* $|S_{i, j}| \le (h + 1) \sigma_{h+1}(M)$ for all $i \notin I_0$, $j \notin J_0$.
3. *(Sylvester determinant identity)* For any $I' \subseteq [m]\setminus I_0$ and $J' \subseteq [n]\setminus J_0$ with $|I'| = |J'| = d \ge 1$,
   $$\det(S_{I', J'}) = \frac{\det(M_{I_0 \cup I', J_0 \cup J'})}{\det(M_{I_0, J_0})}.$$
4. *(Tail singular value bound)* For every $d \ge 1$,
   $$\sigma_{h + d}(M) \le \sigma_d(S) \le \frac{e \sqrt{(m-h)(n-h)}}{d} \left(\max_{|I'|=|J'|=d} |\det(S_{I', J'})|\right)^{1/d}.$$

*Proof.*
For $h = 0$, (1)–(3) are vacuous or tautological, and $|S_{i,j}| = |M_{i,j}| \le \|M\|_2 = \sigma_1(M)$. Assume $h \ge 1$ and $\operatorname{rank}(M) > h$, so $\det(M_{I_0, J_0}) \ne 0$.

1. By Cramer's rule, $\gamma_{i, \alpha} = \pm \det(M_{(I_0 \setminus \{\alpha\}) \cup \{i\}, J_0}) / \det(M_{I_0, J_0})$. Maximality of $|\det(M_{I_0, J_0})|$ gives $|\gamma_{i, \alpha}| \le 1$.
2. Fix $i \notin I_0$, $j \notin J_0$, and set $W := M_{I_0 \cup \{i\}, J_0 \cup \{j\}} \in \mathbb{R}^{(h+1)\times(h+1)}$. If $\det(W) = 0$, then $S_{i,j} = \det(W)/\det(M_{I_0, J_0}) = 0$. Otherwise $W$ is invertible, and by singular value interlacing for submatrices, $\sigma_{h+1}(W) \le \sigma_{h+1}(M)$. By Cramer's rule and maximality of $|\det(M_{I_0, J_0})|$, every entry of $W^{-1}$ satisfies
   $$|(W^{-1})_{v, u}| = \frac{|\det(W_{-u, -v})|}{|\det(W)|} \le \frac{|\det(M_{I_0, J_0})|}{|\det(W)|} = \frac{1}{|S_{i, j}|}.$$
   Therefore
   $$\frac{1}{\sigma_{h+1}(M)} \le \frac{1}{\sigma_{h+1}(W)} = \|W^{-1}\|_2 \le \|W^{-1}\|_F \le (h + 1) \max_{u, v} |(W^{-1})_{v, u}| \le \frac{h + 1}{|S_{i, j}|},$$
   whence $|S_{i, j}| \le (h + 1)\sigma_{h+1}(M)$.
3. Permuting $I_0$ and $J_0$ to the leading $h$ positions (which multiplies $\det(M_{I_0\cup I', J_0\cup J'})$ by $\pm 1$ if we align indices, or keeping block ordering), the block LDU factorization
   $$\begin{pmatrix} A_{11} & A_{12} \\ A_{21} & A_{22} \end{pmatrix} = \begin{pmatrix} I_h & 0 \\ A_{21} A_{11}^{-1} & I_d \end{pmatrix} \begin{pmatrix} A_{11} & 0 \\ 0 & A_{22} - A_{21} A_{11}^{-1} A_{12} \end{pmatrix} \begin{pmatrix} I_h & A_{11}^{-1} A_{12} \\ 0 & I_d \end{pmatrix}$$
   with $A_{11} = M_{I_0, J_0}$ and $A_{22} = M_{I', J'}$ yields $\det(M_{I_0 \cup I', J_0 \cup J'}) = \det(M_{I_0, J_0}) \det(S_{I', J'})$.
4. Let $L := M_{:, J_0} (M_{I_0, J_0})^{-1} M_{I_0, :}$. Then $\operatorname{rank}(L) \le h$, and $M - L$ vanishes on rows $I_0$ and columns $J_0$ while agreeing with $S$ on $([m]\setminus I_0)\times([n]\setminus J_0)$, so $\sigma_d(M - L) = \sigma_d(S)$. If $P$ is a best rank-$(d-1)$ approximation to $M - L$, then $\operatorname{rank}(L + P) \le h + d - 1$, so by Eckart–Young–Mirsky,
   $$\sigma_{h+d}(M) \le \|M - (L + P)\|_2 = \|(M - L) - P\|_2 = \sigma_d(S).$$
   If $d > \min(m-h, n-h)$, then $\sigma_d(S) = 0$. Otherwise, by Cauchy–Binet for the $d$-th compound matrix $C_d(S)$,
   $$\sigma_d(S)^{2d} \le \prod_{t=1}^d \sigma_t(S)^2 \le \sum_{1 \le t_1 < \dots < t_d} \prod_{u=1}^d \sigma_{t_u}(S)^2 = \|C_d(S)\|_F^2 = \sum_{|I'|=|J'|=d} (\det S_{I', J'})^2 \le \binom{m-h}{d}\binom{n-h}{d} \max_{|I'|=|J'|=d}(\det S_{I', J'})^2.$$
   Using $\binom{k}{d} \le k^d / d! \le (ek/d)^d$ and taking the $2d$-th root gives (4). $\square$

---

## 2. Two-Sided Determinant Bounds for $\exp(q_i k_j)$

For $r \ge 1$, denote the Vandermonde determinant by $\Delta(x) := \prod_{1 \le a < b \le r} (x_b - x_a)$ and the superfactorial (Barnes $G$-function) by $G(r + 1) := \prod_{t=0}^{r-1} t!$.

**Lemma 2.1 (Elementary Two-Sided Exponential Determinant Bound).**
Let $0 \le x_1 < x_2 < \dots < x_r \le Q$ and $0 \le y_1 < y_2 < \dots < y_r \le K$. Then
$$\frac{\Delta(x) \Delta(y)}{G(r + 1)} \le \det_{1 \le i, j \le r} \bigl(\exp(x_i y_j)\bigr) \le e^{r Q K} \frac{\Delta(x) \Delta(y)}{G(r + 1)}.$$
In particular, the kernel $\exp(x y)$ is strictly totally positive.

*Proof (completely elementary, via Schur polynomials and confluent LU factorization).*
For any integer $M \ge r$, apply the finite Cauchy–Binet formula to the truncated Taylor series $\sum_{p=0}^M x_i^p y_j^p / p!$:
$$\det_{1 \le i, j \le r} \left(\sum_{p=0}^M \frac{x_i^p y_j^p}{p!}\right) = \sum_{0 \le p_1 < p_2 < \dots < p_r \le M} \frac{\det(x_i^{p_j}) \det(y_i^{p_j})}{p_1! p_2! \cdots p_r!}.$$
Reindexing $p_j = \lambda_{r+1-j} + j - 1$ over partitions $\lambda = (\lambda_1 \ge \dots \ge \lambda_r \ge 0)$ with $\lambda_1 \le M - r + 1$, the bialternant definition of the Schur polynomial $s_\lambda(x) := \det(x_i^{\lambda_{r+1-j}+j-1}) / \Delta(x)$ gives
$$\frac{\det_{1\le i,j\le r}\bigl(\sum_{p=0}^M x_i^p y_j^p/p!\bigr)}{\Delta(x)\Delta(y)} = \sum_{\lambda_1 \le M - r + 1} \frac{s_\lambda(x) s_\lambda(y)}{\prod_{t=1}^r (\lambda_t + r - t)!}.$$
Every Schur polynomial $s_\lambda$ is homogeneous of degree $|\lambda| = \sum_t \lambda_t$ with nonnegative integer coefficients (the generating polynomial of semistandard Young tableaux of shape $\lambda$). As $M \to \infty$, the finite truncation converges uniformly to $\exp(x_i y_j)$, and all summands on the right are nonnegative for $x_i, y_j \ge 0$, so
$$\Phi_r(x, y) := \frac{\det_{1\le i,j\le r}(\exp(x_i y_j))}{\Delta(x)\Delta(y)} = \sum_{\lambda_1 \ge \dots \ge \lambda_r \ge 0} \frac{s_\lambda(x) s_\lambda(y)}{\prod_{t=1}^r (\lambda_t + r - t)!}.$$
- **Lower bound:** Keeping only $\lambda = (0, \dots, 0)$ (where $s_0 \equiv 1$) gives $\Phi_r(x, y) \ge 1 / G(r + 1)$.
- **Upper bound:** By nonnegativity of the coefficients of $s_\lambda$ and $0 \le x_i \le Q$, $0 \le y_j \le K$, we have $s_\lambda(x) \le Q^{|\lambda|} s_\lambda(1^r)$ and $s_\lambda(y) \le K^{|\lambda|} s_\lambda(1^r)$, where $1^r = (1, \dots, 1)$. Thus $\Phi_r(x, y) \le \Phi_r(Q \cdot 1^r, K \cdot 1^r)$, where $\Phi_r$ extends continuously to $\mathbb{R}^r \times \mathbb{R}^r$ by uniform convergence of the power series on compact sets.

To evaluate $\Phi_r(Q \cdot 1^r, K \cdot 1^r)$, take the confluent limit $x_i \to Q$, $y_j \to K$ along distinct points. Expanding $\exp(x_i y_j) = \sum_{a, b \ge 0} \frac{M_{a,b}}{a! b!} (x_i - Q)^a (y_j - K)^b$ with $M_{a, b} := \left.\frac{\partial^{a+b}}{\partial x^a \partial y^b} e^{xy}\right|_{(Q, K)}$, applying Cauchy–Binet, dividing by $\Delta(x)\Delta(y) = \Delta(x - Q)\Delta(y - K)$, and letting $x_i \to Q$, $y_j \to K$ annihilates every term except $(a_1, \dots, a_r) = (b_1, \dots, b_r) = (0, 1, \dots, r-1)$:
$$\Phi_r(Q \cdot 1^r, K \cdot 1^r) = \frac{\det(M_{a, b})_{0 \le a, b \le r-1}}{G(r + 1)^2}.$$
By Leibniz's rule,
$$M_{a, b} = \left.\frac{\partial^b}{\partial y^b}(y^a e^{Q y})\right|_{y=K} = e^{Q K} \sum_{c=0}^{\min(a,b)} \binom{b}{c} \frac{a!}{(a-c)!} K^{a-c} Q^{b-c} = e^{QK} \sum_{c=0}^{\min(a,b)} \binom{a}{c} K^{a-c} \cdot c! \cdot \binom{b}{c} Q^{b-c}.$$
Hence $M = e^{QK} L(K) \operatorname{diag}(0!, 1!, \dots, (r-1)!) U(Q)$, where $L(K)_{a,c} = \binom{a}{c} K^{a-c}$ ($c \le a$) is unit lower triangular and $U(Q)_{c,b} = \binom{b}{c} Q^{b-c}$ ($c \le b$) is unit upper triangular. Therefore $\det(M) = e^{r Q K} G(r + 1)$, and $\Phi_r(Q \cdot 1^r, K \cdot 1^r) = e^{r Q K} / G(r + 1)$. $\square$

**Remark 2.2 (Sharper Unshifted Bound via HCIZ).**
For arbitrary real $q_1 < \dots < q_r$ and $k_1 < \dots < k_r$ with $|q_i k_j| \le B$, the Harish-Chandra–Itzykson–Zuber integral over the unitary group $U(r)$ with normalized Haar measure $dU$ gives the exact identity
$$\frac{\det_{1 \le i, j \le r}(\exp(q_i k_j))}{\Delta(q)\Delta(k)} = \frac{1}{G(r + 1)} \int_{U(r)} \exp\bigl(\operatorname{tr}(Q U K U^*)\bigr)\, dU.$$
Since $|U_{ij}|^2$ is doubly stochastic, $|\operatorname{tr}(Q U K U^*)| = |\sum_{i,j} q_i k_j |U_{ij}|^2| \le r B$, yielding the tighter two-sided bound
$$e^{-rB} \frac{\Delta(q)\Delta(k)}{G(r + 1)} \le \det_{1\le i,j\le r}(\exp(q_i k_j)) \le e^{rB} \frac{\Delta(q)\Delta(k)}{G(r + 1)}.$$
This improves the constant $4(h+1)\tilde{B}$ in Theorem 3.1 below to $2(h+1)\tilde{B}$, while Lemma 2.1 requires no Lie-group harmonic analysis.

---

## 3. Pure Exponential Kernel: Unconditional Proof for All $h \ge 0$

**Theorem 3.1 (Pure Exponential Rank-Tail Bound).**
Let $N \ge 2$, $c > 0$, $B \ge 0$, $\tilde{B} := \max(B, 1)$, and $h \ge 0$. Let $E \in \mathbb{R}^{m \times n}$ ($m, n \le N$) have entries
$$E_{ij} = a_i b_j \exp(q_i k_j), \qquad a, q \in \mathbb{R}^m,\; b, k \in \mathbb{R}^n,\; \max_{i,j} |q_i k_j| \le B.$$
If $\sigma_{h+1}(E) \le 1$, then for
$$d := 1 + \left\lceil \bigl(8 e^3 + 4(h + 1)\bigr)\tilde{B} + (c + 2)\ln N \right\rceil,$$
we have $\sigma_{h + d}(E) \le N^{-c}$. In particular, for $B = O(\log N)$ and $c = 10$, $\sigma_{r}(E) \le N^{-10}$ with $r = h + d = O((h + 1)\log N)$, with exponent $-10$ independent of $h$.

*Proof.*
If $\operatorname{rank}(E) \le h$ or $h + d > \min(m, n)$, then $\sigma_{h+d}(E) = 0 \le N^{-c}$. Assume $\operatorname{rank}(E) > h$ and $h + d \le \min(m, n)$ (in particular $h < N$). Drop any row with $a_i = 0$ and any column with $b_j = 0$, and multiply row $i$ by $\operatorname{sgn}(a_i)$ and column $j$ by $\operatorname{sgn}(b_j)$; these orthogonal transformations preserve all nonzero singular values, so we may assume $a_i > 0$, $b_j > 0$.

**Step 1 (Rescaling and shifting $q, k$ into $[0, 2\sqrt{B}]$).**
Let $Q_{\max} := \max_i |q_i|$ and $K_{\max} := \max_j |k_j|$. If $Q_{\max} = 0$ or $K_{\max} = 0$, then $\exp(q_i k_j) \equiv 1$, so $\operatorname{rank}(E) \le 1$ and $\sigma_2(E) = 0$. Otherwise, picking $i_*, j_*$ achieving $Q_{\max}, K_{\max}$, we have $Q_{\max} K_{\max} = |q_{i_*} k_{j_*}| \le B$. Define $\tilde{q}_i := q_i \sqrt{K_{\max}/Q_{\max}}$ and $\tilde{k}_j := k_j \sqrt{Q_{\max}/K_{\max}}$, so $\tilde{q}_i \tilde{k}_j = q_i k_j$ and $|\tilde{q}_i|, |\tilde{k}_j| \le \sqrt{B}$. Now shift:
$$\hat{q}_i := \tilde{q}_i + \sqrt{B} \in [0, 2\sqrt{B}], \qquad \hat{k}_j := \tilde{k}_j + \sqrt{B} \in [0, 2\sqrt{B}].$$
Then $E_{ij} = \hat{a}_i \hat{b}_j \hat{K}_{ij}$, where $\hat{K}_{ij} := \exp(\hat{q}_i \hat{k}_j)$, $\hat{a}_i := a_i \exp(-\sqrt{B}\tilde{q}_i) > 0$, and $\hat{b}_j := b_j \exp(-\sqrt{B}\tilde{k}_j - B) > 0$.

**Step 2 (Max-vol Schur complement and exact cancellation ratio).**
Let $(I_0, J_0)$ be a max-vol $h \times h$ submatrix of $E$ and $S$ its Schur complement as in Lemma 1.1. Since $\det(E_{I_0, J_0}) \ne 0$, all $\hat{q}_i$ ($i \in I_0$) are distinct and all $\hat{k}_j$ ($j \in J_0$) are distinct. Take any $I' = \{i_1, \dots, i_d\} \subseteq [m]\setminus I_0$ and $J' = \{j_1, \dots, j_d\} \subseteq [n]\setminus J_0$, and set $I := I_0 \cup I'$, $J := J_0 \cup J'$.

If any $\hat{q}$-value repeats in $I$ or any $\hat{k}$-value repeats in $J$, then $\det(E_{I, J}) = 0$, so $\det(S_{I', J'}) = 0$ by Lemma 1.1(3). Otherwise, all $h + d$ values of $\hat{q}$ on $I$ are distinct and all $h + d$ values of $\hat{k}$ on $J$ are distinct. By strict total positivity (Lemma 2.1), every $S_{i_t, j_t} = \pm |\det(E_{I_0\cup\{i_t\}, J_0\cup\{j_t\}})|/|\det(E_{I_0, J_0})|$ is strictly nonzero, and Lemma 1.1(3) yields
$$|\det(S_{I', J'})| = R(I, J; I_0, J_0) \cdot \prod_{t=1}^d |S_{i_t, j_t}|, \qquad R(I, J; I_0, J_0) := \frac{|\det(E_{I, J})| \cdot |\det(E_{I_0, J_0})|^{d-1}}{\prod_{t=1}^d |\det(E_{I_0\cup\{i_t\}, J_0\cup\{j_t\}})|}.$$
In $R(I, J; I_0, J_0)$, all row weights $\hat{a}_i$ and column weights $\hat{b}_j$ cancel identically (each $i \in I_0$ appears with exponent $1 + (d-1) = d$ in both numerator and denominator; each $i_t \in I'$ appears with exponent $1$ in both). Sorting each index set by increasing $\hat{q}$ or $\hat{k}$ leaves $|\det|$ unchanged. Applying Lemma 2.1 with $Q = K = 2\sqrt{B}$ ($QK = 4B$):
- **Vandermonde cancellation:**
  $$\frac{|\Delta(\hat{q}_I)| \cdot |\Delta(\hat{q}_{I_0})|^{d-1}}{\prod_{t=1}^d |\Delta(\hat{q}_{I_0 \cup \{i_t\}})|} = \frac{|\Delta(\hat{q}_{I_0})|^d \bigl(\prod_{t=1}^d \prod_{u \in I_0}|\hat{q}_{i_t} - \hat{q}_u|\bigr) |\Delta(\hat{q}_{I'})|}{|\Delta(\hat{q}_{I_0})|^d \prod_{t=1}^d \prod_{u \in I_0}|\hat{q}_{i_t} - \hat{q}_u|} = |\Delta(\hat{q}_{I'})|,$$
  and identically $|\Delta(\hat{k}_{J'})|$ for $\hat{k}$. Since $\hat{q}_i, \hat{k}_j \in [0, 2\sqrt{B}]$, $|\Delta(\hat{q}_{I'})\Delta(\hat{k}_{J'})| \le (4B)^{d(d-1)/2} \le (4\tilde{B})^{d(d-1)/2}$.
- **Superfactorial ratio:**
  $$\frac{G(h + 2)^d}{G(h + d + 1)\, G(h + 1)^{d-1}} = \frac{(h!)^d G(h + 1)}{G(h + d + 1)} = \prod_{s=0}^{d-1} \frac{h!}{(h + s)!} \le \prod_{s=0}^{d-1} \frac{1}{s!}.$$
- **Exponential factor:**
  In Lemma 2.1, the numerator integrals contribute at most $e^{4(h+d)B} \cdot e^{4(d-1)h B} = e^{4 d (h+1) B} \le e^{4 d (h+1) \tilde{B}}$, while the denominator integrals are each $\ge 1$.

Combining the three factors gives
$$R(I, J; I_0, J_0) \le e^{4 d (h+1)\tilde{B}} \cdot (4\tilde{B})^{d(d-1)/2} \cdot \prod_{s=0}^{d-1} \frac{1}{s!}.$$

**Step 3 (Elementary factorial estimate and final bound).**
For every $0 \le s \le d - 1$, $s!(d - 1 - s)! = (d-1)!/\binom{d-1}{s} \ge (d-1)!/2^{d-1}$. Multiplying over $s = 0, \dots, d - 1$ and using $(d - 1)! \ge ((d - 1)/e)^{d-1}$ yields
$$\left(\prod_{s=0}^{d-1} s!\right)^{1/d} \ge \left(\frac{(d - 1)!}{2^{d-1}}\right)^{1/2} \ge \left(\frac{d - 1}{2e}\right)^{(d-1)/2}.$$
Hence
$$R(I, J; I_0, J_0)^{1/d} \le e^{4(h+1)\tilde{B}} \left(\frac{8 e \tilde{B}}{d - 1}\right)^{(d-1)/2}.$$
By our choice of $d$, $d - 1 \ge 8 e^3 \tilde{B}$, so $8e\tilde{B}/(d-1) \le e^{-2}$, and $d - 1 \ge 4(h+1)\tilde{B} + (c+2)\ln N$, so
$$R(I, J; I_0, J_0)^{1/d} \le e^{4(h+1)\tilde{B} - (d-1)} \le e^{-(c+2)\ln N} = N^{-(c+2)}.$$
Finally, by Lemma 1.1(2) and (4), since $|S_{i_t, j_t}| \le (h + 1)\sigma_{h+1}(E) \le h + 1$, $h + 1 \le N$, and $d > 8 e^3 > 2e$:
$$\sigma_{h + d}(E) \le \frac{e N}{d} (h + 1) R^{1/d} \le N^2 \cdot N^{-(c+2)} = N^{-c}. \qquad \square$$

**Remark 3.2 (Sharper asymptotic for large $h$).**
Using $\frac{(h+s)!}{h!} \ge (h+1)^s$ in Step 2 improves the denominator root to $\max\bigl((h+1)^{(d-1)/2}, ((d-1)/(2e))^{(d-1)/2}\bigr)$, and Remark 2.2 replaces $4(h+1)\tilde{B}$ by $2(h+1)\tilde{B}$, yielding $d = O\bigl(\frac{(h+1)B}{\ln(2 + h/\tilde{B})} + B + c\ln N\bigr)$.

---

## 4. Schur-Multiplier Norm, Exact Hadamard Duality, and Signed Kernel Proofs

We now turn to the signed kernel $A_{ij} = a_i b_j (v_j - t_i)\exp(q_i k_j)$, which is the special case $s = 2$ of $A = F \circ \exp(q k^T)$ with $\operatorname{rank}(F) \le s$ (where $\circ$ denotes the Hadamard/entrywise product).

**Lemma 4.1 (Schur-Multiplier Norm and Truncation Bound for $\exp(\pm q k^T)$).**
Let $X \in \mathbb{R}^{m \times n}$ and $q \in \mathbb{R}^m$, $k \in \mathbb{R}^n$ with $\max_{i,j}|q_i k_j| \le B$. Let $\tilde{q}, \tilde{k}$ be the rescaled vectors with $|\tilde{q}_i|, |\tilde{k}_j| \le \sqrt{B}$ and $\tilde{q}_i \tilde{k}_j = q_i k_j$ (or $\tilde{q}=\tilde{k}=0$ if $q=0$ or $k=0$). Then for every integer $d \ge 0$,
$$\|X \circ \exp(\pm q k^T)\|_2 \le e^B \|X\|_2, \qquad \left\|X \circ \exp(\pm q k^T) - \sum_{j=0}^{d-1} \frac{(\pm 1)^j}{j!} D_{\tilde{q}}^j X D_{\tilde{k}}^j\right\|_2 \le \frac{B^d}{d!} e^B \|X\|_2.$$
In particular, the operator norm bound loses **no** $\sqrt{N}$ factor and holds for arbitrary rectangular dimensions $m, n$.

*Proof.*
Since $X \circ \exp(\pm q k^T) = \sum_{j=0}^\infty \frac{(\pm 1)^j}{j!} D_{\tilde{q}}^j X D_{\tilde{k}}^j$ with $\|D_{\tilde{q}}\|_2 \le \sqrt{B}$ and $\|D_{\tilde{k}}\|_2 \le \sqrt{B}$, the triangle inequality gives
$$\left\|\sum_{j=d}^\infty \frac{(\pm 1)^j}{j!} D_{\tilde{q}}^j X D_{\tilde{k}}^j\right\|_2 \le \sum_{j=d}^\infty \frac{B^j}{j!} \|X\|_2 \le \frac{B^d}{d!} \sum_{t=0}^\infty \frac{B^t}{t!} \|X\|_2 = \frac{B^d}{d!} e^B \|X\|_2,$$
using $(d + t)! \ge d! \, t!$. Setting $d = 0$ yields the first inequality. $\square$

### 4.1 Unconditional Signed Kernel at $h = 0$

**Theorem 4.2 (Signed / Rank-$s$ Kernel at $h = 0$, Arbitrary Reals).**
Let $A = F \circ \exp(q k^T) \in \mathbb{R}^{m \times n}$ ($m, n$ arbitrary) with $\operatorname{rank}(F) \le s$, $\max_{i,j}|q_i k_j| \le B$, $\tilde{B} = \max(B, 1)$, and $\sigma_1(A) = \|A\|_2 \le 1$. Then for $d := \lceil e^2 \tilde{B} + 2\tilde{B} + c\ln N \rceil$,
$$\sigma_{s d + 1}(A) \le N^{-c}.$$

*Proof.*
By Lemma 4.1, $\|F\|_2 = \|A \circ \exp(-q k^T)\|_2 \le e^B \|A\|_2 \le e^B$. Let $A_{\le d-1} := \sum_{j=0}^{d-1} \frac{1}{j!} D_{\tilde{q}}^j F D_{\tilde{k}}^j$. Then $\operatorname{rank}(A_{\le d-1}) \le s d$, and by Lemma 4.1,
$$\sigma_{s d + 1}(A) \le \|A - A_{\le d-1}\|_2 \le \frac{B^d}{d!} e^B \|F\|_2 \le \left(\frac{e \tilde{B}}{d}\right)^d e^{2\tilde{B}} \le e^{-d + 2\tilde{B}} \le N^{-c}. \qquad \square$$

*(Alternative $L_\infty$ proof for $s = 2$ at $h = 0$:* Even under the weaker entrywise hypothesis $\|A\|_\infty \le 1$, assuming $a_i, b_j > 0$ and picking $i_* = \arg\max_i a_i$, shifting $v_j, t_i$ by $t_{i_*}$ splits $A = E^{(1)} - E^{(2)}$ with $|E^{(1)}_{ij}| = \frac{a_i}{a_{i_*}} e^{(q_i - q_{i_*})k_j}|A_{i_* j}| \le e^{2B}$ and $|E^{(2)}_{ij}| \le e^{2B} + 1$, giving $\sigma_{2d+1}(A) \le N^{-c}$ for $d = O(\tilde{B} + c\ln N)$.)

### 4.2 Exact Hadamard Duality and Unconditional Signed Kernel at $h = 1$

**Theorem 4.3 (Exact Duality $\mathcal{P}(s, h) \iff \mathcal{P}(h, s)$ and Signed Kernel at $h = 1$).**
Let $A = F \circ \exp(q k^T) \in \mathbb{R}^{m \times n}$ ($m, n \le N$) with $\operatorname{rank}(F) \le s$, $\max_{i,j}|q_i k_j| \le B$, $\tilde{B} = \max(B, 1)$, and $\sigma_{h+1}(A) \le 1$. Write $A = U + R$ with $\operatorname{rank}(U) \le h$ and $\|R\|_2 \le 1$, and set $Q := U \circ \exp(-q k^T)$.
1. *(Duality)* $Q$ has the form $(\text{rank } \le h) \circ \exp(-q k^T)$ and satisfies $\sigma_{s+1}(Q) \le e^B$. Moreover, if $\sigma_{r_0 + 1}(Q) \le \frac{1}{2} e^{-B} N^{-c}$ for some $r_0$, then with $d_2 := \lceil e^2 \tilde{B} + 2\tilde{B} + c\ln N + 2 \rceil$,
   $$\sigma_{h + d_2(s + r_0) + 1}(A) \le N^{-c}.$$
2. *(Unconditional $h = 1$ for arbitrary rank-$s$ prefactor and arbitrary reals)* If $h = 1$, then $\sigma_{r}(A) \le N^{-c}$ for
   $$r = 2 + d_2 (2s + d_1 - 1) = O\bigl((s + 1)(\tilde{B} + c\ln N)^2\bigr),$$
   where $d_1 := 1 + \lceil (8 e^3 + 4(s + 1))\tilde{B} + 2\tilde{B} + (c + 3)\ln N \rceil$. For the signed kernel ($s = 2$), $r = O\bigl((\tilde{B} + c\ln N)^2\bigr)$.

*Proof.*
1. Multiplying $A = U + R$ entrywise by $\exp(-q k^T)$ yields $Q = F - R \circ \exp(-q k^T)$. Since $\operatorname{rank}(F) \le s$, Lemma 4.1 gives $\sigma_{s+1}(Q) \le \|R \circ \exp(-q k^T)\|_2 \le e^B$. Suppose $Q = Q_{\mathrm{low}} + Q_{\mathrm{err}}$ with $\operatorname{rank}(Q_{\mathrm{low}}) \le r_0$ and $\|Q_{\mathrm{err}}\|_2 \le \frac{1}{2} e^{-B} N^{-c}$. Set $W := F - Q_{\mathrm{low}}$. Then $\operatorname{rank}(W) \le s + r_0$ and $W = R \circ \exp(-q k^T) + Q_{\mathrm{err}}$, so $\|W\|_2 \le e^B + \frac{1}{2} e^{-B} N^{-c} \le e^B + 1$. Multiplying by $\exp(+q k^T)$ gives $R = W \circ \exp(q k^T) - Q_{\mathrm{err}} \circ \exp(q k^T)$. Approximating $W \circ \exp(q k^T)$ by $W_{\le d_2 - 1} := \sum_{j=0}^{d_2 - 1} \frac{1}{j!} D_{\tilde{q}}^j W D_{\tilde{k}}^j$ (rank $\le d_2(s + r_0)$) yields, by Lemma 4.1,
   $$\|A - (U + W_{\le d_2 - 1})\|_2 \le \frac{B^{d_2}}{d_2!} e^B (e^B + 1) + e^B \|Q_{\mathrm{err}}\|_2 \le 2 e^{2\tilde{B} - d_2} + \frac{1}{2} N^{-c} \le N^{-c},$$
   since $d_2 \ge e^2 \tilde{B}$ implies $B^{d_2}/d_2! \le e^{-d_2}$ and $d_2 - 2\tilde{B} \ge c\ln N + 2 > c\ln N + \ln 4$.
2. When $h = 1$, $\operatorname{rank}(U) \le 1$, so $Q = U \circ \exp(-q k^T)$ is a **pure exponential** matrix with $\sigma_{s+1}(e^{-B} Q) \le 1$. Applying Theorem 3.1 to $e^{-B} Q$ with $h_Q = s$ and target error $\frac{1}{2} e^{-2\tilde{B}} N^{-c} \ge e^{-2\tilde{B}} N^{-(c+1)}$ (for $N \ge 2$) yields $\sigma_{s + d_1}(e^{-B} Q) \le \frac{1}{2} e^{-2B} N^{-c}$, i.e. $\sigma_{s + d_1}(Q) \le \frac{1}{2} e^{-B} N^{-c}$. Setting $r_0 = s + d_1 - 1$ in Part 1 completes the proof. $\square$

### 4.3 All $h \ge 0$ Under Exponential Norm Bound $\|A\|_2 \le e^M$

**Theorem 4.4 (Signed / Rank-$s$ Kernel for All $h \ge 0$ with Exponentially Bounded Norm).**
Let $A = F \circ \exp(q k^T) \in \mathbb{R}^{m \times n}$ ($m, n$ arbitrary) with $\operatorname{rank}(F) \le s$, $\max_{i,j}|q_i k_j| \le B$, $\tilde{B} = \max(B, 1)$, $\sigma_{h+1}(A) \le 1$, and $\|A\|_2 \le e^M$ ($M \ge 0$). Let $d_1 \ge e^2 \tilde{B}$ be any integer satisfying $d_1 \ln\bigl(\frac{d_1}{e\tilde{B}}\bigr) \ge 2\tilde{B} + M + c\ln N + 1$ (e.g., $d_1 = \lceil e^2\tilde{B} + 2\tilde{B} + M + c\ln N + 1\rceil$, or asymptotically $d_1 = O\bigl(\tilde{B} + \frac{M + c\ln N}{\ln(2 + M/\tilde{B})}\bigr)$), and $d_2 := \lceil e^2\tilde{B} + 2\tilde{B} + c\ln N + 2\rceil$. Then
$$\sigma_{h + d_2(s + d_1 h) + 1}(A) \le N^{-c}.$$
More generally, if after deleting $r_0$ rows and $c_0$ columns the remaining submatrix $A'$ satisfies $\|A'\|_2 \le e^M$, then $\sigma_{r_0 + c_0 + h + d_2(s + d_1 h) + 1}(A) \le N^{-c}$.

*Proof.*
Let $A = U + R$ be the rank-$h$ SVD truncation, so $\operatorname{rank}(U) \le h$, $\|U\|_2 = \|A\|_2 \le e^M$, and $\|R\|_2 \le 1$. Set $Q_{\mathrm{low}} := \sum_{j=0}^{d_1 - 1} \frac{(-1)^j}{j!} D_{\tilde{q}}^j U D_{\tilde{k}}^j$ and $Q_{\mathrm{err}} := Q - Q_{\mathrm{low}}$. Then $\operatorname{rank}(Q_{\mathrm{low}}) \le d_1 h$, and by Lemma 4.1,
$$\|Q_{\mathrm{err}}\|_2 \le \frac{B^{d_1}}{d_1!} e^B \|U\|_2 \le \left(\frac{e \tilde{B}}{d_1}\right)^{d_1} e^{\tilde{B} + M} \le e^{-d_1 \ln(d_1/(e\tilde{B})) + \tilde{B} + M} \le e^{-\tilde{B} - c\ln N - 1} \le \frac{1}{2} e^{-B} N^{-c}.$$
Applying Theorem 4.3(1) with $r_0 = d_1 h$ yields $\sigma_{h + d_2(s + d_1 h) + 1}(A) \le N^{-c}$. The outlier extension follows because deleting $r_0$ rows and $c_0$ columns changes any singular value index by at most $r_0 + c_0$ and preserves the $F \circ \exp(q k^T)$ structure and $\sigma_{h+1}(A') \le \sigma_{h+1}(A) \le 1$. $\square$

*Relevance to [curvature.md](../curvature.md):* Whenever $\|A\|_2 \le \exp(\operatorname{poly}(h, \log N))$—which holds with exponential headroom for every polynomial-precision / polynomial-range attention matrix (where $\|A\|_2 \le N^{O(1)}$, i.e. $M = O(\log N)$)—Theorem 4.4 yields $\sigma_{O(h(\log N)^2)}(A) \le N^{-c}$ for all $h \ge 0$ and all rectangular submatrices.

### 4.4 Rational / Displacement Kernel Analog (Unconditional for All $s, h \ge 0$)

To isolate why $\exp(q_i k_j)$ is subtler than rational kernels at $h \ge 2$ when $\|A\|_2 \to \infty$, note that any rational approximation with exact finite-degree denominator satisfies the full theorem unconditionally:

**Theorem 4.5 (Displacement Kernel Analog).**
Suppose $A_{ij} = F_{ij} / Q(q_i k_j)$ with $\operatorname{rank}(F) \le s$, $|q_i k_j| \le B$, $Q(x) = \sum_{j=0}^D \alpha_j x^j$ satisfying $0 < \mu \le |Q(x)|$ on $[-B, B]$, and $1/Q(x)$ analytic in a Bernstein ellipse of parameter $\rho > 1$ around $[-B, B]$ (e.g. $Q(x) = 1 - x$ with $B \le 1/2$, or $Q(x) = \sum_{j=0}^D (-x)^j / j!$ for $D \ge 4e B$). If $\sigma_{h+1}(A) \le 1$, then for $d = O(\log_\rho(\|Q\|_\infty N^c / \mu))$,
$$\sigma_{h + d((D+1)h + s) + 1}(A) \le N^{-c}$$
with **no** bound on $F$ or $\|A\|_2$.

*Proof.*
Write $A = U + R$ ($\operatorname{rank}(U) \le h$, $\|R\|_2 \le 1$). Apply the exact operator $\mathcal{L}(X) := X \circ Q(q k^T) = \sum_{j=0}^D \alpha_j D_{\tilde{q}}^j X D_{\tilde{k}}^j$. Since $\mathcal{L}(A) = F$, the matrix $W := F - \mathcal{L}(U) = \mathcal{L}(R)$ satisfies $\operatorname{rank}(W) \le s + (D + 1)h$ and $\|W\|_2 \le \bigl(\sum_{j=0}^D |\alpha_j| B^j\bigr)\|R\|_2$. Inverting gives $R = W \circ (1/Q(q k^T))$; expanding $1/Q$ in a degree-$(d-1)$ Chebyshev polynomial on $[-B, B]$ (whose Schur-multiplier error decays as $O(\rho^{-d})$) gives a rank-$d((D+1)h+s)$ approximation to $R$ with error $\le N^{-c}$. $\square$

---

## 5. Signed Kernel at General $h \ge 2$: Rebuttal of Naive Shift Reduction, Exact-Rank Rigidity, and Separation-Based Theorem

A natural strategy for the signed kernel $A_{ij} = a_i b_j (v_j - t_i)\exp(q_i k_j)$ is to shift both $v_j$ and $t_i$ by a constant $c_0 \in \mathbb{R}$, decomposing $A = E^{(1)}(c_0) - E^{(2)}(c_0)$ into two pure exponentials:
$$E^{(1)}(c_0)_{ij} := a_i b_j (v_j - c_0)\exp(q_i k_j), \qquad E^{(2)}(c_0)_{ij} := a_i b_j (t_i - c_0)\exp(q_i k_j).$$
If there exists $c_0 \in \mathbb{R}$ and $h' = \operatorname{poly}(h, \log N)$ with $\sigma_{h'+1}(E^{(1)}(c_0)) \le \exp(\operatorname{poly}(h, \log N))$, then Weyl's inequality gives $\sigma_{h'+h+1}(E^{(2)}(c_0)) \le \sigma_{h'+1}(E^{(1)}(c_0)) + 1$, and Theorem 3.1 applied to both pure exponentials immediately yields $\sigma_{\operatorname{poly}(h, \log N)}(A) \le N^{-c}$.

We first show that the naive shift reduction with $h' = h$ is **false** at every $h \ge 1$ (even when $v_j - t_i > 0$ everywhere), then prove that exact-rank rigidity holds with $h' \le \max(3h, \binom{h+2}{2})$, and finally prove a quantitative theorem for all $h \ge 0$ with completely unbounded $v_j, t_i$ under $\delta$-separation of distinct $q, k$.

### 5.1 Rebuttal of the Naive $h' = h$ Shift Reduction

**Proposition 5.1 (Counterexample to $h' = h$ Shift Reduction for Every $h \ge 1$).**
For every $h \ge 1$, every $m \ge h + 1$, every $n \ge h + 2$, and every $M > 0$, there exists a signed exponential matrix $A_{ij} = a_i b_j (v_j - t_i)\exp(q_i k_j) \in \mathbb{R}^{m \times n}$ with $0 \le q_i k_j \le 1$ and $v_j - t_i > 0$ for all $i, j$ such that:
1. $\operatorname{rank}(A) = h$, so $\sigma_{h+1}(A) = 0$;
2. $\inf_{c_0 \in \mathbb{R}} \sigma_{h+1}\bigl(E^{(1)}(c_0)\bigr) = \Omega_h(M) \to \infty$ as $M \to \infty$;
3. $\sigma_{h+2}\bigl(E^{(1)}(c_0)\bigr) = 0$ for every $c_0 \in \mathbb{R}$.

*Proof.*
Choose $h + 1$ distinct values $0 = q_0 < q_1 < \dots < q_h \le 1$, and repeat them arbitrarily to fill $m$ rows (with each $q_s$ appearing at least once). Choose $h + 2$ distinct values $0 < k_1 < k_2 < \dots < k_{h+2} \le 1$ (and repeat or add more distinct values in $(0, 1]$ to fill $n$ columns). Set $a_i = M$, $b_j = 1$.

Set $t_0 = 0$ and $t_1 = \dots = t_h = 1$, and choose weights $w_0 = -1$, $w_h = 1$, and $w_1 = \dots = w_{h-1} = \varepsilon > 0$ so that
$$P(k) := \sum_{s=0}^h w_s e^{q_s k} = (e^{q_h k} - 1) + \varepsilon \sum_{s=1}^{h-1} e^{q_s k} > 0 \qquad \forall k \in (0, 1],$$
while
$$Q(k) := \sum_{s=0}^h w_s t_s e^{q_s k} = e^{q_h k} + \varepsilon \sum_{s=1}^{h-1} e^{q_s k} = P(k) + 1.$$
Define $v_j := Q(k_j) / P(k_j) = 1 + 1 / P(k_j)$. Since $P(k)$ is strictly increasing and positive on $(0, 1]$, all $v_j$ for distinct $k_j$ are strictly distinct and satisfy $v_j > 1 \ge t_i$ for every $i, j$.

1. On the $h + 1$ distinct row types $s = 0, \dots, h$, we have $\sum_{s=0}^h w_s (v_j - t_s) e^{q_s k_j} = v_j P(k_j) - Q(k_j) = 0$ for every $j$. Hence $\operatorname{rank}(A) \le h$. Moreover, row type $s = 0$ has entries $M v_j = M(1 + 1/P(k_j))$ and row types $s = 1, \dots, h-1$ have entries $M (v_j - 1) e^{q_s k_j} = M e^{q_s k_j}/P(k_j)$; multiplying columns by $P(k_j) > 0$ turns these $h$ rows into $P(k_j) + 1, e^{q_1 k_j}, \dots, e^{q_{h-1} k_j}$, which are linearly independent for $n \ge h$ since $P(k_j) + 1 = e^{q_h k_j} + \varepsilon\sum_{s=1}^{h-1} e^{q_s k_j}$ and $\{e^{q_1 k}, \dots, e^{q_h k}\}$ is a Chebyshev system by Lemma 2.1. Thus $\operatorname{rank}(A) = h$ and $\sigma_{h+1}(A) = 0$.
2. Fix any $c_0 \in \mathbb{R}$. Since the $h + 2$ values $v_1, \dots, v_{h+2}$ are strictly distinct, at least $h + 1$ of them satisfy $|v_j - c_0| \ge \frac{1}{2}\min_{a \ne b}|v_a - v_b| =: \eta > 0$. Restricting $E^{(1)}(c_0)$ to one row of each of the $h + 1$ distinct $q_s$ and those $h + 1$ columns gives a $(h+1)\times(h+1)$ submatrix $M \cdot K_{h+1} \operatorname{diag}(v_j - c_0)$, whose smallest singular value is at least $M \eta \cdot \sigma_{h+1}(K_{h+1}) > 0$ (strictly positive by Lemma 2.1). By interlacing, $\sigma_{h+1}(E^{(1)}(c_0)) \ge M \eta \min_{|J|=h+1} \sigma_{h+1}(K_{[0..h], J}) = \Omega_h(M)$.
3. Since $q_i$ takes only $h + 1$ distinct values, $\operatorname{rank}(E^{(1)}(c_0)) \le h + 1$, so $\sigma_{h+2}(E^{(1)}(c_0)) = 0$. $\square$

### 5.2 Exact-Rank Rigidity ($\sigma_{h+1}(A) = 0$) for All $h \ge 0$

**Theorem 5.2 (Exact-Rank Rigidity).**
Let $A_{ij} = a_i b_j (v_j - t_i)\exp(q_i k_j) \in \mathbb{R}^{m \times n}$ with $a_i, b_j \ne 0$. If $\operatorname{rank}(A) \le h$, then there exists $c_0 \in \mathbb{R}$ such that
$$\operatorname{rank}\bigl(E^{(1)}(c_0)\bigr) \le \max\!\left(2h,\; h^2 + 2\right), \qquad \operatorname{rank}\bigl(E^{(2)}(c_0)\bigr) \le \max\!\left(h,\; h^2 + 2\right).$$

*Proof.*
Let $K$ be the number of distinct values of $k_j$. If $K < \binom{h+2}{2}$, then for every $c_0 \in \mathbb{R}$, both $E^{(1)}(c_0)$ and $E^{(2)}(c_0)$ have rank at most $K \le \binom{h+2}{2} - 1 \le h^2 + 2$.

Now assume $K \ge \binom{h+2}{2}$. Let $I_0 \subseteq [m]$ be a row basis of $A$ ($|I_0| = \operatorname{rank}(A) \le h$). For every $u \notin I_0$, write $A_{u, :} = \sum_{\alpha \in I_0} \gamma_{u, \alpha} A_{\alpha, :}$, so
$$b_j v_j P_u(k_j) - b_j Q_u(k_j) = 0 \qquad \forall j,$$
where $P_u(k) := a_u e^{q_u k} - \sum_{\alpha \in I_0} \gamma_{u, \alpha} a_\alpha e^{q_\alpha k}$ and $Q_u(k) := a_u t_u e^{q_u k} - \sum_{\alpha \in I_0} \gamma_{u, \alpha} a_\alpha t_\alpha e^{q_\alpha k}$. For any $u, v \notin I_0$, eliminating $b_j v_j$ (and dividing by $b_j \ne 0$) gives
$$P_u(k_j) Q_v(k_j) - P_v(k_j) Q_u(k_j) = 0 \qquad \forall j = 1, \dots, n.$$
The left-hand side is an exponential sum with at most $1 + 2h + \binom{h}{2} = \binom{h+2}{2}$ exponents: $q_u + q_v$ (with coefficient $a_u a_v (t_v - t_u)$), $q_u + q_\alpha$, $q_v + q_\alpha$, and $q_\alpha + q_\beta$ ($\alpha < \beta \in I_0$, since $\alpha = \beta$ contributes $t_\alpha - t_\alpha = 0$). Since it vanishes at $K \ge \binom{h+2}{2}$ distinct points $k_j$, strict total positivity of $\exp(\lambda k)$ (Lemma 2.1) forces the combined coefficient of **every** distinct exponent to vanish.

Let $q(I_0) := \{q_\alpha : \alpha \in I_0\}$ ($|q(I_0)| \le h$), let $\Sigma_2(I_0) := \{q_\alpha + q_\beta : \alpha < \beta \in I_0\}$ ($|\Sigma_2(I_0)| \le \binom{h}{2}$), and let $S := \{q_i : i \in [m]\} \setminus q(I_0)$.
- **Case 1:** $|S| \le h^2 - h + 2$. Then $q_i$ takes at most $h + |S| \le h^2 + 2$ distinct values across $[m]$, so $\operatorname{rank}(E^{(1)}(c_0)), \operatorname{rank}(E^{(2)}(c_0)) \le h^2 + 2$ for every $c_0 \in \mathbb{R}$.
- **Case 2:** $|S| \ge h^2 - h + 3 = 2\binom{h}{2} + 3$. Whenever two rows $u, v$ satisfy $q_u, q_v \in S$ and $q_u + q_v \notin \Sigma_2(I_0)$ (which automatically forces $u, v \notin I_0$), the exponent $q_u + q_v$ is distinct from all $q_u + q_\alpha$, $q_v + q_\alpha$, and $q_\alpha + q_\beta$ ($\alpha < \beta \in I_0$), so its coefficient $a_u a_v(t_v - t_u)$ vanishes, giving $t_v = t_u$. For any two rows $u, v$ with $q_u, q_v \in S$, the set of $z \in S \setminus \{q_u, q_v\}$ with $q_u + z \in \Sigma_2(I_0)$ has size at most $\binom{h}{2}$, and likewise for $q_v + z \in \Sigma_2(I_0)$. Since $|S \setminus \{q_u, q_v\}| \ge 2\binom{h}{2} + 1$, there exists a row $w$ with $q_w \in S \setminus \{q_u, q_v\}$ such that both $q_u + q_w \notin \Sigma_2(I_0)$ and $q_v + q_w \notin \Sigma_2(I_0)$, forcing $t_u = t_w = t_v$. Hence **every** row $i \in [m]$ with $q_i \in S$ shares a single common value $t_i = c_0$. Therefore $E^{(2)}(c_0)$ is supported solely on rows with $q_i \in q(I_0)$ (at most $h$ distinct $q$-values), giving $\operatorname{rank}(E^{(2)}(c_0)) \le h$ and $\operatorname{rank}(E^{(1)}(c_0)) = \operatorname{rank}(A + E^{(2)}(c_0)) \le 2h$. $\square$

### 5.3 Quantitative Theorem for Unbounded $v_j, t_i$ Under Separation of Distinct $q, k$

Quantizing the elimination identity of Theorem 5.2 via Lemma 1.1 and Lemma 2.1 removes **all** bounds on $v_j, t_i$ for every $h \ge 0$, provided distinct $q$-values and distinct $k$-values are $\delta$-separated and $a, b$ have bounded dynamic range.

**Lemma 5.3a (Exponential Sum Coefficient Isolation).**
Let $\lambda_1, \dots, \lambda_{L'} \in [-2\sqrt{B}, 2\sqrt{B}]$ and $k_1, \dots, k_{L'} \in [-\sqrt{B}, \sqrt{B}]$ ($L' \ge 1$) satisfy:
- $|\lambda_1 - \lambda_\ell| \ge \delta$ for all $2 \le \ell \le L'$ (and $\lambda_1, \dots, \lambda_{L'}$ distinct),
- $|k_a - k_b| \ge \delta$ for all $1 \le a < b \le L'$.

If $f(k) = \sum_{\ell=1}^{L'} c_\ell \exp(\lambda_\ell k)$ satisfies $|f(k_a)| \le Y$ for all $a = 1, \dots, L'$, then
$$|c_1| \le Y \cdot (L')! \, e^{(8 L' - 2) B} \, \delta^{-2(L' - 1)}.$$

*Proof.*
Let $E_{a, b} := \exp(\lambda_b k_a)$ ($1 \le a, b \le L'$) and $y_a := f(k_a)$, so $E c = y$. By Cramer's rule,
$$|c_1| = \left|\sum_{a=1}^{L'} (-1)^{a+1} y_a \frac{\det(E_{-a, -1})}{\det(E)}\right| \le Y \sum_{a=1}^{L'} \frac{|\det(E_{-a, -1})|}{|\det(E)|}.$$
Shift $\hat{\lambda}_b := \lambda_b + 2\sqrt{B} \in [0, 4\sqrt{B}]$ and $\hat{k}_a := k_a + \sqrt{B} \in [0, 2\sqrt{B}]$, so $\hat{\lambda}_b \hat{k}_a \in [0, 8B]$ and $\exp(\lambda_b k_a) = e^{-\sqrt{B}\lambda_b} e^{-2\sqrt{B} k_a} e^{-2B} \exp(\hat{\lambda}_b \hat{k}_a)$. Letting $\hat{E}_{a, b} := \exp(\hat{\lambda}_b \hat{k}_a)$, the shift factors cancel on all indices except $(a, 1)$:
$$\frac{|\det(E_{-a, -1})|}{|\det(E)|} = e^{\sqrt{B}\lambda_1 + 2\sqrt{B} k_a + 2B} \frac{|\det(\hat{E}_{-a, -1})|}{|\det(\hat{E})|} \le e^{6B} \frac{|\det(\hat{E}_{-a, -1})|}{|\det(\hat{E})|}.$$
By Lemma 2.1 with $Q = 4\sqrt{B}$, $K = 2\sqrt{B}$ ($QK = 8B$),
$$\frac{|\det(\hat{E}_{-a, -1})|}{|\det(\hat{E})|} \le \frac{e^{8(L'-1)B}}{1} \cdot \frac{G(L' + 1)}{G(L')} \cdot \frac{|\Delta(\hat{\lambda}_{-1})|}{|\Delta(\hat{\lambda})|} \cdot \frac{|\Delta(\hat{k}_{-a})|}{|\Delta(\hat{k})|} = e^{8(L'-1)B} (L'-1)! \prod_{\ell=2}^{L'} \frac{1}{|\lambda_1 - \lambda_\ell|} \prod_{b \ne a} \frac{1}{|k_a - k_b|}.$$
Using $|\lambda_1 - \lambda_\ell| \ge \delta$ and $|k_a - k_b| \ge \delta$, each ratio is at most $(L'-1)! \, e^{(8L'-2)B} \delta^{-2(L'-1)}$. Summing over $a = 1, \dots, L'$ gives the claimed bound. $\square$

**Theorem 5.3 (Signed Kernel with Unbounded $v_j, t_i$, $\delta$-Separated Distinct $q, k$, and Dynamic Range $\kappa_a, \kappa_b$).**
Let $A_{ij} = a_i b_j (v_j - t_i)\exp(q_i k_j) \in \mathbb{R}^{m \times n}$ ($m, n \le N$) with $\max_{i,j}|q_i k_j| \le B$, $\tilde{B} = \max(B, 1)$, and $\sigma_{h+1}(A) \le 1$. After dropping zero rows/columns ($a_i=0$ or $b_j=0$) and rescaling $q, k$ into $[-\sqrt{B}, \sqrt{B}]$, suppose:
- any two distinct values among $\{q_i\}$ (and among $\{k_j\}$) differ by at least $\delta \in (0, 1]$, and
- $\frac{\max |a_i|}{\min |a_i|} \le \kappa_a$ and $\frac{\max |b_j|}{\min |b_j|} \le \kappa_b$.

Then with **no** bound whatsoever on $v_j, t_i$, we have $\sigma_r(A) \le N^{-c}$ for
$$r = O\!\left(h^2\Bigl(\tilde{B} + \ln(h + 2) + \ln\frac{1}{\delta}\Bigr) + \ln(\kappa_a \kappa_b) + c\ln N\right).$$
In particular, if $\delta \ge \exp(-\operatorname{poly}(h, \log N))$ and $\kappa_a \kappa_b \le \exp(\operatorname{poly}(h, \log N))$, then $r = \operatorname{poly}(h, \log N)$ with exponent $-c$ independent of $h$.

*Proof.*
Flip row/column signs so $a_i, b_j > 0$. Let $D_1 := \operatorname{diag}(a_{\min}/a_i)$ and $D_2 := \operatorname{diag}(b_{\min}/b_j)$, so $\|D_1\|_2 \le 1$, $\|D_2\|_2 \le 1$, $\|D_1^{-1}\|_2 \le \kappa_a$, $\|D_2^{-1}\|_2 \le \kappa_b$. Set $\tilde{A} := D_1 A D_2$, whose entries are $\tilde{A}_{ij} = (\tilde{v}_j - \tilde{t}_i)\exp(q_i k_j)$ with $\tilde{v}_j = a_{\min} b_{\min} v_j$, $\tilde{t}_i = a_{\min} b_{\min} t_i$, and $\sigma_{h+1}(\tilde{A}) \le \sigma_{h+1}(A) \le 1$. Set $\varepsilon := (\kappa_a \kappa_b)^{-1} N^{-c}$; it suffices to show $\sigma_r(\tilde{A}) \le \varepsilon$, since $\sigma_r(A) \le \|D_1^{-1}\|_2 \|D_2^{-1}\|_2 \sigma_r(\tilde{A}) \le N^{-c}$.

Drop the tildes and write $A_{ij} = (v_j - t_i)\exp(q_i k_j)$ with $\sigma_{h+1}(A) \le 1$. Let $L := \binom{h+2}{2}$. If $k_j$ takes fewer than $L$ distinct values, then $\operatorname{rank}(A) \le 2(L - 1) = (h+2)(h+1) - 2$, so $\sigma_{2L}(A) = 0$. Otherwise, select $L$ columns with distinct $k$-values $k_{j_1} < \dots < k_{j_L}$, which are $\delta$-separated.

If $\operatorname{rank}(A) \le h$, done. Otherwise let $(I_0, J_0)$ be a max-vol $h \times h$ submatrix of $A$, with Schur complement $S_{u, j} = A_{u, j} - \sum_{\alpha \in I_0} \gamma_{u, \alpha} A_{\alpha, j}$, where $|\gamma_{u, \alpha}| \le 1$ and $|S_{u, j}| \le h + 1$ by Lemma 1.1. Let $R_{\mathrm{bad}} := \{i \in [m] : \exists \alpha \in I_0,\, q_i = q_\alpha\}$. If $R_{\mathrm{good}} := [m]\setminus R_{\mathrm{bad}}$ is empty, then $\operatorname{rank}(A) \le 2h$, done. Otherwise fix any pivot $u \in R_{\mathrm{good}}$ and define
$$R_{\mathrm{coll}} := \bigl\{v \in R_{\mathrm{good}} : q_v = q_u \text{ or } \exists \alpha < \beta \in I_0 \text{ with } |(q_u + q_v) - (q_\alpha + q_\beta)| < \delta\bigr\}.$$
For each of the $\binom{h}{2}$ pairs $\alpha < \beta$ in $I_0$, the open interval $(q_\alpha + q_\beta - q_u - \delta,\, q_\alpha + q_\beta - q_u + \delta)$ has length $2\delta$ and hence contains at most $2$ distinct $\delta$-separated values of $q$. Thus $R_{\mathrm{excl}} := R_{\mathrm{bad}} \cup R_{\mathrm{coll}}$ contains at most $h + 1 + 2\binom{h}{2} = h^2 + 1$ distinct values of $q$. Since rows sharing a common value of $q$ span a subspace of dimension at most $2$ (spanned by $v_j e^{q k_j}$ and $e^{q k_j}$), we have $\operatorname{rank}(A_{R_{\mathrm{excl}}, :}) \le 2(h^2 + 1)$.

Now consider any row $v \in R_{\mathrm{keep}} := [m]\setminus R_{\mathrm{excl}}$. Writing
$$S_{u, j} = v_j P_u(k_j) - Q_u(k_j), \qquad S_{v, j} = v_j P_v(k_j) - Q_v(k_j),$$
with $P_u(k) := e^{q_u k} - \sum_{\alpha \in I_0} \gamma_{u, \alpha} e^{q_\alpha k}$ and $Q_u(k) := t_u e^{q_u k} - \sum_{\alpha \in I_0} \gamma_{u, \alpha} t_\alpha e^{q_\alpha k}$, eliminating $v_j$ yields
$$f(k_j) := P_u(k_j) Q_v(k_j) - P_v(k_j) Q_u(k_j) = P_v(k_j) S_{u, j} - P_u(k_j) S_{v, j}.$$
Since $|\gamma_{u, \alpha}|, |\gamma_{v, \alpha}| \le 1$, we have $|P_u(k_j)|, |P_v(k_j)| \le (h + 1)e^B$, so $|f(k_j)| \le 2(h + 1)^2 e^B$ for all $j$. Expanding $f(k)$, the exponents are $q_u + q_v$ (with coefficient $t_v - t_u$), $q_u + q_\alpha$, $q_v + q_\alpha$, and $q_\alpha + q_\beta$ ($\alpha < \beta \in I_0$, since $\alpha = \beta$ gives $t_\alpha - t_\alpha = 0$), totaling at most $1 + 2h + \binom{h}{2} = L$ exponents. By construction of $R_{\mathrm{keep}}$, $q_u + q_v$ lies at distance $\ge \delta$ from every other exponent. Merging any duplicate exponents among the remaining terms produces $L' \le L$ distinct exponents with $\lambda_1 = q_u + q_v$ and $c_1 = t_v - t_u$. Applying Lemma 5.3a on the first $L'$ points $k_{j_1}, \dots, k_{j_{L'}}$ yields
$$|t_v - t_u| \le 2(h + 1)^2 e^B \cdot L! \, e^{(8L - 2)B} \delta^{-2(L-1)} \le 2(h + 1)^2 L! \, e^{8 L B} \delta^{-2(L-1)} =: T.$$

Finally, on $A_{\mathrm{keep}} := A_{R_{\mathrm{keep}}, :}$, shift by $c_0 = t_u$: $A_{\mathrm{keep}} = E^{(1)} - E^{(2)}$, where $E^{(2)}_{ij} = (t_i - t_u) e^{q_i k_j}$ has rank-1 prefactor $F^{(2)}_{ij} = t_i - t_u$ with $\|F^{(2)}\|_2 \le N T$ and $\|E^{(2)}\|_2 \le N e^B T$, and $E^{(1)} = A_{\mathrm{keep}} + E^{(2)}$ is a pure exponential matrix with $\sigma_{h+1}(E^{(1)}) \le 1 + N e^B T$.
- Applying Lemma 4.1 to $E^{(2)} = F^{(2)} \circ \exp(q k^T)$ with $d_2 = O(\tilde{B} + \ln(N T/\varepsilon))$ gives $\sigma_{d_2 + 1}(E^{(2)}) \le \varepsilon/2$.
- Applying Theorem 3.1 to $(1 + N e^B T)^{-1} E^{(1)}$ with target error $\frac{\varepsilon}{2(1 + N e^B T)}$ gives $\sigma_{h + d_1}(E^{(1)}) \le \varepsilon/2$ with $d_1 = O\bigl((h + 1)\tilde{B} + \ln((1 + N e^B T)/\varepsilon)\bigr)$.

Since $\ln T = O\bigl(L(\tilde{B} + \ln L + \ln(1/\delta))\bigr) = O\bigl(h^2(\tilde{B} + \ln(h + 2) + \ln(1/\delta))\bigr)$ and $\ln(1/\varepsilon) = \ln(\kappa_a\kappa_b) + c\ln N$, Weyl's inequality and adding back $\operatorname{rank}(A_{R_{\mathrm{excl}}, :}) \le 2(h^2 + 1)$ yield $\sigma_r(A) \le \varepsilon$ with
$$r \le 2(h^2 + 1) + h + d_1 + d_2 = O\!\left(h^2\Bigl(\tilde{B} + \ln(h + 2) + \ln\frac{1}{\delta}\Bigr) + \ln(\kappa_a \kappa_b) + c\ln N\right). \qquad \square$$

### 5.4 Status of the Unconditional Signed Question at $h \ge 2$

**Remark 5.4 (Exact Remaining Open Gap).**
Combining Theorems 4.2, 4.3, 4.4, and 5.3, the **only** regime where $\sigma_{\operatorname{poly}(h, \log N)}(A) \le N^{-10}$ for $A_{ij} = a_i b_j (v_j - t_i)\exp(q_i k_j)$ remains open is when **all** of the following hold simultaneously:
1. $h \ge 2$ (the smallest open case is the self-dual problem $\mathcal{P}(2, 2)$: $\operatorname{rank}(F) = 2$, $\operatorname{rank}(U) = 2$, $\|F \circ \exp(q k^T) - U\|_2 \le 1$);
2. $\|A\|_2 \gg \exp(\operatorname{poly}(h, \log N))$ even after removing any $\operatorname{poly}(h, \log N)$ outlier rows and columns (otherwise Theorem 4.4 settles it);
3. For every $c_0 \in \mathbb{R}$, $\sigma_{\operatorname{poly}(h, \log N)}(E^{(1)}(c_0)) \gg \exp(\operatorname{poly}(h, \log N))$ (otherwise Theorem 3.1 settles it);
4. Either distinct $q_i$ or $k_j$ have separation $\delta \ll \exp(-\operatorname{poly}(h, \log N))$ without collapsing into $\operatorname{poly}(h)$ clusters, or $a_i, b_j$ have dynamic range $\gg \exp(\operatorname{poly}(h, \log N))$ (otherwise Theorem 5.3 settles it).

Both our exact-rank rigidity analysis (Theorem 5.2), multiscale perturbative checks, and adversarial numerical searches (in `tests.py`) show rapid superexponential decay in every tested instance, suggesting $\mathcal{P}(2, h)$ is likely true unconditionally, while the restricted theorems already proved (especially Theorem 4.4) completely cover all polynomial- and $\exp(\operatorname{poly}(h, \log N))$-bounded regimes relevant to [curvature.md](../curvature.md) and deep Match3.
