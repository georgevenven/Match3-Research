# Quadratic-in-Entropy Branch-Run Bounds for Rational Scalar Attention of Unbounded Spread

This report gives a self-contained proof that for bidirectional, position-free scalar-score attention with **rational operands of polynomial height** and **unbounded exponential spread**, the new table entropy per read is at most \((s+1)^2 \operatorname{polylog} N\) on \(n = \lfloor N/8 \rfloor\) input bits with independent uniform ordinary multiplicities \(m_i \in \{1,2\}\) plus one filler symbol \(F\).

At fixed depth \(D \ge 1\), this yields the Match3 mod \(N^4\) lower bound
\[
  r \;\ge\; \widetilde\Omega_{a,D}\!\left(N^{\,1/(2^D - 1)}\right),
\]
quadratically improving the exponent \(1/(2(2^D - 1))\) of [scalar_depth.md](../scalar_depth.md) while removing the few-shared-cuts restriction \(K\) of [oscillation.md](../oscillation.md).

The key obstacle in the naive sequential Wronskian–Rolle elimination of \(\{e^{k_l q}, \varphi(q) e^{k_l q}\}\) is an \(O(h^3 d^2)\) zero loss from summing Wronskian degrees \(\sum_{r=1}^h O(r^2 d^2)\). We **remove this \(O(h^3)\) loss** by replacing sequential Rolle elimination with a **Blaschke-decay + top-span dichotomy + single-Wronskian-resultant-Chebyshev** argument on the right-half-plane holomorphic proxy \(G_\gamma(q) = Z_0(q)^{d_\theta} P_\gamma(q, T_0(q)/Z_0(q))\), achieving \(z = O_a(h^2 \log^8 N)\) zeros with failure probability at most \(d(h+1) 2^{-(h-1)}\).

All lemmas and adversarial edge cases are checked by [adversarial_tests.py](adversarial_tests.py).

---

## Main Theorem

Fix a constant \(a \ge 1\) and set \(H = N^a\). Consider the position-free scalar-score network of [scalar_depth.md](../scalar_depth.md) and [oscillation.md](../oscillation.md) on \(N\) input rows, with arbitrary local retention, arbitrary input-independent network coins, and \(r \ge 1\) scalar reads per layer. Each scalar read compares
\[
  f(q) \;=\; \frac{T(q)}{Z(q)} \;=\; \frac{\sum_j m_j w_j v_j e^{q k_j}}{\sum_j m_j w_j e^{q k_j}}
\]
against a receiver-dependent list of cuts \(\theta\), where on every valid input and tape all queries \(q\), keys \(k_j\), values \(v_j\), weights \(w_j > 0\), and cuts \(\theta\) are **rational numbers of height at most \(H = N^a\)** (meaning \(p/r\) with \(p, r \in \mathbb{Z}\), \(|p| \le H\), \(1 \le r \le H\)). No bound is placed on the exponential spread \(e^{q k_j}\).

Use the \(n = \lfloor N/8 \rfloor\)-bit Match3 mod \(N^4\) encoding of [oscillation.md](../oscillation.md) (with \(3n\) ordinary symbols having independent uniform counts \(m_i \in \{1,2\}\), and one filler symbol \(F\) of count \(m_F = N - \sum_{\text{ord}} m_i \ge N/4\)).

**Theorem 1 (Quadratic-in-entropy table update).** *Fix \(X \in \{0,1\}^n\), a network tape, and a family of at most \(2^s\) candidate prior tables (each assigning states to all \(4n+1\) candidate symbols). Assuming \(r \le N\) and \(s \le c_0 n\), with probability at least \(1 - N^{-3}\) over the independent counts \(m_i \in \{1,2\}\) there exists a decoder-only description of the new states at all actual symbols of length*
\[
  s_{\mathrm{new}} \;\le\; C_a \, r \, (s + 1)^2 \log_2^{17}(2N) \qquad \text{(i.e., } \le (s+1)^2 \operatorname{polylog} N \text{ bits per read)}.
\]

**Corollary 2 (Depth-\(D\) Match3 lower bound).** *Iterating \(s_{d+1} = \lceil C_a r (s_d + 1)^2 \ell^{17} \rceil\) from \(s_0 = 0\) with \(\ell = \log_2(2N)\) gives \(s_D \le (4 C_a r \ell^{17})^{2^D - 1}\). Comparing against \(s_D = \Omega(n) = \Omega(N)\) via the Hamming-ball argument of [oscillation.md](../oscillation.md) forces*
\[
  r \;\ge\; \widetilde\Omega_{a,D}\!\left(N^{\,1/(2^D - 1)}\right)
\]
*for worst-input marginal success \(2/3\). With an unrestricted last layer of one-target cost \(C\) under joint success \(2/3\) (as in Section 5 of [scalar_depth.md](../scalar_depth.md), now with \(n = \lfloor N/10 \rfloor\)), \((s_{D-1} + 1) C = \Omega(N)\).*

---

## 1. Right-Half-Plane Anchoring, Bulk Signs, and Pila's Determinant

Fix \(X\), the tape, one scalar read, and one candidate prior table \(T\). Handle \(q = 0\) separately (uniform mean: linear forms in \(2\) real sums, \(O(\log N)\) bits). Handle \(q < 0\) by negating \(q \mapsto -q\) and \(k_j \mapsto -k_j\). Thus assume \(q > 0\).

Since nonzero rationals of height \(\le H = N^a\) lie in \([H^{-1}, H]\), cover \([H^{-1}, H]\) by \(L = \lceil 2a \log_2 N \rceil + 2\) dyadic intervals \([Q, 2Q)\) with \(Q = 2^e\), and subdivide each \([Q, 2Q]\) into four quarter-intervals
\[
  I \;=\; \left[Q\left(1 + \frac{\iota}{4}\right),\; Q\left(1 + \frac{\iota+1}{4}\right)\right], \qquad \iota \in \{0,1,2,3\}.
\]
Writing \(q = Q \zeta\), the interval \(I\) has center \(\zeta_0 = 1 + (2\iota+1)/8 \ge 9/8\) and half-width \(r = 1/8\). The closed disk \(|\zeta - \zeta_0| \le R := 1\) satisfies \(\operatorname{Re}(\zeta) \ge 1/8 > 0\), so \(q = Q\zeta\) stays strictly inside the right half-plane \(\operatorname{Re}(q) \ge Q/8 > 0\), with aspect ratio \(\rho := r/R = 1/8\).

Let \(k_{\max} = x_1 > x_2 > \dots > x_u\) be the distinct actual sender keys, and set \(\lambda_l := x_1 - x_l \ge 0\). Define
\[
  T_0(q) \;=\; \sum_{l=1}^u B_l e^{-\lambda_l q}, \qquad Z_0(q) \;=\; \sum_{l=1}^u C_l e^{-\lambda_l q},
\]
where \(B_l = \sum_{j:\, k_j = x_l} m_j w_j v_j\) and \(C_l = \sum_{j:\, k_j = x_l} m_j w_j\). Then \(f(q) = T_0(q)/Z_0(q)\). For every complex \(q\) with \(\operatorname{Re}(q) > 0\), \(|e^{-\lambda_l q}| = e^{-\lambda_l \operatorname{Re}(q)} \le 1\), so **uniformly on the entire right half-plane (independent of exponential spread)**:
\[
  |T_0(q)| \;\le\; \sum_j m_j w_j |v_j| \;\le\; N H^2, \qquad |Z_0(q)| \;\le\; \sum_j m_j w_j \;\le\; N H. \tag{1.1}
\]
On the real half-line \(q > 0\), every term in \(Z_0(q)\) is positive and \(x_1\) is occupied, so
\[
  Z_0(q) \;\ge\; C_1 \;\ge\; H^{-1} \qquad (q > 0). \tag{1.2}
\]

### 1.1. Bulk moment approximation

Set the degree and closeness parameters
\[
  d \;:=\; \lceil 8(5a + 3)\log_2(2N) \rceil, \qquad \mu \;:=\; \binom{d+2}{2} \;=\; O_a(\log^2 N),
\]
\[
  \varepsilon \;:=\; \frac{1}{4 d \mu^{1 + \mu/2} (2 H^3)^{d\mu}} \;=\; \exp\!\big(-O_a(\log^4 N)\big). \tag{1.3}
\]
To approximate \(T_0(q), Z_0(q)\) on \([Q, 2Q]\) to additive error \(\eta := \varepsilon / (16 N H^4) = \exp(-O_a(\log^4 N))\), discard senders with \(Q\lambda_l > \ln(2 N H^2 / \eta)\) (total tail \(\le \eta/2\)) and expand \(e^{-\lambda_l q}\) on the remaining senders (where \(0 \le \lambda_l q \le 2\ln(2 N H^2/\eta) = O_a(\log^4 N)\)) by Taylor polynomial of degree \(D_T = \lceil 6e\ln(2 N H^2/\eta) \rceil = O_a(\log^4 N)\). Since \(Z_0(q) \ge H^{-1}\) and \(\eta < H^{-1}/2\), the resulting approximations \(\widetilde{T}_0(q), \widetilde{Z}_0(q)\) satisfy \(\widetilde{Z}_0(q) > 0\) and \(|\widetilde{T}_0(q)/\widetilde{Z}_0(q) - f(q)| \le \varepsilon/4\) for all \(q \in [Q, 2Q]\).

The functions \(\widetilde{T}_0(q) - \theta \widetilde{Z}_0(q)\) are fixed linear forms in \(2(D_T+1) = O_a(\log^4 N)\) real moments. By the hyperplane-arrangement bound (Section 3 of [scalar_depth.md](../scalar_depth.md)), the ternary sign vector of \(\widetilde{T}_0(q) - \theta \widetilde{Z}_0(q)\) across all \(\operatorname{poly}(N)\) candidate pairs \((q, \theta)\) on \([Q, 2Q]\) takes \(O_a(\log^5 N)\) bits per dyadic interval, hence \(O_a(\log^6 N)\) bits across all \(O_a(\log N)\) intervals. Every actual pair \((q_i, \theta_i)\) whose true sign differs from this bulk sign must be **\(\varepsilon\)-ambiguous**:
\[
  |f(q_i) - \theta_i| \;\le\; \varepsilon. \tag{1.4}
\]

### 1.2. Pila determinant lemma on a quarter-interval

**Lemma 1.1 (Algebraic curve for ambiguous pairs).** *Let \(\mathcal{A}_I\) be the set of all \(\varepsilon\)-ambiguous rational pairs \((q_i, \theta_i)\) of height \(\le H\) with \(q_i \in I\). The evaluation matrix \(M_{\mathcal{A}_I} = [q_i^\alpha \theta_i^\beta]_{(q_i, \theta_i) \in \mathcal{A}_I,\; \alpha + \beta \le d}\) has rank \(r_I < \mu\). Consequently, there exists a nonzero primitive integer polynomial \(P(q, \theta) \in \mathbb{Z}[q, \theta]\) of total degree \(\le d\) and height*
\[
  \|P\|_\infty \;\le\; H_P \;:=\; \mu^{\mu/2} H^{2 d \mu} \;=\; \exp\!\big(O_a(\log^4 N)\big)
\]
*vanishing on all of \(\mathcal{A}_I\), completely determined by at most \(r_I < \mu\) points of \(\mathcal{A}_I\).*

*Proof.* Take any \(\mu\) pairs \((q_1, \theta_1), \dots, (q_\mu, \theta_\mu) \in \mathcal{A}_I\) and let \(M_{i, (\alpha,\beta)} = q_i^\alpha \theta_i^\beta\). Write \(q_i = a_i / b_i\) and \(\theta_i = c_i / e_i\) with \(|a_i|, |c_i|, b_i, e_i \le H\). Multiplying row \(i\) by \(b_i^d e_i^d\) yields an integer matrix (since \(\alpha, \beta \le d\)) with entries of magnitude \(\le H^{2d}\). Hence if \(\det(M) \ne 0\), then
\[
  |\det(M)| \;\ge\; \prod_{i=1}^\mu (b_i e_i)^{-d} \;\ge\; H^{-2 d \mu}. \tag{1.5}
\]
Let \(\widetilde{M}_{i, (\alpha,\beta)} = q_i^\alpha f(q_i)^\beta\). Since \(|q_i| \le 2H\) and \(|\theta_i|, |f(q_i)| \le H\), each entry difference satisfies \(|M_{i,(\alpha,\beta)} - \widetilde{M}_{i,(\alpha,\beta)}| \le d (2H)^d \varepsilon\). Telescoping row-by-row and applying Hadamard's inequality gives
\[
  |\det(M) - \det(\widetilde{M})| \;\le\; \mu \cdot \mu^{\mu/2} (2H)^{d(\mu-1)} \cdot d(2H)^d \varepsilon \;=\; d \mu^{1 + \mu/2} (2H)^{d\mu} \varepsilon \;\le\; \frac{1}{4} H^{-2 d \mu} \tag{1.6}
\]
by (1.3). Now multiply row \(i\) of \(\widetilde{M}\) by \(Z_0(q_i)^d\) to form \(W_{i, (\alpha,\beta)} = \psi_{\alpha,\beta}(Q\zeta_i)\), where
\[
  \psi_{\alpha,\beta}(Q\zeta) \;:=\; (Q\zeta)^\alpha T_0(Q\zeta)^\beta Z_0(Q\zeta)^{d - \beta}.
\]
Because \(\beta \le d\), \(\psi_{\alpha,\beta}(Q\zeta)\) is holomorphic on the closed disk \(|\zeta - \zeta_0| \le 1\). By (1.1) and \(|Q\zeta| \le 3Q \le 3H\), on \(|\zeta - \zeta_0| \le 1\) we have \(|\psi_{\alpha,\beta}(Q\zeta)| \le B := (3 N H^2)^d\). Expand \(\psi_k(Q\zeta) = \sum_{m=0}^\infty c_{k,m} (\zeta - \zeta_0)^m\); Cauchy's inequality gives \(|c_{k,m}| \le B\). Because \(|\zeta_i - \zeta_0| \le 1/8\), the series converges absolutely, and multilinearity + Cauchy–Binet yield
\[
  \det(W) \;=\; \sum_{0 \le m_1 < \dots < m_\mu} \det[c_{k, m_j}]_{k,j=1}^\mu \cdot \det[(\zeta_i - \zeta_0)^{m_j}]_{i,j=1}^\mu.
\]
By Hadamard's inequality on each \(\mu \times \mu\) factor,
\[
  |\det(W)| \;\le\; \mu^\mu B^\mu \sum_{0 \le m_1 < \dots < m_\mu} 8^{-\sum_{j=1}^\mu m_j}
  \;=\; \mu^\mu B^\mu \, 8^{-\binom{\mu}{2}} \prod_{j=1}^\mu (1 - 8^{-j})^{-1}
  \;\le\; 2 \mu^\mu B^\mu \, 8^{-\binom{\mu}{2}},
\]
using \(\prod_{j=1}^\infty (1 - 8^{-j})^{-1} < e^{2/7} < 2\). Dividing by \(\prod_{i=1}^\mu Z_0(q_i)^d \ge H^{-d\mu}\) from (1.2) gives
\[
  |\det(\widetilde{M})| \;\le\; 2 \mu^\mu (3 N H^3)^{d\mu} \, 8^{-\binom{\mu}{2}}.
\]
With \(d = \lceil 8(5a+3)\log_2(2N)\rceil\), we have \(\frac{3}{2}(\mu - 1) > \frac{3}{4} d^2 > \frac{2}{\mu} + \log_2 \mu + d \log_2(3 N H^5)\), which implies \(|\det(\widetilde{M})| < \frac{1}{2} H^{-2 d\mu}\). Together with (1.6) this forces \(|\det(M)| < \frac{3}{4} H^{-2 d\mu}\), contradicting (1.5). Thus \(\det(M) = 0\) for every \(\mu\)-tuple in \(\mathcal{A}_I\), so \(\operatorname{rank}(M_{\mathcal{A}_I}) = r_I < \mu\). Taking \(r_I\) independent rows and a primitive Cramer kernel vector on those \(r_I\) cleared integer rows (entries \(\le H^{2d}\)) yields \(P \in \mathbb{Z}[q,\theta]\) with \(\|P\|_\infty \le r_I^{r_I/2} H^{2 d r_I} \le \mu^{\mu/2} H^{2 d \mu}\). \(\square\)

### 1.3. Factoring \(P\) and bounding factor heights

**Lemma 1.2 (Bivariate factor height via Mahler measure).** *For any nonzero divisor \(Q \in \mathbb{Z}[q,\theta]\) of \(P \in \mathbb{Z}[q,\theta]\) of total degree \(\le d\),*
\[
  \|Q\|_\infty \;\le\; 2^{2d} \binom{d+2}{2} \|P\|_\infty.
\]
*Proof.* Define the bivariate Mahler measure \(M(F) = \exp\!\left(\frac{1}{(2\pi)^2} \iint_{[0,2\pi]^2} \ln |F(e^{i\alpha}, e^{i\beta})| \, d\alpha \, d\beta\right)\). Then \(M(F_1 F_2) = M(F_1) M(F_2)\). Every nonzero integer polynomial \(R \in \mathbb{Z}[q,\theta]\) has \(M(R) \ge 1\) (applying 1D Jensen's formula in \(\theta\) to the leading \(\theta\)-coefficient \(r_{d_2}(q)\), then in \(q\) to its nonzero integer leading coefficient), so \(M(Q) \le M(P) \le \|P\|_{L^2(\mathbb{T}^2)} \le \|P\|_1 \le \binom{d+2}{2} \|P\|_\infty\). Writing \(Q(q,\theta) = \sum_{j=0}^{d} q_j(q) \theta^j\), the 1D Landau bound \(|q_j(e^{i\alpha})| \le 2^d M_\theta(Q(e^{i\alpha}, \cdot))\) integrated over \(\alpha\) gives \(M_q(q_j) \le 2^d M(Q)\), and a second 1D Landau bound gives \(|c_{i,j}| \le 2^d M_q(q_j) \le 2^{2d} M(Q)\). \(\square\)

Factor \(P(q,\theta)\) canonically in \(\mathbb{Z}[q,\theta]\) into primitive irreducible factors:
\[
  P(q, \theta) \;=\; A(q) \cdot B(\theta) \cdot \prod_{\gamma=1}^{s_P} P_\gamma(q, \theta)^{e_\gamma},
\]
where:
1. **Vertical part \(A(q)\):** has at most \(d\) roots \(q_0 \in I\). Distinct rational cuts of height \(\le H\) differ by \(\ge H^{-2} > 2\varepsilon\), so each \(q_0\) has at most one \(\varepsilon\)-ambiguous cut \(\theta_0\); encode all such pairs explicitly in \(O(d \log N)\) bits.
2. **Horizontal part \(B(\theta)\):** has at most \(d\) rational roots \(\theta_0\) of height \(\le H\). For each such \(\theta_0\), every nonzero \(w_j(v_j - \theta_0)\) lies in \([H^{-3}, 2 H^2]\) (ratio \(\le 2 N^{5a}\)), and distinct keys have normalized gap \(\ge \frac{1}{2} N^{-3a}\). Equation (3) of [oscillation.md](../oscillation.md) applies verbatim with \(a' = 5a+1\), bounding the probability that \(T_0(q) - \theta_0 Z_0(q)\) is non-identically-zero and has \(\ge z_{\mathrm{const}} = \lceil (5a+7) h \log_2(2N) \rceil\) zeros on \([Q, 2Q]\) by \((h+1) 2^{-(h-1)}\).
3. **Non-constant irreducible curves \(P_\gamma(q, \theta)\):** at most \(d\) factors, each irreducible in \(\mathbb{Z}[q,\theta]\) with \(\deg_q P_\gamma \ge 1\), \(d_\theta := \deg_\theta P_\gamma \ge 1\), total degree \(\le d\), and \(\|P_\gamma\|_\infty \le 2^{2d} \mu H_P = \exp(O_a(\log^4 N))\) by Lemma 1.2.

---

## 2. Why Naive Sequential Wronskian–Rolle Elimination Loses \(O(h^3 d^2)\) Zeros

Before giving our \(O(h^2 \operatorname{polylog} N)\) proof, we record why the natural sequential Wronskian elimination of pairs \(\{e^{x_l q}, \varphi(q) e^{x_l q}\}\) loses \(O(h^3 d^2)\) zeros.

Let \(u_1, \dots, u_{2j-2}\) be the functions \(e^{x_1 q}, \varphi e^{x_1 q}, \dots, e^{x_{j-1} q}, \varphi e^{x_{j-1} q}\) on an interval \(J\) where \(\varphi(q)\) is a smooth branch of \(P_\gamma(q, \theta) = 0\), and let \(W_r = W(u_1, \dots, u_r)\) and \(F_r = W(u_1, \dots, u_r, g)\). By Sylvester's Wronskian identity,
\[
  \frac{d}{dq}\!\left(\frac{F_{r-1}}{W_r}\right) \;=\; \frac{W_{r-1} F_r}{W_r^2}.
\]
Applying Rolle's theorem across the \(w_r + 1\) subintervals delimited by the \(w_r\) real zeros of \(W_r\) yields \(z(F_r) \ge z(F_{r-1}) - w_{r-1} - 2 w_r - 1\), so eliminating levels \(1, \dots, h-1\) loses \(3 \sum_{r=1}^{2h-2} w_r + 2h\) zeros.

Factoring out \(e^{x_l q}\) leaves \(W_{2r}(q) = \exp\!\big(2\sum_{l=1}^r x_l q\big) \widetilde{W}_{2r}(q)\), where \(\widetilde{W}_{2r}\) is a \(2r \times 2r\) determinant with \(r\) constant columns and \(r\) columns linear in \(\varphi^{(0)}, \dots, \varphi^{(2r-1)}\). Implicit differentiation of \(P_\gamma(q,\varphi) = 0\) gives \(\varphi^{(m)} = N_m(q,\varphi) / P_{\gamma,\theta}(q,\varphi)^{2m-1}\) with \(\deg N_m \le (2m-1)d\) (Lemma 3.4 below). In any expansion term of \(\widetilde{W}_{2r}\), the \(r\) non-constant columns pick up derivative orders summing to \(\sum_{m=r}^{2r-1} (2m-1) = 3r^2 - 2r\), so the numerator of \(\widetilde{W}_{2r}\) has degree \(\Theta(r^2 d)\) in \((q,\varphi)\), giving Bézout zero bound \(w_{2r} = O(r^2 d^2)\) and cumulative loss \(\sum_{r=1}^h O(r^2 d^2) = O(h^3 d^2)\).

Even at \(r = 2\) (shifting \(x_1 \to 0\), \(\delta = x_2 - x_1\)), exact computation gives
\[
  \widetilde{W}_4(q) \;=\; \delta^2 \Big(2 \varphi' \varphi''' - 3(\varphi'')^2 + \delta^2 (\varphi')^2\Big) \;=\; \delta^2 (\varphi')^2 \big(2 S(\varphi) + \delta^2\big),
\]
where \(S(\varphi)\) is the Schwarzian derivative. For \(P(q,\theta) = \theta^2 - q^2 - 1 = 0\) (\(\varphi(q) = \sqrt{q^2+1}\)) and \(\delta = 1\), \(\widetilde{W}_4(1) = -5/8 < 0 < \widetilde{W}_4(2) = 73/125\), so \(\widetilde{W}_4\) genuinely changes sign on \([1,2]\) (verified in Test 4 of [adversarial_tests.py](adversarial_tests.py)). Changing the basis order to \(\{e^{x_1 q}, \dots, e^{x_j q}, \varphi e^{x_1 q}, \dots, \varphi e^{x_j q}\}\) zeroes out \(w_1, \dots, w_j\) but leaves the last \(j\) Wronskians of degree \(\Theta(j^2 d)\), still summing to \(O(h^3 d^2)\).

---

## 3. Removing \(O(h^3)\) via Blaschke Decay, Top-Span Dichotomy, and a Single Wronskian

Fix one irreducible non-constant factor \(P_\gamma(q, \theta) \in \mathbb{Z}[q, \theta]\) of total degree \(\le d\), \(\theta\)-degree \(d_\theta \ge 1\), leading \(\theta\)-coefficient \(a_{d_\theta}(q)\), and height \(\|P_\gamma\|_\infty \le \exp(O_a(\log^4 N))\). Consider the single function
\[
  G_\gamma(q) \;:=\; Z_0(q)^{d_\theta} P_\gamma\!\left(q,\, \frac{T_0(q)}{Z_0(q)}\right) \;=\; \sum_{\alpha + \beta \le d} c_{\alpha,\beta} \, q^\alpha T_0(q)^\beta Z_0(q)^{d_\theta - \beta}. \tag{3.1}
\]
Note three immediate properties:
1. **Holomorphicity and uniform RHP bound:** \(G_\gamma(Q\zeta)\) is holomorphic on \(|\zeta - \zeta_0| \le 1\) (since \(\operatorname{Re}(Q\zeta) \ge Q/8 > 0\)), and by (1.1),
   \[
     M_G \;:=\; \sup_{|\zeta - \zeta_0| \le 1} |G_\gamma(Q\zeta)| \;\le\; \|P_\gamma\|_1 (3 H)^d (N H^2)^{d_\theta} \;\le\; \exp\!\big(O_a(\log^4 N)\big). \tag{3.2}
   \]
2. **Simultaneous zero capture across all branches:** For any smooth real branch \(\varphi_\nu(q)\) of \(P_\gamma(q,\theta) = 0\) on any non-critical subinterval \(I_\sigma \subset I\), if \(T_0(q) - \varphi_\nu(q) Z_0(q) = 0\) then \(T_0(q)/Z_0(q) = \varphi_\nu(q)\) (as \(Z_0(q) > 0\)), so \(G_\gamma(q) = 0\). Moreover, distinct branches never intersect on \(I_\sigma\), so the real zeros of \(T_0 - \varphi_\nu Z_0\) across all \((\sigma, \nu)\) are **pairwise disjoint** subsets of the real zeros of \(G_\gamma\) on \(I\).
3. **Non-vanishing:** As \(q \to +\infty\) along \(\mathbb{R}\), \(G_\gamma(q) = C_1^{d_\theta} P_\gamma(q, B_1/C_1) + O(q^d e^{-(x_1 - x_2)q})\). Because \(P_\gamma\) is irreducible with \(\deg_q P_\gamma \ge 1, \deg_\theta P_\gamma \ge 1\), the polynomial \(P_\gamma(q, B_1/C_1) \not\equiv 0\), so \(G_\gamma(q) \not\equiv 0\).

### Lemma 3.1 (Blaschke modulus decay on \(I\))
*If \(G_\gamma\) has at least \(z\) distinct real zeros in \(I\), then*
\[
  \sup_{q \in I} |G_\gamma(q)| \;\le\; M_G \cdot 3^{-z}. \tag{3.3}
\]
*Proof.* Map \(D(\zeta_0, 1)\) to the unit disk \(\mathbb{D}\) by \(w = \zeta - \zeta_0\); the interval \(I\) maps to \([-1/8, 1/8] \subset \{|w| \le \rho\}\) with \(\rho = 1/8\). Let \(w_1, \dots, w_z \in [-1/8, 1/8]\) be \(z\) distinct zeros of \(F(w) := G_\gamma(Q(\zeta_0 + w))\). The Blaschke product \(B(w) = \prod_{j=1}^z \frac{w - w_j}{1 - \overline{w_j} w}\) has \(|B(w)| = 1\) on \(|w| = 1\), and \(F/B\) is holomorphic on \(\overline{\mathbb{D}}\). By the Maximum Modulus Principle, \(|F(w)| \le M_G |B(w)|\) for \(|w| \le \rho\). For each factor, \(|w - w_j|/|1 - \overline{w_j} w| \le 2\rho/(1 - \rho^2) = 16/63 < 1/3\). \(\square\)

### Lemma 3.2 (Critical-point-free subinterval \(J''\) and single-branch locking)
*There exists a closed subinterval \(J'' \subset I\) (depending only on \(P_\gamma\) and \(I\)) with middle third \(J''' \subset J''\) of length \(|J'''| \ge \frac{Q}{108 d^2}\) and radius \(R_J \ge \frac{Q}{72 d^2}\) such that for every \(q^* \in J'''\), the closed disk \(\overline{D(q^*, R_J)}\) lies in \(\operatorname{Re}(z) \ge Q/2\), contains \([q^* - \delta, q^* + \delta] \subset J''\) for \(\delta := R_J/6\), and avoids all complex roots of \(D(z) := a_{d_\theta}(z) \operatorname{Disc}_\theta(P_\gamma)(z)\) by at least \(\frac{Q}{48 d^2}\). On \(\overline{D(q^*, R_J)}\), every branch \(\varphi_\nu(z)\) of \(P_\gamma(z,\theta)=0\) is single-valued and holomorphic, with*
\[
  |a_{d_\theta}(z)| \ge \exp\!\big(-O_a(\log^2 N)\big), \qquad |\varphi_\nu(z)| \le M_\varphi := \exp\!\big(O_a(\log^4 N)\big),
\]
\[
  |\varphi_\nu(z) - \varphi_{\nu'}(z)| \ge \delta_{\mathrm{gap}} := \exp\!\big(-O_a(\log^6 N)\big) \qquad (\nu \ne \nu'). \tag{3.4}
\]
*Consequently, if a continuous real function \(f_*(q) = T_*(q)/Z_*(q)\) with \(Z_*(q) \ge H^{-1}\) satisfies \(\sup_{q \in J''} |Z_*(q)^{d_\theta} P_\gamma(q, f_*(q))| \le \eta\) with \(\tau_0 := \big(H^{d_\theta} \eta / \inf_{J''}|a_{d_\theta}|\big)^{1/d_\theta} < \delta_{\mathrm{gap}}/4\), then there exists a **single** real branch \(\varphi_\nu\) on \(J''\) such that \(\sup_{q \in J''} |f_*(q) - \varphi_\nu(q)| \le \tau_0\).*

*Proof.* Since \(P_\gamma\) is irreducible with \(d_\theta \ge 1\), \(D(z) \in \mathbb{Z}[z]\) is nonzero of degree \(M_D \le d + (2d-1)d \le 2d^2\). Projecting the \(\le M_D\) complex roots of \(D\) onto \(\mathbb{R}\) divides \(I\) (length \(Q/4\)) into at most \(M_D + 1\) subintervals; by pigeonhole, one subinterval \(J_0 = [\alpha, \beta]\) has length \(|J_0| \ge \frac{Q}{4(2d^2+1)} \ge \frac{Q}{12 d^2}\). Let \(J''\) be the middle third of \(J_0\) and \(J'''\) the middle third of \(J''\) (length \(|J_0|/9 \ge Q/(108 d^2)\)), and set \(R_J := |J_0|/6\) and \(\delta := R_J/6 = |J_0|/36\). For any \(q^* \in J'''\) and \(z \in \overline{D(q^*, R_J)}\), \(\operatorname{Re}(z) \in [\alpha + \frac{5}{18}|J_0|, \beta - \frac{5}{18}|J_0|]\), so \(|z - z_i| \ge \frac{5}{18}|J_0| > \frac{Q}{48 d^2}\) for every complex root \(z_i\) of \(D\). Since \(a_{d_\theta}, \operatorname{Disc}_\theta(P_\gamma) \in \mathbb{Z}[z]\) have nonzero integer leading coefficients,
\[
  |a_{d_\theta}(z)| \ge \left(\frac{Q}{48 d^2}\right)^d = \exp(-O_a(\log^2 N)), \qquad
  |\operatorname{Disc}_\theta(P_\gamma)(z)| \ge \left(\frac{Q}{48 d^2}\right)^{2d^2} = \exp(-O_a(\log^3 N)).
\]
Cauchy's root bound gives \(|\varphi_\nu(z)| \le 1 + \|P_\gamma\|_1 (3H)^d / |a_{d_\theta}(z)| \le \exp(O_a(\log^4 N))\). Substituting into \(\operatorname{Disc}_\theta(P_\gamma)(z) = a_{d_\theta}(z)^{2 d_\theta - 2} \prod_{\nu < \nu'} (\varphi_\nu(z) - \varphi_{\nu'}(z))^2\) (at most \(d^2/2\) pairs, each \(\le 2 M_\varphi\)) yields \(|\varphi_\nu(z) - \varphi_{\nu'}(z)| \ge \exp(-O_a(\log^6 N))\).

Finally, \(|P_\gamma(q, f_*(q))| \le H^{d_\theta} \eta\) implies that at each \(q \in J''\) some root \(\varphi_{\nu(q)}(q)\) has \(|f_*(q) - \varphi_{\nu(q)}(q)| \le \tau_0 < \delta_{\mathrm{gap}}/4\). A non-real root is separated from its conjugate by \(\ge \delta_{\mathrm{gap}}\), hence from \(\mathbb{R}\) by \(\ge \delta_{\mathrm{gap}}/2 > \tau_0\); thus \(\varphi_{\nu(q)}(q)\) is real and unique. The closed sets \(\{q \in J'' : |f_*(q) - \varphi_\nu(q)| \le \tau_0\}\) are pairwise disjoint and cover the connected interval \(J''\), so one of them equals all of \(J''\). \(\square\)

### Lemma 3.3 (Elementary Chebyshev–Hermite Two-Constants Inequality)
*Let \(h\) be holomorphic on \(\overline{D(q^*, 6\delta)}\) with \(\sup_{|z - q^*| \le 6\delta} |h(z)| \le M_h\) and \(\sup_{q \in [q^* - \delta, q^* + \delta]} |h(q)| \le \varepsilon \le M_h\). Then with \(c_0 := \frac{\ln 2}{\ln 6} > \frac{1}{3}\),*
\[
  \sup_{|z - q^*| \le \delta} |h(z)| \;\le\; 5 \, M_h^{1 - c_0} \varepsilon^{c_0} \;\le\; 5 \, M_h^{2/3} \varepsilon^{1/3}, \qquad
  |h^{(m)}(q^*)| \;\le\; 5 \, m! \, \delta^{-m} M_h^{2/3} \varepsilon^{1/3} \quad (m \ge 0). \tag{3.5}
\]
*Proof.* For any integer \(m \ge 0\), let \(L_m\) be the degree-\(m\) Lagrange interpolant of \(h\) at the Chebyshev nodes \(s_j = q^* + \delta \cos\!\big(\frac{2j+1}{2(m+1)}\pi\big)\) (\(0 \le j \le m\)). By Hermite's contour integral on \(|w - q^*| = 5\delta\), for every \(|z - q^*| \le \delta\) we have \(|z - s_j|/|w - s_j| \le 2\delta/(4\delta) = 1/2\) and \(|w - z| \ge 4\delta\), so
\[
  |h(z) - L_m(z)| \;=\; \left|\frac{1}{2\pi i} \oint_{|w - q^*| = 5\delta} \frac{h(w)}{w - z} \prod_{j=0}^m \frac{z - s_j}{w - s_j}\, dw\right| \;\le\; \frac{5}{4} M_h \, 2^{-(m+1)} \;\le\; M_h \, 2^{-m}.
\]
Expanding \(L_m(q^* + \delta u) = \sum_{n=0}^m c_n T_n(u)\) via discrete Chebyshev orthogonality gives \(|c_0| \le \varepsilon\) and \(|c_n| \le 2\varepsilon\) for \(n \ge 1\). For complex \(|u| \le 1\), \(|T_n(u)| = \frac{1}{2}|(u+\sqrt{u^2-1})^n + (u-\sqrt{u^2-1})^n| \le (1+\sqrt{2})^n < 3^n\), so \(\sup_{|z-q^*|\le\delta} |L_m(z)| \le \varepsilon (1 + 2\sum_{n=1}^m 3^n) < 3\varepsilon \cdot 3^m\). Combining and setting \(m = \lfloor \ln(M_h/\varepsilon)/\ln 6 \rfloor\) gives \(M_h 2^{-m} + 3\varepsilon 3^m \le (2 + 3) M_h^{1 - c_0} \varepsilon^{c_0}\). Cauchy's integral formula on \(|z - q^*| = \delta\) yields the derivative bound. \(\square\)

### Lemma 3.4 (Single-Wronskian-Resultant-Chebyshev Lower Bound \(\Psi(k)\))
*Let \(1 \le k \le N\), let \(0 = \lambda_1 < \lambda_2 < \dots < \lambda_k\) be rationals of the form \(\lambda_l = k_{i_1} - k_{i_l}\) where \(k_{i_l}\) have height \(\le H = N^a\) (so \(\lambda_l = a_l/b_l\) with \(1 \le b_l \le H^2\) and \(0 \le a_l \le 2 H^3\)), and let \(\varphi_\nu\) be a real branch of \(P_\gamma(q,\theta) = 0\) on \(J''\). For any real coefficients \(B_1, C_1, \dots, B_k, C_k\) satisfying \(|B_l|, |C_l| \le N H^2\) and \(|C_1| \ge H^{-1}\) (no sign restriction on \(C_l\)),*
\[
  \sup_{q \in J''} \left| \sum_{l=1}^k \big(B_l - \varphi_\nu(q) C_l\big) e^{-\lambda_l q} \right|
  \;\ge\; \exp\!\big(- C_\Psi \, k^2 \log^6(2N)\big), \tag{3.6}
\]
*where \(C_\Psi > 0\) depends only on \(a\).*

*Proof.* Set \(h(q) := \sum_{l=1}^k (B_l - \varphi_\nu(q) C_l) e^{-\lambda_l q}\) and \(\varepsilon := \sup_{q \in J''} |h(q)|\). We may assume \(\varepsilon \le 1\). For any \(q^* \in J'''\), on \(\overline{D(q^*, R_J)}\) we have \(\operatorname{Re}(z) > 0\) so \(|e^{-\lambda_l z}| \le 1\), hence
\[
  M_h \;:=\; \sup_{|z - q^*| \le R_J} |h(z)| \;\le\; k (N H^2)(1 + M_\varphi) \;\le\; \exp\!\big(O_a(\log^4 N)\big).
\]
Consider the \(2k \times 2k\) Wronskian matrix \(\mathcal{W}_{2k}(q)\) of the \(2k\) functions \(e^{-\lambda_1 q}, -\varphi_\nu(q) e^{-\lambda_1 q}, \dots, e^{-\lambda_k q}, -\varphi_\nu(q) e^{-\lambda_k q}\), factored as \(\mathcal{W}_{2k}(q) = \widetilde{\mathcal{W}}_{2k}(q) \cdot D(q)\) with \(D(q) = \operatorname{diag}(e^{-\lambda_1 q}, e^{-\lambda_1 q}, \dots, e^{-\lambda_k q}, e^{-\lambda_k q})\). For \(0 \le m \le 2k - 1\), row \(m\) of \(\widetilde{\mathcal{W}}_{2k}(q)\) has entries \((-\lambda_l)^m\) in column \((l,1)\) and \(-\sum_{r=0}^m \binom{m}{r} (-\lambda_l)^{m-r} \varphi_\nu^{(r)}(q)\) in column \((l,2)\).

**Step 1 (Non-vanishing of \(\det \widetilde{\mathcal{W}}_{2k}\)).** Suppose \(\det \widetilde{\mathcal{W}}_{2k} \equiv 0\) on \(J''\). Since the \(2k\) functions are real analytic on \(J''\), they are linearly dependent over \(\mathbb{R}\): there exist \((B'_l, C'_l)\) not all zero with \(T'(q) := \sum_{l=1}^k B'_l e^{-\lambda_l q}\) and \(Z'(q) := \sum_{l=1}^k C'_l e^{-\lambda_l q}\) satisfying \(T'(q) \equiv \varphi_\nu(q) Z'(q)\) on \(J''\). Since \(\{e^{-\lambda_l q}\}\) are linearly independent, \(Z' \not\equiv 0\) (else \(C' = 0 \implies T' \equiv 0 \implies B' = 0\)). Hence the entire function \(G'(q) := \sum_{\alpha,\beta} c_{\alpha,\beta} q^\alpha T'(q)^\beta Z'(q)^{d_\theta - \beta}\) vanishes on \(J''\), hence identically on \(\mathbb{C}\). Let \(l_*\) be the smallest index with \((B'_{l_*}, C'_{l_*}) \ne (0,0)\). Multiplying \(G'(q)\) by \(e^{d_\theta \lambda_{l_*} q}\) and letting \(q \to +\infty\) gives \(G'(q) e^{d_\theta \lambda_{l_*} q} = \widetilde{P}_\gamma(q, B'_{l_*}, C'_{l_*}) + o(1)\), where \(\widetilde{P}_\gamma(q, B, C) = C^{d_\theta} P_\gamma(q, B/C)\) if \(C \ne 0\) and \(B^{d_\theta} a_{d_\theta}(q)\) if \(C = 0\). By irreducibility of \(P_\gamma\) with \(\deg_q P_\gamma \ge 1, \deg_\theta P_\gamma \ge 1\), \(\widetilde{P}_\gamma(q, B'_{l_*}, C'_{l_*})\) is a nonzero polynomial in \(q\), contradicting \(G' \equiv 0\). Thus \(\det \widetilde{\mathcal{W}}_{2k} \not\equiv 0\).

**Step 2 (Exact polynomial numerator \(\mathcal{N}_{2k} \in \mathbb{Z}[q,\theta]\)).** By induction on \(r \ge 1\), \(\varphi_\nu^{(r)}(q) = N_r(q, \varphi_\nu(q)) / P_{\gamma,\theta}(q, \varphi_\nu(q))^{2r-1}\) with \(N_1 = -P_{\gamma, q}\) and
\[
  N_{r+1} \;=\; \big(N_{r, q} P_{\gamma,\theta} - N_{r,\theta} P_{\gamma, q}\big) P_{\gamma,\theta} \;-\; (2r-1) N_r \big(P_{\gamma,\theta q} P_{\gamma,\theta} - P_{\gamma,\theta\theta} P_{\gamma,q}\big).
\]
Thus \(\deg(N_r) \le (2r-1)d\) and, by submultiplicativity of the coefficient \(\ell_1\)-norm \(\|\cdot\|_1\), \(\|N_{r+1}\|_1 \le 8 r d^3 \|P_\gamma\|_1^2 \|N_r\|_1\), giving \(\|N_r\|_1 \le (8 r d^3 \|P_\gamma\|_1^2)^r\). Now in \(\widetilde{\mathcal{W}}_{2k}(q)\), multiply each row \(m \ge 1\) by \(P_{\gamma,\theta}(q,\varphi_\nu)^{2m-1}\) and each column \((l,1)\) and \((l,2)\) by \(b_l^{2k-1}\) (clearing each \(\lambda_l = a_l/b_l\) **per column**, avoiding an \(\operatorname{lcm}\) blowup). Every entry in row \(m\) becomes an integer polynomial in \(\mathbb{Z}[q,\theta]\) (evaluated at \(\theta = \varphi_\nu(q)\)) of total degree \(\le 2 m d\) (degree \(\le 1\) in row \(0\)) and \(\ell_1\)-norm at most \(2^m (2 H^3)^{2k-1} (16 k d^3 \|P_\gamma\|_1^2)^{2m}\). Taking the determinant gives a polynomial \(\mathcal{N}_{2k}(q,\theta) \in \mathbb{Z}[q,\theta]\) such that
\[
  \det \widetilde{\mathcal{W}}_{2k}(q) \;=\; \frac{\mathcal{N}_{2k}(q, \varphi_\nu(q))}{\left(\prod_{l=1}^k b_l^{2(2k-1)}\right) P_{\gamma,\theta}(q, \varphi_\nu(q))^{(2k-1)^2}},
\]
with \(\deg(\mathcal{N}_{2k}) \le 1 + \sum_{m=1}^{2k-1} 2 m d \le 4 k^2 d\) and (since \(k \le N\))
\[
  \log \|\mathcal{N}_{2k}\|_1 \;\le\; \log((2k)!) + O_a\big(k^2 \log N + k^2 \log \|P_\gamma\|_1\big) \;=\; O_a\big(k^2 \log^4 N\big).
\]

**Step 3 (Resultant + Chebyshev lower bound at a single point \(q^* \in J'''\)).** Since \(P_\gamma\) is irreducible in \(\mathbb{Z}[q,\theta]\) and \(\mathcal{N}_{2k}(q, \varphi_\nu(q)) \not\equiv 0\), \(P_\gamma \nmid \mathcal{N}_{2k}\), so the Sylvester resultant
\[
  R_{2k}(q) \;:=\; \operatorname{Res}_\theta\!\big(P_\gamma(q,\theta),\; \mathcal{N}_{2k}(q,\theta)\big) \;\in\; \mathbb{Z}[q]
\]
is a **nonzero integer polynomial** of degree \(M_k \le d_\theta \cdot 4 k^2 d + (\deg_\theta \mathcal{N}_{2k}) \cdot d \le 8 k^2 d^2\). Because its leading coefficient has magnitude \(\ge 1\), Chebyshev's alternation theorem on \(J'''\) (length \(|J'''| \ge Q/(108 d^2) \ge H^{-1}/(108 d^2)\)) yields a point \(q^* \in J'''\) with
\[
  |R_{2k}(q^*)| \;\ge\; 2 \left(\frac{|J'''|}{4}\right)^{M_k} \;\ge\; \exp\!\big(-O_a(k^2 d^2 \log N)\big) \;=\; \exp\!\big(-O_a(k^2 \log^3 N)\big).
\]
At \(q^* \in J'''\), by (3.4) every conjugate \(\varphi_{\nu'}(q^*)\) has \(|\varphi_{\nu'}(q^*)| \le M_\varphi = \exp(O_a(\log^4 N))\), so \(|\mathcal{N}_{2k}(q^*, \varphi_{\nu'}(q^*))| \le \|\mathcal{N}_{2k}\|_1 (M_\varphi + 2H)^{\deg \mathcal{N}_{2k}} \le \exp(O_a(k^2 d \log^4 N)) = \exp(O_a(k^2 \log^5 N))\). Using \(R_{2k}(q^*) = a_{d_\theta}(q^*)^{\deg_\theta \mathcal{N}_{2k}} \prod_{\nu'=1}^{d_\theta} \mathcal{N}_{2k}(q^*, \varphi_{\nu'}(q^*))\) (product of \(d_\theta - 1 < d\) other conjugates gives \(\exp(O_a(k^2 \log^6 N))\)), together with \(\prod_{l=1}^k b_l^{2(2k-1)} \le H^{8 k^2}\) and \(|P_{\gamma,\theta}(q^*, \varphi_\nu(q^*))|^{(2k-1)^2} \le \exp(O_a(k^2 \log^5 N))\), we obtain
\[
  |\det \widetilde{\mathcal{W}}_{2k}(q^*)| \;\ge\; \exp\!\big(-O_a(k^2 \log^6 N)\big). \tag{3.7}
\]

**Step 4 (Cauchy cofactor upper bound and Cramer's rule on row 2).** By Cauchy's integral formula on \(D(q^*, R_J/2)\) and (3.4), \(|\varphi_\nu^{(r)}(q^*)| \le r! (R_J/2)^{-r} M_\varphi \le \exp(O_a(r \log N + \log^4 N))\) for \(r < 2k\). Every entry in row \(m\) of \(\widetilde{\mathcal{W}}_{2k}(q^*)\) has magnitude \(\le 2^m (2H)^m \exp(O_a(m\log N + \log^4 N))\), so by Hadamard's inequality every \((2k-1) \times (2k-1)\) cofactor of \(\widetilde{\mathcal{W}}_{2k}(q^*)\) has magnitude at most \(\exp(O_a(k^2 \log N + k \log^4 N))\).

Now \(D(q^*) (B_1, C_1, \dots, B_k, C_k)^\top = \widetilde{\mathcal{W}}_{2k}(q^*)^{-1} (h(q^*), h'(q^*), \dots, h^{(2k-1)}(q^*))^\top\). Because \(\lambda_1 = 0\), the diagonal entry of \(D(q^*)\) in row 2 is \(e^{-\lambda_1 q^*} = \mathbf{1}\) (zero exponential-spread loss!). Applying Cramer's rule, (3.7), and Lemma 3.3 gives
\[
  H^{-1} \;\le\; |C_1| \;\le\; 2k \cdot \frac{\max |\operatorname{cof}(\widetilde{\mathcal{W}}_{2k}(q^*))|}{|\det \widetilde{\mathcal{W}}_{2k}(q^*)|} \cdot 5 (2k)! \, \delta^{-2k} M_h^{2/3} \varepsilon^{1/3}
  \;\le\; \exp\!\big(O_a(k^2 \log^6 N)\big) \cdot \varepsilon^{1/3}.
\]
Raising to the third power yields (3.6). \(\square\)

### Theorem 3.5 (Zero count along \(P_\gamma\) via Top-Span Dichotomy)
*Fix \(X\), the tape, a prior table \(T\), an irreducible non-constant factor \(P_\gamma\), a quarter-interval \(I \subset [Q, 2Q]\), and an integer \(h \ge 1\) (with \(h \le 3n\)). Set*
\[
  \Delta \;:=\; \lceil C_1 \, d \, h^2 \log^6(2N) \rceil \;=\; O_a(h^2 \log^7 N), \qquad
  z \;:=\; 4 d \Delta \;=\; O_a(h^2 \log^8 N) \tag{3.8}
\]
*for a sufficiently large constant \(C_1 = C_1(a)\). Then over the independent uniform multiplicities \(m_i \in \{1,2\}\),*
\[
  \Pr\!\big[G_\gamma \text{ has at least } z \text{ distinct real zeros in } I\big] \;\le\; d (h + 1) \, 2^{-(h - 1)}. \tag{3.9}
\]

*Proof.* Split into two exhaustive cases based solely on the fixed actual key levels \(x_1 > \dots > x_u\) and \(Q\).

**Case A (\(u < h\), or \(u \ge h\) and \(Q(x_1 - x_h) > \Delta\)).**
Let \(k \in \{1, \dots, \min(u, h - 1)\}\) be the largest index such that \(Q(x_1 - x_k) \le \Delta\). (Since \(Q(x_1 - x_1) = 0 \le \Delta\), \(k \ge 1\); if \(u < h\) and \(Q(x_1 - x_u) \le \Delta\), take \(k = u\) and the tail below is \(0\).) Whenever \(k < u\), every lower level \(l \ge k + 1\) satisfies \(Q(x_1 - x_l) \ge Q(x_1 - x_{k+1}) > \Delta\) (**measured from the top key \(x_1\)**, not from \(x_k\)). Let \(T_{\le k}, Z_{\le k}, G_{\le k}\) be the truncations to levels \(1, \dots, k\). On \(J'' \subset [Q, 2Q]\),
\[
  |T_0(q) - T_{\le k}(q)| \;\le\; N H^2 e^{-\Delta}, \qquad |Z_0(q) - Z_{\le k}(q)| \;\le\; N H e^{-\Delta},
\]
so by telescoping each monomial of \(P_\gamma\), \(\sup_{q \in J''} |G_\gamma(q) - G_{\le k}(q)| \le \exp(O_a(\log^4 N)) e^{-\Delta}\). If \(G_\gamma\) has \(\ge z\) zeros on \(I\), Lemma 3.1 gives \(\sup_{q \in J''} |G_\gamma(q)| \le M_G \cdot 3^{-z}\), hence \(\sup_{q \in J''} |G_{\le k}(q)| \le \exp(O_a(\log^4 N)) (3^{-z} + e^{-\Delta})\). Because \(Z_{\le k}(q) \ge C_1 \ge H^{-1}\), Lemma 3.2 locks \(T_{\le k}/Z_{\le k}\) onto a single real branch \(\varphi_\nu\) on \(J''\) with
\[
  \sup_{q \in J''} \big|T_{\le k}(q) - \varphi_\nu(q) Z_{\le k}(q)\big|
  \;\le\; N H \cdot \exp\!\left(O_a(\log^4 N) - \frac{\Delta}{d}\right)
  \;<\; \exp\!\big(-C_\Psi h^2 \log^6(2N)\big)
\]
for \(C_1 \ge 2 C_\Psi + O_a(1)\), contradicting Lemma 3.4 (since \(k \le h\) and \(C_1 \ge H^{-1}\)). Thus Case A has **probability \(0\)** of \(\ge z\) zeros.

**Case B (\(u \ge h\) and \(Q(x_1 - x_h) \le \Delta\)).**
Pick one ordinary symbol \(j_l\) at each of the top \(h\) levels \(l = 1, \dots, h\), skipping a level only if the filler \(F\) is the sole symbol at that level. This gives \(h' \ge h - 1\) distinct ordinary symbols \(j_{l_1}, \dots, j_{l_{h'}}\) at distinct levels \(l_1 < \dots < l_{h'} \le h\). Condition on all unselected ordinary counts. As the \(h'\) selected counts vary over \(\{1,2\}^{h'}\), their sum takes at most \(h' + 1 \le h + 1\) values, so the filler count \(m_F\) takes at most \(h + 1\) values.

Fix one candidate filler count \(m_F\) and one branch index \(\nu \in \{1, \dots, d_\theta\}\). Suppose two distinct vectors \(m, m' \in \{1,2\}^{h'}\) both realize this filler count \(m_F\), both produce \(\ge z\) zeros of \(G_\gamma\) on \(I\), and both lock onto branch \(\varphi_\nu\) on \(J''\) via Lemmas 3.1–3.2. Then for both \(m\) and \(m'\),
\[
  \sup_{q \in J''} \big|T_0(q) - \varphi_\nu(q) Z_0(q)\big| \;\le\; \exp\!\left(O_a(\log^4 N) - \frac{z \ln 3}{d}\right).
\]
Subtracting the two inequalities **cancels every unselected ordinary symbol (including all levels \(l > h\)) and the filler \(F\) identically**:
\[
  \sup_{q \in J''} \left| \sum_{r=1}^{h'} d_r \big(v_{j_{l_r}} - \varphi_\nu(q)\big) e^{-(x_1 - x_{l_r}) q} \right|
  \;\le\; 2 \exp\!\left(O_a(\log^4 N) - \frac{z}{d}\right),
\]
where \(d_r = (m_{j_{l_r}} - m'_{j_{l_r}}) w_{j_{l_r}} \in \{-w_{j_{l_r}}, 0, +w_{j_{l_r}}\}\), not all zero. Let \(r_0 \in \{1, \dots, h'\}\) be the smallest index with \(d_{r_0} \ne 0\), so \(|d_{r_0}| = w_{j_{l_{r_0}}} \ge H^{-1}\). Multiply both sides by \(e^{(x_1 - x_{l_{r_0}}) q}\); since \(q \le 2Q\) on \(J''\) and \(Q(x_1 - x_{l_{r_0}}) \le Q(x_1 - x_h) \le \Delta\), we have \(e^{(x_1 - x_{l_{r_0}}) q} \le e^{2\Delta}\). Therefore
\[
  \sup_{q \in J''} \left| \sum_{r=r_0}^{h'} \big(d_r v_{j_{l_r}} - \varphi_\nu(q) d_r\big) e^{-(x_{l_{r_0}} - x_{l_r}) q} \right|
  \;\le\; 2 \exp\!\left(O_a(\log^4 N) + 2\Delta - \frac{z}{d}\right).
\]
Because \(z/d - 2\Delta = 2\Delta\), this is strictly smaller than \(\exp(-C_\Psi h^2 \log^6(2N))\), contradicting Lemma 3.4 (applied to \(k = h' - r_0 + 1 \le h\) with top coefficient \(|d_{r_0}| \ge H^{-1}\)). Hence for each fixed setting of unselected counts, each of the \(\le h + 1\) filler counts, and each of the \(\le d\) branches, **at most one** vector in \(\{1,2\}^{h'}\) survives. Since the \(h' \ge h - 1\) selected counts are independent uniform in \(\{1,2\}^{h'}\), averaging over unselected counts gives (3.9). \(\square\)

---

## 4. Decoder-Only Table Encoding, Union Bound, and Depth-\(D\) Lower Bound

Fix \(X\) and the tape. For each candidate prior table \(T\) (out of \(\le 2^s\)), each of the \(r \le N\) reads, and each of the \(O_a(\log N)\) quarter-intervals \(I\) (for both query signs), the total number of valid candidate pairs `(receiver_label, cut_index)` is at most \(M_{\mathrm{cand}} \le (4n+1) \cdot 5 H^2 \le N^{2a+2}\) (as at most \((2H+1)^2\) rationals have height \(\le H\)). A canonical curve \(P\) from Lemma 1.1 is determined by \(r_I < \mu\) such pairs, so there are at most
\[
  \sum_{r=0}^{\mu - 1} M_{\mathrm{cand}}^r \;\le\; N^{(2a+2)\mu} \;=\; 2^{C_P \log_2^3(2N)}
\]
candidate polynomials \(P\) per quarter-interval. Each \(P\) has at most \(d\) horizontal rational roots \(\theta_0\) and at most \(d\) irreducible non-constant factors \(P_\gamma\). By a union bound over \(2^s\) tables, \(r\) reads, \(O_a(\log N)\) quarter-intervals, \(2^{C_P \log_2^3(2N)}\) candidate polynomials \(P\), and \(2d\) factors, choosing
\[
  h \;:=\; \left\lceil s + C_P \log_2^3(2N) + 10 \log_2(2N) \right\rceil
\]
bounds the total layer failure probability by \(N^{-3}\) for large \(N\).

Outside this failure event, the new states are reconstructed by a decoder knowing **only \(T\) and the tape (not \(X\))** from the following per-read description:
1. **\(q = 0\) and bulk signs:** Representative sender labels for \(k_{\max}\) and \(k_{\min}\) (\(O(\log N)\) bits), uniform \(q=0\) signs (\(O(\log N)\) bits), and bulk moment signs across all \(O_a(\log N)\) dyadic intervals (\(O_a(\log^6 N)\) bits).
2. **Quarter-interval curves \(P\):** For each of the \(O_a(\log N)\) quarter-intervals, the \(r_I < \mu\) representative `(receiver_label, cut_index)` pairs determining \(P\) canonically: \(O_a(\log N \cdot \mu \log N) = O_a(\log^4 N)\) bits.
3. **Vertical and critical points:** For each quarter-interval, the \(\le d\) ambiguous points on \(A(q) = 0\) and \(\le O(d^3)\) ambiguous points at critical \(q\)-values of all \(P_\gamma\) (at most one ambiguous cut per \(q\)), overwriting only those listed pairs: \(O_a(d^3 \log^2 N) = O_a(\log^5 N)\) bits.
4. **Horizontal branch runs:** For each of the \(\le d\) rational roots \(\theta_0\) of \(B(\theta)\), ternary sign runs of \(T_0(q) - \theta_0 Z_0(q)\) sorted by \(q\) (extending runs over inactive pairs, as in [oscillation.md](../oscillation.md)): \(O_a(\log N \cdot d \cdot z_{\mathrm{const}} \log N) = O_a(h \log^4 N)\) bits.
5. **Algebraic branch runs:** For each of the \(\le d\) irreducible factors \(P_\gamma\), sort all candidate pairs lying on each smooth branch \((\sigma, \nu)\) by \(q\) and encode the true ternary sign runs of \(T_0(q) - \varphi_{\gamma,\sigma,\nu}(q) Z_0(q)\) (extending over inactive pairs). Because zeros across all \((\sigma,\nu)\) are pairwise disjoint subsets of the \(< z\) real zeros of \(G_\gamma\) on \(I\), the total number of runs across all \(O(d^3)\) branches of \(P_\gamma\) is at most \(O(d^3) + 2z\). Across all \(O_a(\log N)\) quarter-intervals and \(\le d\) factors, this costs
   \[
     O_a\!\big(\log N \cdot d \cdot (d^3 + z) \log N\big) \;=\; O_a\!\big(h^2 \log^{11}(2N)\big) \text{ bits.}
   \]

**Correctness on all actual pairs:** Every actual pair not on \(P = 0\) is not \(\varepsilon\)-ambiguous, so its bulk sign is exact. Every actual pair at a vertical or critical \(q\) is either the unique \(\varepsilon\)-ambiguous cut (explicitly overwritten) or non-ambiguous (bulk sign exact). Every actual pair on a horizontal or non-critical algebraic branch of \(P = 0\) (whether \(\varepsilon\)-ambiguous or not!) is overwritten with the exact sign of \(T_0(q) - \theta Z_0(q)\) by the branch runs.

Substituting \(h = O_a(s + \log^3(2N))\) gives per-read cost
\[
  O_a\!\big((s + \log_2^3(2N))^2 \log_2^{11}(2N)\big) \;\le\; C_a (s + 1)^2 \log_2^{17}(2N),
\]
proving Theorem 1. By induction on \(d\), \(s_{d+1} \le C_a r \ell^{17} (s_d + 1)^2\) with \(s_0 = 0\) satisfies \(s_D \le (4 C_a r \ell^{17})^{2^D - 1}\). Using the \(n = \lfloor N/8 \rfloor\) Match3 mod \(N^4\) encoding (tag scale \(K = 4N^2\), max offset \(n^2 - 1 < K\), max triple \(< N^4\), \(m_F \ge N/4 \ge 1\)), the Hamming-ball argument of [oscillation.md](../oscillation.md) forces \(s_D = \Omega(N)\), yielding Corollary 2. \(\square\)

---

## 5. Barrier to Linear \(O(h \operatorname{polylog} N)\) Runs and the Rational-Branch Improvement

Why does Theorem 3.5 give \(z = O_a(h^2 \operatorname{polylog} N)\) rather than \(O_a(h \operatorname{polylog} N)\) (which would yield linear-in-\(s\) table entropy and \(r = \widetilde\Omega(N^{1/D})\))?

The sole source of \(h^2\) in our proof is the exponent \(k^2\) in Lemma 3.4:
\[
  \Psi(k) \;=\; O_a(k^2 \log^6 N).
\]
This quadratic exponent arose from bounding \(|\det \widetilde{\mathcal{W}}_{2k}(q^*)|\) and its cofactors separately, without cancelling the \(\binom{k}{2}\) Vandermonde-like gap factors (whereas for pure exponentials in [scalar_depth.md](../scalar_depth.md) Section 1, the cofactor-to-determinant ratio cancels \(\binom{k}{2} - \binom{k-1}{2} = k - 1\) factors).

**Proposition 5.1 (Linear-in-\(k\) bound for rational branches).** *If \(\varphi(q) = A(q)/B(q)\) is a **rational** function of degree \(\le d\) and height \(\le H_P\) (not merely algebraic), then Lemma 3.4 improves to \(\Psi_{\mathrm{rat}}(k) = O_a(k d \log N + \log^4 N) = O_a(k \log^2 N)\), and Theorem 3.5 improves to \(z = O_a(h \log^4 N)\).*

*Proof.* Multiply \(h(q)\) by \(B(q)\): \(B(q) h(q) = \sum_{l=1}^k (B_l B(q) - C_l A(q)) e^{-\lambda_l q}\) has polynomial coefficients of degree \(\le d\). Apply the **constant-coefficient** normalized operator
\[
  \mathcal{D} \;:=\; \prod_{l=2}^k \left(1 + \frac{1}{\lambda_l} \frac{d}{dq}\right)^{d+1}
\]
of order \((k-1)(d+1)\). It annihilates every term \(l \ge 2\) identically, leaving the degree-\(\le d\) polynomial \(Q(q) := \mathcal{D}[B_1 B - C_1 A](q)\). Because \(A/B\) is non-constant, the integer coefficient vectors of \(B\) and \(-A\) are linearly independent, hence have a \(2 \times 2\) integer minor of determinant \(\ge 1\); thus \(\|B_1 B - C_1 A\|_\infty \ge |C_1| / (2 \|P_\gamma\|_\infty)\). On the \((d+1)\)-dimensional space of polynomials of degree \(\le d\), \(\mathcal{D}^{-1} = \prod_{l=2}^k \big(1 + \lambda_l^{-1} \frac{d}{dq}\big)^{-(d+1)} \bmod \big(\frac{d}{dq}\big)^{d+1}\) has coefficients at most \(\binom{k(d+1)+d}{d} H^{2d} \le \exp(O_a(d\log N))\). Recovering \(B_1 B - C_1 A = \mathcal{D}^{-1}[Q]\) from the Taylor jet of \(Q\) at \(q^* \in J'''\) and bounding \(|Q^{(r)}(q^*)|\) via Lemma 3.3 and \(\lambda_l^{-1} \le H^2\) yields \(|C_1| \exp(-O_a(\log^4 N)) \le \exp(O_a(k d \log N)) \varepsilon^{1/3}\), giving \(\varepsilon \ge \exp(-O_a(k d \log N + \log^4 N))\). \(\square\)

**Open Conjecture (Quantitative algebraic-exponential linear independence).** *Does Lemma 3.4 hold with \(\Psi(k) = O_a(k \operatorname{polylog} N)\) for every irreducible algebraic branch \(\varphi_\nu\) of degree \(d = O_a(\log N)\) and height \(\exp(O_a(\log^4 N))\)?*

Numerical Padé-approximation tests in Test 5 of [adversarial_tests.py](adversarial_tests.py) exhibit clean linear-in-\(k\) decay \(\ln \varepsilon \approx -c k\) for \(\varphi(q) = \sqrt{q}\) and \(\sqrt{q^2+1}\) as well as \(1/(q^2+1)\). Any proof of \(\Psi(k) = O_a(k \operatorname{polylog} N)\) plugs directly into Theorem 3.5 to give \(z = O_a(h \operatorname{polylog} N)\), \(s_{d+1} \le C_a r (s_d + 1) \operatorname{polylog} N\), and \(r = \widetilde\Omega_{a,D}(N^{1/D})\).

---

## 6. Adversarial Verification Summary

Running `python3 sprint/BranchRuns/adversarial_tests.py` verifies all 7 test suites:
1. **Pila determinant under \(> 10^{520}\) spread:** verifies uniform RHP bounds, exact Cauchy–Binet/Hadamard bound \(|\det W| = 6.32 \times 10^{-62} \ll 1.09 \times 10^{32}\), exact integer vanishing \(\det M = 0\) on curves, and Pila degree thresholds across \(a \in \{1,2,4\}\) and \(N \le 10^6\).
2. **Blaschke decay:** verifies \(2\rho/(1-\rho^2) = 16/63 < 1/3\) across \(z \in \{5,15,30\}\) with wild RHP exponential perturbations.
3. **Chebyshev–Hermite Two-Constants Lemma:** verifies the exact constant \(\le 5\) and exponent \(c_0 = \ln 2 / \ln 6 > 1/3\) up to \(M_h/\varepsilon = e^{250}\), plus an adversarial complex oscillation test.
4. **Symbolic Wronskians & \(O(h^3)\) barrier:** verifies exact \(N_r\) polynomials for \(\theta^2 - q^2 - 1 = 0\) to \(10^{-50}\), degree and \(\ell_1\)-norm bounds, explicit sign change of \(W_4\) on \([1,2]\), and non-vanishing of \(W_{2k}\).
5. **Adversarial Padé tests of \(\Psi(k)\):** computes optimal least-squares residuals for \(\sqrt{q}\), \(\sqrt{q^2+1}\), and \(1/(q^2+1)\) at \(k = 1, \dots, 5\) in 80-digit precision, confirming our proved \(O(k^2 \operatorname{polylog} N)\) bound and empirical linear-in-\(k\) scaling.
6. **End-to-end Top-Span Dichotomy:** verifies Case A tail truncation (\(3.65 \times 10^{-67}\) at key \(-150\), tested up to spread \(> 10^{1086}\)) and Case B uniqueness across all \(728\) nonzero multiplicity differences in \(\{-1,0,+1\}^6\).
7. **Match3 mod \(N^4\) & recurrence:** checks \(n = \lfloor N/8 \rfloor\) tag/offset bounds, \(m_F \ge N/4\), and \(s_D \le (4 C r)^{2^D - 1}\).
