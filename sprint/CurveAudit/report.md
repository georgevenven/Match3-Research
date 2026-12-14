# Audit of `sprint/curve_depth.md` and Pure Scalar Unbounded-Tail Investigation

## 1. Verdict on `sprint/curve_depth.md`

**No fatal flaw found.** The proof, determinant-forcing step, shift structure, rational height bounds, candidate-demand filtering, and the $D=3$ square-root lower bound all hold under the stated hypotheses.

### Verified items (`audit_curve_depth.py`)
- **Section 1 (Shifts, intervals, heights, candidate demands):**
  - Receiver-only shifts cancel in $p_i - p_*$.
  - Max-volume basis of occupied differences $p_i - p_*$ enforces $|p_i(x) - p_*(x)| \le (k+1)B$ on the entire real test set ($O((k+1)^2)$ intervals/points), including inactive candidate receivers that pass the basis test and public parameterization family members selected only by inactive receivers.
  - Chebyshev complex-neighborhood estimate $|g_i(z)| \le 4(k+1)R$ on radius $\delta = 1/(100(k+1)^2)$ and piece bound $|b_i(t)| \le 1$ on $|t| \le 8$ verified for $k \le 20$.
  - Under $1+B \le N$, piece coordinates $t = J(x-m)/w - J u_0$ have rational height $O(J N^{3a}) \le N^{O_a(1)}$ and gap $\ge N^{-3a}$; substituted polynomials $b_i(t)$ have degree $\le \ell^a$ and log height/common-denominator $O_a(\ell^{2a})$, independent of $B$.
  - Piece shift $e^{g_i(0)}$ moves into $a_i \in [N^{-a}e^{-2(k+1)B}, 1]$ without polluting rational heights or depending on counts.
- **Section 2 (Determinant forcing):**
  - Exact bivariate clearing ($P_y^{2l}$ per row, $D_j^{u-1}$ per column) matches the numerical branch Wronskian on all branches (verified to $10^{-12}$ relative error) and preserves $h^2 \ell^{O_a(1)}$ degree/log-norm bounds. Avoiding $\operatorname{lc}_y(P) \cdot \operatorname{Res}_y(P, P_y) \cdot \operatorname{Res}_y(P, W)$ handles degree drop of $W(t_0, y)$ and zeros like $b_j'(0) = 0$.
  - Taking the second coordinate of each selected pair in $U$ gives exact $|\det U| = |\det D_S| \prod a_i e^{b_i(t_0)} \ge e^{-2Ms}$ even when $v_i = 0$.
  - Integral minor + projection injectivity ($|\mathcal{S}| \le 2^s$) and contradiction for $s \ge h/4$ verified across 150 trials and rank-$(u-1)$ adversarial matrices ($\sigma_{\min} = 10^{-30}$).
- **Sections 3–4 (Exact rank, Taylor shifts, $D=3$ square-root bound):**
  - Taylor approximation of $e^{b_i(t)}$ **in $t$** at $t=0$ (Cauchy on $|t|=8$) meets $(8e/7)8^{-K}$ (verified to 50 digits). Shifted tests $\theta \pm e^{-L_2}/2$ safely capture boundary ties into (8).
  - Active-column rank on any count-dependent flagged subset of (8) is bounded by (10); hyperplane-arrangement sign descriptions do not need public counts $m_i$ for decoding.
  - Recurrence $s_j \le r(1+B)(s_{j-1}+1+B)\ell^{O_{a,a'}(1)}$ from $s_0=0$ gives $s_{D-1} \le r^{D-1}(1+B)^D \ell^{O_{a,a',D}(1)}$; at $D=3$ with polylog $B$ and $C \approx r \ell^{O(1)}$, $r = \widetilde{\Omega}(N^{1/2})$.

### Minor hygiene notes (non-fatal)
1. **Conflated $L_*$ in Section 2 (lines 63, 72, 83, 128):** Using the same $L_*$ for both the branch analyticity disk radius $e^{-L_*}$ (Property 1) and the matrix entry bound $\max|A_{ij}| \le e^{h L_*}$ (Property 2, (4)) is off by a constant factor in Cauchy's estimate (row $2h-1$ gives $\approx e^{2h L_{\text{rad}} + O(h\ell)}$), and enlarging $L_*$ later would shrink the radius if re-applied to Property 2. Fix: fix branch radius $e^{-L_1}$ first, then take $L_* \ge 4 L_1$ (shrinking the disk to $e^{-L_*}$ in line 139 remains valid).
2. **$a'$ dependence in $O_a(1)$:** Lines 119, 143, 149 write $\ell^{O_a(1)}$ where $L_*$ already depends on $a'$ (acknowledged at line 153).

## 2. Removing Logit Spread Dependence in the Pure Scalar Case (`scalar_tail_probe.py`, `scalar_tail_adversarial.py`, `test_scalar_unbounded.py`)

For $p_i(q) = q k_i$ with no spread bound $B$ on dyadic intervals ($t \in [1, 2]$, $0 = \lambda_1 > \dots > \lambda_L$):
- **Constant cuts:** already $h \ell^{O_a(1)}$ (spread-free) via `interactive_depth.md` Section 3.
- **Mixed factors, $m \ge h/2$ near levels in $[-C_0 h L_*, 0]$:** determinant forcing on those $m$ levels cancels the entire unbounded tail $\lambda_{m+1}, \dots, \lambda_L$ on difference vectors, giving prob $\le (m+1)d_1 2^{1-3m/4} \le 2^{-\Omega(h)}$ at $M = h L_*$ (completely spread-free).
- **Mixed factors, $m \le \sqrt{h}$ near levels:** Cramer's bound $\|A_m^{-1}\| \le e^{m^2 L_*} \le e^{h L_*}$ rules this out deterministically.
- **Mixed factors with $\deg_y P = 1$ (rational curves $q(t)y = p(t)$), ALL $1 \le m < h$:** **Solved spread-free.** Applying $\mathcal{D} = \prod_{j=2}^m (D_t - \lambda_j)^{d_0+1}$ to $E(t) = q(t)T_{\text{near}}(t) - p(t)Z_{\text{near}}(t)$ kills $j \ge 2$ identically and leaves $\mathcal{D}(q_1(t))$; since $\mathcal{D}$ has inverse norm $\le e^{O_a(m d_0 \ell)}$ on $\mathbb{R}[t]_{\le d_0}$ (as $D_t^{d_0+1} = 0$) and $q_1 = A_1 q - B_1 p$ has norm $\ge e^{-2L_*}$, this yields a deterministic contradiction at $M = h(d_0+1)L_*$ (verified in `test_scalar_unbounded.py`).
- **Remaining gap ($\sqrt{h} < m < h/2$, $\deg_y P \ge 2$, unbounded tail $\lambda_{m+1} \ll -M$):**
  - When $\lambda_{m+1} = -N^{10}$, the event $|T - \phi Z| \le e^{-1000 M}$ is independent of tail counts, so if nonempty its probability is $\ge 2^{-m}$ (cannot beat $2^s$ for $m \ll s$). A deterministic contradiction is therefore necessary: $\sup_{t \in I} |\sum_{j=1}^m (A_j - \phi(t) B_j) e^{\lambda_j t}| \ge e^{-C m L_*}$.
  - 140-digit tests across $\deg_y P \in \{2, 3\}$ (spaced, tight $\varepsilon = 10^{-4}$, 2-cluster, geometric, and adversarial $\phi$ mimicking $e^{-t}$ to degree 6) consistently show $\log\|A_m^{-1}\|_\infty = O(m\ell)$ even while $\log|\det A_m| = -\Theta(m^2\ell)$. However, for $\deg_y P \ge 2$ the shifted ODE annihilators $\mathcal{L}(t, D_t - \lambda_j)$ do not commute and expanding $Z_{\text{near}}^{d_1} P(t, T_{\text{near}}/Z_{\text{near}})$ yields $\binom{m+d_1-1}{d_1} \ge m^2/2$ exponentials, so closing $\sqrt{h} < m < h/2$ for $\deg_y P \ge 2$ remains open without a linear-in-$m$ quantitative non-approximation bound for algebraic branches by $m$-term exponential ratios.
