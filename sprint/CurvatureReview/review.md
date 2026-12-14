# Independent Review of the Curvature / Divided-Difference `outputGrid` Proof

## Verdict
**One fatal gap (fixable)** plus four minor omissions, and two substantial exponent/structural sharpenings. Core ingredients—leave-one-out leverage in $\mathbb{R}^{m+1}$, exact Möbius $k$-th divided difference, $u$-direction construction, and box line-counting—are sound and verified in [verify_curvature.py](verify_curvature.py).

## 1. Fatal Gap: Small-$\rho_q$ Auerbach Quantization Failure
The proof requires approximating $f_q(c)$ to additive error $\delta_q = \Delta \rho_q^{k-1}/N^{k+2}$ in $O(r R \log N)$ bits for every receiver $q$ with $\rho_q > 0$. While the degree-$d$ Taylor remainder of $e^{\tilde{s}(q,z)}$ does achieve $N^{-k-4}\rho_q^{k-1}$ for arbitrarily small $\rho_q > 0$, **quantizing the Taylor polynomial itself does not**:
- The degree-$0$ numerator term $S_{A,0} = \sum_{i=1}^n (v(A_i^{x_i}) - v_{\min})$ has dynamic range $\Theta(n\Delta)$, and degree-$t$ terms ($1 \le t \le k-2$) have range $\Theta(n \rho_q^t \Delta)$.
- **Unweighted Auerbach** ($u_q = w(q, U_0)\Phi_d(Q(q))$) quantized to $D\log_2 N$ bits yields error $\Theta(R\Delta N^{-D}) \gg \Delta\rho_q^{k-1}/N^{k+2}$ whenever $\rho_q \ll N^{-D/(k-1)}$.
- **$\rho_q^{-(k-1)}$-weighted Auerbach** has basis evaluations of magnitude $\Theta(n\Delta / \rho_q^{k-1})$, requiring $\Omega(\min(n, k\log(1/\rho_q)))$ bits—not $O(\log N)$—even with private normalization (which cancels $\rho_q^{k-1}$).
- **Information-theoretic obstruction:** For $m=H=1$, $s(q,z) = \eta \phi(q)\psi(z)$ with $\eta = 2^{-n^2}$ ($B = O(\eta) \ll N^{-\delta}$) and $v(z) = N\varepsilon a(z) + \gamma b(z)$ ($\gamma = 2^{-n^2}\varepsilon$, $c=2$), specifying $S_{A,0}$ to $\Delta \rho_q^{k-1}/N^{k+1}$ requires $\Omega(n)$ bits, and $O(\log N)$-bit quantization leaves **100%** of $c \in [0,b]^L$ unresolved (verified in `test_fatal_gap_small_rho_and_fix`).

## 2. Complete Fix for Small $\rho_q$
Set cutoff $\rho_* := N^{-D_0}$ ($D_0 = 4c + 20$):
1. **$\rho_q \ge \rho_*$:** Unweighted Auerbach on $w(q, U_0)\Phi_d(Q(q))$ with $D = D_0(k-1) + k + 8 = O_c(1)$ precision bits ($O_c(r R \log N)$ total) achieves error $\le \Delta \rho_q^{k-1}/N^{k+4}$.
2. **$0 < \rho_q < \rho_*$:** Split $U$ into halves $U^{(1)}, U^{(2)}$ (and use $L = \Theta(n r \log N)$), and set $\theta_l = (v(U_l)-v(U_0))/(N\varepsilon)$, $T_1 = \min(N^{1/4}, \sqrt{b})$. Apply **Erdős–Turán** on $U^{(1)}$:
   - *Non-lattice case:* If for every $1 \le h \le T_1$ some $l \in U^{(1)}$ has $\operatorname{dist}(h\theta_l, \mathbb{Z}) > b^{-1/2}$, then $\Pr_c[\operatorname{dist}(f_{\text{unif}}(c), \varepsilon\mathbb{Z}) \le \delta_0] \le 2\delta_0 + 2/T_1 + O((\log T_1)/\sqrt{b})$. Sending $\hat{f}_{\text{unif}}$ to $N^{-c-12}\varepsilon$ ($O(r c \log N)$ bits) resolves all $\rho_q < \rho_*$ directly.
   - *Lattice case:* Else there is $1 \le Q \le T_1$ (from $U^{(1)}$ only) with $\operatorname{dist}(Q\theta_l, \mathbb{Z}) \le b^{-1/2}$ on $U^{(1)}$. By union bound over $Q \le T_1$, w.h.p. $p_Q = O((\log T_1)/L)$, so all private options and $U^{(2)}$ satisfy this too; decompose $v(z)-v(U_0) = \frac{N\varepsilon}{Q} a(z) + r(z)$ with $a(z)\in\mathbb{Z}$ and $|r(z)| \le R_r := \max_{U^{(2)}}|r(U_l)| \le \frac{N\varepsilon}{Q\sqrt{b}}$ (exchangeability on $U^{(2)}$). Send $\sum a(A_i^{x_i})$ **exactly** ($O(c\log N)$ bits) and $\sum r(A_i^{x_i})$ to relative error $N^{-25}$ ($O(\log N)$ bits).
     - If $R_r > N^{10} A\sqrt{L}\rho_q\Delta$: along $c + j Q(e_{r_{\max}}-e_{r_{\min}})$, the $a$-part shifts by $\varepsilon\mathbb{Z}$ while the $r$-part steps by $\alpha \in [Q R_r/N, 2\varepsilon/\sqrt{b}] \gg \text{err}$, giving unresolved fraction $O(1/\sqrt{b} + T_1/b)$.
     - If $R_r \le N^{10} A\sqrt{L}\rho_q\Delta$: run **degree-$1$ scaled Auerbach** on $Q(q)/\rho_q \in \mathbb{R}^m$ ($O(r m \log N)$ bits). The $\rho_q$ cancels in $|\frac{1}{\rho_q}\sum \tilde{s}(q, A_i^{x_i})\tilde{v}(A_i^{x_i})| \le n A\sqrt{L}\Delta$, giving error $\ll \Delta \rho_q/N^{10}$ simultaneously for all $\rho_q < \rho_*$. Keeping $\rho_q$ in the **$k=2$** divided-difference upper bound $O(A^4 \Delta \rho_q/N^2) \ll \varepsilon/T^3$ ($T = N^{1/2}$) closes the case!

## 3. Minor Gaps / Required Clarifications
- **Value centering:** Must shift $\tilde{v}(z) = v(z) - v_{\min} \in [0,\Delta]$ before Taylor/Auerbach; otherwise numerator errors scale with $\max|v|$ instead of $\Delta$.
- **Sender-only values:** $O(nr/L)$ range union bound, $\rho=0$ sharing, and $O(r R \log N)$ Auerbach implicitly assume $v(z)$ depends only on sender $z$ (standard attention, unlike `repeated.md`'s $v(q,y)$).
- **Degree formula for $B \le N^{-\delta}$:** $d = O_c(\log N / \log(\log N / (1+B)))$ gives $d = \Theta(\log N/\log\log N)$ when $B = N^{-\delta}$; replace $1+B$ by $\max(B, N^{-1})$ to get constant $d = O_c(1/\delta)$.
- **$\rho = 0$ query:** Pre-quantize $\hat{f}_{\text{unif}}$ to $\varepsilon/4$ in $O(c\log N)$ bits before 1 GT ($O(\log^2 N)$ bits) per coordinate; include $t$ in leverage bound for the small-$\rho$ fix.

## 4. Sharper / Novel Refinements
- **Sharper $k, T$ exponent ($8\times$–$16\times$ gain):** Exact threshold $T^{k(k+1)/2} A^{O(k)} \ll N^{k-c}$ gives $T = N^{\frac{2(k-c)}{k(k+1)} - o(1)}$. Optimizing $k \approx 2c+1$ gives $T = N^{\frac{1}{2c+1}-o(1)}$ (vs $N^{1/(8k)} \approx N^{1/(16c+32)}$); for $c=1$, $k=2$ gives $T = N^{1/3-o(1)}$ (vs $N^{1/48}$).
- **Retain $\rho^{k-1}$ in upper bound:** $|f[j_0,\dots,j_k]| \le A^{O(k)}\Delta \rho^{k-1}/N^k$ immediately drops $k$ to $2$ whenever $\rho \le N^{-c-1}$, enabling the degree-$1$ Auerbach fix above.
- **Jarník bound for $c < 3$:** Convexity ($k=2$) alone yields $O(b^{2/3}(A^4 N^{c-2}\rho)^{1/3})$ near-grid points per line, so $c=2$ needs only $k=2$ (unresolved fraction $O(A^{4/3}(L/N)^{1/3})$).
- **No $A$-loss in Taylor remainder:** $w(q, U_0) e^\xi \le \max(w(q, U_0), w(q, z)) \le 1$.
