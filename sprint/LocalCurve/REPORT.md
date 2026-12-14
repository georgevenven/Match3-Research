# Local-Rank, Geometric Trimming, and Sharp Barriers for the `curvature.md` Polynomial Lower Bound

This report attacks the loose approximation-rank parameter $R$ in [curvature.md](../curvature.md) for Boolean Match3 modulo $N^4$ in the critical regime $m = O(\log N)$, $B = O(\log N)$ with arbitrary constants. All constructions, bounds, edge cases, and adversarial barriers are verified in [verify_localcurve.py](verify_localcurve.py) with full execution output in [transcript.txt](transcript.txt).

---

## 1. Executive Summary & Exact Phase Boundary

In `curvature.md`, the bound $r(C + r R) \ge N^{1 - o(1)}$ uses a global degree-$d$ Taylor approximation of $e^{s(q,z) - s(q,t)}$ on $[-B, B]$ requiring $B^{d-1}/d! \le N^{-40(a+1)}$ and $R = \binom{m+d}{d}$. This yields $W \ge N^{1/2 - o(1)}$ on the two coordinate axes ($m = o(\log N), B = O(\log N)$ and $m = O(\log N), B = o(\log N)$), but $R$ becomes $N^{\Omega(c_m + c_B)} \gg N$ when $m = c_m \ln N$ and $B = c_B \ln N$ with arbitrary constants $c_m, c_B$.

We establish a **complete dichotomy** separating what is unconditionally impossible from the strongest airtight extension:

1. **Obstruction 1 (Fixed-Target Upper Bound — Real 2-Layer Transformer):** On `curvature.md`'s fixed-target encoding ($t = -4K - n + 1$), an exact deterministic 2-layer position-free transformer with $H_1 = H_2 = 1$, $m_1 = \lceil 300 \ln N \rceil$, $B_1 = 4 \ln N$, $r = m_1$, sender-only values, $K_1 = 9$ grid ticks ($O(1)$ precision), and uniform Layer 2 ($B_2 = 0$, $\epsilon_2 = 1/(2N)$) solves Boolean Match3 with **zero error** and $W = O(\log^2 N)$ (§2.1, Test 1). Thus any lower bound for arbitrary constants $(c_m, c_B)$ **must** abandon fixed targets and use a random input-dependent target $t$.
2. **Obstructions 2a & 2b (Exact Sharpness of Both Axes for Black-Box Layer 2):** Even with a **random target** $t \sim \mathrm{Unif}(\mathbb{Z}_{N^4})$, correlated active variables $B_i^1 = -t - A_i^1$, arbitrary public filler symbols, and arbitrary random multiplicities summing to $N$, the **black-box Layer-2 communication paradigm** of `curvature.md` and [repeated.md](../repeated.md) is **mathematically false** for arbitrary $(c_m, c_B)$ at polynomial grid resolution $a \ge 1$:
   - **Obstruction 2a (Multi-Scale Bucket-Collision Barrier, $a \ge 1$):** For *any* fixed $c_m > 0$ and sufficiently large $c_B = c_B(c_m)$ (e.g., $c_m = 100, c_B = 6$), a randomized position-free Layer 1 with $H_1 = O(\log N)$ heads ($r = O(\log N)$), $m = c_m \ln N$, $B = c_B \ln N$, $v_h \in \{0, 1\}$, and $\epsilon = 1/N$ ($a = 1$) enables Alice to solve $n$-bit Disjointness from her own Layer-1 states alone with **0 false positives, error $\le 0.03$, and $C = 0$ bits** of Layer-2 communication for every $n \in [60, N/4]$ (§2.2, Test 2).
   - **Obstruction 2b (Krawtchouk PSD Full-Recovery Barrier, tiny $c_B > 0$):** Symmetrically, for *any* fixed $c_B > 0$ (even $c_B = 10^{-6}$!) and sufficiently large $c_m = c_m(c_B)$, a **single** head ($H_1 = 1$, $r = O(\log N)$ Rademacher values) on hypercube keys over $D = \lfloor n / (10 \ln N) \rfloor$ buckets has exact PSD lower bound $M \succeq \frac{1}{2} N^{-\delta} I_D$ via Krawtchouk level $k_0$, allowing Alice to uniquely recover Bob's entire $n$-bit string $y$ (up to $n = N^{0.99}$) at $a \ge 4 + 2 c_B$ with **$C = 0$ bits** (§2.3, Test 3).
3. **Master Positive Theorem (Trimmed Local-Rank + Sparse-Exception Curvature Bound):** Combining (i) random target $t$ with correlated active variables, (ii) a **two-interval intersection** (Regime-A bulk approximation + Regime-B constant-degree-$d_0$ Taylor around $s(q, t)$) that **removes $\rho$-scaling from the bulk** and cuts the required accuracy exponent by up to **$10\times$** (from $N^{-40(a+1)}$ to $N^{-(5a+3)}$ at $d_0 = 6$, or $N^{-(9a+5)}$ at $d_0 = 2$), (iii) **midpoint Chebyshev–Bessel** approximation on $[-B/2, B/2]$ with $e^{-L}$ normalization gain ($4\times$ smaller effective $B$), (iv) **global geometric trimming** of $\le \gamma n$ outlier sender slots, (v) **pairwise sparse exceptions** $\mathcal{E}_{\text{pair}}$ of uniform-pair density $p_{\text{pair}}$ plus **zero-cost self-attention spikes** via a public shift $\delta_q$, and (vi) FRPU noisy binary search inside HKLM point location, we prove (§3):
   $$\bigl(C + r R_+ \log^4(2N)\bigr)\cdot\left(\frac{r}{N^{1-\eta}} + p_{\text{pair}}\right) \;=\; \Omega_{a,\eta}(1), \qquad R_+ := R_{\mathrm{eff}} + \binom{m + d_0}{d_0}.$$
   This yields four sharp positive corollaries at $m = O(\log N), B = O(\log N)$ (§4):
   - **Geometrically trimmed sender clusters:** $M$ bulk clusters (after trimming a constant fraction $p_{\text{send}} \le c_{\mathrm{DISJ}}/400$ of outlier senders) with local $B_\alpha = o(\log N)$ or local intrinsic dimension $m_\alpha = o(\log N)$ give $W \ge N^{(1-\theta)/2 - o(1)}$ for $M = N^\theta$ ($\theta < 1$), and $W \ge N^{1/2 - o(1)}$ for $M = N^{o(1)}$.
   - **Self-attention & sparse/exact equality attention:** Arbitrary positive self-attention spikes cost **0 bits** ($W \ge N^{1/2 - o(1)}$); $D$-bucket equality attention with $B_{\text{bulk}} = o(\log N)$ gives $W \ge N^{1/2 - o(1)}$ for $D \ge N^{1/2}$.
   - **Pigeonhole-gap multi-head theorem:** For any constant $H_1 = O(1)$ heads with *arbitrary* codebook scales $D_1, \dots, D_{H_1} \in [1, N^4]$ (and $B_{\text{bulk}} = o(\log N)$), $\max(C, r) \ge N^{\frac{1}{2(H_1+1)} - o(1)}$ (and $W \ge N^{1/3 - o(1)}$ for $H_1 = 1$), tightly matching Obstruction 2a's need for $H_1 = \Theta(\log N)$ scales.
   - **Interior $(c_m, c_B)$ region:** Even with $M = 1, p_{\text{pair}} = 0$, the $8\times$ smaller degree $c_d$ unlocks an interior polynomial lower-bound region in the $(c_m, c_B)$ quadrant (Test 7).

| Regime ($m = c_m \ln N, B = c_B \ln N, a \ge 1$) | Model / Assumption | Status | Bound / Witness |
|---|---|---|---|
| Fixed target $t$, arbitrary $c_m, c_B$ | Real 2-layer transformer | **FALSE (Upper bound)** | $W = O(\log^2 N)$, $K_1 = 9$, error $0$ (Obs. 1) |
| Random $t$, arbitrary $c_m > 0$, large $c_B(c_m)$ | Black-box Layer-2 ($a \ge 1$) | **FALSE (Barrier)** | $C = 0$, $r = O(\log N)$, $0$ FP (Obs. 2a) |
| Random $t$, arbitrary $c_B > 0$, large $c_m(c_B)$ | Black-box Layer-2 ($a \ge 4+2c_B$) | **FALSE (Barrier)** | $C = 0$, $H_1=1, r = O(\log N)$ (Obs. 2b) |
| Random $t$, $M = N^\theta$ trimmed bulk clusters | Black-box Layer-2 (all $a \ge 1$) | **PROVED** | $W \ge N^{(1-\theta)/2 - o(1)}$ (Cor. 1) |
| Random $t$, $H_1 = O(1)$ equality heads (any $D_h$) | Black-box Layer-2 (all $a \ge 1$) | **PROVED** | $\max(C, r) \ge N^{\frac{1}{2(H_1+1)} - o(1)}$ (Cor. 2) |
| Random $t$, $M=1$, small $(c_m, c_B)$ ($\alpha_{\text{new}} < 1$) | Black-box Layer-2 (all $a \ge 1$) | **PROVED** | $W \ge N^{(1-\alpha_{\text{new}})/2 - o(1)}$ (Cor. 3) |

---

## 2. Unconditional Obstructions at $m = O(\log N), B = O(\log N)$

### 2.1 Obstruction 1: Exact 2-Layer Fixed-Target Upper Bound ($W = O(\log^2 N)$)

**Theorem 1 (Fixed-Target Equality-Attention Solver).** *Fix a target $t \in \mathbb{Z}_{N^4}$ (as in `curvature.md`, where $t = -4K - n + 1$ is input-independent). There exists a deterministic 2-layer position-free transformer with sender-only values solving Boolean Match3 modulo $N^4$ (with reuse allowed, or with distinct indices on `curvature.md`'s promise) with error $0$ and parameters:*
$$H_1 = 1,\quad m_1 = \lceil 300 \ln N \rceil,\quad B_1 = 4 \ln N,\quad r = m_1,\quad K_1 = 9,\quad H_2 = 1,\quad m_2 = 1,\quad B_2 = 0,\quad p_2 = \lceil \log_2(2N) \rceil.$$

*Proof.* By Hoeffding's inequality and a union bound over $\binom{N^4}{2} < N^8$ pairs, there exists a deterministic codebook $u: \mathbb{Z}_{N^4} \to \{\pm 1/\sqrt{m_1}\}^{m_1}$ with $m_1 = \lceil 300 \ln N \rceil$ such that $\langle u(z), u(z) \rangle = 1$ and $|\langle u(z), u(z') \rangle| \le 1/4$ for all $z \ne z' \in \mathbb{Z}_{N^4}$ (since $2 N^8 e^{-m_1/32} < 1$ for $N \ge 2$).

Define Layer 1 by $K(z) = u(z)$, $v(z) = u(z)$ (sender-only, $r = m_1$ scalar outputs), and $Q(q) = \frac{B_1}{2} u((-t - q) \bmod N^4)$ (valid as a local map because $t$ is fixed). For every receiver $q$ and sender $z$, $s(q, z) = \langle Q(q), K(z) \rangle \in [-B_1/2, B_1/2]$, so $\max_z s(q, z) - \min_z s(q, z) \le B_1 = 4 \ln N$. Put $p(q) := (-t - q) \bmod N^4$:
- **If $p(q)$ is present among the $N$ input rows:** $p(q)$ has weight $\ge e^{2 \ln N} = N^2$, while all other $\le N - 1$ rows have individual weight $\le e^{\frac{1}{2} \ln N} = N^{1/2}$ and total weight $\le N^{3/2}$. Hence the exact softmax mean $f(q) \in \mathbb{R}^{m_1}$ puts weight $\ge 1 - N^{-1/2}$ on $u(p(q))$, giving $\langle f(q), u(p(q)) \rangle \ge 1 - 2 N^{-1/2}$.
- **If $p(q)$ is absent:** Every input row $z_i \ne p(q)$ satisfies $\langle u(z_i), u(p(q)) \rangle \le 1/4$, so by convexity $\langle f(q), u(p(q)) \rangle \le 1/4$.

Round each coordinate of $f(q)$ with affine mesh $\epsilon_1 = \frac{1}{4\sqrt{m_1}}$ (range $2/\sqrt{m_1} = 8\epsilon_1$, i.e., $K_1 = 9$ ticks, $a = 1$). Then $|\langle \hat{f}(q) - f(q), u(p(q)) \rangle| \le \epsilon_1 \|u(p(q))\|_1 = 1/4$. Hence for $N \ge 100$:
$$\langle \hat{f}(q), u(p(q)) \rangle \ge 1 - 2 N^{-1/2} - 1/4 \ge 0.55 \quad\text{(present)}, \qquad \langle \hat{f}(q), u(p(q)) \rangle \le 0.50 \quad\text{(absent)}.$$
The local MLP at row $q$ outputs $\mathrm{hit}(q) := \mathbf{1}[\langle \hat{f}(q), u(p(q)) \rangle > 0.525] \in \{0, 1\}$ (on `curvature.md`'s encoding, all partners are distinct from $q$ and $t$, so $\exists i: \mathrm{hit}(z_i) = 1 \iff$ Match3 holds). Layer 2 at target $t$ takes a uniform average ($B_2 = 0$) of $\mathrm{hit}(z_i)$ with mesh $\epsilon_2 = 1/(2N)$, distinguishing $0$ from $\ge 1/N$ with zero error. $\square$

*(Verified in Test 1: 30/30 YES and 30/30 NO instances solved with 0 errors; `min_YES = 0.8562` vs `max_NO = 0.2479`.)*

---

### 2.2 Obstruction 2a: Bucket-Collision Barrier on Random Target ($a \ge 1, C = 0$)

Now suppose the reduction uses a **random target** $t \sim \mathrm{Unif}(\mathbb{Z}_{N^4})$, correlated active variables $B_i^1 = -t - A_i^1$, arbitrary public filler symbols $U_1, \dots, U_L$, and arbitrary multiplicities summing to $N$, with a public option table $(A_i^0, A_i^1, B_i^0, B_i^1)_{i=1}^n$ (all symbols distinct off $O(n^2/N^4)$) and $n \in [60, N/4]$.

**Theorem 2 (Multi-Scale Bucket-Collision Barrier).** *Fix any constant $c_m > 0$. There exists a constant $c_B = c_B(c_m)$ (e.g., $c_m = 100, c_B = 6$) and a randomized position-free first layer (coins $\omega$ independent of the input and public symbols) with $H_1 = 100$ heads (or $H_1 = 100 \lceil \log_2 N \rceil$ heads simultaneously covering all $n \in [60, N/4]$), $m_1 = \lceil c_m \ln N \rceil$, $B_1 = c_B \ln N$, $r = H_1$, sender-only values $v_h \in \{0, 1\}$, and affine rounding mesh $\epsilon = 1/N$ ($a = 1$) such that:*
*Given Alice's own Layer-1 states $\{\hat{f}_h(A_i^{x_i})\}_{i \in [n], h \in [H_1]}$ (plus public symbols, multiplicities, $\omega$, and $x$), Alice alone solves $n$-bit Disjointness with **$C = 0$ bits of communication**, **zero false positives** on disjoint inputs, and error $\le 0.03$ on intersecting inputs.*

*Proof.* By the Chabauty–Shannon–Wyner spherical packing bound, for any $c_m > 0$ setting $\delta := \frac{1}{2} e^{-2/c_m} \in (0, 1/2)$ yields $D = 2n \le N/2$ unit vectors $u_1, \dots, u_D \in \mathbb{S}^{m_1 - 1}$ with $\max_{j \ne j'} \langle u_j, u_{j'} \rangle \le 1 - \delta$ (for $c_m \ge 100$, random $u_j \in \{\pm 1/\sqrt{m_1}\}^{m_1}$ give $\max_{j \ne j'} |\langle u_j, u_{j'} \rangle| \le 1/4$, i.e. $\delta = 3/4$). Take $B_1 := \frac{9}{2\delta} \ln N$ (for $\delta = 3/4$, $B_1 = 6 \ln N$). For each head $h \in [100]$ independently (using $\omega$):
- Draw a uniform random hash $h_k: \mathbb{Z}_{N^4} \to [D]$ and uniform $v_k: \mathbb{Z}_{N^4} \to \{0, 1\}$.
- Set $K_k(z) = u_{h_k(z)}$, $Q_k(q) = B_1 u_{h_k(q)}$ (shifted so spread $\le B_1$ on $\langle u_j, u_{j'} \rangle \in [-1, 1]$ by halving or adding a constant; using nonnegative Gram shift gives in-bucket weight $e^{B_1}$ vs off-bucket weight $\le e^{(1-\delta) B_1} = e^{B_1} N^{-9/2}$).

Call bucket $j_1 = h_k(B_i^1)$ a **clean witness** for index $i$ ($x_i = 1$) in head $k$ if:
1. $j_1$ contains **no** other Bob option ($B_{i'}^b$ for $i' \ne i$, nor $B_i^0$);
2. $j_1$ contains at least one active Alice symbol $A_\ell^{x_\ell}$;
3. The known public+Alice multiplicity in $j_1$ satisfies $M_{\mathrm{pA}, j_1} \le 4 N / n$;
4. $|v_k(B_i^1) - \mu_{\mathrm{pA}, j_1}| \ge 1/2$, where $\mu_{\mathrm{pA}, j_1} := V_{\mathrm{pA}, j_1} / M_{\mathrm{pA}, j_1} \in [0, 1]$.

Note that all four conditions depend **only** on public data, $\omega$, and Alice's $x$ (never on $y$). On a clean witness bucket $j_1$:
- Total off-bucket weight across all $N$ rows is $\le N \cdot e^{B_1} N^{-9/2} = e^{B_1} N^{-7/2}$, while in-bucket weight is $\ge M_{\mathrm{pA}, j_1} e^{B_1} \ge e^{B_1}$.
- **If $y_i = 0$:** No Bob symbol lands in $j_1$, so $|f_k(A_\ell^{x_\ell}) - \mu_{\mathrm{pA}, j_1}| \le N^{-7/2} \ll \epsilon = 1/N$. Therefore $\bigl|\hat{f}_k(A_\ell^{x_\ell}) - \lfloor (\mu_{\mathrm{pA}, j_1} - a_0)/\epsilon \rfloor\bigr| \le 1$ (for any affine offset $a_0$).
- **If $y_i = 1$:** $B_i^1$ contributes multiplicity $c^* \ge 1$ to $j_1$, shifting $f_k(A_\ell^{x_\ell})$ by
  $$|f_1 - f_0| \;=\; \frac{c^* |v_k(B_i^1) - f_0|}{M_{\mathrm{pA}, j_1} + c^* + O(N^{-7/2})} \;\ge\; \frac{0.49}{2 \max(M_{\mathrm{pA}, j_1}, c^*)/c^*} \;\ge\; \frac{0.49\,n}{8 N} \;>\; \frac{n}{20 N} \;\ge\; 3\epsilon \qquad (n \ge 60).$$
  Thus $\bigl|\hat{f}_k(A_\ell^{x_\ell}) - \lfloor (\mu_{\mathrm{pA}, j_1} - a_0)/\epsilon \rfloor\bigr| \ge 2$!

Alice outputs $1$ iff some $(k, i)$ with $x_i = 1$ has a clean witness bucket with tick deviation $\ge 2$.
- **Disjoint inputs:** Every $i$ with $x_i = 1$ has $y_i = 0$, so Alice outputs $1$ with probability **$0$** (zero false positives).
- **Intersecting inputs ($x_{i^*} = y_{i^*} = 1$):** Per head, (1) holds w.p. $(1 - \frac{1}{2n})^{2n-1} \ge e^{-1}$, (2) holds w.p. $1 - (1 - \frac{1}{2n})^n \ge 1 - e^{-1/2}$ (independent of (1) since active Alice symbols are distinct from Bob options), (3) holds w.p. $\ge 1/2$ by excluding the $\le D/4$ symbols of multiplicity $> 4N/D$ and applying Markov to the rest, and (4) holds w.p. $\ge 1/2$ since $\max(|0 - \mu|, |1 - \mu|) \ge 1/2$ for every $\mu \in [0, 1]$ and $v_k(B_{i^*}^1)$ is independent of $\mu_{\mathrm{pA}, j_1}$. Combining gives clean-witness probability $\ge 0.035$ per head; across $H_1 = 100$ independent heads, failure is $\le (1 - 0.035)^{100} < 0.03$. Covering all dyadic scales $D \in \{2^7, 2^8, \dots, N/2\}$ simultaneously uses $H_1 = 100 \lceil \log_2 N \rceil$ heads. $\square$

*(Remark: Even if $B_i^0$ were private to Bob, replacing $v_k \in \{0, 1\}$ by a random codebook $v_k(z) = u_{\mathrm{id}}(z) \in \{\pm 1/\sqrt{m_2}\}^{m_2}$ at $a = 2, r = O(\log^2 N)$ yields the same $C = 0$ barrier. Verified in Test 2: 0/20 false positives, 20/20 detections at $a = 1$.)*

---

### 2.3 Obstruction 2b: Krawtchouk PSD Full-Recovery Barrier (Arbitrarily Small $c_B > 0$)

**Theorem 3 (Krawtchouk PSD Barrier for Tiny $c_B$).** *Fix any constant $c_B > 0$ (arbitrarily small) and $\delta \in (0, 1/4)$. There exists $c_m = c_m(c_B, \delta)$ such that for $m_1 = \lceil c_m \ln N \rceil$, $B_1 = c_B \ln N$, $H_1 = 1$, $r = \lceil 100 \ln N \rceil$ i.i.d. Rademacher value coordinates $v^{(c)}: \mathbb{Z}_{N^4} \to \{-1, +1\}$, and $a \ge 4 + 2 c_B$, Alice uniquely recovers Bob's entire $n$-bit input $y \in \{0, 1\}^n$ (up to $n = N^{0.99}$) from her Layer-1 states with $C = 0$ bits and error $o(1)$.*

*Proof.* Set $D := \lfloor n / (10 \ln N) \rfloor$. Draw a uniform hash $h: \mathbb{Z}_{N^4} \to [D]$ and i.i.d. hypercube keys $u_1, \dots, u_D \in \{\pm 1/\sqrt{m_1}\}^{m_1}$, setting $K(z) = u_{h(z)}$, $Q(q) = B_1 u_{h(q)}$. With probability $1 - D e^{-10\ln N} \ge 1 - N^{-8}$, every bucket $j \in [D]$ contains at least one active Alice row, so Alice observes the rounded $D \times r$ matrix $\hat{F}$ of all $D$ bucket softmax means to accuracy $\epsilon = N^{-a}$.

The $D \times D$ kernel matrix $M_{j, j'} = \exp(B_1 \langle u_j, u_{j'} \rangle)$ has the **exact Fourier/Krawtchouk PSD expansion**:
$$M \;=\; \cosh^{m_1}\!\left(\frac{B_1}{m_1}\right) \sum_{k=0}^{m_1} \tanh^k\!\left(\frac{B_1}{m_1}\right) M^{(k)}, \qquad M^{(k)} := \sum_{|S|=k} \chi_S(u)\chi_S(u)^\top \succeq 0.$$
Choose $\kappa > 0$ small enough that $|\kappa \ln(e c_B / \kappa)| \le \delta/2$, then $c_m$ large enough that $k_0 := \lceil \kappa \ln N \rceil$ satisfies $P_{k_0} := \binom{m_1}{k_0} \ge N^3 \gg D^2$. Since $\mathbb{E}[M^{(k_0)}_{j, j'}] = 0$ and $\operatorname{Var}(M^{(k_0)}_{j, j'}) = P_{k_0}$ for $j \ne j'$, we have $\mathbb{E}\|P_{k_0}^{-1} M^{(k_0)} - I_D\|_F^2 = D(D-1)/P_{k_0} \le N^{-1}$, so by Markov, $\|P_{k_0}^{-1} M^{(k_0)} - I_D\|_{\mathrm{op}} \le 1/2$ w.p. $1 - 4/N$. Dropping all levels $k \ne k_0$ (all PSD!) yields
$$M \;\succeq\; \cosh^{m_1}(B_1/m_1)\tanh^{k_0}(B_1/m_1) M^{(k_0)} \;\succeq\; \frac{1}{2} P_{k_0} \tanh^{k_0}(B_1/m_1)\, I_D \;\succeq\; \frac{1}{2} N^{-\delta} I_D.$$
For any candidate $y' \in \{0, 1\}^n$ with implied bucket denominator vector $\lambda(y') = M(m_{\mathrm{pA}} + m_B(y'))$ and Bob value matrix $V_B(y')$, define the residual $R(y') := \operatorname{diag}(\lambda(y')) \hat{F} - M(V_{\mathrm{pA}} + V_B(y'))$. For the true $y$, $\|R(y)\|_F \le \sqrt{Dr} Z_{\max} \epsilon \le \sqrt{Dr} N^{1 + c_B - a}$. For any $y' \ne y$ at Hamming distance $k \ge 1$, put $\alpha_j := (\lambda_j' - \lambda_j)/\lambda_j$. Then
$$R(y') - R(y) \;=\; \operatorname{diag}(\alpha) M V_{\mathrm{pA}} + \bigl[\operatorname{diag}(\alpha) M V_B - M(V_B' - V_B)\bigr] + O(\sqrt{Dr} Z_{\max}\epsilon),$$
which is a linear operator $L_{y, y'}$ acting on the independent Rademacher matrix $[V_{\mathrm{pA}}; V_B]$. Let $s \ge \Omega(\min(k, D))$ be the number of buckets where $y'$ and $y$ differ, and set $\tau := \frac{1}{4} N^{-1.5 - c_B - \delta}$. Let $S_\alpha := \{j : |\alpha_j| \ge \tau\}$:
- If $|S_\alpha| \ge s/4$: by Cauchy interlacing, $M_{S_\alpha, S_\alpha} \succeq \frac{1}{2} N^{-\delta} I_{|S_\alpha|}$, so $\operatorname{diag}(\alpha_{S_\alpha}) M_{S_\alpha, :} \Sigma_{\mathrm{pA}}$ contributes at least $s/4$ singular values $\ge \frac{1}{2} \tau N^{-\delta}$.
- If $|S_\alpha| < s/4$: by singular-value interlacing on $T = [D] \setminus S_\alpha$, $M_{T, :} \Sigma_{\Delta B}$ retains at least $\frac{3}{4} s$ singular values $\ge \frac{1}{2} N^{-\delta}$, while $\|\operatorname{diag}(\alpha_T) M_{T, :} \Sigma_B\|_{\mathrm{op}} \le \tau N^{1.5 + c_B} = \frac{1}{4} N^{-\delta}$; Weyl's inequality leaves $\ge \frac{3}{4} s$ singular values $\ge \frac{1}{4} N^{-\delta}$.

Hence $L_{y, y'}$ always has $\Omega(\min(k, D))$ singular values $\ge \frac{1}{8} N^{-1.5 - c_B - 2\delta} \gg N^{1 + c_B - a}$ (for $a \ge 4 + 2c_B$). Across $r = \lceil 100 \ln N \rceil$ independent Rademacher columns, anti-concentration gives failure probability $e^{-\Omega(r \min(k, D))} \ll \binom{n}{k}^{-1} N^{-10}$, so a union bound over all $2^n - 1$ false strings $y'$ ensures Alice recovers $y$ uniquely with $C = 0$. $\square$

*(Verified in Test 3: exact Fourier error $6.2 \times 10^{-14}$; at $B = 0.5$ with $e^B = 1.65 \ll D = 20$, $\lambda_{\min}(M) = 0.2024 \ge \lambda_{\min}(M^{(2)}) = 0.0906$; exact recovery over all $2^{10}$ strings with $8375\times$ separation.)*

---

## 3. Master Positive Theorem: Trimmed Local-Rank + Sparse-Exception Curvature Bound

We now prove the strongest airtight positive extension of `curvature.md`, replacing global Taylor rank $R$ with trimmed local approximation rank $R_{\mathrm{eff}}$ plus sparse exceptions, tightening the required accuracy exponent up to $10\times$, and defeating Obstruction 1 via a random target.

### 3.1 Setup & Random-Target Correlated Input Distribution

Assume the model of `curvature.md`: $N$ position-free input rows modulo $M = N^4$, repetitions allowed (reuse or distinct indices), Boolean Match3 at one designated target row correct w.p. $\ge 2/3$ on every input, coins $\omega$ independent of input, arbitrary local maps, $r$ total first-layer scalar head outputs with dot-product dimension $\le m$ and sender-only values $v_c(z)$, affine per-coordinate rounding with $\max_z v_c(z) - \min_z v_c(z) \le N^a \epsilon$ and $\max_z s_h(q, z) - \min_z s_h(q, z) \le B \le a \ln N$ ($a \ge 1$ fixed), and remaining one-target communication cost $C \ge 1$.

Reduce $n$-bit non-disjointness on $(x, y) \in \{0, 1\}^n \times \{0, 1\}^n$ with $S = 2n + 1 \le N/2$:
- **Public symbols (independent of $\omega, x, y$):** Draw $t \sim \mathrm{Unif}(\mathbb{Z}_{N^4})$ and i.i.d. $A_i^0, A_i^1, B_i^0 \sim \mathrm{Unif}(\mathbb{Z}_{N^4})$ ($i = 1, \dots, n$). Set $B_i^1 := (-t - A_i^1) \bmod N^4$. Let $\mathcal{C} := \{t\} \cup \{A_i^0, A_i^1, B_i^0, B_i^1\}_{i=1}^n$ ($4n+1$ formal candidate symbols).
- **Correctness & accidental hits:** Any common $1$ ($x_i = y_i = 1$) gives $A_i^1 + B_i^1 + t \equiv 0 \pmod{N^4}$. Every other formal pair $(u, v)$ (including reuse $u = v$ or collisions $u = v$ violating distinctness) constrains an independent uniform element mod $N^4$ to at most $3$ values (since $\gcd(2, N^4) \le 2, \gcd(3, N^4) \le 3$). By a union bound over $\le 10 n^2$ pairs, the accidental-hit or symbol-coincidence probability is at most $30 n^2 / N^4 \le 30 / N^2$ (verified in Test 5).
- **Exact pairwise marginal uniformity:** For every candidate $q \in \mathcal{C}$ and every candidate sender $z \in \mathcal{C}$ belonging to any slot **other than $q$'s own slot** (including $q = A_i^1, z = B_i^1$, since $t$ is independent of $A_i^1$!), $(q, z)$ has the **exact law of $\mathrm{Unif}(\mathbb{Z}_{N^4}^2)$** (verified exhaustively in Test 5).
- **Public variable multiplicities (independent of $\omega, \mathcal{C}, x, y$):** Set $b = \lfloor N/S \rfloor - 1$, draw i.i.d. $c_0, \dots, c_{S-1} \sim \mathrm{Unif}(\{0, \dots, b\})$, place $1 + c_j$ copies of each actual slot $j$ ($2n$ private slots and $1$ target slot), and fill the remaining $N - \sum_{j=0}^{S-1}(1 + c_j) \ge 0$ rows with extra copies of $t$ (with one copy of $t$ at the designated target position).

### 3.2 Trimmed Bulk Decomposition, Two-Interval Intersection & Zero-Cost Self-Spikes

Fix $\omega$ and $\mathcal{C}$ (both public). For each head $h$, define the **publicly normalized weight**:
$$\widetilde{W}_h(q, z) := e^{s_h(q, z) - s_{\max, h}(q)} \in [N^{-a}, 1], \qquad s_{\max, h}(q) := \max_{z' \in \mathcal{C}} s_h(q, z').$$

**Definition (Trimmed $(R_{\mathrm{eff}}, \gamma, p_{\mathrm{pair}}, \eta_0)$-Decomposition).** Let $d_0 \in \{2, 6\}$ be fixed, and define the Regime-B cutoff and Regime-A accuracy requirement:
$$(\rho_*, \eta_0) \;:=\; \begin{cases} \left(\frac{1}{500} N^{-(6a+2)},\; \frac{1}{5\cdot 10^5} N^{-(9a+4)}\right) & \text{if } d_0 = 2, \\[6pt] \left(\frac{1}{2} N^{-(2a + 2/5)},\; \frac{1}{2000} N^{-(5a + 12/5)}\right) & \text{if } d_0 = 6. \end{cases}$$
A tape $\omega$ admits a trimmed $(R_{\mathrm{eff}}, \gamma, p_{\mathrm{pair}}, \eta_0)$-decomposition if, given $(\omega, \mathcal{C})$:
1. *(Global geometric trimming)* There is a public set $E_{\mathrm{glob}} \subseteq [2n]$ of at most $\gamma n$ trimmed private slots (covering, e.g., any outlier sender set $\mathcal{E}_{\mathrm{send}} \subseteq \mathbb{Z}_{N^4}$ of density $p_{\mathrm{send}} \le \gamma/4$).
2. *(Pairwise sparse exceptions)* There is a public exception relation $\mathcal{E}_{\mathrm{pair}}^{(\omega)} \subseteq \mathbb{Z}_{N^4}^2$ with $\Pr_{(q,z)\sim\mathrm{Unif}(\mathbb{Z}_{N^4}^2)}[(q, z) \in \mathcal{E}_{\mathrm{pair}}^{(\omega)}] \le p_{\mathrm{pair}}$. For each candidate $q \in \mathcal{C}$, let $E_{\mathrm{pair}}(q)$ be the set of private slots $i \ne \mathrm{slot}(q)$ having an option $z \in \{z_i^0, z_i^1\}$ with $(q, z) \in \mathcal{E}_{\mathrm{pair}}^{(\omega)}$, and put $E_q^{\mathrm{rev}} := E_{\mathrm{glob}} \cup E_{\mathrm{pair}}(q)$.
3. *(Low-rank bulk + optional positive self-spikes)* For every head $h$, there is a public rank-$R_{\mathrm{eff}}$ factorization $\widehat{W}_h(q, z) = \sum_{\alpha=1}^{R_{\mathrm{eff}}} \phi_{h,\alpha}(q)\psi_{h,\alpha}(z)$ such that for all $q \in \mathcal{C}$ and all $z \in \mathcal{C}$ from slots $i \notin E_q^{\mathrm{rev}}$:
   - If $z \ne q$, then $|\widetilde{W}_h(q, z) - \widehat{W}_h(q, z)| \le \eta_0$.
   - If $z = q$ (self-pair at $q$'s own slot $i_q = \mathrm{slot}(q) \notin E_q^{\mathrm{rev}}$), either $|\widetilde{W}_h(q, q) - \widehat{W}_h(q, q)| \le \eta_0$, OR $(q, q)$ is a **positive self-spike** satisfying $\delta_q := \widetilde{W}_h(q, q) - \widehat{W}_h(q, q) \ge 0$ and $\widetilde{W}_h(q, z_{i_q}^{1-b}) + \delta_q - \widetilde{W}_h(q, t) \ge 2\rho_*$ (which holds automatically whenever $s_h(q, q) \ge \max_{z \in \mathcal{C}_{\mathrm{bulk}}} s_h(q, z) + 2$!).

**Algebraic Subtraction & Self-Spike Shift (One Global Vector).** Let $E_{\mathrm{rev}} := E_{\mathrm{glob}} \cup \bigcup_{q \in \mathcal{C}} E_{\mathrm{pair}}(q)$. Once the parties reveal all private bits in $E_{\mathrm{rev}}$, the exact active symbol $z_i$ is publicly known for every $i \in E_q^{\mathrm{rev}}$. For each candidate $q \in \mathcal{C}$, coordinate $c$ of head $h$, and threshold $\theta$, define the **Regime-A interval** with center and radius:
$$C_A(q, c, \theta) \;:=\; \sum_{\alpha=1}^{R_{\mathrm{eff}}} \phi_{h,\alpha}(q)\bigl(S_{h,\alpha}^{(v_c)} - \theta S_{h,\alpha}^{(1)}\bigr) \;-\; \sum_{i \in E_q^{\mathrm{rev}}} (1+c_i)\widehat{W}_h(q, z_i)(v_c(z_i)-\theta)$$
$$\qquad\qquad\qquad +\; \sum_{i \in E_q^{\mathrm{rev}}} (1+c_i)\widetilde{W}_h(q, z_i)(v_c(z_i)-\theta) \;+\; c_t^{\mathrm{tot}} \widetilde{W}_h(q, t)(v_c(t)-\theta) \;+\; (1+c_{i_q})\delta_q (v_c(q) - \theta)\mathbf{1}_{\mathrm{self}}(q),$$
$$R_A(q, c, \theta) \;:=\; \eta_0 \left(\bigl(S^{(|v_c - v_c(t)|)} - \sum_{i \in E_q^{\mathrm{rev}}} (1+c_i)|v_c(z_i) - v_c(t)|\bigr) + |v_c(t)-\theta|\sum_{i \notin E_q^{\mathrm{rev}}} (1+c_i)\right),$$
where $S_{h,\alpha}^{(1)} := \sum_{i=1}^{2n}(1+c_i)\psi_{h,\alpha}(z_i)$, $S_{h,\alpha}^{(v_c)} := \sum_{i=1}^{2n}(1+c_i)\psi_{h,\alpha}(z_i) v_c(z_i)$, and $S^{(|v_c - v_c(t)|)} := \sum_{i=1}^{2n}(1+c_i)|v_c(z_i) - v_c(t)|$ are **global additive statistics** (identical for all $q$!). Simultaneously, define the **Regime-B interval** (omitted when $\mathbf{1}_{\mathrm{self}}(q) = 1$) using degree-$d_0$ Taylor $T_{d_0}(x) = \sum_{j < d_0} x^j/j!$ of $e^{x_z}$ ($x_z := s_h(q, z) - s_h(q, t)$) with nonnegative polynomial error $E_z^{(0)} := N^a x_z^{d_0}/d_0!$, which is linear in $O(r \binom{m + d_0}{d_0})$ global statistics.

A comparison $(q, c, \theta)$ is **settled** if **either** the Regime-A interval $[C_A - R_A, C_A + R_A]$ or the Regime-B interval settles the sign ($\mathrm{lo} \ge 0 \Rightarrow \text{true}$, $\mathrm{hi} < 0 \Rightarrow \text{false}$); otherwise it is **unresolved**.

**Lemma 1 (Exact Soundness & $\rho$-Proportional Accuracy Without Bulk $\rho$-Scaling).**
1. *For every **active** candidate $q$ (and $q = t$), both Regime-A and Regime-B intervals contain the exact signed numerator $\sum_{i=1}^N \widetilde{W}_h(q, z_i)(v_c(z_i) - \theta)$ (respectively, with $e^{x_{z_i}}$ for Regime B).*
2. *For every **inactive** candidate $q$ with $\mathbf{1}_{\mathrm{self}}(q) = 1$, the Regime-A interval contains the exact signed numerator of a valid positive-weight Möbius mean $f_{\mathrm{shift}}(c)$ with weights in $[N^{-a}, 2]$, values in $[v_{\min}, v_{\max}]$, and weight spread $\tilde{\rho}_q \ge 2\rho_*$.*
3. *For every candidate $q$ (active or inactive), if $(q, c, \theta)$ is unresolved then $\Delta > 0$, $\rho_q > 0$, and:*
   $$|f(q) - \theta| \;\le\; \frac{\rho_q \Delta}{200 N^{2a + 2}} \;=:\; \lambda \qquad \text{(with } f = f_{\mathrm{shift}}, \rho_q = \tilde{\rho}_q \text{ if inactive with self-spike).}$$

*Proof.* (1) When $q$ is active ($z_{i_q} = q$), the global sum contains $(1+c_{i_q})\widehat{W}_h(q, q)$, so adding $(1+c_{i_q})\delta_q = (1+c_{i_q})(\widetilde{W}_h(q, q) - \widehat{W}_h(q, q))$ replaces $\widehat{W}_h(q, q)$ by exact $\widetilde{W}_h(q, q)$ with zero error on slot $i_q$; every other slot $i \notin E_q^{\mathrm{rev}}$ has error $\le \eta_0$, and every $i \in E_q^{\mathrm{rev}}$ is exact. Regime B is exact by Lagrange remainder since $|x_z| \le a \ln N$.
(2) When $q = A_{i_q}^b$ is inactive ($z_{i_q} = A_{i_q}^{1-b} \ne q$) and $\mathbf{1}_{\mathrm{self}}(q) = 1$, adding $(1+c_{i_q})\delta_q \ge 0$ at value $v_c(q) \in [v_{\min}, v_{\max}]$ produces a positive-weight Möbius mean whose effective slot-$i_q$ weight is $\widetilde{W}_h(q, A_{i_q}^{1-b}) + \delta_q \in [N^{-a}, 2]$, differing from $\widetilde{W}_h(q, t)$ by $\ge 2\rho_*$, so $\tilde{\rho}_q \ge 2\rho_*$.
(3) If $\Delta = 0$: at $\theta = v_c(t)$, $R_A = 0$ (settled); at $\theta \ne v_c(t)$, $|C_A| \ge (N^{1-a} - \eta_0 N)|v_c(t) - \theta| > \eta_0 N |v_c(t) - \theta| = R_A$ (settled). If $\rho_q = 0$: Regime B has $x_z \equiv 0 \Rightarrow$ radius $0$ (settled). Now suppose $\rho_q \Delta > 0$:
- **Case $\rho_q \ge \rho_*$ (including inactive self-spikes):** Regime A is unresolved, so dividing $2 R_A$ by $\widetilde{Z} \ge N^{1-a}$ and using $|v_c(t) - \theta| \le \Delta + |f - \theta|$ gives $|f - \theta| \le 2 N^a \eta_0 (2\Delta + |f - \theta|) \implies |f - \theta| \le 5 N^a \eta_0 \Delta \le \frac{\rho_* \Delta}{200 N^{2a+2}} \le \lambda$.
- **Case $0 < \rho_q < \rho_*$:** Every actual slot satisfies $|x_{z_i}| \le N^a \rho_q$ by the mean value theorem for $\ln$. Regime B has $E_{\max}^{(0)} \le N^a (N^a \rho_q)^{d_0}/d_0!$, giving $|f - \theta| \le 5 N^a E_{\max}^{(0)} \Delta = \frac{5 N^{(d_0+2)a}}{d_0!} \rho_q^{d_0} \Delta \le \frac{\rho_q \Delta}{200 N^{2a+2}} = \lambda$ by our choice of $\rho_*$ for both $d_0 = 2$ and $d_0 = 6$. $\square$

*(Verified in Test 4 with exact `Fraction` arithmetic at $\rho_q = 4\times 10^{-50}, 0$ and $\Delta = 0$, and in Test 6 across 13,065 checks with 0 violations on both active and inactive self-spike candidates.)*

### 3.3 Möbius Integer Rigidity, Communication Protocol & Master Theorem

**Theorem 4 (Master Trimmed Local-Rank + Sparse-Exception Curvature Bound).** *Under the model of §3.1, fix $d_0 \in \{2, 6\}$ and suppose that with probability $\ge 1 - \frac{1}{200}$ over the network coins $\omega$ (for every fixed input), the first layer admits a trimmed $(R_{\mathrm{eff}}, \gamma, p_{\mathrm{pair}}, \eta_0)$-decomposition with $\gamma \le c_{\mathrm{DISJ}}/20$. Put $R_+ := R_{\mathrm{eff}} + \binom{m + d_0}{d_0}$. Then for every fixed $\eta > 0$,*
$$\bigl(C + r R_+ \log^4(2N)\bigr)\cdot\left(\frac{r}{N^{1-\eta}} \;+\; p_{\mathrm{pair}}\right) \;=\; \Omega_{a,\eta}(1).$$

*Proof.* Let $c_{\mathrm{DISJ}} n$ be Razborov's public-coin communication lower bound for $n$-bit non-disjointness at error $2/5$. Assume for contradiction that $(C + r R_+ \log^4(2N))(\frac{r}{N^{1-\eta}} + p_{\mathrm{pair}}) \le c'$ for sufficiently small $c' = c'(a, \eta) > 0$. Set $n := \lceil c_0(C + r R_+ \log^4(2N)) \rceil$ for a sufficiently large constant $c_0 = c_0(a)$, so $2n + 1 \le N/2$, $r n \le c' c_0 N^{1-\eta}$, and $20 n^2 p_{\mathrm{pair}} \le \frac{c_{\mathrm{DISJ}}}{1000} n$. Execute the following public-coin protocol on $(x, y)$:

1. **Public sampling & exception revelation:** Draw $(\omega, \mathcal{C}, c)$ publicly. Compute $E_{\mathrm{rev}} = E_{\mathrm{glob}} \cup \bigcup_{q \in \mathcal{C}} E_{\mathrm{pair}}(q)$. By exact pairwise marginal uniformity (§3.1), conditioned on a good $\omega$, $\mathbb{E}_{\mathcal{C}}[|\bigcup_q E_{\mathrm{pair}}(q)| \mid \omega] \le (4n+1)(4n) p_{\mathrm{pair}} \le 20 n^2 p_{\mathrm{pair}} \le \frac{c_{\mathrm{DISJ}}}{1000} n$. If $|E_{\mathrm{rev}}| > \frac{c_{\mathrm{DISJ}}}{10} n$, abort and output $0$ (by Markov, probability $\le 1/50$, since $|E_{\mathrm{glob}}| \le \frac{c_{\mathrm{DISJ}}}{20} n$). Otherwise reveal all bits in $E_{\mathrm{rev}}$ ($\le \frac{c_{\mathrm{DISJ}}}{10} n$ bits).
2. **HKLM Point Location with FRPU Comparisons:** There are $Q = O(n r (N^a + 1))$ affine forms (endpoints of Regime A and Regime B) in $p = O(r R_+)$ global additive statistics $v_A(x) + v_B(y) \in \mathbb{R}^p$. By Hopkins–Kane–Lovett–Mahajan (Theorem 1.5), all $Q$ signs (including zero) are determined with tree error $\le 1/1000$ using $T_{\mathrm{tree}} = O_a(r R_+ \log^3(2N))$ linear sign queries. Each query compares two private subtotals (each taking $\le 2^n$ values, hence rank bit-length $n + 2 \le N$) via the rank + FRPU noisy binary search protocol of [direct-product.md](../direct-product.md) (line 38) at per-query error $\frac{1}{1000 T_{\mathrm{tree}}}$, costing $O(\log(2N))$ bits per query. Total HKLM cost is $O_a(r R_+ \log^4(2N)) \le \frac{c_{\mathrm{DISJ}}}{10} n$ bits (by choice of $c_0$), with comparison error $\le 1/1000$.
3. **Möbius Rigidity & Capped Exact Repairs:** Fix $(x, y, \omega, \mathcal{C})$ off the $30/N^2$ accidental-hit event; $c_0, \dots, c_{S-1} \in \{0, \dots, b\}$ are independent of everything so far. At every candidate $q$ and coordinate $c$, any unresolved cut satisfies $|f - \theta| \le \lambda = \frac{\rho_q \Delta}{200 N^{2a+2}}$. Check all three Möbius rigidity conditions of `curvature.md`:
   - $\lambda / \epsilon \le \frac{N^a}{200 N^{2a+2}} = \frac{1}{200 N^{a+2}} < 1/3$ (at most 1 unresolved cut per $(q, c)$);
   - $2\lambda < \frac{\Delta}{2 N^{1+2a}}$ and $4\lambda < \frac{\Delta \rho_q}{4 N^{2+2a}}$ (first and second divided differences remain strictly nonzero after snapping hits to grid integers $z_j$);
   - On any four hits, replacing $y_j = (f(j) - a_*)/\epsilon$ by $z_j$ changes the $4\times 4$ determinant $\det(1, j, y_j, j y_j) = 0$ by at most $48 N^2 (N^a + 2)\lambda/\epsilon \le 48 N^2 (2 N^a)/(200 N^{a+2}) = 0.48 < 1$, forcing the integer determinant to vanish identically.
   - *(Note: For inactive self-spike candidates with weight upper bound $2$ instead of $1$, dividing all weights by $2$ rescales $Z(j) \in [\frac{1}{2} N^{1-a}, N]$, losing at most a factor of $8$ in $f[i,j,k]$, which is absorbed by $200 > 128$!)*

   By `curvature.md`'s signed-divisor bound on $(\gamma j + \delta)(\gamma z_j - \alpha) = \gamma\beta - \alpha\delta \ne 0$, every progression covering a valid point has $\le N^{o(1)}$ hits, so each $(q, c)$ is unresolved with probability $\le N^{o(1)} n / N$. Cap repairs at $K_{\mathrm{cap}} := \lfloor \frac{c_{\mathrm{DISJ}} n}{10 c_{\mathrm{FRPU}} \log(2N)} \rfloor$ FRPU comparisons ($\le \frac{c_{\mathrm{DISJ}}}{10} n$ bits, error $\le 1/1000$). By Markov, repair-cap overflow occurs with probability $O(N^{o(1)} r n \log(2N)/N) = o(1)$.
4. **Final Layer-2 Simulation:** On the good event, both parties know $t$'s exact first-layer state and each party knows all of its own active rows' exact first-layer states. Running the remaining one-target simulation costs $C \le \frac{c_{\mathrm{DISJ}}}{10} n$ bits (error $\le 1/100$).

Total communication is $\le 0.4\, c_{\mathrm{DISJ}} n < c_{\mathrm{DISJ}} n$, while total error is at most:
$$\frac{1}{3} + \frac{1}{200} + \frac{1}{50} + \frac{1}{100} + \frac{3}{1000} + \frac{30}{N^2} + o(1) \;=\; 0.3713 + o(1) \;<\; \frac{2}{5},$$
contradicting Razborov's lower bound. $\square$

---

## 4. Concrete Breakthrough Corollaries at $m = O(\log N), B = O(\log N)$

### 4.1 Elementary Midpoint Chebyshev–Bessel Bound ($4\times$ Smaller Effective $B$)

**Lemma 2 (Cluster-Centered Chebyshev–Bessel Approximation).** *Let a sender cluster $C_\alpha \subseteq \mathcal{C}$ have bulk score range $[s_{q,\alpha}^{\mathrm{mid}} - L, s_{q,\alpha}^{\mathrm{mid}} + L]$ at receiver $q$, with $L \le B_\alpha / 2$ and $s_{q,\alpha}^{\mathrm{mid}} + L \le s_{\max}(q)$. Approximate $\widetilde{W}(q, z) = e^{s_{q,\alpha}^{\mathrm{mid}} - s_{\max}(q)} e^{s(q,z) - s_{q,\alpha}^{\mathrm{mid}}}$ by $\widehat{W}_\alpha(q, z) := e^{s_{q,\alpha}^{\mathrm{mid}} - s_{\max}(q)} P_{d-1}(s(q, z) - s_{q,\alpha}^{\mathrm{mid}})$, where $P_{d-1}(x) = I_0(L) + 2\sum_{k=1}^{d-1} I_k(L) T_k(x/L)$ is the degree-$(d-1)$ Chebyshev truncation. Then for every $d \ge \max(2, L)$:*
$$\sup_{z \in C_\alpha} |\widetilde{W}(q, z) - \widehat{W}_\alpha(q, z)| \;\le\; 4 \, e^{-L}\, \frac{(L/2)^d}{d!}\, \exp\!\left(\frac{L^2}{4(d+1)}\right).$$

*Proof.* Since $e^{s_{q,\alpha}^{\mathrm{mid}} - s_{\max}(q)} \le e^{-L}$, $|T_k| \le 1$, and $I_k(L) = \sum_{j=0}^\infty \frac{(L/2)^{k+2j}}{j!(k+j)!} > 0$, term-by-term comparison gives $I_{k+1}(L)/I_k(L) \le \frac{L}{2(k+1)} < \frac{1}{2}$ for all $k \ge d \ge L$, so $2\sum_{k \ge d} I_k(L) \le 4 I_d(L)$. Using $(d+j)! \ge d!(d+1)^j$ gives $I_d(L) \le \frac{(L/2)^d}{d!} \exp(\frac{L^2}{4(d+1)})$. $\square$

*(Verified to 60-digit precision in Test 4: `max(actual/bound) = 0.7175 <= 1.0` across all $L \in [0.2, 12]$.)*

### 4.2 Corollary 1: Geometrically Trimmed Sender Clusters

Suppose that on each tape $\omega$, after globally trimming an outlier sender set $\mathcal{E}_{\mathrm{send}}$ of density $\le c_{\mathrm{DISJ}}/400$ (or any $\le \frac{c_{\mathrm{DISJ}}}{20} n$ sampled private slots) and pairwise exceptions of density $p_{\mathrm{pair}}$, the remaining bulk sender keys partition into $M$ clusters $C_1, \dots, C_M$ such that within each cluster $C_\alpha$, either:
- Local score spread $B_\alpha = o(\log N)$ with local dimension $m_\alpha = O(\log N)$ (taking $d_\alpha = O_a(\frac{\log N}{\log(2 + \log N / (1 + B_\alpha))}) = o(\log N)$ in Lemma 2), **or**
- Local intrinsic dimension $m_\alpha = o(\log N)$ with arbitrary $B_\alpha = O(\log N)$ (taking $d_\alpha = O_a(\log N)$), **or**
- Sublinear local spread $B_\alpha \le N^{-\beta}$ with unrestricted $m_\alpha$ (taking constant $d_\alpha = O_a(1/\beta)$).

Then $R_{\mathrm{eff}} \le \sum_{\alpha=1}^M \binom{m_\alpha + d_\alpha - 1}{d_\alpha - 1} = M \cdot N^{o(1)}$ (while $d_0 = 6$ adds only $\binom{m+6}{6} = O(\log^6 N)$ when $m = O(\log N)$, or $d_0 = 2$ adds $O(m^2)$). By Theorem 4:
- For $M = N^{o(1)}$ and $p_{\mathrm{pair}} \le N^{-1/2}$: **$W \ge N^{1/2 - o(1)}$** (even with global $m = O(\log N)$ and global $B = O(\log N)$ of arbitrary constants, separated across cluster centers!).
- For polynomially many clusters $M = N^\theta$ ($\theta < 1$) and $p_{\mathrm{pair}} \le N^{-(1-\theta)/2}$: **$W \ge N^{(1-\theta)/2 - o(1)}$**.

### 4.3 Corollary 2: Equality / Codebook Attention, Self-Attention & Pigeonhole-Gap Multi-Head Bound

1. **Self-attention spikes ($s_h(q, q)$ arbitrarily large within spread $B \le a \ln N$, bulk $B_{\mathrm{bulk}} = o(\log N)$):** Handled at $p_{\mathrm{pair}} = 0$, $R_{\mathrm{eff}} = N^{o(1)} \implies W \ge N^{1/2 - o(1)}$.
2. **Large-codebook / exact equality attention ($D$-bucket equality with $B_{\mathrm{bulk}} = o(\log N)$, $p_{\mathrm{pair}} = 1/D$):** For $D \ge N^{1/2}$ (including unique-symbol equality $D = N^4$), $W \ge N^{1/2 - o(1)}$.
3. **Pigeonhole-Gap Multi-Head Theorem (Arbitrary Scales $D_1, \dots, D_{H_1} \in [1, N^4]$):** Suppose Layer 1 has $H_1$ heads where head $h$ is $D_h$-bucket equality attention ($B_{\mathrm{bulk}} = o(\log N)$, arbitrary $B = O(\log N)$ on matches, arbitrary $D_h \in [1, N^4]$). Sort $\{1, N\} \cup (\{D_1, \dots, D_{H_1}\} \cap (1, N))$ as $1 = x_0 \le x_1 \le \dots \le x_k \le x_{k+1} = N$ ($k \le H_1$). By pigeonhole, some gap satisfies $x_{j+1}/x_j \ge N^{1/(H_1 + 1)}$. Assign all heads with $D_h \le x_j$ to **Cluster mode** ($R_{\mathrm{eff}, h} = D_h N^{o(1)} \le x_j N^{o(1)}$) and all heads with $D_h \ge x_{j+1}$ to **Sparse-Exception mode** ($p_{\mathrm{pair}, h} = 1/D_h \le 1/x_{j+1}$). Plugging $R_+ \le x_j N^{o(1)}$ and $p_{\mathrm{pair}} \le H_1 / x_{j+1}$ into Theorem 4 gives:
   $$\bigl(C + r x_j N^{o(1)}\bigr)\cdot\left(\frac{r}{N^{1-\eta}} + \frac{H_1}{x_{j+1}}\right) \;=\; \Omega(1) \;\implies\; \max(C, r) \;\ge\; N^{\frac{1}{2(H_1 + 1)} - o(1)},$$
   and for $H_1 = 1$, balancing $D \le N^{1/3}$ vs $D > N^{1/3}$ gives **$W \ge N^{1/3 - o(1)}$ uniformly over all $D \in [1, N^4]$**. This explains sharply why Obstruction 2a needed $H_1 = \Theta(\log N)$ dyadic scales!

### 4.4 Corollary 3: Tightened Interior $(c_m, c_B)$ Polynomial Region

Even for unstructured single-cluster bilinear attention ($M = 1, p_{\mathrm{pair}} = 0$) with $m = c_m \ln N$ and $B = c_B \ln N$, combining Lemma 2 ($c_L = c_B / 2$) with Regime-B ($d_0 = 6 \Rightarrow \eta_0 \approx N^{-(5a + 2.4)}$) lowers the required degree constant $c_d$ from $c_d \ln(c_d / (e c_B)) \ge 40(a+1)$ to:
$$c_L + c_d \ln\!\left(\frac{2 c_d}{e c_L}\right) - \frac{c_L^2}{4 c_d} \;\ge\; 5a + 2.5,$$
cutting $c_d$ by **$\sim 8\times$** and yielding $W \ge N^{(1 - \alpha(c_m, c_B))/2 - o(1)}$ whenever $\alpha(c_m, c_B) := (c_m + c_d) H_e\!\left(\frac{c_d}{c_m + c_d}\right) < 1$ (e.g., at $a = 1$: $(c_m, c_B) = (0.20, 1.00)$ improves from $\alpha_{\mathrm{old}} = 1.218$ [DEAD] to $\alpha_{\mathrm{new}} = 0.803 \implies W \ge N^{0.099}$; $(0.20, 2.00)$ improves from $1.260$ to $0.848 \implies W \ge N^{0.076}$; Test 7).

---

## 5. Beyond Black-Box Layer 2: Why Actual 2-Layer Transformers Still Resist Obstruction 2

Obstructions 2a & 2b break the **black-box Layer-2 communication model** because Alice is allowed to combine her knowledge of $x_{i^*}$ (at row $i^*$) with the Layer-1 state $\hat{f}_h(A_\ell^{x_\ell})$ of a *different* row $\ell \ne i^*$ that happened to share a random hash bucket with $B_{i^*}^1$. In an **actual** 2-layer position-free transformer, row $A_\ell^{x_\ell}$ only sees $(A_\ell^{x_\ell}, \hat{f}(A_\ell^{x_\ell}))$ — it does *not* know $x_{i^*}$ or the public symbols in its bucket — and Layer 2 only aggregates rows into a single target $t$. Consequently, overcoming Obstructions 2a & 2b for unrestricted $(c_m, c_B)$ requires moving **outside** the black-box Layer-2 communication abstraction and exploiting the **row-by-row locality** of Layer 2 (e.g., via number-in-hand / row-factored additive Layer-2 models rather than arbitrary 2-party protocols on Alice's pooled Layer-1 states).

---

## 6. Verification Summary

All 7 test suites in [verify_localcurve.py](verify_localcurve.py) passed cleanly (full log in [transcript.txt](transcript.txt)):
- **Test 1 (Obstruction 1):** 30/30 YES and 30/30 NO fixed-target Match3 instances solved with 0 errors (`min_YES = 0.8562` vs `max_NO = 0.2479`, $K_1 = 9$).
- **Test 2 (Obstruction 2a):** 0/20 false positives and 20/20 detections on random-target correlated Match3 at $a = 1$ ($\epsilon = 1/N$) with $C = 0$.
- **Test 3 (Obstruction 2b):** Krawtchouk identity verified to $6.2 \times 10^{-14}$; at $B = 0.5$ ($e^B = 1.65 \ll D = 20$), $\lambda_{\min}(M) = 0.2024 \ge \lambda_{\min}(M^{(2)}) = 0.0906$; exact recovery over $2^{10}$ strings with $8375\times$ residual separation.
- **Test 4 (Chebyshev–Bessel & Regime A $\cap$ B):** 60-digit verification (`max(actual/bound) = 0.7175 <= 1.0`); exact `Fraction` test at $\rho_q = 4\times 10^{-50}$ confirms Regime A fails while Regime B ($d_0 = 2$) settles cleanly; $\rho_q = 0, \Delta = 0$ ties exact.
- **Test 5 (Random-Target Embedding):** Exact exhaustive pairwise uniformity mod 16; accidental-hit rate $0.00080 \le 0.00286$ over 5,000 trials mod $32^4$.
- **Test 6 (End-to-End Master Protocol):** 13,065 soundness checks with 0 violations across clusters + global trimming + sparse pair exceptions + 28 active and 28 inactive self-spike shifts (0 bits revealed), plus exact $4\times 4$ Möbius determinant check.
- **Test 7 (Phase Diagram):** Confirms $\sim 8\times$ smaller $c_d$, 5 newly unlocked interior $(c_m, c_B)$ points, and pigeonhole-gap exponents.
