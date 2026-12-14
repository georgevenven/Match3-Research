# Audit of `piecewise.md` and Binary Input Embeddings at Dimension $O(\log N)$ with Unbounded Logits

## Executive Summary

1. **Strict audit of `sprint/piecewise.md`:** **Sound.** Every step—parameter compatibility in (1)–(2), assigned receivers (including public reference receivers and repeated formal slots), growing-$k$ rational/logarithmic polynomial approximations and composite degree $D_0$, private-rank binary search with adaptive paths and ties, and all external affine-grid rounding/zero-margin/tiny-$(\rho, G)$ curvature bounds—checks out. Only minor exposition tightening points are noted.
2. **Binary input embeddings with query-key dimension $d = O(\log N)$ and unbounded logits—explicit falsifications:** Matching on aligned subcubes and product weights **cannot** in general get beyond arbitrary lookup for unbounded (or even $\Theta(\log N)$-spread) binary embeddings:
   - **Falsification 1 (Isolated tag / fixed target):** A 2-layer network with $H_1=H_2=1, r_1=r_2=1, d=4\log_2 N$ solves Match3 at any fixed target $t$ on **every** input via exact lookup.
   - **Falsification 2 (Target-independent universal carry-free subcube solver):** One fixed bilinear binary head $s_1(x,y)=-\Lambda\sum_{j=0}^{d-1}\gamma_j(2x_j-1)(2y_j-1)$, $v_1(y)=y$, followed by $z(x)=(x+\hat y(x))\bmod M$ and one Layer-2 lookup head solves **every** carry-free aligned-subcube non-disjointness instance (whenever $|F|>2|\bar F|$ or $d_H(c_A,c_B)\ge d_H(c_A,t|_{\bar F})$) with zero false positives on all inputs, without hard-coding $t, F, c_A, c_B$.
   - **Falsification 3 (Kronecker rank explosion & bounded-spread code solver):** Even at bounded spread $B=O(\log N)$ ($\alpha=\Theta(1)$ on $m=\Omega(\log N)$ bits), the product-weight kernel $K=K_1^{\otimes m}$ has normalized squared singular values distributed exactly as $\mathrm{Binomial}(m, p_\alpha)$ ($p_\alpha=\frac{\tanh^2\alpha}{1+\tanh^2\alpha}$), forcing $\varepsilon$-approximate rank $\ge 2^{h_2(p_\alpha)m - O(\sqrt{m})}$ ($2^{0.999m}$ at $\alpha=2$). On a complement-paired distance-separated code of size $N^2$, constant $\alpha=15$ ($B=O(\log N)$) already solves Match3 with $H_1=H_2=1, r_1=r_2=1$.
   - **Falsification 4 (Subset-collapse & cross-party argmax barriers):** Every subset $G_B\subseteq\{0,1\}^d$ of size $K$ embeds $I_K$ in product weights as $\Lambda\to\infty$. Without group collapse, any $T\ge 0$ public symbols and any receiver assignment partition $R=R_1\sqcup R_2$ incur at least $\frac{(2n+T)n}{T+n}\ge n$ expected cross-party argmax hits.
3. **Positive actual Match3 lower bound (heavy-sparse aligned subcubes):** Aligned subcubes and product weights **do** yield an actual Match3 lower bound $r(C+r)\ge N^{1-\eta}$ ($W\ge N^{1/2-o(1)}$) with **no value-spacing assumption** whenever logits are completely unbounded (even nonlinear) on $\bar F$ (up to $d-m\approx 3\log_2 N$ fixed bits) plus at most $s=O(1)$ receiver-, read-, and tape-varying unbounded bits inside $F$, and L1 logit sum $B_{\text{light}}=o(\log N)$ on the remaining bits of $F$. This pinpoints the exact phase transition at $B_{\text{light}}=o(\log N)$ vs $\Theta(\log N)$ (or growing heavy support).

All claims are backed by runnable pure-stdlib numerical tests in `sprint/DigitEmbedding/verify_digit_embedding.py` (9/9 suites passing).

---

## 1. Strict Independent Audit of `sprint/piecewise.md`

We checked every assumption, inequality, and edge case in `sprint/piecewise.md` (with its dependencies `opposite.md`, `curvature.md`, and `interactive_depth.md`).

### 1.1 Parameter Compatibility and Corollaries (1)–(2)
With $F = C + r + k$, $\ell = \ln(2N)$, $n = \lceil c_0(C + (r+k)\ell^{20})\rceil$, $T = \lceil r\ell^8\rceil$, $J = \lceil(rPk+r^2)\ell^{20}\rceil$, and (1) assuming $rF \le N^{1-\eta}$ and $rPkF \le N^{4-\eta}$:
- $rn = O(rF\ell^{20}) \le N^{1-\eta+o(1)} = o(N)$, even after an $N^{o(1)}$ curvature factor.
- Since $r \le F$ and $rF \le N^{1-\eta}$, we have $r \le N^{1/2}$, so $r^2 F \le N^{3/2-\eta} \ll N^{4-\eta}$. Hence $Jn = O((rPk+r^2)F\ell^{40}) \le N^{4-\eta+o(1)} = o(N^4)$, giving $b_0/n = \Omega(N^4/(Jn)) \to \infty$ and $T \le n = o(b_0)$.
- $T^2/J = O(\ell^{-4}) = o(1)$.
- $S = 2n+2T+1 = O(n) = o(N)$, so $b = \lfloor N/S\rfloor - 1 = \Omega(N/n) \to \infty$, and expected repair cost $N^{o(1)} rnS/N = N^{o(1)} rn^2/N = n \cdot N^{-\eta+o(1)} = o(n)$.
- For $L_0$ ReLU/leaky-ReLU layers of widths $O(W)$ on a scalar input, each layer subdivides each affine interval into at most $O(W)$ pieces, giving $P = O(W^{L_0})$ and $k=1$. With $r\le W$ and $F=O(W\log^2 N)$, $rPkF = O(W^{L_0+2}\log^2 N)$ yields $W\ge N^{\min(1/2,\,4/(L_0+2))-o(1)}$, confirming the square-root exponent through $L_0=6$.

### 1.2 Assigned Receivers, Exchangeability, and Public Slots (Section 1)
- **Assigned receivers:** Alice owns her $2n$ private candidate alternatives plus her $T$ public reference receivers; Bob owns his $2n$ private candidate alternatives plus his $T$ public reference receivers; the target state is computed publicly. Because the final-layer simulation (`interactive_depth.md`) only requires each source's first-layer state on its assigned side and a public target state, assigning each party's public reference rows to that party is valid.
- **Exchangeability with priorities and repeats:** Adding the prospective private group $G$ with an independent continuous priority $\pi_0$ to the $T$ i.i.d. reference draws yields $T+1$ exchangeable pairs; deleting index $0$ preserves both $z$ (maximizing $(W,\pi)$) and $s$ (maximizing $(D,\pi)$) unless index $0$ is one of those two indices, so failure probability is $\le 2/(T+1)$ even with repeated reference draws.
- **Independence across alphabets:** For any fixed candidate receiver $x$ in Alice's alphabet (private or public reference), its expected exception count $e_x$ averages over Bob's independent draws and the tape, giving $\mathbb{E}[e_x]=O(\ell^{-8})$. Conditioning on avoiding public-public sums (probability $1 - O(T^2/J) = 1-o(1)$, since conditioning on $G_A, G_B$ and one reference leaves at most $3$ forbidden choices of the opposite reference group) preserves the $O(\ell^{-8})$ average over the four lists (two private groups and two public reference lists). Deleting public labels from the retained half of $G_A, G_B$ leaves $\Omega(b_0)$ labels since $T = o(b_0)$, and $G_A+G_B$ has $< 2b_0$ sums, yielding $\ge 3n$ disjoint complementary pairs.
- **Formal slots with repeated reference labels:** Each of the $S=2n+2T+1$ formal slots receives independent $1+c_i$ copies. Duplicate reference labels simply sum their formal multiplicities linearly; in Section 5, pairs of identical labels have $(w_i-w_j, w_i v_i - w_j v_j)=(0,0)$ and are never selected as basis or extremal directions, while formal counts along any zero-sum progression keep the filler target count constant.

### 1.3 Growing $k$ across Sections 1, 2, and 3
- **Section 1 exception count ($O(Pk)$):** Each of the $P$ pieces has at most $3k$ complex roots (score denominator, value denominator, and numerator of $v_y-v_z$ unless identically zero). For any root $\zeta\in\mathbb{C}$, $|c-\operatorname{Re}\zeta|\le |c-\zeta|\le 4b_0$ excludes at most $9$ consecutive groups of width $b_0$. On each piece, $s_x'$ has degree $O(k)$ and $(\log D_y)' = s_x' + v_y'/(v_y-v_z)$ has numerator/denominator degree $\le 4k$; cutting at poles, zeros of $v_y-v_z$ (handling kinks of $|v_y-v_z|$), and zeros of $s_x'$ and $(\log D_y)'$ (handling constant portions where derivatives vanish identically) leaves $O(k)$ monotone or constant intervals per piece, so ternary signs vary on $O(Pk)$ groups.
- **Section 2.1 Cauchy bound (growing $k$):** On a non-exceptional group, $|u|=|(y-c)/b_0| < 1/2 < 1$ and every denominator root satisfies $|\alpha_j| > 4$. On $|u|\le 2$, $|Q(c)/Q(c+b_0 u)| \le 2^k$; on $|u|\le 1$, $|Q(c)/Q(c+b_0 u)| \ge (4/5)^k$ (in fact $(8/9)^k$ on $|u|\le 1/2$). By Cauchy's formula on $|z|=2$, the degree-$M$ Taylor tail is at most $2^k\cdot 2^{-M}$, giving relative error $\le (5/2)^k 2^{-M} \le \xi^2$ for $M = \lceil k\log_2(5/2) + (80a+480)\log_2 N\rceil = O_a(k+\ell)$ (implied constant independent of $k$). Multiplying by the exact shifted numerator $P(c+b_0 u)/Q(c)$ preserves exact zeros and yields degree $O_a(k+\ell)$.
- **Section 2.2 log-difference bound:** For real $u\in[-1/2,1/2]$ and complex roots $|\alpha_j|>4$, $\operatorname{Re}\log(1-u/\alpha_j)$ has series tail $\le 2k\sum_{m>M} 8^{-m} \le k\cdot 8^{-M} \le \xi^2$ for $M = O_a(\ell)$ (since $k\le N$ by (1)), and magnitude $O(k)$ on $G$.
- **Section 2 max-volume basis & eq. (3):** Projecting to a maximal independent row subset gives $|\alpha_j(y)|\le 1$ by Cramer's rule, $|\beta_j|\le N$, and bit cost $O_a((k+\ell)\ell^2)$ once for the entire layer. For $|P_0(y)-U_y|\le \xi|U_y|$ ($\xi\le 1/2$), $|U_y-P_0(y)|\le 2\xi|P_0(y)|\le 2(D_0+1)\xi B_{P_0}$, yielding total error $\le (2N+1)(D_0+1)\xi B_{P_0} \le 4N(D_0+1)\xi B_{P_0}$.
- **Section 3 Nearby & Distant with growing $k$:**
  - *Nearby:* On $[-\Delta-1, 1]$, $h(u)=\int_0^1 e^{tu}\,dt$ satisfies $h(u)\ge \frac{1}{2(1+\Delta)}$ on $[-\Delta,0]$ and $0<h'(u)\le e/2$. Taylor degree $O_a(\ell)$ gives relative error $O(\Delta^2\xi^2)\le \xi$ and composite degree $O_a((k+\ell)\ell)\le D_0$. Using $W_z|e^U-1|\le 2e^\Delta\rho W_y$ (checking $\rho<1/2$ and $\rho\ge 1/2$ separately) and $D_0=O_a(N\ell^2)$ gives $E_\theta \le N^{-4a-14}\rho R_\theta^*$.
  - *Distant:* Although $s_x(y)-s_x(y_*)$ and $\log|v_y-v_z|-\log|v_{y_*}-v_z|$ can each vary by $\Theta(k)$, their sum $g_y=\log(D_y/D_s)$ lies in $[-\Delta,0]$! Since $s_x(y)-s_x(y_*)$ has pointwise relative error $\xi^2$ and magnitude $O(k+\Delta)$ at every $y\in G$, its additive error is $O((k+\Delta)\xi^2)\ll 1$, keeping $\tilde g(y)\in[-\Delta-1,1]$. Exponentiating via Taylor degree $O_a(\ell)$ gives relative error $O(e^\Delta(k+\Delta+1)\xi^2)\le \xi$ and composite degree $O_a((k+\ell)\ell)\le D_0$. Since $\rho\ge 1/2$ and $D_s\le 2R_\theta$, adding $3Ne^{-\Delta}R_\theta$ satisfies (4), with exact zero radius if $R_\theta=0$.

### 1.4 Private Ranks and Adaptive Binary Search (Section 4)
We checked every possible circularity or adaptivity failure:
- **Public list length and forced path:** The candidate receiver list ($2n+T$ labels), exception/branch tests, and grid threshold list per receiver (at most $\lfloor N^a\rfloor + 3$ cuts, independent of $X,Y$) are completely public. Hence the sorted endpoint list length $M_{\text{list}}\le 4N^{a+1}$ is public.
- **Well-defined enumeration of $U_t$:** After the non-interactive Section 2 messages $(M_A, M_B)$ are public, given any forced search path $(o_1,\dots,o_{t-1})\in\{<,=,>\}^{t-1}$, the deterministic midpoint index $\mathrm{mid}_t$ is public. Alice's comparison value $a_t(X) = L(X; M_B)[\mathrm{mid}_t]$ is a deterministic real function of $X\in\{0,1\}^n$ computable by Bob for every $X$; Bob's value $b_t(Y)=V_B(Y)$ is computable by Alice for every $Y\in\{0,1\}^n$. Both parties compute the identical finite union $U_t$ of size $\le 2^{n+1}$, assign exact tie-preserving integer ranks in $[0, 2^{n+1})$ ($n+1 \le n+2$ bits), and compare via public-coin prefix-equality binary search in $O(\log n) = O(\ell)$ rounds at $O_c(\ell)$ bits/round ($O_c(\ell^2)$ bits/comparison, error $\le N^{-c}$).
- **Adaptivity:** Conditioning on $(X,Y)$, tape, and counts, the intended error-free execution makes at most $O_a(r\ell + n)\le N^2$ comparisons (before the cap). By the chain rule using fresh coins at each step, the probability that any step errs along the intended path is $\le N^{2-c} = o(1)$.
- **Essentiality of shared $v_y$:** Grouping all nearby receivers into two binary searches per read depends critically on $V_B = \sum_{\text{priv}} m_y v_y$ being independent of Alice's receiver $x$.

### 1.5 Rounding Assumptions and Zero-Margin Edge Cases (Section 5)
- **External floor only:** The proof relies on exact real softmax means followed by an external affine-grid floor (with receiver-, read-, and tape-dependent $\epsilon_x, a_{0,x}$). Internal rounding of normalized weights is explicitly outside scope.
- **Exact zero radius and ties:** When $\rho=0$, constancy of $W_y$ vs $W_z, e^{-\Delta}W_z$ on $G$ guarantees the Nearby branch with $U_y=0$, so $P_0(y_j)=0$ on every basis column and $E_\theta=0$. When $G=0$, (120) forces $f=\theta=v_0$, giving $v_{y_j}=\theta$ (Nearby) and $R_\theta=D_s=0$ (Distant), again $E_\theta=0$. Whenever $E_\theta=0$, lower and upper endpoints agree (including exact equality), requiring no repair.
- **Tiny positive $\rho, G$:** Along a qualifying progression, $|f[i,j]|\ge G/(8N^2)$ and $|f[i,j,k]|\ge \rho G/(16N^3)$, while snapping within $\lambda=\rho G N^{-2a-6}$ perturbs them by at most $2\lambda$ and $4\lambda$, where $\rho G$ cancels identically. The $4\times 4$ determinant perturbation is $O(N^2(N^a+2)\lambda/\epsilon) = O(N^{-4}) < 1$, preserving exact integer vanishing.
- **Minor exposition notes (non-fatal):** (i) On $G$, $|u| < 1/2$ rather than $|u|\le 1$ (stronger); (ii) including endpoints of grid cells meeting a range of length $N^a\epsilon$ can yield $\lfloor N^a\rfloor + 3$ cuts when $N^a\notin\mathbb{Z}$ (still $O(N^a)$); (iii) in $n=\lceil c_0(C+(r+k)\ell^{20})\rceil$, $c_0$ only needs to dominate $1/c_{\text{disj}}$ for $C$, since $O_{a,c}((r+k)\ell^3)=o((r+k)\ell^{20})$.

---

## 2. Explicit Falsifications for Binary Input Embeddings ($d = O(\log N)$, Unbounded Logits)

Let $M = N^4$ (for clarity take $M = 2^d$, $d = 4\log_2 N$, or $d=\lceil\log_2 M\rceil$), with binary input embedding $\mathrm{bits}(y)=(y_0,\dots,y_{d-1})\in\{0,1\}^d$. Linear keys $k_h(y)=K_h\mathrm{bits}(y)$ yield affine scores $s_h(x,y) = c_h(x) + \alpha_h(x)\cdot\mathrm{bits}(y)$ and **product weights** $W_y = e^{c_h(x)}\prod_{j=0}^{d-1} w_{h,j}(x)^{y_j}$.

We show via four explicit falsifications that matching on aligned subcubes and product weights **cannot** overcome arbitrary lookup in the unrestricted unbounded-logit (or even $B=\Theta(\log N)$) regime.

### Falsification 1: Isolated Fixed-Target Exact Lookup ($H_1=H_2=1, r_1=r_2=1$)
**Proposition 1.** *For any fixed target $t\in\mathbb{Z}_M$, there is a 2-layer position-free binary-embedding network with $H_1=H_2=1$, $r_1=r_2=1$, key/query dimension $d=\lceil\log_2 M\rceil=O(\log N)$, linear $k_1(y)=2\mathrm{bits}(y)-1$, linear $v_1(y)=y$ (range $M=N^4$, $\epsilon=1$, $a=4$), and unbounded logits, that solves Match3 at target $t$ **exactly on every input** in $\mathbb{Z}_M^N$.*

**Proof.** Set $\gamma_j = 1 + 2^{-j-2}$ ($0\le j<d$) and
$$q_1(x) = \Lambda\cdot\bigl(\gamma_j(2(-t-x\bmod M)_j - 1)\bigr)_{j=0}^{d-1}.$$
Because the perturbations $2^{-j-2}$ are strictly super-decreasing, $y\mapsto q_1(x)\cdot k_1(y)$ is **strictly injective** on $\{0,1\}^d$ with minimum distinct gap $\ge \Lambda\cdot 2^{-d}$, uniquely maximized at $b^*=(-t-x)\bmod M$. For $\Lambda > 2^{d+2}\ln(4NM)$, the exact softmax mean $f_1(x)$ lies within $1/4$ of the unique argmax $y^*\in\{x_1,\dots,x_N\}$, so external floor $\hat y(x)=\lfloor f_1(x)+1/2\rfloor$ recovers $y^*$ exactly. Row $x$ outputs $\mathbb{I}[\hat y(x)=b^*]$, and Layer 2 takes a single uniform average at row $t$ ($C=O(\log^2 N)$). $\square$

*Consequence:* Any communication reduction that fixes a single target $t$ before fixing the network (an isolated tag instance) is completely falsified for binary embeddings with $d=O(\log N)$ and unbounded logits.

### Falsification 2: Universal Target-Independent Bilinear Carry-Free Subcube Solver
Even when $q_1(x)$ is restricted to be **purely linear in $\mathrm{bits}(x)$** and **completely independent of $t, F, c_A, c_B$**, aligned carry-free subcube matching still collapses to $1$ head per layer.

**Proposition 2.** *Consider the single fixed 2-layer network ($H_1=H_2=1, r_1=r_2=1, d=\log_2 M$):*
- *Layer 1 (purely bilinear):* $s_1(x,y) = -\Lambda\sum_{j=0}^{d-1}\gamma_j(2x_j-1)(2y_j-1)$, $v_1(y)=y$, $\hat y(x)=\lfloor f_1(x)+1/2\rfloor$, local MLP $z(x)=(x+\hat y(x))\bmod M$.
- *Layer 2:* At target row $t$, lookup $(-t)\bmod M$ among $\{z(x_i)\}$ via $q_2(t)=\Lambda\gamma\odot(2\mathrm{bits}(-t\bmod M)-1)$, $k_2(h_i)=2\mathrm{bits}(z_i)-1$, $v_2(h_i)=z_i$; output $\mathbb{I}[\lfloor f_2(t)+1/2\rfloor = (-t)\bmod M]$.

*Then:*
1. *On **every** input in $\mathbb{Z}_M^N$, the network has **zero false positives** (since $\hat y(x_i)$ is an actual input symbol).*
2. *On **every** carry-free aligned-subcube non-disjointness instance ($S_A=c_A+\{0,1\}^F$, $S_B=c_B+\{0,1\}^F$, $c_A\ne c_B$, $a_j+b_j=1$ on $F$, $t=-(c_A+c_B+\sum_{j\in F}2^j)\bmod M$) whose pairs avoid the Hamming ball of radius $|\bar F|$ around $1-t|_F$ (which is $1-o(1)$ of $S_A$ whenever $|F|>2|\bar F|$, or all of $S_A$ whenever $d_H(c_A,c_B)\ge d_H(c_A,t|_{\bar F})$), the network solves Match3 **exactly**, with no knowledge of $t, F, c_A, c_B$.*

**Proof.** For $a\in S_A$, every $a'\in S_A$ agrees with $a$ on $\bar F$ (contributing $-\Lambda\sum_{\bar F}\gamma_j$), whereas $b\in S_B$ disagrees on at least one bit of $\bar F$ ($c_A\ne c_B$) and achieves the unique strict maximum $+\Lambda\sum_F\gamma_j$ on $F$. Hence $s_1(a,b) > s_1(a,y)$ for all $y\in (S_A\cup S_B)\setminus\{b\}$. Outside the ball of radius $|\bar F|$ around $1-t|_F$, $b$ also beats $t$. Thus $\hat y(a)=b$ iff $b$ is present, giving $z(a)=(a+b)\bmod M = (-t)\bmod M$ iff a matched pair is present, which Layer 2 detects at row $t$. $\square$

*(Remark: As verified numerically in Suite 2, this universal network fails on carry-heavy general Match3 where $-t-a$ is uncorrelated with bitwise complement $\bar a$.)*

### Falsification 3: Kronecker Approximate-Rank Explosion & Bounded-Spread Code Solver
Can a product-weight communication protocol still work at **moderate** logit magnitude $\alpha = \Theta(1)$ (spread $B = O(\log N)$) on an aligned subcube $\{0,1\}^F$ of dimension $m = |F| \ge \log_2(3n)$? **No.**

**Proposition 3 (Exact Kronecker Spectrum).** *For $K(\sigma, y) = \prod_{j\in F} e^{\alpha \sigma_j(2y_j-1)}$ ($\sigma\in\{-1,+1\}^m$, $y\in\{0,1\}^m$), $K = K_1^{\otimes m}$ is diagonalized by the $2^m\times 2^m$ Walsh-Hadamard basis with exact singular values*
$$\sigma_S = (2\cosh\alpha)^{m-|S|}(2\sinh\alpha)^{|S|}, \qquad S\subseteq F.$$
*Consequently, the normalized squared singular values $\sigma_S^2 / \|K\|_F^2$ follow $\mathrm{Binomial}(m, p_\alpha)$ where $p_\alpha = \frac{\tanh^2\alpha}{1+\tanh^2\alpha}$. Any rank-$R$ approximation capturing even $1\%$ of $\|K\|_F^2$ requires*
$$R \ge 2^{h_2(p_\alpha)m - O(\sqrt{m})}.$$
- At $\alpha = 2$ (spread $B = 4m \le 16\log_2 N$): $p_2 = 0.482$, $h_2(p_2) = 0.9991$, forcing $R \ge 2^{0.999 m - O(\sqrt{m})} = \Omega(2^m)$.
- At $\alpha = 1$: $p_1 = 0.367$, $h_2(p_1) = 0.948$, forcing $R \ge 2^{0.948 m - O(\sqrt{m})}$.
- Even at $\alpha = 0.5$: $p_{0.5} = 0.176$, $h_2(p_{0.5}) = 0.671$, forcing $R \ge 2^{0.671 m - O(\sqrt{m})}$.

Furthermore, on a complement-paired linear code $\mathcal{C}\subset\{0,1\}^d$ of size $N^2$ and minimum Hamming distance $d_{\min}\ge 0.11 d = 0.44\log_2 N$ (Gilbert-Varshamov), even **constant** $\alpha = 15$ (spread $B = 120\log_2 N = O(\log N)$) yields weight ratio $e^{-2\alpha d_{\min}}\le N^{-19}\ll N^{-5}$, so the single bilinear head of Proposition 2 solves Match3 on $A=\mathcal{C}, B=\overline{\mathcal{C}}$ ($t=1$) with $H_1=H_2=1, r_1=r_2=1$.

### Falsification 4: Universal Subset-Collapse & Cross-Party Argmax Barriers
1. **No subset of $\{0,1\}^d$ collapses product weights:** For *any* subset $G_B\subseteq\{0,1\}^d$ of size $K$ (aligned subcube, consecutive block, or arbitrary subset), taking $q_z = \Lambda(2\mathrm{bits}(z)-1)$ yields $\exp(q_z\cdot(2\mathrm{bits}(y)-1) - \Lambda d) \to \mathbb{I}[y=z]$ as $\Lambda\to\infty$, embedding the full $K\times K$ identity matrix $I_K$ inside product weights.
2. **Cross-party argmax barrier without group collapse:** If $n$ private symbols on each side do not collapse into $o(n)$ non-crossing groups, then for *any* number $T\ge 0$ of public reference symbols $R = R_1\sqcup R_2$ ($|R_1|=T_1, |R_2|=T_2$, $T_1+T_2=T$) assigned to Alice and Bob, a single head with independent random total orders $\prec_x$ produces expected cross-party argmax hits
   $$(n+T_1)\frac{n}{T+n} + (n+T_2)\frac{n}{T+n} = \frac{(2n+T)n}{T+n} \ge n \qquad \text{for every } T\ge 0.$$
   Thus public references alone cannot rescue an uncollapsed private set.
3. **Reference-domination likelihood-ratio calculation on aligned subcubes:** Drawing $S_B = c_B + \{0,1\}^F$ ($|F|=\delta d$) makes $M(S_B)=\max_{y\in S_B} q\cdot y = q\cdot Y$ with $Y\sim\mu_p=\mathrm{Bernoulli}(\frac{1+\delta}{2})^d$, whereas $T=2^{\gamma d}$ public references draw $Z^{(t)}\sim\mu_{1/2}$. Bounding the likelihood ratio $\frac{\mu_p(y)}{\mu_{1/2}(y)}=(1+\delta)^{|y|}(1-\delta)^{d-|y|}$ on the typical Hamming-weight set $|y|\le pd + \sqrt{\frac{d}{2}\ln(2/\epsilon)}$ shows that $T = N^{O(\delta)}$ references *do* achieve $M(R_B)\ge M(S_B)$ with probability $1-\epsilon-N^{-100}$ for every $q\in\mathbb{R}^d$. However, at moderate $\alpha\in[1, \Delta/d]$ (where $d=4\log_2 N$ and $\Delta=(10a+50)\ln(2N)$), the gap $M(R_B)-M(S_B)$ is strictly less than $\Delta$, so $S_B$ is **not** drowned out—precisely in the regime where Proposition 3 already forces exponential Kronecker rank $2^{\Omega(m)}$!

---

## 3. Positive Actual Match3 Lower Bound: Heavy-Sparse Aligned Subcubes

Despite the falsifications above, aligned subcubes **do** yield a genuine **actual Match3** lower bound strictly beyond `curvature.md` (which requires global spread $B=o(\log N)$) and `piecewise.md` (which requires scalar piecewise-rational scores) whenever the unbounded logits are **heavy-sparse** on an aligned subcube $F$.

### Theorem (Actual Match3 Lower Bound for Heavy-Sparse Binary Embeddings)
*Consider Boolean Match3 on $N$ symbols from $[0, M)\cap\mathbb{Z}$, $M=N^4$, with repetitions allowed and either index convention (reusing indices allowed or forbidden), probability $\ge 2/3$ at a designated target on every input, $r\ge 1$ first-layer scalar reads with exact softmax and external affine-grid floor (receiver-, read-, and tape-dependent mesh $\epsilon_x>0$ and offset), arbitrary shared sender values $v_y$ of range $\le N^a\epsilon_x$ (**no value-spacing condition**), arbitrary local maps, and capped two-party final-layer simulation cost $C\ge 1$ at error $\le 1/100$.*

*Let $d_0 = \lfloor\log_2(\lfloor M/100\rfloor)\rfloor = 4\log_2 N - O(1)$. Suppose there is a fixed subset $F\subseteq\{0,\dots,d_0-1\}$ of size $m = |F| \ge \log_2 N$ (fixed across tapes) such that for every first-layer receiver $x$, read, and tape, the score has the form*
$$s_x(y) = g_x(y|_{\bar F}) + \sum_{j\in F} \alpha_{x,j}(y|_{\bar F})\, y_j,$$
*where:*
1. *$g_x(y|_{\bar F})$ is **completely arbitrary and unbounded** (allowing arbitrary nonlinear dependence and unbounded logits on all $d - m$ bits outside $F$, up to $\approx 3\log_2 N$ bits).*
2. *Inside $F$, at most $s = O(1)$ bit coordinates (a subset $H(x)\subseteq F$ allowed to **vary arbitrarily** across receivers, reads, and tapes) have **unbounded** logits $|\alpha_{x,j}|$, while the remaining bits in $F\setminus H(x)$ have L1 sum at most $B_{\text{light}} = o(\log N)$.*

*Then for every fixed $\eta > 0$ and all sufficiently large $N$,*
$$r(C + r) \ge N^{1-\eta}.$$
*In particular, for two layers with $W=mpHD$, $r\le mH$, and $C=O(1+H_2 m_2 p\log^2(2N))$, we obtain $W\ge N^{1/2 - o(1)}$.*

*(More generally, the same bound holds for growing $s$ whenever $(2m)^s = N^{o(1)}$ and $2^s(B_{\text{light}}+1) = o(\log N)$, e.g. $s \le \log_2\log_2 N - \omega(1)$ when $B_{\text{light}}=O(1)$.)*

### Proof

#### Step 1: Dyadic Aligned-Subcube Match3 Instance and $s$-Bit-Hitting References
Set $L = 2^{d_0}$, so $100L \le M < 200L$ and all elements of $4L+[0,L)$ and $12L+[0,L)$ share fixed top bits above bit $d_0-1$. Choose arbitrary fixed bits $c_A, c_B\in\{0,1\}^{\{0,\dots,d_0-1\}\setminus F}$, and define the aligned subcubes
$$S_A = 4L + c_A + \{0,1\}^F, \qquad S_B = 12L + c_B + \{0,1\}^F,$$
with carry-free target $t = -(16L + c_A + c_B + \sum_{j\in F} 2^j)\bmod M$. Because $S_A\subset 4L+[0,L)$, $S_B\subset 12L+[0,L)$, and $t = -16L - t'\bmod M$ with $0\le t'<2L$ and $L\le M/100$, the tag calculation of `opposite.md` Section 2 implies that a triple containing $t$ sums to $0\bmod M$ **if and only if** it consists of $t$, an element $a\in S_A$, and its exact bitwise complement on $F$, $b = \bar a_F \in S_B$ (all three distinct, so both index conventions coincide).

Assume for contradiction that $r(C+r)\le N^{1-\eta}$. Put $\ell = \ln(2N)$ and choose $T = \lceil 100\cdot 2^s(s\ln(2m) + \ell)\rceil = O(\ell)$. Draw $T$ public references $R_A\subset S_A$ and $T$ public references $R_B\subset S_B$ uniformly at random.
- *Hitting every $s$-bit restriction:* There are $\binom{m}{s}2^s \le (2m)^s$ pairs $(S,\sigma)$ with $S\subseteq F$, $|S|=s$, $\sigma\in\{0,1\}^S$. The probability that $R_B$ misses any such pair is at most $(2m)^s(1-2^{-s})^T \le (2m)^s e^{-T2^{-s}} \le N^{-50}$ (and identically for $R_A$).
- *No complementary public pair:* Since $2^m \ge N$, $\Pr[\exists (r_A, r_B)\in R_A\times R_B : r_A + r_B \equiv -t] \le T^2\cdot 2^{-m} = O(\ell^2/N) = o(1)$.

Fix $R_A, R_B$ satisfying both properties (before seeing inputs, counts, or network tape). Remove $R_A\cup\overline{R_B}$ from $S_A$ and $R_B\cup\overline{R_A}$ from $S_B$, leaving at least $2^m - 2T \ge N - O(\ell)$ disjoint private complementary pairs. Let $n = \lceil c_0(C + r\cdot N^{\eta/4})\rceil$ (so $n = o(N)$, $3n \le 2^m - 2T$, and $rn \le N^{1-3\eta/4}$). Select $3n$ pairs for $n$-bit non-disjointness exactly as in `piecewise.md` Section 1, and assign $1+c_i$ copies ($c_i\sim\mathrm{Unif}\{0,\dots,b\}$, $b=\lfloor N/S\rfloor - 1$) to the $S=2n+2T+1$ formal slots, filling the remaining rows with $t$.

#### Step 2: Adaptive Heavy/Light Split
Fix an Alice candidate receiver $x$ ($2n+T$ candidates), a read, and the tape. On $S_B$, $y|_{\bar F}=c_B$ is constant, so $s_x(y) = \tilde c_x + \sum_{j\in F}\alpha_{x,j} y_j$. Sort $|\alpha_{x,j}|$ ($j\in F$) in nonincreasing order $a_1\ge a_2\ge\dots\ge a_m\ge 0$, where $\sum_{j>s} a_j \le B_{\text{light}}$. Let $L_k = \sum_{j=k+1}^m a_j$, and define $k^*\in\{0,1,\dots,s\}$ to be the **largest** index with
$$a_{k^*} > 1 + L_{k^*}$$
(setting $k^*=0$ if no such index exists). By backward induction from $L_s\le B_{\text{light}}$ using $L_{k-1}=a_k+L_k\le 2L_k+1$ for all $k>k^*$, we have
$$L_{k^*} \le 2^{s-k^*}(B_{\text{light}}+1) - 1 \le 2^s(B_{\text{light}}+1) =: B_{\text{eff}} = o(\log N).$$
Let $H_x\subseteq F$ be the top $k^*$ bit indices (publicly determined by $x$, read, and tape).

#### Step 3: Slice-Wise Moment Transmission and Two-Branch Resolution
Choose Taylor degree $d_{\text{deg}}$ so that on $[-B_{\text{eff}}, B_{\text{eff}}]$, both $h(u)=(e^u-1)/u$ and $e^u$ have relative error $\le \xi := e^{-2B_{\text{eff}}} N^{-40a-240}$. Since $B_{\text{eff}} = o(\log N)$,
$$d_{\text{deg}} = O_a\!\left(\frac{\log N}{\log\!\left(2 + \frac{\log N}{1+B_{\text{eff}}}\right)}\right) = o(\log N), \qquad R = \sum_{j=0}^{d_{\text{deg}}}\binom{m}{j} = N^{o(1)}.$$
For each scalar read and each of the $\sum_{k=0}^s \binom{m}{k}2^k = O((2m)^s) = N^{o(1)}$ restrictions $(H, \sigma)$ ($H\subseteq F, |H|\le s, \sigma\in\{0,1\}^H$), let $S_{B,(H,\sigma)} = \{y\in S_B : y|_H = \sigma\}$. On the occupied private senders in $S_{B,(H,\sigma)}$ (sending a 1-bit flag if empty), Bob forms the $2R$-dimensional feature vector $\Phi(y)$ of all multilinear monomials of degree $\le d_{\text{deg}}$ in $y|_{F\setminus H}$ and their products with $v_y$, names a maximum-volume column basis, and sends the coordinates of $\sum_{\text{priv}\cap S_{B,(H,\sigma)}} m_y\Phi(y)$ rounded to absolute error $\xi$. Total communication across all $r$ reads is $O_a(r(2m)^s R\ell^2) = r\cdot N^{o(1)}$ bits.

Alice resolves each candidate receiver $x$, read, and grid cut $\theta$ in two publicly determined branches:
- **Branch $k^*=0$ ($H_x=\emptyset$):** Pick a fixed public anchor $y_0\in R_B$ and write $U_y = s_x(y)-s_x(y_0)\in[-B_{\text{eff}}, B_{\text{eff}}]$. Split Bob's private contribution as
  $$W_{y_0}(V_B - n_B\theta) + W_{y_0}\sum_{\text{priv}} m_y (e^{U_y}-1)(v_y-\theta).$$
  Approximate $(e^{U_y}-1)(v_y-\theta)$ by $P_0(y) = U_y\tilde h(U_y)(v_y-\theta)$, which is exact at $U_y=0$ and at $v_y=\theta$, has degree $\le d_{\text{deg}}$, and on every occupied basis label $y_j$ satisfies $W_{y_0}|P_0(y_j)|\le 4(1+e^{B_{\text{eff}}})\rho R_\theta^*$ (checking $\rho<1/2$ and $\rho\ge 1/2$ as in `piecewise.md` Section 3). By (3), the computable error radius satisfies $E_\theta \le N^{-4a-14}\rho R_\theta^*$ and equals $0$ whenever $\rho=0$ or $G=0$. Alice resolves all endpoints across all $k^*=0$ receivers for each read using **two private-rank binary searches** against $V_B$ (`piecewise.md` Section 4), costing $O_a(r\ell^3)$ bits.
- **Branch $k^*\ge 1$:** Because $R_B$ hits every $s$-bit restriction, $R_B$ contains two occupied public symbols $y', y''$ agreeing on $H_x\setminus\{j_{k^*}\}$ and differing on bit $j_{k^*}$. Since $a_{k^*} > 1 + L_{k^*}$, $|s_x(y')-s_x(y'')| \ge a_{k^*} - L_{k^*} > 1$, **guaranteeing $\rho \ge 1 - e^{-1} > 1/2$!** Hence no $(e^U-1)$ split or $V_B$ search is needed: for each of the $2^{k^*}\le 2^s$ slices $\sigma\in\{0,1\}^{H_x}$, Alice picks an occupied reference $y_\sigma\in R_B\cap S_{B,(H_x,\sigma)}$, sets $U_y = s_x(y)-s_x(y_\sigma)\in[-B_{\text{eff}},B_{\text{eff}}]$, and evaluates the direct degree-$d_{\text{deg}}$ Taylor approximation $W_{y_\sigma}\tilde e(U_y)(v_y-\theta)$ on Bob's slice message. On every occupied basis label $y_j$, $|W_{y_\sigma}\tilde e(U_{y_j})(v_{y_j}-\theta)|\le 2 R_\theta^*\le 4\rho R_\theta^*$, with exact zero when $v_{y_j}=\theta$ ($G=0$). Summing over $\le 2^s$ slices gives $E_\theta \le N^{-4a-14}\rho R_\theta^*$.

#### Step 4: Curvature Repairs and Contradiction
The target state is computed publicly in $O_a(r\ell^3)$ bits. Every unresolved cut satisfies $|f-\theta|\le \rho G N^{-2a-6}$ (`piecewise.md` eq. (5)), with at most one per receiver and read. By the five-direction curvature and $4\times 4$ integer determinant divisor bound (`curvature.md` and `piecewise.md` Section 5), the unresolved fraction over the count cube is $N^{o(1)}/(b+1)\le N^{o(1)}S/N$, giving expected repair cost $N^{o(1)} r n S / N = o(n)$ since $rn\le N^{1-3\eta/4}$. Capping repairs at a small constant fraction of $n$, adding the final-layer simulation ($C$), and taking $c_0$ sufficiently large yields a public-coin protocol for $n$-bit non-disjointness with error $< 2/5$ and cost below Razborov's $\Omega(n)$ lower bound—a contradiction. $\square$

---

## 4. Runnable Numerical Verification

Running `python3 sprint/DigitEmbedding/verify_digit_embedding.py` (pure Python standard library, zero dependencies) executes all 9 verification suites and produces:

- **Audit 1 (`piecewise.md` growing $k$):** Verified Cauchy relative error $\le (5/2)^k 2^{-M}$, exact zero preservation, and complex-root log-difference tail $\le k\cdot 8^{-M}$ for $k=2,5,10,15$.
- **Audit 2 (`piecewise.md` Nearby/Distant/Max-Vol/Private Ranks):** Verified $|\alpha_j|\le 1$, eq. (3) error radius, $\rho=0$ exact zero radius, $\rho=10^{-11}$ proportional scaling, $O(k)$ cancellation in $g_y$, and exact tie-preserving binary search.
- **Audit 3 (`piecewise.md` Curvature):** Exact `Fraction` arithmetic at $\rho=G=10^{-20}$ preserves divided-difference signs under $\lambda=\rho G N^{-8}$; $4\times 4$ determinant perturbation $<10^{-3}<1$.
- **Falsif 1 (Fixed-target lookup):** $60/60$ exact Match3 answers at fixed $t=1337$ with $H_1=H_2=1, r_1=r_2=1$.
- **Falsif 2 (Universal carry-free subcube solver):** $40/40$ exact across unknown random subcubes ($|F|=11, |\bar F|=5$) and targets $t$; $0$ false positives on 50 general inputs; $26/26$ false negatives on carry-heavy general Match3.
- **Falsif 3 (Kronecker rank & bounded-spread code):** Exact Walsh-Hadamard spectrum of $K_1^{\otimes 6}$ verified to $10^{-12}$ ($r_{99}=43/64$ at $\alpha=0.5$, $62/64$ at $\alpha=1.0$, $64/64$ at $\alpha=2.0$); single bilinear head at bounded $\alpha=2.0$ solves $20/20$ code-paired Match3 instances.
- **Falsif 4 (Cross-party argmax & domination):** Empirical cross-party hits match $\frac{(2n+T)n}{T+n}\ge n$ across $T\in\{0,10,40,200\}$; mean domination gap $10.36 \ll \Delta=60.0$ at $\alpha=2.0$.
- **Positive 1 (Dyadic Match3 & $s$-bit hitting refs):** Exact $2048$ Match3 pairs with $0$ spurious triples at $M=2^{20}, L=2^{13}, |F|=11$; complementary-free $2$-bit-hitting references sampled at $T=30$.
- **Positive 2 (Heavy-sparse protocol):** End-to-end verification across all 6 regimes ($\rho=0$, $\rho=10^{-10}$, light-only, 1 and 2 unbounded $\pm 500$ heavy bits + $\pm 400$ shifts on $\bar F$, and borderline cascade $L_{k^*}\le 2^s(B_{\text{light}}+1)$) with nonlinear zero-spacing values.
