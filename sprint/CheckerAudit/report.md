# Independent Audit of `sprint/checkerboard.md` Equations (1)–(7)

## 1. Verdict on Soundness (Equations (1)–(7))

**No fatal counterexample found.** Every equation (1)–(7) in `sprint/checkerboard.md` withstands both analytical proof-checking and exact rational/arbitrary-precision computation (`audit_exact_protocols.py`, `audit_sharpness_and_attacks.py`, `outputs.txt`):

- **Reduction to $j=0$ & Eq. (1)–(2):** Exact. Exchangeability equates $\Delta^k L_j$ to averaging $V^{\otimes S_0}\otimes(V-U)^{\otimes K}\otimes U^{\otimes (S_0\cup K)^c}$ over disjoint $(S_0,K)$, and convexity fixes $(S_0, x_{S_0}, y_{S_0})$. For fixed $J\neq\varnothing$ and orientation $\sigma$, $x,y$ are independent under $\mu_{J,\sigma}$, giving $\sum_{\text{leaves}} abuv = 0$ identically (verified to `0/1` exact rational error even on 4-round interactive protocols with 5 leaves having zero mass under all base orientations).
- **Test $D_B(T)$, Eq. (3), and energy inequality:** Exact. Since $\Pr_T[y\in B\land y_i=0]=\frac12 b_{T\setminus\{i\}}$, $D_B(T)$ forces $\Pr_T[\exists i\in T: y_i=0\mid y\in B]\le 1/4$, hence $v_T\ge 1/2$ because $\chi(1)=+1$. Induction over failing sets proves Eq. (3) with coefficient $2^{r-|T|}(r-|T|)!$. The 4-case energy inequality $S_r \le 25 E\sum W$ is sound (and sharpens to $10 E\sum W$; see §2).
- **Change of experiment & Bonami–Beckner (Eq. (4)):** Exact. Mapping $(T,L,\sigma)\mapsto(T,\tau)$ with $\tau|_L\equiv A$ has exact Jacobian $2^l/\binom{n-t}{l}$ (verified as exact rational equality `lhs == rhs` across all $0\le t<r\le 4$). Splitting leaves at $a\ge 2^{-p}$ *before* changing orientations controls low-mass leaves by $2^{h-p}$ without introducing bias; $\rho^2 = l/(2p) < 1/2$ holds unconditionally, and base-2 matches $a\ge 2^{-p}$ with no missing $\ln 2$. The induction closes cleanly for $C=10^5$, and $k>n/2$ follows from $\|\Delta^k L_j\|_1 \le 2^k$.
- **Eq. (5)–(7) (Signed mixtures, adaptive disclosure, $\gamma_2$ spectral bound):**
  - Discrete Taylor remainder $q(x)-P(x)=\sum_{j=0}^{x-k}\binom{x-1-j}{k-1}\Delta^k q(j)$ gives grid error $\le \binom{r}{k}\max|\Delta^k q| \le B(2Cpr/n)^k < 1/64$, and Markov + nearest-integer bound $|P|\le M + d/2$ closes the contradiction.
  - In (6), coupling uniform $I^*\in[n]$ with unread $I'\in R(\pi_0)$ on the base law $U^{\otimes n}$ differs with prob $\le 1/100$; since $|\tilde F|\le 1.01$, $|q(1)-E_{L_1}[\tilde F]|\le 0.0202$, giving $|q(1)-q(0)|\ge \frac13 - 0.0402 > 0.293 > 1/4$. Because $\pi_0$ is drawn under $U^{\otimes n}$ independently of $j$, $\Delta^k$ commutes with $E_{\omega,\pi_0}$ even when remaining size $m(\pi_0)\in[0.99n,n]$ varies across paths.
  - In (7), $\tilde U = D^{-1}UD^{-1}$ and $\tilde V = I_2$ share orthonormal eigenbasis $(e_0,e_1)$ with eigenvalues $(1,-1/3)$ and $(1,1)$. Replacing $-1/3$ by $+1/3$ inside $E[(-1/3)^{s-|S\cap J|}]$ yields positive coefficients $\binom{s}{l}(1/3)^{s-l}(2/3)^l\binom{j}{l}/\binom{m}{l}\le(1/3+2j/(3m))^s\le(2/3)^s$ for $j\le m/2$ (verified exact; fails for $j>m/2$, confirming why the cap $\lfloor n/3\rfloor \le m/2$ is essential).

---

## 2. Sharpness Results & Exact Computations

1. **Eq. (3) deletion-order factorial $2^r r!$ is *exact* (cannot be improved for $D_B$):**
   With $b_S = 2^{-|S|}\sum_{Y\subseteq S} f(Y)$, $D_B(S)$ fails for all $S\neq\varnothing$ while $f\in[0,1]$ can saturate $b_s = 2 s b_{s-1}$ (via Möbius inversion, $f_s = \sum_{i=0}^s (-1)^{s-i}\binom{s}{i} 4^i i! > 0$). Exact computation (`attack1_eq3_factorial_sharpness`) gives $\sup b_J / b_\varnothing = 2^r r!$ with ratio `1.000000` for $r=1,\dots,10$ (and an explicit valid $f\in[0,1]$ at $r=5$ achieves $b_J/b_\varnothing = 3838.91$ vs $2^5 5! = 3840$).
2. **The $k!$ in Eq. (1) is *genuinely forced* even at $h=2$:**
   For the 2-bit threshold protocol $A=\{|x|\ge \lfloor n/4\rfloor+1\}, B=\{|y|\ge \lfloor n/4\rfloor+1\}$, the bivariate correlation shifts by $\Delta\rho = 4/(3n)$ per $V$-coordinate around $\rho_0=-1/3$; the $\arcsin(\rho)$ singularity at $\rho=\pm 1$ forces $\|\Delta^k L_0\|_1 = \Omega(k!(c/n)^k)$. Exact 60-digit DP (`attack2_k_factorial_forced_at_h2`, $n=80$, $k=1\dots 10$) gives $(\|\Delta^k L_0\|_1 n^k / k!)^{1/k} \approx 0.75\text{–}1.19$. However, for $h\gg k\log n$, coordinate-reveal protocols only reach $(h/(4n))^k$, so Eq. (1) still loses up to a $k!$ factor in the large-$h$ regime (and a $(k\log n)^k$ factor in the $h=O(1)$ regime, where (6) gives $k=\Omega((n/\log n)^{1/3})$ vs (7)'s $k=\Omega(\sqrt n)$).
3. **Sharpening Eq. (5) — eliminating $\log(2C_*)$ completely:**
   On every disjoint $(x,y)$ with $Z(x,y) = |\{i : x_i=y_i=0\}|$, exact Radon–Nikodym calculation (verified for $n=5$) gives
   $$L_1(x,y) = \frac{3 Z(x,y)}{2n} L_0(x,y).$$
   Since $F\le -1<0$ on $L_0$ and $F\ge 1$ on intersecting inputs, splitting at $Z\le \frac23 n$ (where $\frac{3Z}{2n}-1\le 0$, so $(\frac{3Z}{2n}-1)F\ge 0$) and $Z>\frac23 n$ (prob $\le e^{-n/18}$ by Hoeffding for $Z\sim\mathrm{Bin}(n,1/2)$) yields
   $$q(1) - q(0) \ge \frac14 - \frac12 C_* e^{-n/18}.$$
   Exact computation (`attack3_sharpen_eq5`) gives $\inf_F(q(1)-q(0)) \approx 0.500$ for all $C_* \le n^2$ at $n=500$. Thus $j_0=1$ suffices in Eq. (5), sharpening it to
   $$C_*\, k^2\big(h + k\log(2n)\big) = \Omega(n)$$
   (and analogously $C_*(\log 2G)^2 = \Omega(n)$ for $\gamma_2$).
4. **Minor sharpenings:**
   - The energy constant $25$ in line 48 sharpens to $10$: for $u,v\in[1/2,1]$, $u^2+v^2 \le \frac52 uv$, and on $E_{10}$, $|uv|\le 2u^2$, giving $S_r \le (5 + \frac52\cdot 2) E\sum W = 10 E\sum W$.
   - In (6)–(7), $B$ and $G$ need only bound the *expectation* over base paths $E_{\pi_0\sim U^{\otimes n}}[B_{\pi_0}]\le B$ (resp. $E[G_{\pi_0}]\le G$), not uniformly over every path.

---

## 3. Minor Gaps / Unstated Details

- **Private coins in (1):** Line 19 says "Fixing public coins suffices", omitting explicit mention of private coins (unlike `planted_xor.md` line 106). Private coins are independent of inputs and can be fixed by convexity of $\|\cdot\|_1$ identically to public coins, so this is purely expository.
- **No-peeking assumption in (6):** Line 93 implicitly assumes the adaptive disclosure tree inspects *only* disclosed coordinates and public coins independent of the coupled coordinate $I^*$ (made explicit in the application on line 147, worth stating explicitly in (6)).
- **Loss at large $h$ / small $h$:** Eq. (1) yields $k!(C(h+k\log n)/n)^k$, leaving an open sharpening gap of $k!$ against $(h/n)^k$ when $h\gg k\log n$, and of $k\log n$ against (7) when $h=O(1)$.

---

## 4. Primary Literature Subsumption

None of the cited literature subsumes (1)–(6) for adaptive interactive protocols with arbitrary signed mixtures:

- **Razborov (1992)** & **BJKS (2004):** $U$ is the BJKS collapsed-OR coordinate law, but Razborov (1992) proves a one-sided rectangle corruption bound for a *single* constant-error protocol (nonnegative mixture), not $k$-th finite differences $\Delta^k L_j$ or arbitrary signed mixtures with unbounded cancellation $B\gg C_*$.
- **Razborov (2003) / Linial–Shraibman (2009) / Sherstov (2011):** Eq. (7) explicitly adapts the Razborov/Linial–Shraibman spectral/$\gamma_2$ method to $(U,V)$, extended via the new adaptive-disclosure coupling to survive $n/100$ adaptive reveals.
- **Sherstov (arXiv:2611.30432, Nov 2026) & XOR lemmas (Klauck 2010, etc.):** Sherstov 2611.30432 proves optimal information-complexity XOR lemmas $\mathrm{IC}_\varepsilon(F^{\oplus n})=\Theta(n\,\mathrm{IC}_{\varepsilon/n}(F))$ for *small/moderate* error $\varepsilon\in[0,1/3]$, not exponentially small advantage $2^{-\Omega(k)}$. Even strong direct-product / high-error XOR bounds giving $2^{-\Omega(k)}$ at $h\le cn$ do **not** suffice for polynomial interpolation in (5)–(6), because multiplying by $\binom{r}{k}\approx(r/k)^k$ requires quantitative decay $(Ckp/n)^k \ll (1/r)^k$ as $h/n\to 0$.
- **Small-advantage communication (Braverman–Moitra STOC 2013; Göös–Watson 2016; Watson 2018):** Braverman–Moitra gives tight $\Omega(\epsilon n)$ for a *single* protocol with advantage $\epsilon$ (beating (5) by $\mathrm{polylog}$ when $B=C_*=1/\epsilon$), and Göös–Watson gives $\Theta(n(1-\beta/\alpha)+\log n)$ for a single nonnegative protocol. Converting a signed mixture with total bound $B\gg C_*$ into a single protocol yields advantage $\epsilon=1/B$, so Braverman–Moitra gives only $\Omega(n/B)$ (trivial for $B\ge n$), whereas sharpened (5) gives $\Omega(n/(C_*\log^2 B))$ — exponentially stronger in $B$.

---

## 5. Optional: Low-Range, Tiny-Margin Output Ratios

Suppose a signed mixture $F$ of $h$-bit protocols (term-bound sum $B_0$) has low range $[-1,1]$ and tiny margin $\delta\ll 1$ (so range-to-margin ratio $C_*=1/\delta$ is large; likewise for a nonnegative/ratio score $N/D$ with range $R$ and gap $\alpha-\beta$ giving $C_*=R/(\alpha-\beta)$):

- **Lower bound (positive answer for $\delta \gg \frac{k^2(h+k\log n)}{n}$):** Rescaling by $1/\delta$ puts $C_*=1/\delta$, $B=B_0/\delta$, $k=\lceil\log_2(2B_0/\delta)\rceil+6$. Sharpened (5) proves
  $$\frac{1}{\delta}\,k^2(h+k\log(2n))=\Omega(n),$$
  and $\gamma_2$ gives $\frac{1}{\delta}(\log(2G_0/\delta))^2=\Omega(n)$.
- **Exact barrier (tightness in $1/\delta$):**
  1. At $\delta \le 1/(2n)$, no lower bound exists: $\frac{1}{n}(\sum_{i=1}^n x_i y_i - 1/2)$ has range $[-1,1]$, margin $1/(2n)$, $h=2$, $B_0=1+\frac{1}{2n}$.
  2. For all $\delta\in[1/n,1]$, our explicit Chebyshev signed mixture of 2-bit rectangle protocols $F(I)=\frac{1}{C_*}(1+\alpha(1-T_d(\frac{n+1-2I}{n-1})))$ (`attack4_chebyshev_low_range_tiny_margin`) achieves range $[-1,1]$, margin $\delta$, $h=2$, and $\log_2(B_0/\delta) = O(\sqrt{n\delta}+\log(1/\delta))$ — proving $C_*(\log B)^2 = O(n)$ is an unavoidable barrier.
