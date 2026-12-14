# Independent Review of `sprint/window.md`

**Scope.** Independent mathematical audit of [window.md](../window.md), covering communication, kernel disclosure, adaptive correctness on all completions, bit accounting, and unbounded-depth transferral to Match3, together with (i) a strict exponent improvement from $N^{6/7}$ to $N^{5/6}$, (ii) partial removal of the shared-cut restriction via Bombieri–Pila filtering and a $p$-adic pole theorem for linear-in-$y$ predicate curves, and (iii) explicit impossibility examples for direct $(a,b)$ list-decoding and nonlinear ($\deg_y P \ge 2$) curves. All claims are paired with runnable checks in [test_window_audit.py](test_window_audit.py).

---

## 1. Line-by-Line Audit of `sprint/window.md`

### 1.1 Communication & Preprocessing (Section 1, lines 14–33)
- **Verdict: Sound**, with two implicit prerequisites worth making explicit:
  1. **Common denominator LCM (line 16):** Taking the LCM of each party's reduced denominators stays $\le N^{2a}$ **only because** [uniform_grid.md](../uniform_grid.md#L15) assumes all $a_i, a_i v_i$ share a *single* common denominator $\le N^a$ after rescaling. After normalizing by $\max a_i = \alpha_{\max}/D_0$, every reduced denominator divides $\alpha_{\max} q_\theta \le N^{2a}$, so $D_A, D_B \le N^{2a}$ and $D_A D_B \le N^{4a}$ (hence $A = 5a + 2$ suffices; using $\operatorname{lcm}(D_A, D_B)$ tightens this to $N^{2a}$). If terms had *independent* denominators $\le N^a$, the LCM would be $e^{\Omega(N)}$ (Test 5c).
  2. **Omitted $O_a(\ell^3)$-bit setup steps:** Normalizing by the global largest factor when the scaling is private (via [uniform_grid.md, Section 5](../uniform_grid.md#L107)) and exchanging occupied key extrema (for subtracting the extreme key and discarding inactive candidates beyond it) cost $O_a(\ell^3)$ bits per read, negligible next to $N^{6/7}$.
- **Analytic window (Section 2, lines 34–76): Completely sound.**
  - Blaschke estimate: on $\gamma/2 \le \Re z \le 2\gamma \le 1$, $|\Im z| \le 2$, $t_j \in [1, 2]$, we get $|b_j(z)|^2 \le 1 - 2\gamma/13$, so $c = 1/13$ works explicitly (Test 1).
  - Cancellation of $K$ in $u\gamma = \lceil K\ell^2 \rceil \cdot \frac{h\ell^3}{100K} \ge \frac{1}{100} h\ell^5 \gg O_a(h\ell)$ and Gaussian tail $B^2/(4A_0) = \frac{1}{4} h\ell^5 \gg O_a(h\ell)$ cleanly force the integer moment sum (4) to be $o(1)$, hence $0$.
  - Note by Laplace/Paley–Wiener inversion and Hardy's uncertainty principle, $u = \Omega(K)$ (to beat $e^{b\gamma}$ on $\Re z = \gamma > 0$) and $B = \Omega_a(h\ell)$ (to suppress $e^{O_a(h\ell)}$ on $|y| \ge 1$ and $|x| \ge B$ simultaneously) are tight for this analytic kernel.

### 1.2 Kernel Disclosure (Section 3, lines 77–109)
- **Verdict: Sound**, and improvable by a $\ell^6$ factor in logs:
  - Rolle's theorem (lines 94–99): $\mathcal{D}_i$ has $h - 2 < u$ factors; $\|E\|_1 \le e^{-L + O_a(u\ell)}$; $\|\mathcal{D}_i E\|_\infty \le e^{-L + O_a(u\ell)} < 1$; nonpositive terms $\le e^{O_a(h\ell)}$; $i$-th term $\ge e^{B - O_a(h\ell)}$ using $|\lambda_j - \lambda_i| = Q|j_j - j_i| \ge \frac{1}{2} N^{-a}$. Contradiction forces $d_i = 0$ for $H - \lambda_i > B$.
  - $\lambda_{\rm ref} \in [H - B, H]$ exists (since $H$ is itself a suffix frequency), so $e^{-(H - \lambda_{\rm ref})t} \le 1$ on $[1,2]$ and $b = b' - \lambda_{\rm ref} \in [K, 2K + B] \subset [K, 3K]$.
  - **Prime-window tightening:** [window.md](../window.md#L103) uses primes $p \le h/\ell^2$ ($t = \Omega(h/\ell^3)$) and off-diagonal bound $a\log_2 N$, giving $\dim \ker A \le O_a(s_b^2 \ell^8 / h^2)$. Using primes $p \in [c_a h/2, c_a h]$ still satisfies $p^h > \|P\|_1^{p-1}$ (since $h \ln p = \Omega(h\ell)$ vs $(p-1)\ln\|P\|_1 \le c_a h \cdot O_a(\ell)$), increases $t$ to $\Omega_a(h/\ell)$, and cuts every off-diagonal entry of $A^\top A$ to $k = \lfloor a\ln N / \ln(c_a h/2) \rfloor = O_a(1)$ (a constant!). This tightens eq. (6) from $O_a(s_b^2 \ell^8 / h^2)$ to **$O_a(s_b^2 \ell^2 / h^2)$** (Test 2).
  - **Tightness of the Frobenius exponent $s_b^2 / t^2$:** For general $\{0,1\}$ symmetric matrices $E$ with eigenvalue $-t$, blowing up a Sylvester Hadamard bipartite graph by factor $q$ gives $D = \frac{m-2}{16m} \frac{s_b^2}{t^2} = \Theta(s_b^2 / t^2)$ (Test 2c), so beating $s_b^2 / h^2$ requires arithmetic structure beyond Gram Frobenius norms.

### 1.3 Adaptive Correctness on All Completions (Section 4, lines 110–125)
- **Verdict: Sound.**
  - **Non-realizable completions:** Enumerating all integer vectors in $[-N^A, N^A]^{s_{\rm suffix}}$ consistent with the announced *sums* on the prefix, band, and $\ker A$ determining coordinates is valid because Sections 2–3 depend only on integrality and $|d_i| \le 2N^A$, never on Match3 realizability.
  - **Johnson / Cauchy–Schwarz list bound:** $v = \lceil 4\sqrt{2Nu} \rceil$ gives $v^2 \ge 16pu \ge 2pu$, forcing $|\mathcal{L}| \le 2p/v$ (actually $\le \frac{16}{15} p/v$; Test 6).
  - **Different-suffix match safety (line 122):** If the actual block equals a listed candidate whose $\ge v$ near nodes came from a *different* suffix, equality fingerprints match the exact true block $c_{\rm block}^{\rm actual}$ (unique since listed blocks are distinct); removing it keeps the prefix 100% exact and still removes $\ge h$ terms.
  - **Terminal step (line 124):** The public prefix offset $\alpha(t) = e^{Ht} F_{\rm prefix}(t)$ enters HKLM point location as an exact real constant, never approximated or transmitted. Truncating $\lambda_i - H > M_{\rm cut} = O_a(L + \ell)$ and Taylor-expanding to degree $d' = \lceil 6e M_{\rm cut} \rceil = O_a(L + \ell)$ gives tail error $\le e^{-L}/8$, so every ambiguous node satisfies $|e^{Ht} F(t)| \le \frac{5}{8} e^{-L} < e^{-L}$, hence $< v$ ambiguous nodes remain (Test 6).
  - **Adaptive randomness:** Because fresh public coins are used at each primitive call and budgets are hard-capped, the probability of a *first* error at step $t$ conditioned on the adaptive transcript is $\le N^{-C}$. Since $\sum_\lambda J_\lambda < N$ in every nontrivial case (Section 1.5), total primitive calls across the entire multi-layer execution are bounded by a fixed polynomial $N^{O(1)}$ independent of depth, yielding total error $\le 1/100$.

### 1.4 Bit Accounting (Section 5, lines 126–134)
- **Verdict: Sound**, with exact log accounting:
  - Per interval: band exchange $O_a(N h \ell^5 / K)$, kernel coordinates $O_a(N^2 \ell^9 / h^2)$ (tightenable to $O_a(N^2 \ell^3 / h^2)$), list fingerprints $O_a(N^2 \ell / (hv))$, terminal HKLM $O_a((h + L + \ell)\ell^{O(1)})$ using $O_a(\ell^2)$-bit randomized GT on $O(N)$-bit ranks, and terminal repairs $O_a(v\ell^2)$.
  - Band interval overlap is indeed $\le 2$: since $H_{r+1} > b'_r + B \ge H_r + K + B$, we have $H_{r+2} + K - B > H_r + 3K + B > H_r + 2K + B$.
  - **Sharper log exponent:** None of the log exponents in $B, u, L, A_0, \dim \ker A$, or HKLM depend on $a$ (only the threshold $N \ge N_0(a)$ and leading constant do). Thus the $\log^{O_a(1)}(2N)$ in Theorem (1) is actually $O_a(\log^{O(1)}(2N))$.

### 1.5 Actual Transferral to Match3 at Unbounded Depth
- **Where transferral works:**
  - The distinct-input non-disjointness reduction ([uniform_grid.md, Section 6](../uniform_grid.md#L111-L116)) has $n = \lfloor N/4 \rfloor$ slots per party, keeping $\le 2N$ candidate states across *arbitrary* depth $D$ because all comparison outcomes at all $\le 2N$ candidate queries become public at every layer.
  - Because $J_\lambda \ge 1$, any nontrivial case has $\sum_\lambda J_\lambda < N$, so total reads $< N$ regardless of depth $D$ (empty layers incur 0 communication and 0 error). No constant or log exponent grows with $D$.
  - Thus Theorem (1) genuinely transfers to unbounded-depth Match3 for **few-threshold** scalar reads (e.g., 1-bit sign / constant-bit quantized attention where $J_\lambda = O(1)$, giving $D H m \ge \widetilde\Omega_a(N^{1/7})$, improved to $\widetilde\Omega_a(N^{1/6})$ below).
- **Critical transfer gap for standard $p$-bit external rounding:**
  - Standard $p$-bit external output rounding $Q_{2^p}(f(q))$ uses $J_\lambda = 2^p$ uniform thresholds.
  - Even for a *single* read ($\sum 1 = 1$), $N^{6/7} \cdot 2^p \ge N$ (and $N^{5/6} \cdot 2^p \ge N$) becomes **vacuous** once $p \ge \frac{1}{7}\log_2 N$ (resp. $p \ge \frac{1}{6}\log_2 N$)—far below the $4\log_2 N$ bits needed to represent a Match3 symbol in $\mathbb{Z}_{N^4}$ (Test 5c).
  - Binary searching $p$ bits across $p$ layers does not evade this: different receivers branch onto different thresholds, still forcing $\sum_\lambda J_\lambda \ge 2^p - 1$.

---

## 2. Improving $N^{6/7}$ to $N^{5/6}$ via Dyadic Block-Size Bucketing

In [window.md](../window.md#L130), the $N^{6/7}$ barrier comes from balancing three tight terms—band exchange $Nh/K$, worst-case kernel $\sum s_b^2 / h^2 \le N^2/h^2$, and list-decoding repairs $v = \widetilde\Theta(\sqrt{NK})$—while charging $N^2/h^2$ as if one block had size $\Theta(N)$ and yet paying $\sqrt{NK}$ as if there were $N/h$ blocks.

**Key observation.** Blocks of large size $s_b \approx S$ can occur at most $2N/S$ times, so we do **not** need list-decoding for them: running HKLM point location *directly* at each heavy block finds the exact ambiguous set $S_{\rm ambig}$ in $\widetilde O_a(K)$ bits. If $|S_{\rm ambig}| < u$, we repair $< u = \widetilde O(K)$ nodes and finish; if $|S_{\rm ambig}| \ge u$, we publicly know $u$ exact near nodes and uniquely recover the block with zero list-decoding. Balancing HKLM $\frac{N}{S} K$, band $\frac{Nh}{K}$, and kernel $\frac{NS}{h^2}$ gives $h = S^{3/5}$, $K = S^{4/5}$, and cost $\widetilde O_a(N S^{-1/5})$.

### Dyadic Protocol
Set $M_0 = \lceil N^{5/6} \rceil$, and for $j = 0, 1, \dots, J = \lceil \log_4(2N / M_0) \rceil$ define:
$$M_j = 4^j M_0, \qquad h_j = \lceil M_j^{3/5} \rceil, \qquad K_j = \lceil M_j^{4/5} \rceil, \qquad B_j = h_j \ell^4, \qquad u_j = \lceil K_j \ell^2 \rceil, \qquad L_j = K_j \ell^5.$$
At level $j=0$: $h_0 = \lceil N^{1/2} \rceil$, $K_0 = \lceil N^{2/3} \rceil$, and $v_0 = \lceil 4\sqrt{2Nu_0} \rceil = \widetilde\Theta(N^{5/6})$.

At each stage, if the remaining suffix has $< h_0$ terms, exchange them and finish. Otherwise, let $H_j$ be the $h_j$-th suffix frequency, $n(j) = \#\{i \in \text{suffix} : \lambda_i \le H_j + 2K_j + B_j\}$, and $n_{\min}(j) = \#\{i \in \text{suffix} : \lambda_i \le H_j + K_j + B_j\}$. Pick the **smallest** $j^* \in \{0, \dots, J\}$ with $n(j^*) \le M_{j^*}$:
- **Monotonicity invariant:** Since $4^{4/5} \approx 3.0314 > 3$, $B_{j-1} = o(K_{j-1})$, and $h_j > h_{j-1}$ (so $H_j \ge H_{j-1}$), every $j \ge 1$ satisfies
  $$H_j + K_j + B_j > H_{j-1} + 2K_{j-1} + B_{j-1} \implies n_{\min}(j) \ge n(j-1).$$
  Hence minimality of $j^* \ge 1$ gives $m \ge n(j^*-1) > M_{j^*-1} = \frac{1}{4} M_{j^*} \gg h_{j^*}$ (so $H_{j^*}$ always exists) and **every heavy block has size $s_b \in (\frac{1}{4} M_{j^*}, M_{j^*}]$**.
- **Light level ($j^* = 0$, $s_b \le M_0 = N^{5/6}$):** Run the list-decoding step of `window.md` with $(h_0, K_0, B_0, u_0, L_0, v_0)$.
  - Band exchange: $O_a(N B_0 \ell / K_0) = \widetilde O_a(N^{5/6})$.
  - Kernel coords: $\sum_{j^*=0} O_a(s_b^2 \ell^2 / h_0^2) \le O_a(M_0 \cdot 2N \ell^2 / h_0^2) = \widetilde O_a(N^{5/6})$.
  - List tests: $(2N/h_0)(2p/v_0) O_a(\ell) = \widetilde O_a(N^{2/3})$.
  - Terminal step (at most once): HKLM $\widetilde O_a(K_0) = \widetilde O_a(N^{2/3})$ + repairs $\widetilde O_a(v_0) = \widetilde O_a(N^{5/6})$.
- **Heavy level ($j^* \ge 1$, $\frac{1}{4} M_j < s_b \le M_j$):** At most $8N/M_j$ blocks occur at level $j$.
  1. Run HKLM point location on $\widetilde\Sigma_j(t) \pm \frac{1}{2} e^{-L_j}$: cost $\widetilde O_a(K_j)$ per block, total $\widetilde O_a((N/M_j) K_j) = \widetilde O_a(N M_j^{-1/5})$.
  2. If $|S_{\rm ambig}| < u_j$: repair $< u_j = \widetilde O_a(K_j) = \widetilde O_a(N^{4/5})$ nodes and **stop the interval**.
  3. If $|S_{\rm ambig}| \ge u_j$: fix the first $u_j$ nodes $T_j \subseteq S_{\rm ambig}$, exchange band $[b'_j - B_j, b'_j + B_j]$ (per-level interval overlap remains $\le 2$ even when heavy and light blocks interleave, because intermediate blocks only push the suffix further right; Test 3) and $\ker A_b$ coordinates, then uniquely recover $c_{\rm block}^{\rm actual}$ from $T_j$ via Section 3.
  - Band exchange at level $j$: $\widetilde O_a(N h_j / K_j) = \widetilde O_a(N M_j^{-1/5})$.
  - Kernel coords at level $j$: $(8N/M_j) \cdot \widetilde O_a(M_j^2 / h_j^2) = \widetilde O_a(N M_j^{-1/5})$.

Summing the geometric series $\sum_{j=1}^J N M_j^{-1/5} = N^{5/6} \sum_{j=1}^J 4^{-j/5} = O(N^{5/6})$ gives:

> **Theorem (Improved exponent).** Under the hypotheses of [window.md](../window.md),
> $$C + N^{5/6} \log^{O(1)}(2N) \sum_\lambda J_\lambda \ge \Omega_a(N),$$
> raising the read-count exponent from $1/7$ to $1/6$ (with a 2-level split already yielding $16/19$).

*(Verified in Test 3: asymptotic slope $0.83338$ vs $5/6 = 0.83333$, and 42 interleaved blocks across levels $0, 1, 2$ satisfy $n_{\min}(j) \ge n(j-1)$ and per-level overlap $\le 2$.)*

---

## 3. Removing the Shared-Cut Restriction & Explicit Impossibility Barriers

Suppose each candidate query $t_k \in [1, 2]$ ($k = 1, \dots, p \le 2N$) carries its **own** rational cut $\theta_k$ of polynomial height $\le N^a$ (up to $2N$ distinct cuts, or all $N^{O(a)}$ rational pairs).

### 3.1 Where the Shared-Cut Restriction Can Be Removed Completely
1. **Large scales ($Q \ge N^{-5/6}$) or moderate spread ($Q U \le N^{5/6}$):** Already solved with **no** shared-cut restriction by [uniform_grid.md, Section 4](../uniform_grid.md#L70-L95) (cost $\widetilde O_a(1/Q)$ independent of $U$) and [residue_span.md, Section 3](../residue_span.md#L51-L65) (cost $\widetilde O_a(N^{2/3} + QU)$). The only hard regime is $Q < N^{-5/6}$ with $QU > N^{5/6}$.
2. **Eliminating $J_\lambda$ on ALL horizontal cuts via Bombieri–Pila + Bézout:**
   Run **one** preliminary HKLM point-location call on $\widetilde{T}(t_k) - \theta_k \widetilde{Z}(t_k) \pm \frac{1}{2} e^{-L}$ (cost $\widetilde O_a(K_0) = \widetilde O_a(N^{2/3})$ using Taylor approximations of $T(t)$ and $Z(t)$ separately, since $\lambda_i \ge 0$ and $Z(t) \ge a_1 \ge 1$). Every unflagged pair is immediately resolved; every pair in the public flagged set $\mathcal{F}$ satisfies $|f_Q(t_k) - \theta_k| \le e^{-L}$ and therefore lies on a single integer polynomial $P^*(t, y) = 0$ of degree $d = O_a(\ell)$ and log-height $O_a(\ell^3)$ ([rational_depth.md, Section 1](../rational_depth.md#L33-L56)). By Bézout's theorem, at most $d = O_a(\ell)$ horizontal lines $y = \theta_0$ contain $> d^2$ points of $\mathcal{F}$—all publicly identifiable from $\mathcal{F}$! Running our $N^{5/6}$ single-cut protocol on those $\le d$ horizontal cuts resolves **all** horizontal factors in $\widetilde O_a(N^{5/6})$ bits, **completely removing the $\sum_\lambda J_\lambda$ factor for arbitrary per-receiver constant cuts**.
3. **Extending $N^{5/6}$ to ALL linear-in-$y$ ($\deg_y P = 1$) predicate curves via a $p$-adic pole theorem:**
   Any non-horizontal irreducible factor $P(t, y) = p_1(t) y + p_0(t)$ with $> d^2$ points in $\mathcal{F}$ is publicly identifiable (at most $d$ such curves). For $\Delta G(z) = p_1(z)\Delta T(e^{-Qz}) + p_0(z)\Delta Z(e^{-Qz})$ of two completions agreeing on the prefix and band (exchanging both $a_i, b_i$), Rolle's theorem with $(\partial_t - (H - \lambda_j))^{d_t+1}$ kills $H - \lambda_i > B$ (using $B = h\ell^5$). Integrating $\Delta G^{(n)}(z)$ against $e^{bz + A_0 z^2} \frac{dz}{z}$ kills all $z^s$ ($s \ge 1$) and forces $\Delta G_{\rm block}^{(n)}(0) = 0$ for $0 \le n < h$, i.e. $p_1(z)\Delta T_{\rm block}(z) + p_0(z)\Delta Z_{\rm block}(z) = O(z^h)$.

   Substituting $u = 1 - e^{-Qz}$ so $z = -Q^{-1}\ln(1-u)$ and expanding the non-constant rational function $R(z) = -p_0(z)/p_1(z) = c_0 + c_r z^r + \sum_{s>r} c_s z^s$ ($r \ge 1, c_r \ne 0$; swap $T, Z$ if $p_1(0) = 0$), write $P_Z(1-u) = \sum A_k u^k \in \mathbb{Z}[[u]]$ and $P_T(1-u) = \sum B_k u^k \in \mathbb{Z}[[u]]$. For every prime $p \in (h/2, 3h/4)$ not dividing $c_r$ or denominators (at most $O_a(\ell^2)$ excluded primes, leaving $\Theta(h/\ell)$ good primes with product $e^{(1/4 - o(1))h}$):
   - In $(\ln(1-u))^r$, the coefficient of $u^{p+r-1}$ has exact $p$-adic pole $(-1)^r r / p \pmod{\mathbb{Z}_p}$ (since $a_1+\dots+a_r = p+r-1$ with some $a_j = p$ forces all other $a_i = 1$).
   - Every higher power $s > r$ at $u^{p+r-1}$ has all $a_i \le p - 1$, contributing **zero** $1/p$ pole!
   - By induction on $m = 0, \dots, m_0 - 1$ ($m_0 = \lfloor c_a h/\ell \rfloor$), examining $u^{p+r-1+m}$ forces $p \mid A_m$ for all good primes, hence $A_m = 0$ (since $|A_m| \le e^{O_a(m\ell)} < e^{(1/4-o(1))h}$), and therefore $B_m = 0$ too (Test 4).
   - Thus both $(X-1)^{m_0} \mid P_Z(X)$ and $(X-1)^{m_0} \mid P_T(X)$, forcing $d_{a,\rm block}, d_{b,\rm block} \in \ker A$ and yielding full $N^{5/6}$ block recovery on every $\deg_y P = 1$ curve!

### 3.2 Explicit Impossibility Examples Showing Where Removal Breaks
1. **Direct $(a, b)$ list-decoding fails exponentially (Common-Factor Explosion, Test 5a):**
   Take $m = \lfloor \sqrt{N/2} \rfloor$, contiguous block $S_{\rm block} = \{r + mc : 1 \le r, c \le m\} = \{m+1, \dots, m^2+m\}$ (size $m^2 \le N/2$), and tail key $\Delta$ with $Q\Delta \ge L + 10$. For $h \gg m\sqrt{\ln m}$, $\sum_{p \le h} (p-1) > m^2$, so $\dim \ker A = 0$ (zero kernel coordinates disclosed). For every $w \in \{0,1\}^m \setminus \{0\}$, set $R_w(X) = \sum_{c=1}^m w_c X^{mc}$, $Z_w(X) = R_w(X)\sum_{r=1}^m X^r$, and $T_w(X) = Z_w(X) + X^\Delta$. All $2^m - 1 = 2^{\Omega(\sqrt{N})}$ completions have distinct $(a_{\rm block}, b_{\rm block})$, zero band entries, and satisfy $|T_w(e^{-Qt})/Z_w(e^{-Qt}) - 1| \le e^{-L}$ at *every* $t \in [1, 2]$. Single-cut `window.md` survives only by collapsing $(a, b) \mapsto b - \theta a$, which vanishes identically on the block; without a shared cut, $(a, b)$ list-decoding explodes to size $2^{\Omega(\sqrt{N})}$.
2. **Nonlinear ($\deg_y P \ge 2$) and bilinear ($T_1 Z_2 - T_2 Z_1$) curves fail by Sumset Band-Flooding (Test 5b):**
   For $\deg_y P = 2$ (e.g. $P(t, y) = y^2 - t$) or cross-multiplied differences $T_1 Z_2 - T_2 Z_1$, the frequencies belong to the 2-fold sumset $\Lambda^{(2)} = \{\lambda_i + \lambda_{i'}\}$. On the uniform grid $\lambda_i = \frac{3K}{N} i$ ($0 \le i \le N$), **every** cutoff $b' \in [K, 2K]$ has $\Omega(N^2 B / K)$ pairs summing into $[b'-B, b'+B]$ involving **$\ge N/3$ distinct indices $i$** (Test 5b: $\ge 103$ of $300$ indices for every $b' \in [K, 2K]$). No thin band of size $o(N)$ can zero out $G^{(1)} - G^{(2)}$ on $[b'-B, b'+B]$, and $|\Lambda^{(2)}| = \Theta(N^2)$ makes the residue bound $O(|\Lambda^{(2)}|^2/h^2) = O(N^4/h^2) \gg N$ vacuous.

---

## 4. Verification Summary

Running `python3 sprint/WindowList/test_window_audit.py` passes all 6 test suites:
1. Gaussian step & Blaschke constant $c = 1/13$ + moment extraction.
2. Prime-window off-diagonal $O_a(1)$ bound, contiguous $\ker A = 0$, and blown-up Hadamard $\Theta(n^2/t^2)$ tightness.
3. Asymptotic slope verification ($6/7$ vs $5/6$) and 42-block interleaved dyadic simulation ($n_{\min}(j) \ge n(j-1)$, overlap $\le 2$).
4. Exact $(-1)^r r/p$ $p$-adic pole and higher-order $s > r$ pole vanishing for linear-in-$y$ predicate curves.
5. Explicit counterexamples: $2^6 - 1 = 63$ common-factor completions with $\ker A = 0$, $\Lambda^{(2)}$ band-flooding ($\ge N/3$ indices for every $b'$), denominator LCM contrast, and Match3 $2^p$ threshold gap.
6. End-to-end two-party terminal recovery (exact huge prefix, Taylor error $\le e^{-L}/8$, 100% exact ternary signs, Johnson bound).
