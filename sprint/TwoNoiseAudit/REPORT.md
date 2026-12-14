# Independent Adversarial Audit & Extensions of the Unrestricted-Randomness Two-Noise Proof

Audited proposal: the unrestricted-randomness (arbitrarily tape-dependent $v_c^{(\omega)}(y)$) two-layer proof with private counts $c_a \sim \mathrm{Unif}\{1,\dots,S\}$ and balanced public multiplicities $m_l$, compared against [balanced.md](../balanced.md), [repeated.md](../repeated.md), and [BalanceAudit/REPORT.md](../BalanceAudit/REPORT.md). All claims, sharpenings, and counterexamples are independently verified in [audit_twonoise.py](audit_twonoise.py) with execution log [audit_twonoise.log](audit_twonoise.log).

---

## 1. Verdict & Executive Summary

**Overall Verdict: SOUND.** Every step, conditioning quantifier, and edge case in the proposed proof is mathematically rigorous and yields $A K^2 r^2 (C + r\ell)\ell^{5.5} = \Omega(N)$ ($W = \widetilde\Omega((N/(A K^2))^{1/3})$) for arbitrarily tape-dependent $v_c^{(\omega)}(y)$, cleanly bypassing both Obstruction 1 (no post-$\omega$ pruning of inputs; $E_c$ is revealed, not dropped) and Obstruction 2 (random $c_a$ breaks Case-1 exact cancellation) from `BalanceAudit/REPORT.md` §4.1.

**Key Sharpenings & Square-Root Barrier:**
1. **Single shared count $c \sim \mathrm{Unif}\{1,\dots,S\}$ + zero-sum cube-slicing + noisy binary search (saves $\ell^3$):** Replacing $2n+1$ independent $c_a$ by a **single shared** $c \sim \mathrm{Unif}\{1,\dots,S\}$ writes $P = A_0 + c B_0$, removes the $1/|E_c| = 1/\ell$ loss from Case 1, handles arbitrary self-spikes $w(q,q)$ automatically (Test 5), and combined with `BalanceAudit` Thm. 1 + Feige–Raghavan–Peleg–Upfal noisy binary search sharpens the bound to
   $$A K^2 r^2 (C + r\ell')\ell'^{5/2} = \Omega(N) \quad\text{(bit model)}, \qquad A K^2 r^2 (C_{\mathrm{GT}} + r\ell')\sqrt{\ell'} = \Omega(N) \quad\text{(GT model)},$$
   with $\ell' = \lceil \log_2(2 n r K)\rceil$ and per-receiver average $\bar{A}$.
2. **Full square-root recovery at $A = 1$ (Test 4A):** When $w(q, y) \equiv w(q)$ (uniform attention weights, arbitrarily tape-dependent $v_c^{(\omega)}$), $g(z_a^1)-g(z_a^0) = w(q)(v_c(z_a^1)-v_c(z_a^0))$ is independent of $\theta$, so $|T - P| \le O(\sqrt{\ell'}\|d\|_2)$ with **$S = 1$** (no $c_a$ needed!). Case 1 disappears completely, recovering the full square-root exponent **$K r (C + r\ell')\ell'^{3/2} = \Omega(N)$** ($W = \widetilde\Omega(\sqrt{N/K})$).
3. **Information-theoretic cube-root barrier for any $A > 1$ (Tests 3, 4B):** Within the two-noise $(c_a, m_l)$ architecture at $L = 2n$, the cube-root exponent $A K^2 r^2 n = \Omega(N)$ is **sharp** even at $A = 1 + 10^{-6}$ (and even with binary search over $K$, heterogeneous $S_a$, or non-uniform $c_a$), via an explicit two-half attack forcing $\Omega(n r K \cdot \max_k\Pr[c=k] + n r K \cdot A\mathbb{E}[c]/b)$ genuinely unresolved tests and the universal bound $\mathbb{E}[c]\cdot\max_k\Pr[c=k] \ge 1/2$. Sender-only $w_h(y)$ ($A=2$) also fails to kill Case 1 even after pruning $w_h, v_h, w_h v_h$ (Test 4B). Varying $L \in [2n, nr)$ cancels $L$ in Case 1 while worsening Case 2 by $L^2$; at $L = \Theta(nr), S=1$ it recovers `BalanceAudit`'s Bertrand-Ballot bound $A K r^3 C\ell'^{3/2} = \Omega(N)$ (which still beats Two-Noise when $K \gg r$).

---

## 2. Step-by-Step Rigor Verification

1. **Construction & Match3 correctness:** Drawing $(U_1,\dots,U_L, t, A_i^0, A_i^1, B_i^0)$ i.i.d. uniform mod $M=N^4$ ($B_i^1 = -t-A_i^1$) together with $\pi \in S_n$, $c_a \in [1,S]$, and balanced $m_l$ independently of $\omega$ and $(x,y)$ ensures accidental hits occur w.p. $O(n^2/N^4)$ and network error on the input is $\le 1/3$. Since $c_a \ge 1$, every active private symbol and $t$ appears $\ge 1$ time; public rows plus $S(2n+1)$ reserved rows sum to $N$ exactly.
2. **$3n$-merge hypergeometric tail bound & $s=0$ exactness (Test 1):** Merging $n$ alternatives of each of the 4 lists with $L=2n$ references gives $\mathrm{Hypergeom}(3n, 2n, k)$ with mean $2k/3$; Hoeffding without replacement gives $\Pr[u_k < k/3] \le e^{-2k/9}$, union-bounding to $\ll N^{-15}$ for $k \ge d = \lceil 100\ell\rceil$. Discarding the top $d$ and bottom $d$ alternatives (after random tie-breaking) guarantees strict-tail dominance $a_{\mathrm{kept}} \le 2u$ for every threshold $\tau$ (avoiding tie-splitting) and $\sum_{i\in I_c,\text{ 4 opts}}(v_c(z_i)-\theta)^2 \le 8s^2$ simultaneously for all $\theta$. When $s = 0$, every light option satisfies $v_c(z) = \theta$, while all $E_c$ (including $t$) are public/revealed, so $T = P$ identically with zero error.
3. **Revealing $R = \bigcup_c E_c$ while predicting $R\setminus E_c$ as light:** Revealing $(\tilde{x}_i, \tilde{y}_i)$ for $i \in R$ costs $\le 16 r d = O(r\ell)$ bits. For channel $c$, treating $R\setminus E_c$ as light keeps $|E_c| \le 16d + 1 = O(\ell)$ and makes $P_{\mathrm{light}}$ depend only on $(U,A,B,\omega,c_a,w_A,w_B)$ — independent of the revealed bits of $R$. Conditioning $\mathrm{Bernoulli}(p_A)^n$ on its mode $\sum \tilde{x}_i = w_A$ (prob $\ge 1/(n+1)$) gives $|T-P| \le 100 S\sqrt{\ell}\,s$ simultaneously over all $(6n+1)rK$ formal tests w.p. $1 - O(N^{-10})$.
4. **Case 2 ($\|d\|_2 \ge s/(16A)$):** Conditioning on $(x,y,\omega,U,t,A,B,\pi,c_a)$, only $m$ is random; `balanced.md`'s $J=\lceil 1000\ell\rceil$ balanced sign vectors yield unresolved probability $N^{-20} + O(A S \ell^{3/2}/b)$ (Test 2).
5. **Case 1 ($\|d\|_2 < s/(16A)$):** Under $b/(AS) \ge C_0$ (WLOG since otherwise $N = O(ASn)$ already proves the theorem), $|G_{\mathrm{pub}}| > b\sqrt{L}\,s/(2A)$ while $|P_{\mathrm{light}} + \sum_{a\in E_c} S g(U_{a\bmod L})| \le 9 S\sqrt{n}\,s$ (each $U_l$ is filler for $\le 3$ slots). If $\max_{a\in E_c} |g(z_a^{\mathrm{actual}}) - g(U_{a\bmod L})| < \frac{b\sqrt{L}\,s}{8 A S |E_c|}$, the test is deterministically resolved for every draw of $(c_a)$. Otherwise the maximizer $a^* \in E_c$ is fixed before $(c_a)$ is drawn, does not appear in $P_{\mathrm{light}}$ ($a^* \notin \mathrm{Light}_c$), and conditioning on $c_{-a^*}$ moves $P$ in steps of $\Delta \ge \Omega(b\sqrt{n}\,s/(AS\ell))$, yielding unresolved probability $\le \frac{1}{S} + O\!\left(\frac{A S \ell^{3/2}}{b\sqrt{n}}\right)$ (Test 2).
6. **Accounting & last-layer simulation:** Unresolved tests are public, $T$ splits additively between Alice and Bob, and every row has public ownership. Expected repair cost is $O(n r K \ell^2(\frac{1}{S} + \frac{A S \ell^{3/2}}{b}))$; setting $S = \Theta(r K \ell^2)$ and $n = \Theta(C + r\ell)$ yields $A K^2 r^2 (C + r\ell)\ell^{5.5} = \Omega(N)$.

---

## 3. Sharpenings & Square-Root Analysis

### 3.1 Single Shared Count $c$ + Cube-Slicing + Noisy Binary Search
Use one $c \sim \mathrm{Unif}\{1,\dots,S\}$ for all $2n+1$ private/target slots and zero-sum cube-slicing (`BalanceAudit` Thm. 1) for $m_l$. Then:
$$P = \underbrace{G_{\mathrm{pub}} + S\sum_{\text{all } a} g(U_{a\bmod L})}_{A_0\text{ (indep. of }c)} \;+\; c\cdot\underbrace{\left(\sum_{a\in\mathrm{Light}_h}(\bar{g}_a - g(U_{a\bmod L})) + \sum_{a\in E_h}(g(z_a^{\mathrm{actual}}) - g(U_{a\bmod L}))\right)}_{B_0\text{ (indep. of }c,m)}.$$
- **Hoeffding window:** $|T - P| \le 100\,c\sqrt{\ell'}\,s$ (linear in $c$).
- **Case 2:** Cube-slicing gives $\Pr_m[|P| \le 100\,c\sqrt{\ell'}\,s \mid c] \le N^{-20} + O(A c\sqrt{\ell'}/b)$, averaging to $O(A S\sqrt{\ell'}/b)$.
- **Case 1:** $|A_0| > b\sqrt{L}\,s/(4A)$, so any potentially unresolved test has $|B_0| \ge b\sqrt{L}\,s/(8 A S)$ (no $|E_h| = O(\ell)$ loss!), giving $\Pr_c[|P| \le 100\,c\sqrt{\ell'}\,s] \le \frac{1}{S} + O\!\left(\frac{A S \sqrt{\ell'}}{b\sqrt{n}}\right)$.
- **Self-spikes for free (Test 5):** For an active private receiver $q = A_{i_0}^a$ with arbitrary $w(q,q) \ge 1/A$, putting $c g(q)$ into $c B_0$ leaves $A_0$ off-diagonal, resolving Case 1 automatically without `BalanceAudit`'s Subcase 2b.
- **Bound:** With noisy binary search ($O(\ell')$ bits) and $S = \Theta(r K \ell')$, we obtain $A K^2 r^2 (C + r\ell')\ell'^{5/2} = \Omega(N)$ (GT: $S=\Theta(rK)$, $A K^2 r^2 (C_{\mathrm{GT}} + r\ell')\sqrt{\ell'} = \Omega(N)$).

### 3.2 Full Square-Root Recovery at $A = 1$ vs. Sharpness Barrier for $A > 1$
- **Positive ($A = 1$, Test 4A):** When $w(q, y) \equiv w(q)$, $g(z_a^1)-g(z_a^0) = w(q)(v_c(z_a^1)-v_c(z_a^0))$ has sum of squares $\le 16\|d\|_2^2$ on $\mathrm{Light}_c$ for **every** $\theta \in \mathbb{R}$. Setting $S = 1$ gives $|T-P| \le 100\sqrt{\ell'}\|d\|_2$; if $\|d\|_2 = 0$ then $T = P$ exactly, and if $\|d\|_2 > 0$ cube-slicing gives unresolved probability $O(\sqrt{\ell'}/b)$ with zero Case-1 failures, recovering **$K r (C + r\ell')\ell'^{3/2} = \Omega(N)$** ($W = \widetilde\Omega(\sqrt{N/K})$).
- **Barrier ($A > 1$, Test 3):** Split the $r$ channels into two halves. On Half 1, set $v_c(y) = V\mathbf{1}[y\in O_c]$ ($\Pr[O_c]=1/(2n)$), $w_c(q,y) = 1 - (1-1/A)\mathbf{1}[y\in S_{q,c}]$ ($\Pr[S_{q,c}]=1/(2n)$), and $\theta_k = k V/(N - \frac{1}{2}(1-1/A))$ ($k=1,\dots,K-1$). W.p. $\Omega(1)$, $O_c$ hits 1 revealed slot $a_1$, $S_{q,c}$ hits 1 unrevealed light slot $a_2$, and $U$ misses both; then $m_l$ has zero effect and whenever $c_{a_1} \in [1, K-1]$ (prob $\Omega(K\cdot\max_k\Pr[c=k])$), the sign of $T(\theta_{c_{a_1}})$ flips with $a_2$'s private bit — **genuinely unresolved** even at $A = 1 + 10^{-6}$ and even with binary search over $K$. On Half 2, `BalanceAudit` Test-5A forces $\Omega(n r K \cdot A\mathbb{E}[c]/b)$ genuinely unresolved tests. Since every positive integer law satisfies $\mathbb{E}[c]\cdot\max_k\Pr[c=k] \ge 1/2$ (and heterogeneous $S_a$ fail by AM–HM), the minimum over all distributions of $c$ is $\Omega(n r K\sqrt{A n/N})$, making $A K^2 r^2 n = \Omega(N)$ information-theoretically tight for the two-noise architecture.

---

## 4. Verification Artifacts (`sprint/TwoNoiseAudit/`)

- [REPORT.md](REPORT.md): This audit report.
- [audit_twonoise.py](audit_twonoise.py): Pure-stdlib adversarial suite (5 test groups: $3n$-merge tail bound & $s=0$; independent-$c_a$ vs shared-$c$ Case 1/Case 2; cube-root sharpness barrier at $A=1+10^{-6}$; $A=1$ square-root recovery & sender-only $w$ counterexample; self-spikes under shared-$c$).
- [audit_twonoise.log](audit_twonoise.log): Deterministic pass log (`ALL TWONOISEAUDIT TESTS PASSED`).
