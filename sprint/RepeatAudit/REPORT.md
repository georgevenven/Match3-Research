# Independent Adversarial Audit of `sprint/repeated.md`

## 1. Verdict & Executive Summary

**Overall Verdict: Core theorem and proof architecture are SOUND, with one genuine interface/quantifier gap in the Layer 2 exact-softmax bullet (lines 7 & 12), one finite-test bug in `sprint/repeated.py`, and substantial polylogarithmic strengthenings (saving $\ell^{5/2}$ in eq. (1) and $\ell^{7/2}$ in the 2-layer exact-softmax bound).** The polynomial exponent $r^5 C$ (giving $W = \widetilde\Omega((N/K)^{1/6})$) resists all local perturbations of the marking/dithering framework, as confirmed by explicit adversarial constructions.

- **Audited targets:** [repeated.md](../repeated.md), [repeated.py](../repeated.py), and [PosFree.lean](../../work/PosFree.lean) (plus [FullHead.lean](../../work/FullHead.lean), [RealHead.lean](../../work/RealHead.lean), [SparseLayer.lean](../../work/SparseLayer.lean), [Grid.lean](../../work/Grid.lean), [TraceWords.lean](../../work/TraceWords.lean)).
- **Verification suite:** [stress_test.py](stress_test.py) and [stress_test.log](stress_test.log) (all 9 adversarial tests PASS).

---

## 2. Step-by-Step Adversarial Audit

### 2.1 Public Construction, Composite Modulus $M = N^4$, and Coincidences (Lines 17–26)
- **Accidental hits (line 23):** Every formal symbol in $\{0, t, U_1, \dots, U_L, A_i^0, A_i^1, B_i^0, B_i^1\}$ is a linear form in the independent uniform $\mathbb Z_M$ variables $(t, U_1, \dots, U_L, A_i^0, A_i^1, B_i^0)$ with $B_i^1 = -t - A_i^1$. For any non-intended pair $\{u, v\}$ (allowing reuse $u = v$ or $u \in \{0, t\}$):
  1. Neither is $B_i^1$: $t + u + v$ has $t$-coefficient $c \in \{1, 2, 3\}$, so conditional on the remaining variables there are at most $\gcd(c, M) \le 3$ solutions in $\mathbb Z_M$ (sharp when $3 \mid N$, e.g., $3t \equiv 0 \pmod{N^4}$).
  2. One is $B_i^1$, the other is $w \notin \{B_j^1\}$ with $w \ne A_i^1$: $t + B_i^1 + w = w - A_i^1$ has $A_i^1$-coefficient $-1$ (prob $1/M$).
  3. Both are $B_i^1, B_j^1$ (including $i = j$): $t + B_i^1 + B_j^1 = -t - A_i^1 - A_j^1$ has $t$-coefficient $-1$ (prob $1/M$).
  Union bounding over all $O(N^2)$ formal pairs holds **simultaneously for all disjoint $(x, y)$**, for both reuse and distinct-indices Match3. Verified in Test 1.
- **Coincidences & formal names (line 25):** Because Layer 1 is position-free, assigning each formal candidate $U_l$ strictly its $m_l$ physical rows (and $0$ strictly the remaining anchor rows) yields a valid disjoint partition of all $N$ physical positions even if $U_l = U_{l'}$ or $U_l \in \{0, t\}$. **Bug in `sprint/repeated.py`:** Lines 159–161 (`dict(zip(U, m))`) and line 202 (`public[q]`) overwrite/double-count colliding symbols, failing `public.total() + 2*n == N` on collisions (reproduced in Test 4; `repeated.md` itself is unaffected).

### 2.2 Maximal-Volume Leave-One-Out Lemma (Lines 27–39)
- **Proof check:** Let $v_1, \dots, v_{j+1} \in \mathbb R^2$, $V = \operatorname{span}(v_1, \dots, v_{j+1})$.
  - $\dim V = 0$: $0$ violators.
  - $\dim V = 1$: any $i^*$ maximizing $\|v_i\|$ dominates every other $v_i$ ($|v_i \cdot u| \le |v_{i^*} \cdot u|$), so $\le 1$ violator (and $0$ on ties).
  - $\dim V = 2$: choosing $\{a, b\}$ maximizing $|\det(v_a, v_b)| > 0$ gives $v_i = \lambda_i v_a + \mu_i v_b$ with $|\lambda_i|, |\mu_i| \le 1$ by Cramer's rule, so for $i \notin \{a, b\}$, $|v_i \cdot u| \le |v_a \cdot u| + |v_b \cdot u| \le 2 \max_{k \ne i} |v_k \cdot u|$. Thus violators $\subseteq \{a, b\}$ (at most $2$, including all ties).
  - Permutation equivariance under i.i.d. sampling gives probability $\le 2/(j+1)$. **Sound.**
- **Sharpness & alternative:** Factor $2$ is sharp: on $v = \{(2,0), (-1,2), (-1,-2)\}$, threshold $2$ has $0$ violators while threshold $1.99$ has all $3$ violating (Test 2). An $\ell_2$ leverage-score alternative ($|D_c(z) \cdot u| > \sqrt{2}\|D_c(U) u\|_2$) also gives $\le 2/(j+1)$ (since $\sum \tau_i \le 2$ and each violator has $\tau_i > 2/3$) and tightens the constant $5$ in eq. (4) to $3$ (Test 2).

### 2.3 Marking & Revelation Cost Eq. (3) (Lines 41–48)
- **Target $t$:** Every option $A_i^0, A_i^1, B_i^0, B_i^1 = -t - A_i^1$ is marginally uniform independent of $(t, U_1, \dots, U_L)$, giving expected cost $O(nr/L)$.
- **Public candidates $q \in \{0, U_1, \dots, U_L\}$ ($L+1$ candidates):** Crucially, we do **not** condition on $t$. For any two distinct slots $s_1 \ne s_2$ and any choice of options $(z_1, z_2)$—including mates $(A_i^1, -t - A_i^1)$ and pairs $(B_i^1, B_j^1)$ ($i \ne j$)—$(z_1, z_2)$ is uniform on $\mathbb Z_M^2$ and independent of $(U_1, \dots, U_L)$. Splitting $U_{-l_0}$ into two disjoint halves of size $\lfloor(L-1)/2\rfloor \ge 1$ (valid since $L = \lceil A n r^2 \rceil \ge 3$) makes the two coordinate-option events conditionally independent given $q$, yielding $\Pr[s_1, s_2 \text{ both marked at } q] = O(r^2/L^2)$. Using $d \mathbf 1_{d \ge 2} \le d(d-1)$ and summing over $\binom{2n}{2}$ pairs and $L+1$ candidates gives $O(n^2 r^2 / L)$.
- **Private candidates ($4n$ candidates):** Own slot is always marked; any option $z$ of any other slot $s' \ne \text{own}(q)$ is marginally uniform independent of $(q, U_1, \dots, U_L)$ (same pairwise law as above, including its mate!). With $d'$ other marks, revelation cost is $(1 + d')\mathbf 1_{d' \ge 1} \le 2d'$, contributing $4n \cdot O(nr/L) = O(n^2 r / L)$.
- **Ownership (line 47):** For a private candidate $q$, either $d_q \ge 2$ (all marks revealed, 0 unknown) or $d_q = 1$ (only its own slot is marked, owned by $q$'s party). For a public candidate $q$, at most 1 unrevealed mark remains; assigning all physical rows of $q$ to that bit's owner gives a **public** disjoint partition of $[N]$. **Sound.**

### 2.4 Conditioning, Hoeffding Bound, and Eq. (4) (Lines 50–81)
- **Monotone cuts (lines 52–57):** $w(q, y) > 0$ ensures $\sum_j g(z_j) > 0$ (or $\ge 0$) is equivalent to $\mu > \theta$ (or $\ge \theta$), and $g(y) - g(0) = D_c(y) \cdot (1, -\theta)$. At most $K-1$ cuts suffice even with singleton point intervals $\{c\}$ (using `>= c` and `> c`, tested in Test 8). On finite length-$N$ inputs, attainable means for active candidates are separated by $\le K-1$ cuts depending only on $(q, \omega)$. Inactive private options and zero-multiplicity public symbols are never used by Layer 2.
- **Hoeffding conditioning (line 69):** Fix $(x, y)$, $\omega$, candidate $q$, and condition on $(t, U_1, \dots, U_L, q)$. Setting aside the entire index $i_0$ when $q$ is private is **essential** because $q$'s mate $B_{i_0}^1 = -t - A_{i_0}^1$ becomes deterministic given $(t, q)$ (Test 3). On Alice's side separately, $(A_i^0, A_i^1)_{i \ne i_0}$ are i.i.d. uniform on $\mathbb Z_M^2$; on Bob's side separately, $(B_i^0, -t - A_i^1)_{i \ne i_0}$ are i.i.d. uniform on $\mathbb Z_M^2$. Defining `light(q)` strictly from marks *at $q$* (ignoring revelations by other candidates!) preserves symmetry under orientation flips; Test 3 demonstrates that dropping externally revealed slots breaks symmetry (nonzero bias $-2.5$). Hoeffding gives $\Pr[|E_A| > 8\sqrt{\ell \mathcal R_A}] \le 2e^{-128\ell}$ (exact constant: $2 \cdot 64 = 128$), same for Bob, and the set-aside mate adds $\le \sqrt{\mathcal R}/2$, total $(8\sqrt 2 + 1/2)\sqrt{\ell \mathcal R} < 12\sqrt{\ell \mathcal R} < 20\sqrt{\ell \mathcal R}$. Union bound over $O(N r K) \le O(N^3)$ tests gives failure $\le O(N^3) \cdot 4 e^{-128\ell} \ll N^{-8}$. **Sound.**
- **Eq. (4) (lines 71–81):** If $d = 0$, eq. (2) forces $f(z) = 0$ for every light option, so $\mathcal R = 0$ ($0/0 = 0$). Otherwise $|f(z)| \le 2\|d\|_2 \implies \mathbf 1_{\rm light} \frac{f(z)^2}{\|d\|_2^2} \le 5 \frac{f(z)^2}{\|d\|_2^2 + f(z)^2}$. Dropping $q = U_{l_0}$'s own coordinate from the denominator only increases the fraction (still valid when $f(z) = 0$ via $0/0 = 0$), and exchangeability of $L$ i.i.d. terms gives expectation $\le 5/L$. Summing over $\le 2n$ slots with $(a-b)^2 \le 2(a^2+b^2)$ yields $\mathbb E[\mathcal R / \|d\|_2^2] \le 40 n / L$. **Sound.**

### 2.5 Random Multiplicities & Anti-Concentration (Lines 82–94)
- $0 \le m_l = JB + \sum_{j=1}^J \varepsilon_l^j c_j \le 2JB \le b$ are legal integers. Even when $B = 0$ ($b < 2J$), $\frac{1}{B+1} < \frac{2J}{b}$ remains valid for all $b \ge 1$.
- Paley–Zygmund on $Z^2 = (\sum_l \varepsilon_l d_l)^2$ uses $\mathbb E[Z^4] \le 3\|d\|_2^4$, giving $\Pr[|Z| \ge \|d\|_2/2] \ge \frac{(3/4)^2}{3} = 3/16$. For $J = \lceil 200\ell \rceil$, $(13/16)^J < (2N)^{-59} \ll N^{-20}$.
- Conditional on the first working $j^*$ and $c_{-j^*}$, the arithmetic progression has step $\ge \|d\|_2/2$, so $\Pr[|P| \le 20\sqrt{\ell \mathcal R}] \le N^{-20} + \frac{1 + 80\sqrt{\ell \mathcal R}/\|d\|_2}{B+1}$. Averaging via Jensen and eq. (4) gives $O(\frac{\ell(1 + \sqrt{\ell n/L})}{b}) + N^{-20} = O(\ell^{3/2}/b) + N^{-20}$ (note $\sqrt{n/L} \le 1/r$ was coarsely bounded by $1$). **Sound (and significantly improvable — see Section 4).**

### 2.6 Communication, Comparisons, and Randomized Quantifiers (Lines 95–112)
- **Randomized quantifiers:** Public randomness is $(\omega, S, m, R_{\rm cmp}, R_{\rm last})$. For every fixed $(x, y)$ and every fixed network tape $\omega$, eq. (5) holds in expectation over $(S, m)$, so capping pre-simulation at $cn/2$ bits fails with prob $\le 6/1000$ by Markov; Hoeffding fails with prob $O(N^{-8})$; comparisons fail with prob $O(N r K \cdot N^{-12}) \le O(N^{-9})$; accidental hits fail with prob $O(N^{-2})$. Independence of $\omega$ from $(S, m)$ ensures $\Pr_{\omega, S, m}[\mathcal N_\omega(X) \ne \operatorname{Match3}(X)] \le 1/3$ by averaging the worst-input $1/3$ bound over $(S, m)$. Total worst-case error for fixed $(x, y)$ is $\le 1/3 + 1/100 + 6/1000 + o(1) < 2/5$ for large $N$, contradicting Razborov's $\Omega(n)$ bound (with constant-error amplification to $2/5$). Small $N < N_0$ is absorbed into $\Omega(N)$. **Sound.**
- **Comparison protocol (line 97):** Ranking the union of $\le 2^n$ values on each side produces $\le 2^{n+1}$ distinct ranks ($n+1$ bits, so $n+2$ suffices). Binary search takes $\lceil\log_2(n+2)\rceil \le \ell$ rounds of $\lceil 13\ell \rceil$ fresh random parity checks, costing $O(\ell^2)$ bits at error $\le N^{-12}$. Works with prior transcripts fixed since fresh coins are independent of the transcript. **Sound for the Layer 1 repair phase.**

---

## 3. Genuine Gaps, `PosFree.lean` Audit, and Repairs

### Gap 1 (Genuine Interface & Union-Bound Gap): Layer 2 Exact-Softmax Simulation (Lines 7 & 12)
1. **Domain-size mismatch between lines 7 and 12:** Line 7 defines $C$ abstractly *"when Alice and Bob hold disjoint pieces of the first-state array"*, with no restriction on the number of possible local inputs on each side. Yet line 12's $C = O(1 + H_2 m_2 p_2 \ell^2)$ relies on line 97's $O(\ell^2)$ real comparison, which requires *"at most $2^n$ possible inputs on each side"*. On arbitrary first-state arrays of length $\le N$ over alphabet $\Sigma_1$, Alice has up to $|\Sigma_1|^N$ possible subtotals (rank length $N \log_2 |\Sigma_1|$ bits, giving $O(\log(N \log |\Sigma_1|) \cdot \ell)$ per comparison—or unbounded if $|\Sigma_1|$ is not bounded on invalid inputs!).
2. **Union-bound overflow when $H_2 m_2 p_2 \gg N^{12}$:** Line 12 performs $T = H_2 m_2 p_2$ comparisons. At per-comparison error $N^{-12}$ (cost $O(\ell^2)$), the union bound fails whenever $H_2 m_2 p_2 > N^{12}/100$ (Test 9).
3. **Missing Layer 2 public-interval condition:** Line 12 omits stating explicitly that the Layer 2 rounding intervals are public given the target's first state and network coins (needed for binary search).

**Clean Repair:**
- Qualify line 7 to *"on any subproblem where each party's owned rows are determined by at most $2^n$ private inputs ($n \le N$)"* (which is all the reduction uses).
- State in line 12 that the Layer 2 monotone intervals are public given the target's first state and network coins.
- For $H_2 m_2 p_2 \le N$, run $H_2 m_2 p_2$ comparisons at error $\frac{1}{100 N}$ each (costing $O(H_2 m_2 p_2 \ell)$ via noisy binary search, or $O(H_2 m_2 p_2 \ell^2)$ via elementary binary search); for $H_2 m_2 p_2 > N$, Alice simply sends her $n$-bit input $x$ in $n \le N < H_2 m_2 p_2$ bits with $0$ error. Thus $C = O(1 + H_2 m_2 p_2 \ell)$ holds **unconditionally** for the reduction's interface.

### Gap 2: Actual `work/PosFree.lean` Alignment
Inspecting [PosFree.lean](../../work/PosFree.lean) reveals exact structural matches and subtle caveats:
1. **Per-head rounding before summation:** `raw P A X i o = ∑ h, coord P A X i h o` applies `P.eval` (`Grid.q R` or `FullHead.head R`) **inside** `coord` before summing across `h : H`. Thus for `PosFree.Model F H` with $m = |F|$, $H = |H|$, $D = \text{blocks.length} = 2$:
   - Layer 1 has $r = H m$ scalar head outputs `coord`, and `raw` + `act` is an admissible local map (note `PosFree.lean` has no residual connection, strictly weaker than `repeated.md`'s local maps).
   - `PosFree.cost T p = m * p * H * D = 2 m p H = W`.
2. **External alphabet & tick hypotheses required:** `PosFree.Model` itself carries no bound on the image size $K$ of `Grid.q R` (`R^(-192) * ℤ` is infinite) and no bound on internal ticks of `FullHead.head R`. Applying `repeated.md` to `PosFree.outputGrid R` requires an external alphabet certificate such as `TraceWords.Fits S (PosFree.outputGrid R) T N M` with $\#S \le K$ (and $\#S \le 2^{p_2}$ for Layer 2), as used in [CubeModel.lean](../../work/CubeModel.lean) and [WindowModel.lean](../../work/WindowModel.lean). For `PosFree.fixed R`, Layer 1 is **not** covered (correctly acknowledged in line 15), and Layer 2 requires an explicit tick bound like `GridMatrix.safe` (correctly acknowledged in line 13).
3. **Corollary $W = \widetilde\Omega((N/K)^{1/6})$ (line 15):** Substituting $r = H m$ and $C = O(1 + H m p \ell^2)$ gives $K (Hm)^6 p \ell^{11/2} = \Omega(N)$. Since $W^6 = 64 (Hm)^6 p^6 \ge 64 p^5 (Hm)^6 p$, we indeed get $W = \Omega(p^{5/6} (N/K)^{1/6} \ell^{-11/12}) = \widetilde\Omega((N/K)^{1/6})$ for $p \ge 1$.

---

## 4. Strengthened Theorem & Exponent Barrier Analysis

### 4.1 Strengthening A: Uniform Multiplicities + Cube-Slicing (Saves $\ell$ to $\ell^{3/2}$, Eliminates $J, B, N^{-20}$)
Replace `repeated.md`'s $J$-projection dither ($J = \lceil 200\ell \rceil$, $B = \lfloor b/(2J) \rfloor$) with **direct i.i.d. uniform multiplicities** $m_1, \dots, m_L \stackrel{\text{i.i.d.}}{\sim} \operatorname{Unif}(\{0, 1, \dots, b\})$.

**Lemma (Uniform-Box Anti-Concentration).** *For all $L \ge 1$, $b \ge 1$, $d \in \mathbb R^L \setminus \{0\}$, $x \in \mathbb R$, and $W \ge 0$,*
$$\Pr_{m \sim \operatorname{Unif}(\{0,\dots,b\}^L)}\!\left[\left|\sum_{l=1}^L m_l d_l - x\right| \le W\right] \le \frac{24\sqrt 2}{11}\cdot\frac{1 + W/\|d\|_2}{b+1} < \frac{3.09}{b+1}\left(1 + \frac{W}{\|d\|_2}\right).$$

*Proof (5 lines).* Let $U_1, \dots, U_L \stackrel{\text{i.i.d.}}{\sim} \operatorname{Unif}([-1/2, 1/2])$ be independent of $m$. Then $\widetilde m_l := m_l + U_l \stackrel{\text{i.i.d.}}{\sim} \operatorname{Unif}([-1/2, b+1/2])$, and $\widetilde S := \sum_l \widetilde m_l d_l = S + Z$ where $Z = \sum_l U_l d_l$ is independent of $S = \sum_l m_l d_l$. Since $\operatorname{Var}(Z) = \|d\|_2^2/12$, Chebyshev gives $\Pr[|Z| \le \|d\|_2] \ge 11/12$. Whenever $|S - x| \le W$ and $|Z| \le \|d\|_2$, we have $|\widetilde S - x| \le W + \|d\|_2$, so $\frac{11}{12}\Pr[|S-x|\le W] \le \Pr[|\widetilde S - x| \le W + \|d\|_2]$. Writing $\widetilde S = (b+1)\|d\|_2 \langle V, a\rangle - \text{const}$ with $V \sim \operatorname{Unif}([0,1]^L)$ and unit vector $a = d/\|d\|_2$, **Ball's cube-slicing theorem (1986)** bounds the density of $\langle V, a\rangle$ by $\sqrt{2}$ everywhere (a 4-line elementary Hölder+$\operatorname{sinc}$ proof gives constant $2.3$ without Ball's sharp $\sqrt{2}$: if $\max_l |a_l| > 1/\sqrt{2}$ condition on $V_{-l^*}$; else apply Hölder with $p_l = 1/a_l^2 \ge 2$ to $\frac{1}{2\pi}\int \prod_l |\operatorname{sinc}(a_l t/2)| dt$). Integrating over the interval of length $2(W+\|d\|_2)$ gives $\Pr[|\widetilde S - x| \le W+\|d\|_2] \le \frac{2\sqrt 2}{b+1}(1 + W/\|d\|_2)$, completing the proof. $\square$

Verified exhaustively across 132 discrete distributions in Test 5 (max observed constant $1.8701 \le 3.0856$). Plugging $W = 20\sqrt{\ell'\mathcal R}$ and retaining $\sqrt{n/L} = O(1/r)$ from eq. (4) yields per-test repair probability $O\big(\frac{1 + \sqrt{\ell'}/r}{b}\big)$ with **zero** $N^{-20}$ floor.

### 4.2 Strengthening B: Noisy Binary Search for Comparisons (Saves Another $\ell$ in Both Layers)
Replacing naive binary search ($O(\ell^2)$ bits) with **Feige–Raghavan–Peleg–Upfal (1994)** random-walk noisy binary search (tested in Test 6) compares two $(n+1)$-bit ranks with error $\le \delta$ in $O(\log n + \log(1/\delta))$ bits. Setting $\ell' = \lceil \log_2(2 L r K) \rceil = O(\log(2 C r^3 K)) \le O(\ell)$:
- Layer 1 Hoeffding radius needs only $O(\sqrt{\ell' \mathcal R})$ and each repaired test costs $O(\ell')$ bits (error $\frac{1}{1000 L r K}$).
- Layer 2 exact-softmax simulation drops from $C = O(1 + H_2 m_2 p_2 \ell^2)$ to **$C = O(1 + H_2 m_2 p_2 \ell)$** (with the $n$-bit fallback when $H_2 m_2 p_2 > N$).

### 4.3 Combined Strengthened Bound
Total expected pre-simulation cost is $O\big(\frac{n^2 r^2}{L} + \frac{L^2 r K \ell'(1 + \sqrt{\ell' n/L})}{N}\big)$. At $L = \lceil A n r^2 \rceil$:
$$K r^4 (r + \sqrt{\ell'}) C \ell' = \Omega(N), \qquad \ell' = \lceil\log_2(2 C r^3 K)\rceil \le O(\ell). \tag{1'}$$
- Always implies $K r^5 C \ell^{3/2} = \Omega(N)$, and **$K r^5 C \ell = \Omega(N)$** whenever $r \ge \sqrt{\ell}$ (saving $\ell^{5/2}$ over eq. (1)).
- For 2-layer exact-softmax `PosFree.Model`: $K (Hm)^5 (Hm + \sqrt{\ell}) p \ell^2 = \Omega(N)$, improving $W$ from $\Omega((N/K)^{1/6} \ell^{-11/12})$ to **$\Omega(p^{5/6} (N/K)^{1/6} \ell^{-1/3})$** (saving $\ell^{7/2}$ inside the 6th root).

### 4.4 Why $r^5$ (Exponent $1/6$ in $W$) Is a Structural Barrier for This Architecture
Two natural attempts to lower $r^5$ fail quantitatively (confirmed in Test 7):
1. **Dropping "bad" public candidates ($m_l = 0$ when $d_{U_l} \ge 2$) to achieve $L = \Theta(n r)$:** On a 1-sparse $d$ supported on a single heavy $U_{l^*}$, $U_{l^*}$ is bad with probability $\Theta(n^2 r^2 / L^2) = \Theta(1/A^2)$ (observed $0.0475$ at $L = 4nr$), killing $\|d_G\|_2 = 0$ and forcing $\Omega(L r K \cdot n^2 r^2 / L^2) = \Omega(n^2 r^3 K / L)$ repairs—strictly worse whenever $K$ grows.
2. **Exploiting `PosFree.lean`'s receiver-independent $v_{h,o}(y)$:** Setting $w(q, y) = 10^9$ on $S_q$ (density $1/\sqrt{L}$) and $v_o(y) = 10^9$ on $T_o$ (density $1/\sqrt{L}$) creates $r$ distinct density-$1/L$ sets $S_q \cap T_o$ per receiver $q$, preserving the $\Theta(r^2/L^2)$ joint marking rate at $U_l$ (Test 7b: observed $0.00165 \approx 0.165(r/L)^2$).

---

## 5. Primary-Source Priority

| Technique / Result | Cited in `repeated.md` | Primary-Source Priority |
|---|---|---|
| $\Omega(n)$ randomized communication complexity of Set Disjointness | Razborov (1992) | **Kalyanasundaram & Schnitger** (SCT 1987 / *SIAM J. Discrete Math.* 1992) first proved $\Omega(n)$; **Razborov** (ICALP 1990 / *Theor. Comput. Sci.* 1992) gave the simplified distributional proof; **Bar-Yossef–Jayram–Kumar–Sivakumar** (JCSS 2004) gave the information-complexity proof. |
| Maximal-volume basis (coefficients in $[-1, 1]$) | Uncited ("elementary") | **Auerbach** (1930, PhD thesis, Lwów; Auerbach basis); rediscovered in TCS as *barycentric spanners* by **Awerbuch & Kleinberg** (STOC 2004 / *JCSS* 2008). |
| Sub-Gaussian tail for oriented pairs | Hoeffding | **Hoeffding** (1963, *JASA* 58:13–30). |
| Second/fourth-moment lower tail | Paley–Zygmund | **Paley & Zygmund** (1932, *Proc. Cambridge Philos. Soc.* 28:190–205). |
| Cube-slicing anti-concentration (Strengthening A) | N/A (new) | **Hensley** (1979, *Proc. AMS* 73:95–100) / **Vaaler** (1979); sharp $\sqrt{2}$ by **Keith Ball** (1986, *Proc. AMS* 97(3):465–473, "Cube slicing in $\mathbb R^n$"). |
| $O(\log n + \log(1/\delta))$ Greater-Than / noisy binary search (Strengthening B) | Naive $O(\ell^2)$ binary search | **Feige, Raghavan, Peleg & Upfal** (1994, *SIAM J. Comput.* 23(5):1001–1018); **Nisan** (1993) and **Viola** (2015, *Combinatorica* 35:495–520) for randomized GT communication complexity. |
| Match3 Transformer resource lower bounds ($W = mpHD$) | Uncited | **Sanford, Hsu & Telgarsky** (NeurIPS 2023, Theorem 7 & Conjecture 19); see also **Peng, Narayanan & Papadimitriou** (COLM 2024) for communication lower bounds on Transformers. |

---

## 6. Artifacts in `sprint/RepeatAudit/`

- [REPORT.md](REPORT.md): This audit report.
- [stress_test.py](stress_test.py): 9 finite adversarial tests covering composite $M = N^4$, Auerbach sharpness, conditioning/symmetry breaking, `repeated.py` coincidence bug, exact uniform-$m_l$ cube-slicing verification, noisy binary search GT, $r^5$-barrier adversaries, end-to-end 2-layer `PosFree` execution, and Layer 2 union-bound overflow.
- [stress_test.log](stress_test.log): Full deterministic execution log (`ALL AUDIT STRESS TESTS PASSED`).
