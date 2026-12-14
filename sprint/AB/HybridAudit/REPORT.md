# Independent Mathematical Referee Report: `sprint/Columns/hybrid.md`

**Target:** [`sprint/Columns/hybrid.md`](../../Columns/hybrid.md) (Sections 1–6)  
**Cross-checked imports & encodings:** [`sprint/Columns/actual.md`](../../Columns/actual.md), [`sprint/sparse_layers.md`](../../sparse_layers.md), [`sprint/gt-product.md`](../../gt-product.md), [`sprint/direct-product.md`](../../direct-product.md), [`sprint/checkerboard.md`](../../checkerboard.md), [`sprint/planted_xor.md`](../../planted_xor.md), [`sprint/AB/A12/report.md`](../A12/report.md)  
**Exact independent test suite:** [`audit_hybrid.py`](audit_hybrid.py) | **Full log:** [`tests.txt`](tests.txt)

---

## 1. Verdict

**Sound — no fatal errors found in Sections 1–6.** Theorem (1), the finite mod-$N^4$ direct-product and Sherstov encodings, the unknown-size Möbius expansion on wrong guesses, the $t$-block pattern-matrix bound (5), the marginal-to-majority reduction, and both Section 6 extensions all hold under the stated quantifiers.

However, this audit establishes:
1. **Four strict sharpenings** — most notably **completely eliminating** Section 6 Bullet 2's extra hypothesis of integer, polynomial-tick-bounded baseline entries for internal-floor Layer 2 (via a shifted clean-sum pivot guess), removing $\log_2(h_2)$ in both §6 Bullet 2 and the §1 rank-$q$ example, and removing $\log_2(2N)$ from `outputGrid` Layer-1 cost in §6 Bullet 1.
2. **Sharpness / falsification proofs for every key quantifier** — explicit $O(\log^3 N) \ll N$ two-layer counterexamples showing that relaxing pairwise locality of $e_j$ (to top-1/rigidity masks) or relaxing the all-inputs sparse cap $|B|\le kt$ (to unique-intersection inputs) literally falsifies (1); plus exact exponential blowup/cancellation counterexamples when $|B|\le K$ fails on wrong guesses or error tapes.
3. **Precise map of current stronger repository results** that strictly dominate (1) in special regimes ($k=0$, $R=0$, deterministic exact, known list sizes).
4. **Four minor clarifications / nitpicks** (literal $\mathbf{1}\mathbf{1}^\top + I$ vs. permuted $\mathbf{1}\mathbf{1}^\top + P$, per-head quantization requirement, exact-span vs. substitute in §6 Bullet 2, and exact numerical constants $b=47$, $d_{\min}=103$).

---

## 2. Section-by-Section Quantifier Audit (Sections 1–6)

### Section 1 (Setting, Finite Input Encoding, and Structural Quantifiers)
- **Finite input encoding (`actual.md` §2 + `hybrid.md` §4; Test 1):**
  - For $t,n\ge 1$ with $t(2n+1)\le N$, $P=tn$, $K=4N^2$: lower parts satisfy $|L|\le Pt-1 = t^2 n - 1 \le N^2/9 < K/36$. Wraparound $3(16K+N-1) < N^4$ fails for $N\le 13$ and holds for all $N\ge 14$ (hence $N\ge 16$; Test 1A).
  - Strict distinctness of $B_z$'s lower part $P\lfloor z/n\rfloor + P - 1 - z = (P-n)q + P - 1 - r$ holds for all $t,n\ge 1$ (since $P-n\ge n > r$ for $t\ge 2$). Only tags $(1,3,-4)$ sum to $0$, forcing $z=z'$, $\lfloor z'/n\rfloor=i$, and three distinct indices (both index conventions agree; Test 1B).
  - Restricting $(x,y)$ to the $u=\lfloor n/4\rfloor$ Sherstov 4-slot gadgets with zeroed remainders lies inside this family and matches $\mathrm{OR}_u^{\otimes t}$ identically (Test 1C).
- **Locality of $b_j, e_j$ (Test 6A):** Each $b_j, e_j$ is determined solely from $(Z_{\mathrm{targets}}, Z_j, \text{public data})$, independent of other outside senders and of guessed dense indices. *Sharpness:* On `actual.md` §2, a 2-layer solver with $H_1=m_1=p_1=H_2=m_2=p_2=1$ flags $f_z = x_z y_z$ in Layer 1 via exact mate lookup; if Layer 2 uses a global top-1 mask (attending to the *first* flagged sender per block), then $R=1, k=1$ on **all** inputs with $(R+1)L(k+1)^2 J^2 = O(\log^3 N) \ll N$ (Test 6A). Pairwise locality is therefore strictly necessary.
- **All-inputs sparse cap $|B|\le kt$ (Test 6B):** *Sharpness:* Using the **same** 2-layer network with a **purely local** pairwise mask ($e_j \ne 0 \iff f_z = 1$, depending only on $Z_j$), we get $R=1$, $|B|\le t$ ($k=1$) on every unique-intersection input ($\le 1$ hit per block), and exact solution at cost $O(\log^3 N) \ll N$ (Test 6B). Theorem (1) escapes this solely because the dual polynomial $\psi$ of degree $\ge d$ must be supported on Hamming weights $\ge d = \Omega(\sqrt{N/t})$, where the pairwise network has $|B| = \Theta(N) \gg kt$.
- **All-tapes quantifier & randomized asymmetry (Test 6C):** Requiring the conditions on **every tape, including error tapes**, is strictly necessary for the sparse cap $|B|\le K$ whenever bad tapes may depend on the input: even $\eta > 0$ input-dependent violations of $|B|\le K$ break (3) for fixed tapes. By contrast, an *input-independent* bad-tape set of probability $\eta < 1/6$ (or an input-dependent failure of the *dense-span* condition alone, keeping $|B|\le K$ universal, of probability $\eta < 1/6$) is salvageable by enlarging odd $b(\eta)$ (e.g., $\eta=1/12 \implies b=193$, Test 6C), whereas $\eta=1/3$ is strictly fatal (marginal accuracy $\frac{2}{3}\cdot\frac{1}{2}+\frac{1}{3}\cdot 1 = \frac{2}{3}$, conditional accuracy $1/2$).
- **Other Section 1 checks:**
  - *Block-count quantifier:* Hypothesis is only invoked at the single block count $t = \lceil C_3(R+1)L\rceil$ (when $t \le c_0 N$). Thus $R$ must be fixed prior to choosing $t$ (ruling out the circular trivial bound $R = t H_2(m_2+1)$). Nonnegative real $k\ge 0$ (including $k=0$ and $0<k<1$) and $R=0$ all work cleanly.
  - *Per-head quantization:* As in `actual.md`, quantization in both layers is per head, per coordinate (before cross-head summation); summing unrounded head means before rounding would yield degree-$H_i$ rational surfaces rather than linear comparisons/hyperplanes.
  - *Decoder generality:* Because the predictor receives $Z_{\mathrm{targets}}$ and all active outside records $\{Z_j:j\in A\}$, the proof holds even for an arbitrary **joint** decoder reading all $t$ targets' Layer-2 outputs, all $t$ target records, and all active outside records (confirming line 24).
  - *Minor nitpick on $\mathbf{1}\mathbf{1}^\top + I$ (line 26; Test 3A):* For literal $\mathbf{1}\mathbf{1}^\top + I$, the diagonal lies inside target-to-target entries, so the target-vs-outside submatrix is actually rank $1$. A *permuted* identity $\mathbf{1}\mathbf{1}^\top + P$ placing each target's exceptional entry on a distinct outside sender genuinely gives full rank $t$ on the target-vs-outside submatrix.

### Section 2 (Finite List of Predictions)
- **Affine forms, signed terms, exact ties, substitute relaxation (Test 3B):** Even when $b_j, e_j$ take negative signs (making intermediate offsets $D^{(0)}_{i,h} < 0$ on proper subsets $A\subsetneq B$) and quantizers have exact ties or isolated singleton cells, the $tH_2$ positivity forms $D_{i,h}(\lambda)>0$ and $\le t h_2(2^{p_2}-1)$ cut forms $N_{i,h,o}(\lambda)-\theta D_{i,h}(\lambda)$ give at most $M_{\mathrm{forms}} \le t h_2 2^{p_2} \le N h_2 2^{p_2}$ affine forms in $\mathbb{R}^R$ (since $H_2 \le h_2$). Filtering to $D_{i,h}(\lambda)>0$ preserves the true (or substitute) $\lambda^*$, and lexicographically ordering attainable Boolean vectors padded to $(1+M_{\mathrm{forms}})^{2R} \le 2^{2RL}$ yields $\le C_0(R+1)L$ description bits (with $C_0=3$, or $C_0=2$ via deletion-contraction).
- **Necessity of $\log_2(h_2)$ in $L$:** Unlike per-coordinate decoupled bounds, for a single shared $R$-dimensional basis across $H_2 m_2$ coordinates, $\log_2(h_2)$ inside $L$ is genuinely necessary by [`AB/A12/report.md`](../A12/report.md) Prop. 1 ($R=2, k=0, H_2=2^{2P}$).

### Section 3 (Unknown-Size Sparse Union on Wrong Guesses & $\gamma_2$ Bound)
- **Why unknown-size sparse union works on wrong guesses (Test 2A–2B):** Fix tape $\omega$ and description $d=(j_1,\dots,j_R,\mathrm{face\_idx})$. On **every** input $(x,y)$ — even when $d$ is a wrong or infeasible guess — the true active outside set $B = \{j\notin\mathrm{targets} : e_j(Z_{\mathrm{targets}}, Z_j, \omega)\ne 0\}$ is **independent of $d$** and obeys $|B|\le K=\min(N,\lfloor kt\rfloor)$. In eq. (3),
  $$f(B) = \sum_{\substack{S\subseteq[N]\setminus\mathrm{targets}\\|S|\le K}} [S\subseteq B]\sum_{A\subseteq S}(-1)^{|S|-|A|} f(A),$$
  two properties are essential and both hold:
  1. $f(A)$ evaluates the predictor using $Z_{\mathrm{targets}}$, $\{Z_{j_r}\}_{r=1}^R$, and the **actual** records $\{Z_j : j\in A\}$ (with fixed defaults on invalid/infeasible lists), and crucially **does not depend on $S\setminus A$**, so $\sum_{A\subseteq S\subseteq B}(-1)^{|S|-|A|} = \mathbf{1}[A=B]$ cancels identically (including $B=\varnothing$).
  2. $[S\subseteq B]$ and $f(A)$ together use at most $t+R+K$ actual first-layer records, with $\sum_{s=0}^K\binom{N-t}{s}2^s \le (1+2N)^K$ terms. For $b$ independent tapes, expanding independently in all $b$ list variables $(B^{(1)},\dots,B^{(b)})$ gives $\le (1+2N)^{bK}$ terms, each using $\le b(t+R+K)$ records (Test 2B).
- **Why $|B|\le K$ on wrong guesses cannot be dropped (Test 2C–2D):** If $|B| > K$ on wrong guesses, the truncated Möbius sum $M_K(B)$ fails eq. (3) and blows up exponentially: for $f(A)=(-1)^{|A|}$ at $|B|=K+1$, $M_K(B) = (-1)^{K+1} - (-2)^{K+1}$ (error $2^{K+1}$; e.g., $K=4$: true $-1$, $M_K = +31$, Test 2C). Worse, $M_K \tau$ can go negative on wrong guesses and cancel correct-guess mass inside Section 4's global expectation $\mathbb{E}_{\mu^{\otimes t}}$ (Test 2D: $E[(1+M_1\tau)/2]=0$ despite $\Pr[g=\tau]\ge 1/2$).
- **First-layer $\gamma_2$ bound (2) (Test 4A–4B):** After disclosing the $\le a$ input choice bits ($2^a$ rectangles), each exact-mean comparison reduces on the finite domain to ranks of $\le tn+1 \le N/2+1$ bits, giving $\gamma_2(\ge)\le b+1$, $\gamma_2(\text{interval})\le 2(b+1)\le 2N$, hence $\gamma_2 \le 2^{a + a H_1 m_1(p_1 + \log_2(2N))} \le 2^{2aJ}$ (Test 4A). Moreover, $\gamma_2(T_{2^b}) \ge \|T_{2^b}\|_*/2^b = (\frac{\ln 2}{\pi}+o(1))b = \Theta(N)$ (Test 4B), confirming that $\log_2(2N)$ inside $J$ cannot be removed by $\gamma_2$ alone. For internal-floor Layer 1, deterministic partial-sum exchange uses $O(aJ)$ bits, giving $\gamma_2 \le 2^{O(aJ)}$.

### Sections 4 & 5 (Pattern-Matrix Product Estimate & Parameters; Test 5)
- **Dual polynomial & lifting (Test 5A–5B):** All constants check out exactly. On $u$ bits with $d=\lfloor\sqrt{u}/20\rfloor$, Markov's inequality yields $D \le \frac{0.0099}{0.9975} \approx 0.009925 < 0.04$, so Hahn–Banach duality produces $\psi$ with $\mathbb{E}|\psi|=1$, $\mathbb{E}[F\psi]>0.98$, $\widehat{\psi}(S)=0$ for $|S|<d$, and $|\widehat{\psi}(S)|\le 1$. Exact rational checks verify $J_4^\top G = J_4 G^\top = 0$, $\|J_4\|_2=4$, $\|G\|_2=2\sqrt{2}$, $\|\Psi\|_2 \le B 2^{-d/2}$, $\sum|\Psi|=B^2$, and $\Pr_\mu[\tau\ne F]<0.01$ (checked end-to-end on $64\times 64$ exact $\Psi$ at $u=3,d=2$ in Test 5B).
- **Product correlation, Hamming ball, and parameter closure (Test 5C):**
  - Restricting blocks outside $I$ preserves $\gamma_2 \le G_0$, giving nuclear norm $\le B^{|I|} G_0$ and correlation $\le G_0 2^{-d|I|/2} \le 2^{-dt/128}$ for $|I|\ge t/32$.
  - $H(1/32)+H(1/8) \approx 0.744187 < 0.75$, giving $1 - H(1/32)-H(1/8) \approx 0.255813 > 0.25$. At $d=256$, (5) holds for all $t \ge 3$ (and even $d \ge 103$ suffices).
  - The exact smallest odd $b$ giving $\Pr[\mathrm{Bin}(b,1/3)>b/2]\le 0.01$ is **$b=47$** ($\text{err}_{45}\approx 0.01030 > 0.01$, $\text{err}_{47}\approx 0.00900 \le 0.01$; Test 5C).
  - Since $t=\lceil C_3(R+1)L\rceil \ge R$, $R+(k+1)t \le 2(k+1)t$, so $C_4 b(R+(k+1)t)J > dt/128$ yields $(k+1)J = \Omega(\sqrt{N/t})$, i.e., $(R+1)L(k+1)^2 J^2 = \Omega(N)$. (And if $t > c_0 N$, $(R+1)L = \Omega(N)$ directly.)

### Section 6 (Two Extensions; Tests 7 & 8)
- **Bullet 1 (Locally known list sizes; Test 8A):** Sound for both per-target known sizes (testing target-$i$ membership $e_j(i,\cdot)\ne 0$) and known union size (testing $e_j\ne 0$), and lifts to **marginal $2/3$** correctness via the $b$-tape product mixture of $P^b$ comparison trees (depth $bh$, log multiplicity $b\log_2 P$) plus a publicly guessed Hamming correction vector of weight $\le \lfloor \delta t\rfloor$. Critically, because `gt-product.md`'s real comparisons (and `fixed` Layer-1 partial sums) have **zero** error and verification does not depend on the dense guess, the total output weight is **identically $1$** on every input and every right or wrong/infeasible dense guess (Test 8A).
- **Bullet 2 (Internal floors in Layer 2; Test 7B):** Sound under exact span (note: unlike §1 Bullet 3, the two-stage linear system requires exact column span rather than a Boolean-decision substitute). Pre-denominator identifiability of a capped active superset $B \supseteq B_E \cup B_P$ is genuinely essential: on a wrong Stage-1 denominator guess $\widehat{\mathbf{D}}$, a post-denominator active set $B_P(\widehat{\mathbf{D}})$ can blow up to size $> K$, breaking (3) (Test 7B).

---

## 3. Four Strict Mathematical Sharpenings

1. **Eliminating §6 Bullet 2's extra baseline hypothesis & $\log_2(h_2)$ (Internal-floor Layer 2; Test 7A):**  
   `hybrid.md` line 93 asserts that internal-floor Layer 2 *"requires integer, polynomial-tick-bounded baseline entries, in addition to the bound on the actual ticks."* **This extra hypothesis is completely unnecessary.** For every outside sender $j \notin B$, $e_j = 0$ already forces $b_j = E_{\bullet,j}$ (resp. $P_{\bullet,j}$), which is an integer in $[0, 2^{p_2}]$ (resp. $[-2^{p_2}, 2^{p_2}]$). Write
   $$\sum_{j\notin\mathrm{targets}} b_j = \underbrace{\sum_{j\notin\mathrm{targets}\cup B} E_{\bullet,j}}_{=: \mathbf{S}_{\mathrm{clean}} \in ([0, N 2^{p_2}]\cap\mathbb{Z})^{t H_2}} + \sum_{j\in B} b_j.$$
   In $f(A)$, the predictor **already knows** $\{Z_j : j\in A\}$ and hence $\sum_{j\in A} (b_j)_U$. By guessing the integer pivot vector $z_U = (\mathbf{S}_{\mathrm{clean}})_U \in [0, N 2^{p_2}]^{r'_E}$ (Stage 1) and $[-N 2^{p_2}, N 2^{p_2}]^{r'_P}$ (Stage 2) instead of $(\sum_{j\notin\mathrm{targets}} b_j)_U$, adding $\sum_{j\in A}(b_j)_U$, and solving $M_{U,J'}\hat\lambda = z_U + \sum_{j\in A}(b_j)_U$ over $\mathbb{R}$, we recover $\mathbf{D}$ and $\mathbf{Y}$ **identically** even when $b_j$ on $j\in B$ has arbitrary non-integer / $\sim 10^{50}$ entries (Test 7A). Simultaneously, this drops $\log_2(h_2)$ from $L$, sharpening §6 Bullet 2 to:
   $$(R_E + R_P + 1)\big(p_2 + \lceil\log_2(2N)\rceil\big)(k+1)^2 J^2 = \Omega(N).$$

2. **Removing $\log_2(2N)$ from `outputGrid` Layer 1 in §6 Bullet 1 (Test 8B):**  
   In `gt-product.md`'s exact comparison model, reconstructing $t+R+kt$ `outputGrid` Layer-1 rows costs $h = O((R+(k+1)t)(W_1+1))$ comparisons ($W_1=H_1 m_1 p_1$, **no** $\log_2(2N)$ factor), while the sorted-list mixture adds $\log_2 P = O(kt\log_2(2N))$. Thus §6 Bullet 1 sharpens from $(R+1)L(k+1)J = \Omega(N)$ to:
   $$(R+1)L\Big((k+1)W_1 + k\log_2(2N) + 1\Big) = \Omega(N),$$
   saving a full $\Theta(\log N)$ factor when $p_1 = o(\log N)$ (e.g., $43.5\times$ at $N=2^{20}, H_1=1024, m_1=p_1=k=1$, Test 8B) and seamlessly recovering `actual.md` + `gt-product.md` at $k=0$.

3. **Eliminating $\log_2(h_2)$ & "polynomial dimensions" in §1's rank-$q$ Example:**  
   Applying per-coordinate decoupling ([`AB/A12/report.md`](../A12/report.md) Theorem 2) to the rank-$q$ baseline + sender-only values example enumerates faces independently in $\mathbb{R}^{2q}$ per $(h,o)$ with $\le t 2^{p_2}$ affine forms each, giving
   $$\big(H_2(m_2+1)q + 1\big)\big(p_2 + \lceil\log_2(2N)\rceil\big)(k+1)^2 J^2 = \Omega(N),$$
   valid even for superpolynomial $H_2 m_2$.

4. **Sharper analytic & combinatorial constants (Tests 3B, 5C):**  
   Deletion-contraction halves the face-count exponent ($(2M+1)^R$ vs. $(1+M)^{2R}$, cutting $C_3$ and $t$ nearly in half); Markov's bound in §4 holds at $d = \lfloor\sqrt{u}/10\rfloor$ ($2\times$ larger $d$, $4\times$ smaller $u_0$); and $d\ge 103$ already suffices for (5) (vs. $256$).

---

## 4. Stronger Current Results in Special Regimes

| Regime | `hybrid.md` (1) | Current Stronger Result in Repo | Source |
|---|---|---|---|
| Pure dense ($k=0$, exact L2) | $(R+1)L J^2 = \Omega(N)$ ($W\ge \widetilde\Omega(N^{1/3})$) | $(R+1)L W_1 = \Omega(N)$ (`outputGrid` L1) / $(R+1)L J = \Omega(N)$ (`fixed` L1) ($W\ge\widetilde\Omega(N^{1/2})$) | [`actual.md`](../../Columns/actual.md), [`gt-product.md`](../../gt-product.md), [`AB/A12`](../A12/report.md) |
| Pure unknown-size sparse ($R=0$, bounded error, $k \ll J/\ell^3$) | $L(k+1)^2 J^2 = \Omega(N)$ ($J\ge\widetilde\Omega(N^{1/2})$ at $k=N^{o(1)}$) | $(k+1)^3(J+\ell)\ell^3 = \Omega(N)$ (**$J\ge\widetilde\Omega(N)$** at $k=N^{o(1)}$); also $(k+1)^2 J^2 = \Omega(N)$ (no $L$) | [`checkerboard.md`](../../checkerboard.md) (8), [`sparse_layers.md`](../../sparse_layers.md) (2) |
| Pure unknown-size sparse ($R=0$, deterministic exact) | $L(k+1)^2 J^2 = \Omega(N)$ | $(k+1)J = \Omega(N)$ (no $L$, linear in $k, J$) | [`sparse_layers.md`](../../sparse_layers.md) (3) |
| Known-size sparse + dense (`outputGrid` L1) | $(R+1)L(k+1)J = \Omega(N)$ (§6 Bullet 1) | $(R+1)L((k+1)W_1 + k\log_2(2N) + 1) = \Omega(N)$ (and $(k+1)(W_1+\log(2N))=\Omega(N)$ at $R=0$) | Sharpening 2 above; [`sparse_layers.md`](../../sparse_layers.md) (1) |
| Internal-floor L2 + unknown-size sparse | $(R_E+R_P+1)L(k+1)^2 J^2 = \Omega(N)$ + bounded-int baseline | $(R_E+R_P+1)(p_2+\lceil\log_2(2N)\rceil)(k+1)^2 J^2 = \Omega(N)$, **arbitrary real baseline** on $B$ | Sharpening 1 above |

Where `hybrid.md` is genuinely **unique and unsubsumed**: simultaneous arbitrary-rank-like dense combinations ($R\ge 1$) **plus** unknown-size pairwise-identifiable negative/positive corrections ($k>0$) with **no** stability/margin assumption and exact ties (unlike [`normalization.md`](../../normalization.md), which requires $\eta$-stability and dyadic scale control).

---

## 5. Summary of Independent Exact Verification (`audit_hybrid.py`, `tests.txt`)

All 8 exact-arithmetic test suites pass (`exit 0`):
- **Test 1:** Mod-$N^4$ wraparound boundary ($N\le 13$ fails, $N\ge 14$ holds), exhaustive zero-sum triple classification with reuse across 72 instances, and exhaustive 256-pair Sherstov gadget check ($u=2$, remainder $1$).
- **Test 2:** Exact Möbius inversion (3) over all 93 subsets $|B|\le 3$ (incl. $B=\varnothing$), $b=3$ multi-tape majority expansion, exact $2^{K+1}$ blowup at $|B|=K+1$, and explicit wrong-guess cancellation collapsing $\mathbb{E}[(1+M_1\tau)/2]$ to $0$.
- **Test 3:** Rank check of $(\mathbf{1}\mathbf{1}^\top+I)|_{\mathrm{tgt}\times\mathrm{out}}$ (rank $1$) vs. $(\mathbf{1}\mathbf{1}^\top+P)|_{\mathrm{tgt}\times\mathrm{out}}$ (full rank $t$), and exact hybrid predictor with negative $e_j$, exact singleton tie, distinct substitute $\lambda^*$, and deletion-contraction face count ($61 \le 73 \ll 2401$).
- **Test 4:** Exact prefix $\gamma_2$ factorization of $>$, $\ge$, and all 4 interval types on 4-bit ranks, plus $\Theta(b)$ nuclear-norm tightness of $T_{2^b}$.
- **Test 5:** Exact rational orthogonality and norms of $J_4, G$, exact $64\times 64$ pattern matrix $\Psi$ ($u=3,d=2$), and exact constants ($D_{\max}=0.009925<0.04$, $d_{\min}=103$, $t_{\min}=3$, smallest odd $b=47$).
- **Test 6:** End-to-end $O(\log^3 N)$ counterexamples for global top-1 mask (6A) and unique-intersection-only sparse cap (6B), plus randomized tape-failure threshold check ($\eta=1/3$ vs. $\eta=1/12 \implies b=193$).
- **Test 7:** Exact two-stage `FullHead.head` reconstruction (incl. $D=0 \to 0/0=0$) via shifted clean-sum pivot guesses with $\sim 10^{50}$ non-integer baseline entries on $j\in B$ (7A), and post-denominator $|B_P(\widehat{\mathbf{D}})|$ blowup on wrong $\widehat{\mathbf{D}}$ (7B).
- **Test 8:** Identical weight-$1$ verification of single-tape ($P=22$) and 3-tape ($P^3=10648$) known-size mixtures across 50 right/wrong/infeasible dense guesses (8A), $43.5\times$ cost sharpening at $N=2^{20}$ (8B), and regime exponents (8C).
