# Adversarial Independent Referee Report: `residue_span.md` and its use of `uniform_grid.md`

**Targets reviewed:**
- [residue_span.md](../residue_span.md)
- [uniform_grid.md](../uniform_grid.md)
- Imported lemmas from [grid_depth.md](../grid_depth.md) and [rational_depth.md](../rational_depth.md)

**Verification artifacts (all in `sprint/ResidueReferee/`):**
- Executable test suite: [referee_tests.py](referee_tests.py)
- Captured run log: [test_results.txt](test_results.txt) (10/10 tests pass)

---

## Executive Verdict

**Asymptotic soundness:** **PASS (with 5 specification/tightness patches).** Under the fixed integer-key grid model of [uniform_grid.md:8-15](../uniform_grid.md#L8-L15), the main bound [residue_span.md:8-13](../residue_span.md#L8-L13),
\[
C + (\log(2N))^{O_a(1)} \sum_\lambda \min\big\{\sqrt{U_\lambda},\, N^{2/3} + B_\lambda\big\} \ge \Omega(N),
\]
is mathematically sound; no fatal counterexample breaks the asymptotic claim.

**Constructive results (prime valuation design matrices, barrier, and spread):**
1. **\(\ell^6\)-sharpened kernel bound via prime-valuation weighted design matrices \(A_{\mathrm{val}}\):** Replacing unweighted primes \(p \le M_0/\ell^2\) by all prime powers \(p^k\) satisfying \(\varphi(p^k) < \frac{M_0 \ln p}{\ln \|P\|_1}\) weighted by \(\sqrt{\ln p}\) upgrades the Gram diagonal to Chebyshev's \(\psi(c_a M_0) = \Omega(M_0/a)\) while bounding off-diagonals by \(\sum_p \min(v_p(|j-j'|), k_p)\ln p \le \ln |j-j'| \le a\ln N\). This reduces \(\dim\ker A\) from \(O_a(N^{2/3}\ell^8)\) to \(O(a^4 N^{2/3}\ell^2)\) (a **1305x** reduction already at \(N=10^5, a=2\)), and removes the \(N < 1398\) empty-set threshold.
2. **Higher-multiplicity prime-power theorem \(\Phi_{p^k}(X)^{r_{p^k}} \mid P(X)\):** Hasse derivatives give Vandermonde-residue constraints \(\sum_{j \equiv b \bmod p^k} c_j j^u = 0\) for \(0 \le u < r_{p^k} = \lfloor \frac{M_0\ln p}{C_a\varphi(p^k)\ln N}\rfloor\), killing sparse prime-only near-obstructions such as the 8D primorial cube (`ker(p)=1` drops to `ker(p^k)=ker(p+mom)=0`).
3. **Sharp \(\mathbb{F}_q^3\) Line-Design Barrier Theorem:** Any proof bounding \(\dim\ker A\) solely from design-matrix parameters \((s, T, D)\) of \(A^\top A\) **cannot beat the \(N^{2/3}\) exponent** (read exponent \(1/3\)). We construct explicit \(t\)-partition matrices on \(s=q^3\) columns with \(t=\Theta(s^{2/3})\), pairwise collision \(d=1\), and exact \(\dim\ker A = \lfloor q/2\rfloor(q-1) = \Theta(s^{2/3}) = \Theta(s^2 d^2/t^2)\).
4. **Partial spread removal via mid-scale spread \(\widetilde B_\lambda\) & gap truncation:** Replacing \(B_\lambda\) by \(\widetilde B_\lambda = \max_{q \ne 0}\min\{|q|(j_{\max}-j_{\min}),\, 1/|q|\}\) removes spread completely for all \(|q| \ge N^{-2/3}\) while preserving §2's public candidate filtering; we also prove an Empty-Shell Gap Truncation Lemma and exhibit the Geometric-Shell Cascade obstruction explaining why naive truncation cannot remove spread unconditionally across \(O_a(\log N/\log\log N)\) shells.

---

## 1. Line-by-Line Audit of Checklist Items & Attacks

### 1.1 Known alternative support under arbitrary local maps ([residue_span.md:45-49](../residue_span.md#L45-L49))
- **Verified:** On the disjointness encoding of [uniform_grid.md:111-115](../uniform_grid.md#L111-L115), \(n=\lfloor N/4\rfloor\) Alice rows and \(n\) Bob rows each have 2 starting symbols, while the target and \(N-2n-1\) padding rows have 1 each. Total candidate trajectories equal \(N + 2n \le \frac{3}{2}N \le 2N\). Because each read makes all permitted query/cut answers (respecting the spread promise) public and network coins are public, arbitrary position-dependent, unbounded-state local maps with adaptive cuts remain deterministic functions of \((x_i, \pi)\) (or \((y_i, \pi)\)) by induction.
- **Attack / Specification Gap 1 (Input-dependent key grid step \(g\)):** [uniform_grid.md:16](../uniform_grid.md#L16) asserts that *"the scale and origin of a common key grid can be absorbed in \(q\) and a cancelling shift."* While shifting by the publicly announced occupied extremum \(k_{\max}\) cancels an input-dependent origin \(k_0\), an **input-dependent grid step \(g = 1/D_k\)** breaks §2's *"discard candidate keys outside the declared alphabet"*: an inactive candidate key can lie strictly inside \([k_{\min}, k_{\max}]\) yet fail to land on the actual integer grid (verified in Test 1 with active keys \(\{0, 2/5\}\), \(g=2/5\), and inactive key \(1/3 \in [0, 2/5]\)).
  - **Patch:** Either restrict Eq. (1) to a publicly fixed integer grid (as literally written in [uniform_grid.md:10](../uniform_grid.md#L10)), or exchange each side's active key-difference rational gcd in \(O_a(\ell)\) bits before dropping off-grid inactive alternatives.
- **Minor hygiene:** Inactive alternatives whose receiver queries violate the spread promise must be assigned a deterministic default state (kept aligned in both parties' candidate tables), while inactive sender keys outside \([j_{\min}, j_{\max}]\) are dropped only from that read's support matrix \(A\) without altering active rows.

### 1.2 Varying masses, common denominators, and normalization ([uniform_grid.md:15,43,107](../uniform_grid.md#L15), [residue_span.md:18,24,55-57](../residue_span.md#L18))
- **Verified exact arithmetic:** Let pre-scaled sender factors and weighted values be \(a_i = \alpha p_i / D\) (\(1 \le p_i \le N^a\)) and \(a_i v_i = \alpha q_i / D\) (\(|q_i| \le N^a\)) with \(D \le N^a\) and arbitrary \(\alpha > 0\). Dividing by \(a_{\max} = \max(a_A, a_B) = \alpha p_{\max}/D\) cancels both \(\alpha\) and \(D\), giving \(\tilde a_i = p_i / p_{\max} \in [N^{-a}, 1]\) and \(\tilde a_i v_i = q_i / p_{\max} \in [-N^a, N^a]\) with common denominator \(p_{\max} \le N^a\).
- **Exact denominator & \(\ell_1\) bounds for \(c_j = B_j - y_0 A_j\):**
  - \(Z(1) = P_{\mathrm{tot}}/p_{\max}\) with \(p_{\max} \le P_{\mathrm{tot}} \le N^{a+1}\); \(T(1) = Q_{\mathrm{tot}}/p_{\max}\) with \(|Q_{\mathrm{tot}}| \le N^{a+1}\).
  - \(y_0 = Q_{\mathrm{tot}}/P_{\mathrm{tot}}\) can have reduced denominator up to \(N^{a+1} > N^a\) (Test 2 exhibits \(1727 > 144\)); this is safe because clearing \(y_0\) in [grid_depth.md:66](../grid_depth.md#L66) only adds polynomial log-height, and if \(y_0\) has height \(> N^a\) it is not even a permitted cut so the \(y_0\) branch can be skipped!
  - Cancelling \(p_{\max}\) in \(c_j = \frac{1}{p_{\max} P_{\mathrm{tot}}}(P_{\mathrm{tot}}\sum_{j_i=j} q_i - Q_{\mathrm{tot}}\sum_{j_i=j} p_i)\) yields common denominator \(D_c = p_{\max} P_{\mathrm{tot}} \le N^{2a+1}\) and cleared integer polynomial \(P(X) = \sum c'_j X^j\) with \(\|P\|_1 \le 2 N^{2a+2}\) (tight up to factor 2: Test 2 achieves \(N^{2a+2}\)). Partial coefficients \(c_j^{(A)}, c_j^{(B)}\) fit in \((4a+4)\log_2 N + O(1) = O_a(\ell)\) bits each.
  - Similarly for \(y_\infty = B_0/A_0\): \(A_0 \ge N^{-a}\), \(Z(e^{-Qt}) \ge A_0 \ge N^{-a}\) for all \(t \ge 0\), and \(|c_{j_*}^{(\infty)}| \ge N^{-(2a+1)}\) even when \(a_i\) varies by a factor of \(N^a\).
- **Simplification / Patch 2:** On the disjointness encoding, the **target row is always active and public**, so \(a_{\mathrm{target}} = \alpha p_{\mathrm{target}}/D > 0\) is public. Alice and Bob can normalize directly by \(a_{\mathrm{target}}\) and exchange the short rationals \(a_A/a_{\mathrm{target}}, a_B/a_{\mathrm{target}}\) (height \(\le N^a\)) deterministically in \(O_a(\ell)\) bits, eliminating the randomized binary search of [uniform_grid.md:107](../uniform_grid.md#L107). Also, in [uniform_grid.md:102](../uniform_grid.md#L102), fixed-width rational encodings for prefix fingerprints must canonicalize \(-0\) to \(+0\).

### 1.3 Number of possible partial sums for adaptive comparisons ([uniform_grid.md:104-105](../uniform_grid.md#L104-L105), [residue_span.md:55](../residue_span.md#L55))
- **Verified:** At any forced transcript \(\pi_{<t}\) and fixed prior public coins \(R_{<t}\), even when the query hyperplane \(h(\pi_{<t}, R_{<t})\) in HKLM point location is adaptive and incorporates \(y_0 \in \pi_{<t}\) and \(r_{\mathrm{norm}} = a_A/a_B \in \pi_{<t}\), Alice's subtotal \(v_A(x, \pi_{<t}, R_{<t})\) depends only on \((x, \pi_{<t}, R_{<t})\) and Bob's only on \((y, \pi_{<t}, R_{<t})\). Hence \(|\mathcal{V}(\pi_{<t}, R_{<t})| \le 2^n + 2^n = 2^{n+1}\), giving \((n+1)\)-bit ranks and \(O_a(\ell^2)\)-bit Greater-Than using fresh coins \(R_t\) (martingale union bound over polynomially many comparisons).
- **Attack / Specification Gap 3 (Off-path impossible transcripts):** If an earlier randomized GT call errs, \(\pi_{<t}\) may be inconsistent with every \((x, y)\). Defining \(\mathcal{V}(\pi_{<t}, R_{<t})\) over *consistent* inputs would crash/desynchronize; it must be defined over **all** \(x', y' \in \{0,1\}^n\) using the deterministic default-state rule of §2 (e.g. \(r_{\mathrm{norm}}\cdot \frac{\sum a_i}{a_A(x')}\) with default \(0\) if invalid; verified in Test 3).
- **Communication Patch 4 (\(O_a(\ell)\)-bit moment test):** [residue_span.md:55](../residue_span.md#L55) tests Eq. (2) via HKLM point location on \(M_0\) statistics (which also requires infinitesimal tie-splitting for exact equalities) or \(M_0\) ranked comparisons, costing \(M_0 \ell^{O(1)}\) bits. Because \(c'_j{}^{(A)}, c'_j{}^{(B)}\) are exact integers after clearing \(D_c = p_{\max} P_{\mathrm{tot}}\), testing \(\sum_j (c'_j{}^{(A)} + c'_j{}^{(B)}) j^i = 0\) simultaneously for all \(0 \le i < M_0\) is a **single vector equality test**, solvable in **\(O_a(\ell)\) bits** via a random-modulus polynomial hash \(\sum_{i=0}^{M_0-1} S(i) r^i \bmod q\) (verified in Test 3 with 0/200 false positives).

### 1.4 Index shifts, Hasse Taylor jets, and per-interval switching ([residue_span.md:49,53-63](../residue_span.md#L49))
- **Verified:** Shifting by \(j = j_{\max} - k_i\) (\(q > 0\)) and \(j' = k_i - j_{\min}\) (\(q < 0\)) keeps \(A_0 \ge N^{-a}\). By binomial expansion, \(\sum c_j (j_{\max}-k)^i = 0 \;\forall i < M_0 \iff \sum c_j (k-j_{\min})^i = 0 \;\forall i < M_0\), so Eq. (2) and the kernel reconstruction need only run **once per read** (Test 4).
- **Tighter jet bound (no factorial loss):** At [residue_span.md:57](../residue_span.md#L57), using the Hasse/binomial Taylor coefficient \(\alpha_m = S^{(m)}(1)/m! = \sum_j c_j \binom{j}{m}\) gives an exact rational with denominator dividing \(D_c\) (no \(m!\) in the denominator), so \(|G_0^{(m)}(0)/m!| = |\alpha_m| Q^m \ge D_c^{-1} (2N^a)^{-m}\) directly enters Cauchy's estimate \(\max_{|z|=1}|G_0(z)|\). This eliminates the \(\log(m!)\) term and yields explicit constants (Test 4):
  \[
  u = \left\lceil \frac{8 B_\lambda + ((a+1)M_0 + 4a + 5)\ell}{\ln 2} \right\rceil = O_a(B_\lambda + (M_0+1)\ell), \qquad
  L = O_a\big((B_\lambda+1)\ell + (M_0+1)\ell^2\big).
  \]
- **Minor boundary fix in per-interval rule ([residue_span.md:61-63](../residue_span.md#L61-L63)):** For \(Q = 2^{-k} < 1\), \(K = \lceil 1/Q\rceil = 1/Q\) gives \(Q = 1/K\) (equality rather than strict \(Q > 1/K\) as stated in [uniform_grid.md:85](../uniform_grid.md#L85)); \(QR \ge \ell^{c_0}\) still holds identically. Also, if all eligible intervals pick the \(1+1/Q\) branch, Eq. (2) should be skipped entirely.

### 1.5 Finite-\(N\) thresholds and constants ([residue_span.md:18-42](../residue_span.md#L18-L42))
- For `residue_span.md`'s cutoff \(p \le M_0/\ell^2\), the prime set is **empty** for all \(N \le 1397\) (Test 5). Even at \(N = 10^5, a = 2\), only \(t = 6\) primes satisfy \(p \le M_0/\ell^2\), making the Frobenius bound loose by over three orders of magnitude compared to the exact cyclotomic threshold below.

---

## 2. Sharpenings via Prime Valuation Design Matrices

### Theorem 1 (Prime-Valuation Weighted Design Matrix — \(\ell^6\) Sharpening)
Let \(J \subset \{0,\dots,N^a\}\) have \(|J| = s \le 2N\), and suppose \(P(X) = \sum_{j \in J} c'_j X^j \in \mathbb{Z}[X]\) satisfies \((X-1)^{M_0} \mid P(X)\) and \(\|P\|_1 \le H = 2 N^{2a+2}\). Let
\[
\mathcal{Q} = \left\{ p^k \text{ prime power} : \varphi(p^k) < \frac{M_0 \ln p}{\ln H} \right\},
\qquad k_p = \max\{k : p^k \in \mathcal{Q}\}.
\]
1. For every \(p^k \in \mathcal{Q}\), we have \((X^{p^k} - 1) \mid P(X)\), hence \(\sum_{j \equiv b \bmod p^k} c_j = 0\) for all \(0 \le b < p^k\).
2. Let \(A_{\mathrm{val}}\) be the design matrix with rows indexed by \((p^k, b)\) (\(p^k \in \mathcal{Q},\, 0 \le b < p^k\)) having entry \(\sqrt{\ln p}\) at column \(j\) iff \(j \equiv b \bmod p^k\). Then \(G = A_{\mathrm{val}}^\top A_{\mathrm{val}}\) satisfies:
   \[
   G_{j,j} = T := \sum_{p^k \in \mathcal{Q}} \ln p \ge \psi\!\left(\frac{M_0}{5a+6}\right) = \Omega\!\left(\frac{M_0}{a}\right),
   \qquad
   G_{j,j'} = \sum_{p} \min\big(v_p(|j-j'|), k_p\big)\ln p \le \ln |j-j'| \le a \ln N \quad (j \ne j').
   \]
3. Consequently, with \(\bar g = \frac{1}{s(s-1)}\sum_{j \ne j'} G_{j,j'}\) (using \(\mathbf{1}^\top c = 0\) for \(c \in \ker A_{\mathrm{val}}\)):
   \[
   \dim\ker A_{\mathrm{val}}
   \le \min\left\{ \frac{\sum_{j \ne j'}(G_{j,j'} - \bar g)^2}{(T - \bar g)^2},\; \frac{s \|G - T I\|_F^2}{s T^2 + \|G - T I\|_F^2} \right\}
   \le \frac{s(s-1) a^2 \ell^2}{T^2}
   = O\!\left(\frac{a^4 N^2 \ell^2}{M_0^2}\right).
   \]

**Proof.** Because \(\Phi_{p^r}(1) = p\) and \(\varphi(p^r) = p^{r-1}(p-1)\) increases with \(r\), any \(p^k \in \mathcal{Q}\) satisfies \(p^{M_0} > \|P\|_1^{\varphi(p^r)}\) for all \(1 \le r \le k\), forcing \(\Phi_{p^r} \mid P\) for all \(1 \le r \le k\). Together with \((X-1) \mid P\), \((X^{p^k}-1) = (X-1)\prod_{r=1}^k \Phi_{p^r}(X) \mid P(X)\). For \(M_0 \ge N^{1/2}\) and \(p \le \frac{M_0}{5a+6}\), every prime has \(\ln p \ge \frac{1}{2}\ln N\) on \([M_0/\ell, \frac{M_0}{5a+6}]\) and trivially satisfies \((p-1)\ln H < M_0 \ln p\) below \(M_0/\ell\), so \(T \ge \psi(\frac{M_0}{5a+6}) = \Omega(M_0/a)\). Off-diagonals follow from the exact von Mangoldt identity \(\sum_{p^k \mid m} \ln p = \ln m\). Finally, \((G - \bar g J)c = 0\) on \(\ker A_{\mathrm{val}}\) gives \((\dim\ker A_{\mathrm{val}})(T-\bar g)^2 \le \sum_{j\ne j'}(G_{j,j'}-\bar g)^2\). \(\square\)

**Impact:** At \(M_0 = \lceil N^{2/3}\rceil\), \(\dim\ker A_{\mathrm{val}} = O(a^4 N^{2/3} \ell^2)\) instead of \(O_a(N^{2/3}\ell^8)\) (a **\(\ell^6\) improvement**; **1305.1x** tighter at \(N=10^5, a=2\) in Test 6). Balancing \(O(a^4 N^2\ell^2/M_0^2)\) against the \(O_a(M_0\ell)\) contour-node count at \(M_0 = \lceil a^{4/3} N^{2/3} \ell^{1/3}\rceil\) reduces the \(y_0\) step to \(O(a^{4/3} N^{2/3} \ell^{4/3})\) coordinates.

### Theorem 2 (Higher-Multiplicity Prime-Power Constraints)
Under the hypotheses of Theorem 1, let \(D^{(r)} P(X) = \sum_{j \in J} c'_j \binom{j}{r} X^{j-r} \in \mathbb{Z}[X]\) be the \(r\)-th Hasse derivative. Since \((X-1)^{M_0 - r} \mid D^{(r)} P\) and \(\|D^{(r)} P\|_1 \le \|P\|_1 N^{a r}\), whenever a prime power \(p^k\) and integer \(r \ge 0\) satisfy
\[
\varphi(p^k) \big(\ln H + a r \ln N\big) < (M_0 - r)\ln p,
\]
we have \(\Phi_{p^k}(X)^{r+1} \mid P(X)\). Taking \(r_{p^k} = \max\{r+1 : \text{above holds}\} = \Theta(\frac{M_0 \ln p}{a \varphi(p^k)\ln N})\) yields \((X^{p^k}-1)^{r_{p^k}} \mid P(X)\), hence
\[
\sum_{j \equiv b \bmod p^k} c_j j^u = 0 \qquad (0 \le b < p^k,\; 0 \le u < r_{p^k}).
\]
Every residue class of size \(\le r_{p^k}\) is immediately forced to vanish by Vandermonde nonsingularity. Test 7 verifies this algebraically and shows that on the `8D-primorial-cube` (\(s=256\), \(P=65\), \(\sum p = 501 > 256\)), where the prime-only matrix still has \(\dim\ker A_p = 1\), both prime powers and higher multiplicities collapse the kernel to \(0\).

---

## 3. Sharp Barrier Theorem: Why Design-Matrix Bounds Cannot Beat \(N^{2/3}\)

### Theorem 3 (\(\mathbb{F}_q^3\) Line-Design Obstruction)
For every prime power \(q\), let \(s = q^3\), \(Z = \lfloor q/2\rfloor\), and let \(S \subset \mathrm{PG}(2,q)\) be the complement of \(Z\) projective lines passing through a fixed point \(O \in \mathrm{PG}(2,q)\). Let \(A\) be the \(0/1\) incidence matrix whose rows are all affine lines in \(\mathbb{F}_q^3\) parallel to directions in \(S\). Then:
1. \(A\) consists of \(t = |S| = (q + 1 - Z)q = \Theta(s^{2/3})\) partitions of the \(s\) columns (so \((A^\top A)_{j,j} = t\)).
2. Every pair of distinct columns collides in at most \(d = 1\) row (so \((A^\top A)_{j,j'} \in \{0,1\}\)).
3. \(\dim\ker A = Z(q - 1) = \Theta(s^{2/3}) = \Theta\!\left(\frac{s^2 d^2}{t^2}\right)\).

**Proof.** By Fourier analysis on \(\mathbb{F}_q^3\), a function \(f:\mathbb{F}_q^3\to\mathbb{C}\) sums to \(0\) on every line in direction \(v \in S\) iff \(\widehat f(\xi) = 0\) for all \(\xi \perp v\). Thus \(\dim\ker A\) equals the number of \(\xi \in \mathbb{F}_q^3 \setminus \{0\}\) whose orthogonal projective line \(\xi^\perp \subset \mathrm{PG}(2,q)\) is disjoint from \(S\). By construction these are precisely the \(Z\) excluded lines through \(O\), each contributing \(q-1\) nonzero dual vectors \(\xi\). Exact Gaussian elimination in Test 8 confirms \(\dim\ker A = 2, 8, 18\) for \(q = 3, 5, 7\). \(\square\)

**Consequence:** No refinement of the Frobenius/Gram design-matrix inequality using only \((s, T, D)\) can improve the \(N^{2/3}\) exponent (read exponent \(1/3\)). Breaking \(N^{2/3}\) requires exploiting genuine additive/arithmetic structure of integer sets \(J \subset [0, N^a]\) — the same bottleneck as bounding the vanishing order of sparse integer polynomials (where pigeonhole/Siegel gives a lower bound \(m = \Omega(\sqrt{N/(a\log N)})\); Test 10).

---

## 4. Partial Spread Removal & Obstruction to Unconditional Spread Removal

1. **Mid-Scale Spread Replacement (Unconditional Improvement of Eq. (1)):** Define
   \[
   \widetilde B_\lambda := \max_{\text{actual } q \ne 0} \min\big\{|q|(j_{\max} - j_{\min}),\; 1/|q|\big\} \le \min\{\sqrt{U_\lambda},\, B_\lambda\}.
   \]
   Since \(j_{\max}, j_{\min}\) are public, both parties can enforce the weaker promise \(\min\{|q|(j_{\max}-j_{\min}), 1/|q|\} \le \widetilde B_\lambda\) on candidate receivers in §2. On every eligible dyadic interval \(Q\), either \(Q(j_{\max}-j_{\min}) \le \widetilde B_\lambda\) (Method A costs \((M_0 + 1 + \widetilde B_\lambda)\ell^{O_a(1)}\)) or \(1/Q \le 2\widetilde B_\lambda\) (Method B of [uniform_grid.md:70-95](../uniform_grid.md#L70-L95) with \(K = \lceil 1/Q\rceil\) costs \((1 + \widetilde B_\lambda)\ell^{O_a(1)}\)). Thus **all queries with \(|q| \ge N^{-2/3}\) incur zero spread penalty**, even when \(U_\lambda = N^a\) and global spread \(B_\lambda = N^a\) (Test 9: \(\widetilde B_\lambda = 1\) vs \(B_{\mathrm{global}} = 2\cdot 10^{12}\)).
2. **Empty-Shell Gap Truncation Lemma:** On a small-scale interval \(Q < N^{-2/3}\), order the scaled exponents \(0 = x_1 < \dots < x_s\) (\(x_r = Q j_r\)). If there exists \(m\) with \(x_{m+1} \ge \Gamma(x_m + M_0 + 1)\) (for \(\Gamma = \ell^{C_a}\)), truncating \(Z, T\) to \(J_{\mathrm{near}} = \{j_1,\dots,j_m\}\) incurs error \(\le N^{a+1} e^{-x_{m+1}} \ll e^{-2L}\) on \(t \in [1,2]\), replacing \(B_\lambda\) by \(x_m\) with no circularity (Test 9).
3. **Geometric-Shell Cascade Obstruction:** Removing \(B_\lambda\) unconditionally on \(Q < N^{-2/3}\) via truncation fails when an adversary populates all \(K_{\mathrm{shells}} = O_a(\log N / \log\log N) \ll N\) shells \((M_0 \Gamma^k, M_0 \Gamma^{k+1}]\) (only 9 shells at \(N=1000, a=4\); Test 9): including shell \(k\) raises the contour bound on \(|w|=8\) to \(\exp(\Gamma^k M_0 \ell^{O(1)})\), forcing tolerance \(L\) to pull shell \(k+1\) into the non-negligible window.
