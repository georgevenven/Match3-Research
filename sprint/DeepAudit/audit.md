# Adversarial Referee Report: `sprint/scalar_depth.md` (and `PosFree.lean` / `TraceWords.lean`)

**Verdict:** **No fatal counterexample found.** The proof strategy is mathematically sound, remarkably self-contained, and establishes the claimed polynomial lower bound
\[
r \ge \widetilde{\Omega}_{a,D}\!\left(N^{1/(2(2^D-1))}\right)
\]
for constant-depth, position-free bidirectional scalar-score attention on Boolean Match3 mod \(N^4\) under marginal \(2/3\) accuracy.

However, the audit uncovered **one genuine (fixable) \(\log(2N)\)-factor undercount** in Section 3 (Line 152) propagating into Equation (9) (Line 179), plus **five minor precision/bookkeeping gaps**, several concrete improvements, and exact literature connections. All numerical and structural claims are cross-checked by the standalone arbitrary-precision verifier in [`adversarial_verifier.py`](adversarial_verifier.py).

---

## 1. Confirmed Genuine (Fixable) Gap

### Gap 1 (Line 152 & Eq. (9), Line 179): Missing \(\log(2N)\) factor in fine moment statistics and bit length
* **Where:** `sprint/scalar_depth.md`, Lines 150–152 and Line 179.
* **Claimed:** With \(\zeta = \tau/(8N^{a+1})\) and \(\tau = N^{-(C_a+10)h^2}\):
  > *"The total number of statistics is \(O_a(h^2\log(2N))\). All fine signs therefore have a joint description in \(O_a(h^2\log^2(2N))\) bits."*
  This feeds into Eq. (9): \(s_{d+1} = \lceil C'_a r \ell^2 (s_d + \ell^3)^2 \rceil\).
* **Why it is false:**
  1. Splitting positive queries \(q \in [N^{-a}, N^a]\) into dyadic intervals \([Q_0, 2Q_0)\) produces \(K_{\mathrm{int}} = \lfloor 2a\log_2 N \rfloor + 1 = \Theta_a(\log(2N))\) intervals.
  2. In each interval, the cutoff \(Q_0(k_*-k) \le \ln(1/\zeta)\) leaves exponent \(x = q(k_*-k) \le 2\ln(1/\zeta)\). Achieving Taylor remainder \(x^d/d! \le \zeta\) requires degree
     \[
     d = \Theta(\ln(1/\zeta)) = \Theta_a\!\left(h^2 \log(2N)\right)
     \]
     **per interval** (verified numerically in `adversarial_verifier.py`: for \(a=2, h=4\), `stats / (h^2 log2(2N))` grows from `6252` at \(N=10^2\) to `41560` at \(N=10^{12}\), whereas `stats / (h^2 log2(2N)^2)` stabilizes around `~1000`).
  3. Multiplying \(K_{\mathrm{int}} = \Theta_a(\log(2N))\) intervals by \(2d = \Theta_a(h^2\log(2N))\) moments per interval gives
     \[
     p = \Theta_a\!\left(h^2 \log^2(2N)\right) \quad \text{statistics,}
     \]
     not \(O_a(h^2\log(2N))\). (Notice that Line 156 *correctly* multiplied \(\log(2N)\) intervals \(\times \log(2N)\) moments \(= O_a(\log^2(2N))\) statistics for the coarse approximation, but Line 152 dropped one factor of \(\log(2N)\).)
  4. Whether the hyperplane sign pattern is encoded jointly over all \(p = \Theta_a(h^2\log^2(2N))\) unknowns or separately per dyadic interval (\(K_{\mathrm{int}}\) intervals \(\times O_a(h^2\ell)\cdot O_a(\ell)\) bits), the fine description requires \(O_a(h^2\log^3(2N))\) bits.
* **Fix:** Replace \(O_a(h^2\log(2N))\) statistics and \(O_a(h^2\log^2(2N))\) bits in Line 152 by \(O_a(h^2\log^2(2N))\) statistics and \(O_a(h^2\log^3(2N))\) bits, and update Eq. (9) to
  \[
  s_{d+1} = \left\lceil C'_a r \ell^3 (s_d + \ell^3)^2 \right\rceil.
  \]
  Solving this corrected recurrence gives \(s_D \le C_{a,D} r^{2^D-1} \ell^{6\cdot 2^D - 3}\) (versus \(\ell^{5\cdot 2^D - 2}\) previously). Equation (1) is completely unaffected because \(\widetilde{\Omega}_{a,D}\) absorbs \(\ell^{O_D(1)}\).
* **Structural note:** By Beckermann–Townsend (2019), the \(\zeta\)-rank of the Laplace kernel \(e^{-q\Delta}\) on \([N^{-a}, N^a]\times[0, 2N^a]\) scales as \(\Theta(\log(q_{\max}/q_{\min})\log(1/\zeta)) = \Theta_a(h^2\log^2 N)\), so the extra \(\log(2N)\) factor is inherent to low-rank approximation of \(e^{-q\Delta}\) across polynomial query dynamic range.

---

## 2. Minor Precision & Bookkeeping Gaps (All Easily Fixable)

1. **Duplicate / non-strictly-ordered cuts & "public" wording (Lines 12, 170, 172):**
   Line 12 refers to *"a public list of ordered cuts"* that *"can depend on the receiver state"*, and Line 170 indexes a cut *"by its index in its list"*. If a cut list allowed duplicate entries, its length could exceed \(2N^{2a}+1\). **Fix:** Specify *"strictly increasing list of cuts"* (or deduplicate before indexing) and clarify *"public"* as *"fixed deterministically by the receiver state and coin tape"*.
2. **Dyadic interval right endpoint \(|q| = N^a\) (Line 150):**
   Half-open intervals \([Q_0, 2Q_0)\) starting at \(N^{-a}\) must include \(Q_0 = 2^{\lfloor 2a\log_2 N \rfloor} N^{-a}\) (i.e., \(\lfloor 2a\log_2 N \rfloor + 1\) intervals) so that exact endpoint \(|q| = N^a\) is covered.
3. **Separate lower-tail moments for the exceptional cut (Line 150):**
   When \(\theta_{\mathrm{exc}}\) has \(\ge h\) nonzero levels, its alternate anchor \(k_*^{\mathrm{exc}}\) can be strictly smaller than \(k_*\) (and distinct for positive vs. negative queries). Line 150 notes retaining only the \(< h\) nonzero levels above \(k_*^{\mathrm{exc}}\), but should explicitly state that the lower-tail moments of \((k_*^{\mathrm{exc}} - k)\) weighted by \(m_j(v_j - \theta_{\mathrm{exc}})\) are maintained separately from the main-anchor moments (this adds one set of moments per dyadic interval and sign, at most doubling the statistic count).
4. **Existence of \(h-1\) ordinary columns in Section 3 (Lines 85, 140, 183):**
   Section 2 assumes \(h^2 \le N\), whereas Section 3's filler projection selects \(h-1\) independent columns of \(G\) from the \(3n\) ordinary symbols, which requires \(h - 1 \le 3n \approx 0.03\sqrt{N}\). Under Section 4's contradiction regime \(s_D \le c n\), we have \(h^2 \le s_{d+1} \le s_D \le cn \implies h \le \sqrt{cn} \ll 3n\), so no proof step fails, but Section 3 should state \(h \le 3n\) explicitly alongside \(h^2 \le N\).
5. **Prefix-free / fixed-length padding in Section 4 (Lines 176–181):**
   Since a read can fall into different branches (\(\le h^2\) vs. \(> h^2\) keys; exceptional cut absent / exact / approximate; variable number of amendments \(\le 4h^2 + h\)), explicitly note prefix-free framing (or padding to fixed budget per read) so the total cardinality of \(\mathcal{T}_{d+1}(\omega)\) is bounded cleanly by \(2^{s_{d+1}}\).

---

## 3. Section-by-Section Adversarial Verification

### Section 1: Relative cancellation of exponentials (Lines 28–82) — **PASS**
* **Integral identity (3):** Exact. Subtracting \(x_i\) from all rows, differencing adjacent columns, expanding on row \(i\) (Laplace sign \((-1)^{i-1}\) cancels the \(i-1\) negative factors \(x_p - x_i\) for \(p < i\)), and integrating column derivatives yields (3) identically, and proves \(\det E > 0\) by induction.
* **Schur-branching monotonicity (Lines 48–62):** Exact. The identity in Lines 55–57 is the branching rule for Schur polynomials \(s_\lambda(z_1,\dots,z_k) = \det[z_i^{d_j}]/V(z)\). Exponent of \(w\) is \(d_1 + \sum_{j=1}^{k-1}(d_{j+1}-1-e_j) \ge 0\); multiplying by \(V(z)\) telescopes cleanly via \((w-z)\sum_{e=d_j}^{d_{j+1}-1} z^e w^{d_{j+1}-1-e} = z^{d_j}w^{d_{j+1}-d_j} - z^{d_{j+1}}\), with Laplace sign \((-1)^{k-1}\) canceling the \(k-1\) negated columns. Translation \(z \mapsto z + c\mathbf{1}\) preserves \(V(z)\) and multiplies \(\det[e^{b_i z_j}]\) by the positive constant \(e^{c\sum b_i}\), validly extending monotonicity from \(z \ge 0\) to all ordered real \(z\) whenever \(b_i \ge 0\).
* **Cofactor bound (4) (Lines 64–75):** Exact. For deleted column \(j\), the \(\delta\)-subinterval at \(y'_\ell\) lies inside \([y_\ell, y_{\ell+1}]\) as \([y'_\ell, y'_\ell+\delta]\) (\(\ell < j\)) or \([y'_\ell-\delta, y'_\ell]\) (\(\ell \ge j\)), so \(z_\ell \ge y'_\ell - \delta\) and \(|z_\ell - y'_\ell| \le \delta\) everywhere. Shifting \(b_p\) by \(m = \min b\) incurs at most \(e^{-4(u-1)N^A\delta} \ge e^{-6uN^A\delta}\), and \(V(z)/V(y') \ge (1-2N^A\delta)^{u(u-1)/2}\). For \(\delta = N^{-(2A+6)}\), the product exceeds \(1/2\) for **all** \(N \ge 2, A \ge 1, u \le N\). Factoring \(e^{-x_i \sum y'_\ell}\) out of the \((u-1)\times(u-1)\) determinant leaves exact prefactor \(e^{x_i y_j}\), proving (4).
* **Off-diagonal inverse / uncrossing argument (Lines 77–82):** Exact. With \(F = E^\top\) strictly totally positive (TP), Jacobi's complementary minor identity gives \(|F^{-1}| = S F^{-1} S\) (\(S = \operatorname{diag}((-1)^{i-1})\)), which is strictly TP; hence \(P = |F^{-1}| F\) is strictly TP by Cauchy–Binet. Every \(2\times 2\) minor positivity \(P_{a,\pi(b)}P_{b,\pi(a)} > P_{a,\pi(a)}P_{b,\pi(b)}\) for an inversion \(a < b, \pi(a) > \pi(b)\) strictly increases the permutation product while strictly decreasing the inversion count, proving \(\prod_{i\in S} P_{i,\pi(i)} \le \prod_{i\in S} P_{i,i}\). Since \(P_{ii} = \sum_j e^{x_i y_j}|\operatorname{cof}_{ij}(E)|/\det E \le 2u(N^A/\delta)^{u-1} = L\), assuming \(|Fc| \le \epsilon F|c|\) yields \(|c| \le \epsilon P|c|\), a cycle of length \(l \ge 1\) with \(1 \le (u\epsilon L)^l\), and a contradiction at \(\epsilon = 1/(2uL) \ge N^{-(3A+10)u}\). Verified in 600-digit arithmetic up to \(\exp(500)\).

### Section 2: Signed matrix on largest keys (Lines 83–112) — **PASS**
* **Uniqueness of exceptional cut:** Since \(2(h-1) < h^2\) for all \(h \ge 2\), two distinct cuts cannot both vanish on \(\ge h^2 - (h-1)\) of the top \(h^2\) levels.
* **Equal-cut case (Line 97):** Picking \(h\) distinct levels among the top \(h^2\) with \(|v_j - \theta| \ge N^{-a}\) and applying (2) with \(u=h, A=a+1, y = k - k_* \ge 0\) yields (6).
* **Two-block greedy selection & value elimination (Lines 99–109):**
  - Each interval \([p_1, p_1 + w + N^{-a}/2]\) holds at most \(h\) queries: if it held \(h+1\), then \(p_{h+1} - p_2 \le (w + N^{-a}/2) - N^{-a} = w - N^{-a}/2 < w\), contradicting minimality of \(w\).
  - Removing \(\le h(h-1)\) rows sharing cuts with \(B_1\) leaves \(> 3h^2 + h\) rows, plenty for \(h\) greedy picks (each deleting \(\le h\) rows).
  - Cross-sums \(q_i + q'_l\) have intra-block gaps \(\ge N^{-a}\) and inter-block gaps \(> (w + N^{-a}/2) - w = N^{-a}/2\).
  - Eliminating \(v_j\) via \(S_\lambda E_\mu - S_\mu E_\lambda = \sum_{i,l}\lambda_i\mu_l(\theta_l-\theta_i)e^{(q_i+q_l)y}\) works with arbitrary signed \(v_j\). Since \(q_i > 0, y \ge 0\), both \(M_\lambda, M_\mu \ge 1\), so \(M_\lambda + M_\mu \le 2 M_\lambda M_\mu\); disjoint cuts give \(|\theta_{l_0} - \theta_{i_0}| \ge N^{-a}\), bounding the relative error by \(2hN^a\eta\), contradicting (2) with \(u = h^2, A = a+2\) once \(C_a \ge 3a + 14\).
* **Exceptional cut (Line 111):** If \(\ge h\) levels have \(v_j \neq \theta_{\mathrm{exc}}\), shifting to the \(h\)-th highest such level \(k_*^{\mathrm{exc}}\) restores the equal-cut argument; if \(< h\) levels, the signed sum is exact in \(< h\) unknowns.

### Section 3: Match3, filler projection, counts, coarse/fine, inactive labels (Lines 113–173) — **PASS (with Gap 1 & minor fixes)**
* **Match3 mod \(N^4\) gadget (Lines 115–123):** Exhaustively verified. All \(4n+1\) possible symbols lie in \((-N^4/2, N^4/2)\) and are distinct; max triple sum is \(\le 28K + 3n^2 < 113N^2 < N^4/2\) (no wrap-around); among tags \(\{1, 7, 3, -4, 16\}\), \(-4 + t_1 + t_2 = 0\) iff \(\{t_1, t_2\} = \{1, 3\}\); offset sum \(j - l + n(l-i) = 0\) iff \(j = l = i\). Works for both reuse and distinct-index conventions and all positive multiplicities.
* **Filler projection lemma (Lines 129–143):** Airtight. Killing the filler column \(a_F\) with orthonormal \(U \in \mathbb{R}^{(h-1)\times h}\) annihilates the coupled difference \(m_F^{(1)} - m_F^{(2)} = -\sum_{j\in S}(m_j^{(1)} - m_j^{(2)})\) while preserving \(\|(wU)A_I\|_\infty = \|wG\|_\infty\) and \(\|wU\|_2 = \|w\|_2\). Max-\(|\det|\) submatrix \(J\) yields Cramer coefficients in \([-1,1]\), row \(\ell_2\)-norm of \(J^{-1}\) at most \(\sqrt{h}(h-1)N^{C_a h^2} \le h^{3/2}N^{C_a h^2}\), and \(\|d\|_\infty \le 2h^{5/2}N^{-10h^2} < 1\), forcing \(d = 0\) by integrality and probability \(\le b^{-(h-1)}\).
* **Hyperplane ternary sign count (Line 146):** Rigorous. Choosing a basis of the zero-set linear forms (codimension \(k \le p\)) uniquely determines the zero set \(Z(s)\) and restricts to open cells in \(\mathbb{R}^{p-k}\), bounded by \(R(Q, p-k) \le R(Q-1, p-k) + R(Q-1, p-k-1)\), giving \(\le (2Q+2)^{O(p+1)}\) regardless of coefficient magnitudes.
* **Coarse-to-fine pipeline & exact ties (Lines 154–172):**
  - Anchored at \(k_{\max}\), \(D(q) \ge 1\), \(|\widetilde{N} - N| \le N^{a+1}\zeta_0\), \(|\widetilde{D} - D| \le N\zeta_0\), so \(|\widetilde{N}/\widetilde{D} - N/D| \le 4N^{a+1}\zeta_0 = 4N^{-3a-9} \ll N^{-a}/16\).
  - Comparing \(\widetilde{N} - (\theta \pm N^{-a}/4)\widetilde{D}\) is linear in the \(O_a(\log^2(2N))\) coarse moments, giving \(\le 2^{O_a(\log^3(2N))}\) coarse lists per \((X, T, \rho)\).
  - At both \(k_*\) and \(k_*^{\mathrm{exc}}\), the denominator is \(\ge 1\) (since the anchor has an actual sender with \(m_j \ge 1\)), so any ternary sign flip (including exact ties \(S = 0\)) implies \(|S| \le \tau/4 \implies |f(q) - \theta| \le \tau/4 \implies |\tilde{f}(q) - \theta| < N^{-a}/4\), guaranteeing \(\theta\) appears in the coarse list.
  - Union bound (8): \((4n+1)^h b^{-(h-1)} = (4n+1)((4n+1)/b)^{h-1} \le \sqrt{N}\cdot 100^{-(h-1)}\) (actual ratio \((4n+1)/b \approx 0.0012\)), so \(h = \lceil c_a(s+\ell^3)\rceil\) easily pushes (8) below \(N^{-3}\).
  - Inactive alternatives (Line 172): No circularity and zero information leak of \(X\); locally invalid receiver states get defaults, locally valid ones add at most \(\mathrm{poly}(N)\) linear forms, and amendments apply by exact \((q, \theta)\) match from the prior table.

### Section 4: Iteration & marginal error (Lines 174–192) — **PASS (with Eq. (9) updated to \(\ell^3\))**
* Inductive sets \(\mathcal{T}_d(\omega)\) are constructed purely from \(\omega\) (independent of \(X, m\)) with \(|\mathcal{T}_d(\omega)| \le 2^{s_d}\).
* For every fixed \((\omega, X)\), the failure event across \(D\) layers has probability \(\le DN^{-3}\) over \(m\).
* Marginal \(2/3\) accuracy at every row implies \(\mathbb{E}_{X,m,\omega}[W] \le n/3\); Markov gives \(\Pr[W \le 5n/12] \ge 1/5\); Hoeffding gives \(2^{-n}\sum_{j \le 5n/12}\binom{n}{j} \le e^{-2(n/12)^2/n} = e^{-n/72}\); averaging over \(\omega\) gives \(s_D \ge \frac{n}{72\ln 2} - O(1) = \Omega(\sqrt{N})\), yielding (1).

### Interface with `work/PosFree.lean` and `work/TraceWords.lean` — **PASS**
* **`PosFree.outputGrid R`:** Defined as `exactMean (Grid.q R)` where `Grid.q R t = ⌊t * R^192⌋ / R^192`. For scalar-product heads (`score A h u v = q(u) * k(v)`), \(R \le N^c\), and operands in \(R^{-192}\mathbb{Z} \cap [-N^a, N^a]\), all cuts \(z/R^{192}\) and values satisfy separation \(\ge N^{-a'}\) with \(a' = \max(a, 192c)\) (each value equals a cut and is \(\ge R^{-192}\) from every other cut), and summing heads in `PosFree.raw` only weakens the model relative to observing all \(r = |H|\cdot|F|\) pre-mix reads.
* **`PosFree.fixed R` (`FullHead.head R`):** Floors `exp(t j)`, `e j / Z`, and products internally, creating hard zeros that break strict positivity of exponentials; Line 17 correctly excludes it.
* **`TraceWords.Fits S`:** Restricts values/logits/outputs to a finite set `S : Finset ℝ`, which imposes no minimum gap \(N^{-a}\) (e.g., \(S = \{0, 2^{-2^N}, 1\}\)); Line 17 accurately notes that a finite codebook alone does not imply the required spacings.

---

## 4. Concrete Improvements

1. **Tighten Section 2 threshold from \(4h^2\) to \(2h(h-1)\):**
   After removing \(\le h(h-1)\) cut-sharing rows, \(> h(h-1)\) remaining rows already suffice for \(h\) greedy picks (deleting \(\le h\) rows per step). Hence \(> 2h(h-1)\) distinct queries suffice (halving the worst-case amendment count). `adversarial_verifier.py` constructs an explicit tight example showing \(2h(h-1)\) can fail for the greedy rule.
2. **Tighten union bound (8) via \(\binom{4n+1}{h}\):**
   Replacing \((4n+1)^h\) by \(\binom{4n+1}{h} \le (e(4n+1)/h)^h\) improves the decay to \(b \cdot (\Theta(1/h))^h\), allowing \(h = O\big((s_d + \ell^3)/\log(s_d + \ell^3)\big)\) once \(s_d\) grows, saving polylog factors in \(s_D\). (Optimizing \(n = N^\alpha\) does *not* improve the polynomial exponent \(1/(2(2^D-1))\): taking \(n = \sqrt{N H}\) forces \(h_0 \ge \Omega(H)\), giving \(s_D \sim r^{2^D-1} H^{2^D}\) against target \(\Omega(N^{1/2} H^{1/2})\), which degrades \(r\) for any \(H > 1\); taking \(\alpha < 1/2\) directly degrades \(n\).)
3. **One-line spectral alternative to cycle uncrossing (Section 1):**
   Because \(P = |F^{-1}| F\) is strictly TP, Gantmacher–Krein guarantees all eigenvalues of \(P\) are strictly positive, so \(\rho(P) < \operatorname{tr}(P) \le u L\), whereas \(|c| \le \epsilon P|c|\) implies \(\rho(P) \ge 1/\epsilon\) by Collatz–Wielandt. (Keeping the current uncrossing proof is still preferable for self-containedness, as it avoids invoking Gantmacher–Krein.)
4. **Explicit constants:**
   Section 1's box bound holds for all \(N \ge 2\), Eq. (2) holds with \(\epsilon \ge N^{-(3A+10)u}\), and Section 2 holds with explicit \(C_a = 3a + 14\) for \(N \ge 8\).
5. **Bounded per-sender biases:**
   Scores of the form \(q_i k_j + c_i + d_j\) with \(|d_j| \le c\log N\) (so \(e^{d_j} \in [N^{-c}, N^c]\)) are easily covered by absorbing \(e^{d_j}\) into sender weights and tightening \(\tau\) by \(N^{-c}\), whereas unconstrained \(d_j\) (e.g. 1D RBF \(-(q_i-k_j)^2\) with polynomial \(k_j\)) can produce \(e^{-k_j^2} \ll \tau\) and break the denominator/integrality arguments.

---

## 5. Closely Related Literature

* **Transformer / Attention Lower Bounds & Match3:**
  - **Sanford, Hsu, Telgarsky (NeurIPS 2023)**, *"Representational Strengths and Limitations of Transformers"* — introduced the Match3 task and proved 1-layer communication/width lower bounds.
  - **Sanford, Hsu, Telgarsky (ICML 2024)**, *"Transformers, Parallel Computation, and Logarithmic Depth"* — established MPC equivalence and logarithmic-depth upper bounds vs. constant-depth barriers.
  - **Peng, Narayanan, Papadimitriou (COLM 2024)**, *"On Limitations of the Transformer Architecture"* — 1-layer communication complexity lower bounds for function composition.
  - **Chen, Peng, Wu (2024/2025)**, *"Theoretical Limitations of Multi-Layer Transformer"* — unconditional constant-depth lower bounds for multi-layer *decoder-only* Transformers via multi-party autoregressive communication and indistinguishable decompositions (contrast: `scalar_depth.md` handles *bidirectional, position-free* multi-layer attention under 1D scalar scores without causal masking).
  - **Alman, Song (NeurIPS 2023)**, *"Fast Attention Requires Bounded Entries"* — polynomial approximation of \(\exp(q^\top k)\) with \(o(\sqrt{\log N})\) entries vs. SETH barrier at \(\Theta(\sqrt{\log N})\) (contrast: `scalar_depth.md` handles *polynomially large* logits \(\pm N^{2a}\) by anchoring high keys exactly and expanding only the decaying tail).
* **Total Positivity, Cofactor Bounds & Low-Rank Exponential Kernels:**
  - **Gantmacher & Krein (1950)**; **Karlin (1968)**, *Total Positivity*; **Fallat & Johnson (2011)**, *Totally Nonnegative Matrices*; **Pinkus (2010)**, *Totally Positive Matrices* — total positivity of exponential/Vandermonde kernels, checkerboard inverse \(|F^{-1}| = S F^{-1} S\), and positive simple spectrum of TP matrices.
  - **Demmel & Koev (2005)**, *"The Accurate and Efficient Solution of a Totally Positive Generalized Vandermonde Linear System"* (SIMAX) — relative accuracy and Schur-function positivity for totally positive Vandermonde systems, closely mirroring Section 1's relative conditioning bound (2).
  - **Beckermann & Townsend (2019)**, *"Bounds on the Singular Values of Matrices with Displacement Structure"* (SIAM Review) — \(\epsilon\)-rank \(O(\log(q_{\max}/q_{\min})\log(1/\epsilon))\) for structured/Laplace kernels, matching the corrected \(\Theta_a(h^2\log^2 N)\) statistic count in Section 3.
* **Hyperplane Arrangements & Sign Patterns:**
  - **Warren (1968)**, *"Lower bound for approximation by nonlinear manifolds"* (Trans. AMS); **Zaslavsky (1975)**, *"Facing up to arrangements"* (Mem. AMS); **Alon (1995)**, *"Tools from higher algebra"* — classical bounds on regions and zero/sign patterns of real linear forms (Line 146).
