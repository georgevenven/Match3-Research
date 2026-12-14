# Independent Referee Report: `sprint/window.md` (with `residue_span.md`, `uniform_grid.md`, and Imported Lemmas)

## Executive Verdict

**Soundness: Valid asymptotically (no fatal mathematical flaw found).** Under its stated hypotheses—common polynomial denominator after a single rescaling, integer key grid of span \(U \le N^a\), rational queries and cuts of height \(\le N^a\), and at most \(J_\lambda \ge 1\) public common cuts per scalar read—Theorem (1) of [window.md](../window.md) holds for all sufficiently large \(N\). All core analytic and combinatorial steps (Blaschke interpolation, Cauchy derivative bounds, Gaussian-smoothed Perron contour integral, generalized Rolle elimination, cyclotomic prime-residue kernel bound, Cauchy–Schwarz/Johnson candidate list bound, terminal scaled-tail point location, and the distinct-input non-disjointness reduction) survive rigorous adversarial testing and high-precision/exact verification.

However, the audit uncovered:
1. **Minor gaps, implicit steps, and an extreme asymptotic threshold** (\(N \gtrsim 10^{60.1}\) as written for \(B \le K\), and \(N \gtrsim 2.1 \times 10^{25}\) for \(\gamma \le 1/2\)), plus an imprecise wording slip in Section 4 (line 124) and an unnecessary \(a\)-dependence in the logarithmic exponent of Theorem (1).
2. **Sharp counterexamples** showing that **none** of the core structural hypotheses (vanishing band, common denominator / integrality, Rolle gap \(B\), pre-shift Rolle deletion, prime/prime-power cyclotomic condition, \(v \ge \Omega(\sqrt{pu})\) list threshold, common-cut restriction) can be dropped without breaking the corresponding lemma.
3. **Substantial sharpenings**:
   - Cutting the per-cut bit cost from \(N^{6/7}\log^{O_a(1)}(2N)\) (effectively \(O_a(N^{6/7}\ell^{10})\)) down to a **fixed, \(a\)-independent logarithmic exponent**:
     \[
       O_a\!\left(N^{6/7}\,\frac{\log^{24/7}(2N)}{(\log\log(4N))^{2/7}}\right),
     \]
     while lowering the asymptotic threshold \(N_0\) by ~39 orders of magnitude.
   - A \(Q\)-normalized Rolle operator \(\prod_{j:\lambda_j<H,\,j\ne i}(Q^{-1}\partial_t-(j_H-j_j))\) eliminating upper-bound dependence on \(Q\) and removing the \(Q^{h-2}\) key-gap loss.
   - Tightness constructions proving that **breaking the \(6/7\) exponent is impossible** via generic Gram-matrix bounds (even for nonnegative PSD matrices with \(\ker B \perp \mathbf{1}\)) or adaptive per-block moment orders alone.

All claims, counterexamples, and sharpenings are backed by reproducible high-precision (`mpmath` up to 950 digits) and exact (`sympy`/`fractions`) test suites in:
- [test_contour_and_blaschke.py](test_contour_and_blaschke.py)
- [test_rolle_and_tail.py](test_rolle_and_tail.py)
- [test_residue_and_candidates.py](test_residue_and_candidates.py)

---

## 1. Line-by-Line Audit of `sprint/window.md`

### Section 1: Single-cut communication problem (lines 14–33)
- **Candidate support \(\le 2N\) and candidate queries \(\le 2N\)**: Sound via [residue_span.md](../residue_span.md#L45-L50). Each of the \(N\) rows has at most \(2\) initial alternatives in the non-disjointness encoding; since all read answers at all candidate queries and public cuts are public by induction, each candidate's trajectory is publicly deterministic (given public coins). Invalid inactive alternatives are assigned fixed defaults and discarded outside the declared alphabet/height bounds.
- **Common denominator clearing & integer norm \(N^A\)**: Under [uniform_grid.md](../uniform_grid.md#L15) and [uniform_grid.md](../uniform_grid.md#L107), after normalizing by \(a_{\max} = \max(a_A, a_B)\) (found in \(O_a(\ell^3)\) bits via binary search over rationals of height \(\le N^a\) using rank comparisons), \(\tilde{a}_i = p_i / p_{\max} \in [N^{-a}, 1]\) and \(\tilde{a}_i v_i = q_i / p_{\max} \in [-N^a, N^a]\). Subtracting a shared rational cut \(\theta = r/s\) (\(|r|, s \le N^a\)) yields terms with common denominator \(s p_{\max} \le N^{2a}\). Thus each party's reduced-denominator LCM \(D_A, D_B\) divides \(s p_{\max} \le N^{2a}\) (with \(D = 1\) if all active partial sums vanish). Multiplying by \(D_A D_B \le N^{4a}\) gives integer partial sums and total sums of magnitude \(\le 4 N^{5a+1} \le N^{5a+2}\).
  - *Minor note*: Line 16 omits the explicit \(O_a(\ell^3)\)-bit normalization and \(O_a(\ell)\)-bit extrema exchange (implicitly imported from `uniform_grid.md`/`residue_span.md`), and multiplying by \(\operatorname{lcm}(D_A, D_B) \le N^{2a}\) instead of \(D_A D_B\) reduces \(A\) from \(5a+2\) to \(3a+2\).
- **Query separation & dyadic intervals**: Distinct nonzero rational queries in the same dyadic interval \(|q| = Q t\) (\(t \in [1, 2]\), \(Q = 2^k \in [\frac{1}{2}N^{-a}, N^a]\)) satisfy \(|t_1 - t_2| = |q_1 - q_2|/Q \ge N^{-3a}\). There are \(O_a(\ell)\) dyadic scales and 2 signs. Handling \(q = 0\) directly costs \(O_a(\ell)\) bits by exchanging \(\sum c_{A,i}\) and \(\sum c_{B,i}\).

### Section 2: Window of integer moments (lines 34–76)
- **Blaschke interpolation (lines 36–49)**: Sound. For \(G(z) = \sum d_i e^{-\mu_i z}\) with \(\mu_i \ge 0\) and \(|d_i| \le 2N^A\), \(\|G\|_{H^\infty(\mathbb C_+)} \le 4 N^{A+1}\). With \(|b_k(t_j)| = |t_j - t_k|/(t_j + t_k) \ge \frac{1}{4}N^{-3a}\), the Blaschke interpolant satisfies \(\|I\|_\infty \le 2 u e^{-L} (4N^{3a})^{u-1} = 2 e^{-L + O_a(u\ell)} \le e^{-L/2}\) since \(u\ell \sim K\ell^3 \ll K\ell^5 = L\). By Schwarz's lemma (via Cayley map to the unit disk), \(|G(z) - I(z)| \le (\|G\|_\infty + \|I\|_\infty) \prod_{j=1}^u |b_j(z)|\).
  - On \(W = \{\gamma/2 \le \Re z \le 2\gamma,\,|\Im z| \le 2\}\) with \(0 < \gamma \le 1/2\) and \(t_j \in [1, 2]\), the exact worst-case decay of \(|b_j(z)|^2 = 1 - \frac{4 t_j \Re z}{|z+t_j|^2}\) occurs at \((t_j, \Re z, |\Im z|) = (1, \gamma/2, 2)\), yielding \(|b_j(z)| \le \exp(-\frac{16}{89}\gamma)\) (i.e., \(c = 16/89 \approx 0.1798\); crude denominator bound \(13\) gives \(c = 1/13\)). Verified to \(10^{-80}\) in [test_contour_and_blaschke.py](test_contour_and_blaschke.py).
- **Differential operator & Cauchy derivative bound (lines 51–60)**: Sound. Since \(\mu_i = Q(j_i - j_{\rm ref})\),
  \[
    (j_{\rm ref} - Q^{-1}\partial_z)^l e^{-\mu_i z} = j_i^l e^{-\mu_i z}
  \]
  holds identically (with \(0^0 = 1\)). For \(z = \gamma + iy\) with \(|y| \le 1\), the disk \(D(z, \gamma/2)\) lies inside \(W\) whenever \(\gamma \le 1/2\). Expanding \((j_{\rm ref} - Q^{-1}\partial_z)^l\) and applying Cauchy's derivative estimate gives
  \[
    |G_l(z)| \le M_W \cdot l! \cdot \left(|j_{\rm ref}| + \frac{2}{Q\gamma}\right)^l \le \exp\!\left((a + 5/7) h\ell + O(h)\right)\left(e^{-L/2} + 5 N^{A+1} e^{-c u \gamma}\right),
  \]
  since \(l! \le h^h = e^{\frac{4}{7}h\ell + O(h)}\), \(|j_{\rm ref}| \le N^a\), \(Q^{-1} \le 2 N^a\), and \(\gamma^{-1} = O(N^{1/7}\ell^{-3})\). On the vertical rays \(|y| \ge 1\), direct summation gives \(|G_l(z)| \le \sum |d_i| |j_i|^l \le e^{O_a(h\ell)}\), independent of \(Q\).
- **Contour integral & Gaussian smoothing (lines 62–75)**: Sound. With \(A_0 = h\ell^3\), \(\gamma = A_0/(100K) \le 1/2\), and \(b \in [K, 3K]\):
  - Central segment (\(|y| \le 1\)): \(b\gamma + A_0 \gamma^2 \le (\frac{3}{100} + \frac{1}{4}) A_0 = 0.28 A_0 < A_0/3\), while \(c u \gamma \ge \frac{c}{100} h\ell^5\) and \(L/2 = \frac{1}{2} K\ell^5\) dominate \(\frac{1}{3}h\ell^3 + O_a(h\ell) + \ln(1/\gamma)\).
  - Off-segment (\(|y| \ge 1\)): \(b\gamma + A_0\gamma^2 - A_0 y^2 \le -\frac{2}{3} A_0 y^2 \le -\frac{2}{3} h\ell^3\), dominating \(O_a(h\ell)\).
  - Single-mode identity (lines 71–73): Differentiating in \(x\), shifting the entire integrand \(e^{xz+A_0z^2}\) to \(\Re z = 0\), and using \(e^{x\gamma} \to 0\) as \(x \to -\infty\) on the fixed line \(\Re z = \gamma > 0\) rigorously proves \(\frac{1}{2\pi i}\int_{\gamma-i\infty}^{\gamma+i\infty} e^{xz+A_0z^2}\frac{dz}{z} = \frac{1}{2}\operatorname{erfc}(-x/(2\sqrt{A_0}))\). Verified to \(< 3 \times 10^{-82}\) across 7 regimes.
  - Tail bound: \(\frac{1}{2}\operatorname{erfc}(B/(2\sqrt{A_0})) \le \frac{1}{2} e^{-B^2/(4A_0)}\) for all \(B > 0\). With \(B^2/(4A_0) = \frac{1}{4} h\ell^5 \gg O_a(h\ell)\), the total tail error is \(o(1)\). Since \(d_i = 0\) for \(|b - \mu_i| \le B\) and \(\sum_{\mu_i < b} d_i j_i^l \in \mathbb Z\), magnitude \(o(1)\) forces exact equality to \(0\).

### Section 3: Recovering a block (lines 77–109)
- **Deterministic band choice & overlap \(\le 2\) (lines 79–85, 128)**: Sound. The count \(f(x) = \#\{i \in \text{suffix} : \lambda_i \in [x-B, x+B]\}\) is piecewise constant on \([H+K, H+2K]\) with at most \(2s\) jump points \(\lambda_i \pm B\); its uniform average is at most \(\frac{2B}{K} \#\{i \in \text{suffix}: \lambda_i \in H + [K-B, 2K+B]\}\), so an open subinterval disjoint from all \(\lambda_i\) and \(\lambda_i \pm B\) achieves at most the floor of this bound. Because the next suffix starts strictly above \(b'+B \ge H+K+B\), we have \(H_{r+2} + K - B > H_r + 3K + B > H_r + 2K + B\), so intervals \(I_r\) and \(I_{r+2}\) are disjoint (overlap \(\le 2\); total band coordinates \(\le 8NB/K\)).
- **Generalized Rolle step (lines 87–99)**: Sound. For \(S(t) = \sum_{i \in \text{suffix}} d_i e^{(H-\lambda_i)t}\) with \(|S(t)| \le 2 e^{-L}\) at \(u\) separated nodes, the Lagrange interpolant \(E\) of degree \(< u\) has monomial \(\ell_1\) norm \(\|E\|_{\ell_1} \le 2 u e^{-L} 3^u N^{O_a(u)} = e^{-L + O_a(u\ell)}\). Applying \(D_{\rm op} = \prod_{j:\lambda_j<H,\,j\ne i} (\partial_t - (H-\lambda_j))\) (\(m = h-2\) commuting factors; \(m=0\) when \(h=2\)) via repeated multiplication by \(e^{-(H-\lambda_j)t} > 0\) and Rolle's theorem yields at least \(u - (h-2) \ge 1\) zeros of \(D_{\rm op}(S - E)\) in \((1, 2)\). At such a \(t_*\):
  - \(|(D_{\rm op} E)(t_*)| \le 2^u (R_{\max} + u)^{h-2} \|E\|_{\ell_1} \le e^{-L + O_a(u\ell) + O_a(h\ell)} \ll 1\).
  - Nonpositive-exponent terms (\(\lambda_k \ge H\)) satisfy \(|D_{\rm op}(d_k e^{(H-\lambda_k)t_*})| \le |d_k| (N^{2a})^{h-2} \cdot 1\), totaling \(\le e^{O_a(h\ell)}\).
  - The \(i\)-th term (\(\lambda_i < H - B\)) has magnitude \(\ge |d_i| (\frac{1}{2}N^{-a})^{h-2} e^{B t_*} \ge e^{B - O_a(h\ell)}\) if \(d_i \ne 0\), contradicting \(B = h\ell^4 \gg O_a(h\ell)\).
- **Shift to \(\lambda_{\rm ref}\) and residue kernel (lines 101–108)**: Sound. Since \(H \ge H - B\), \(\lambda_{\rm ref} \in [H-B, H]\) exists. Deleting the proved zero terms (\(\lambda_i < H-B\)) and multiplying by \(e^{-(H-\lambda_{\rm ref})t} \le 1\) on \([1, 2]\) produces \(G(t)\) with \(\mu_i = \lambda_i - \lambda_{\rm ref} \ge 0\), \(|G(t_j)| \le 2 e^{-L}\), and \(b = b' - \lambda_{\rm ref} \in [K, 2K + B] \subset [K, 3K]\) (for \(B \le K\)). Section 2 yields \(\sum_{\text{block}} d_i j_i^l = 0\) for \(0 \le l < h\) (restoring the deleted zero terms and the zero band terms). Applying [residue_span.md](../residue_span.md#L16-L44) with primes \(p \le h/\ell^2\) gives \(d_{\rm block} \in \ker A\) and \(\dim \ker A = O_a(s_b^2 \ell^8 / h^2)\). Exchanging coefficients on \(\dim \ker A\) independent rows of a basis matrix of \(\ker A\) forces \(d_{\rm block} = 0\).

### Section 4: Candidate list & terminal step (lines 110–125)
- **Cauchy–Schwarz / Johnson bound (lines 112–122)**: Sound. For \(s'\) subsets of \([p]\) of size \(v\) with pairwise intersection \(\le u - 1 < u\), \((s' v)^2 / p \le s' v + s'(s'-1)u\), so \(v^2 \ge 2pu\) (satisfied with margin \(16\times\) by \(v = \lceil 4\sqrt{2Nu}\rceil\) since \(p \le 2N\)) gives \(s' \le 2p/v\).
- **Public enumeration & equality fingerprints (lines 116–122)**: Sound. Because completions only constrain the sum \(c_i = c_{A,i} + c_{B,i} \in [-N^A, N^A]\), the true completion is included. Testing \(c_{A,\rm block} = w^{(k)} - c_{B,\rm block}\) via \(O_a(\ell)\)-bit \(\mathbb F_2\) inner-product fingerprints has zero false negatives and inverse-polynomial false-positive rate. Even if the true block matches a candidate whose suffix differs from the true suffix, the recovered block is exact.
- **Terminal scaled tail & HKLM point location (line 124)**: Sound.
  - Dropping terms with \(\lambda_i - H > C_a(L + \ell)\) and Taylor-expanding \(e^{-(\lambda_i - H)t}\) to degree \(d' = O_a(L + \ell)\) approximates the nonpositive-exponent tail on \([1, 2]\) to absolute error \(\le e^{-L}/8\).
  - The known prefix \(\Pi(t)\) and the \(h-1\) positive-exponent terms are kept **exact** in the affine forms; hence even an astronomically large prefix (\(\sim \exp(2 N^{2a})\)) causes **zero** error amplification (verified at 950-digit precision in [test_rolle_and_tail.py](test_rolle_and_tail.py)).
  - **Tie-breaking immunity**: Using the shifted forms \(\tilde{S}(t) \pm e^{-L}/2\) via Hopkins–Kane–Lovett–Mahajan (Theorem 1.5) and rank comparisons over the \(\le 2^{n+1}\) possible real subtotals (for fixed public transcript \(\tau\)), even arbitrary tie-breaking at \(\tilde{S}(t) = \pm e^{-L}/2\) is 100% exact: \(\tilde{S}(t) \ge e^{-L}/2 \implies S_{\rm true}(t) \ge \frac{3}{8}e^{-L} > 0\), and \(|\tilde{S}(t)| \le e^{-L}/2 \implies |S_{\rm true}(t)| \le \frac{5}{8}e^{-L} < e^{-L}\), guaranteeing \(< v\) ambiguous nodes.
  - *Wording slip (line 124)*: "dropping frequencies farther than \(O_a(L+\ell)\) below the anchor" should read "dropping terms with \(\lambda_i - H > O_a(L+\ell)\)" (since \(\lambda_i\) is *above* \(H\), while the signed exponent \(H - \lambda_i\) is below \(0\)).

### Section 5: Accounting & reduction (lines 126–136)
- **Disjointness & error union**: There are \(\le \lfloor 2N/h \rfloor\) recovered blocks plus at most \(1\) tested-but-not-recovered block, all pairwise disjoint, so \(\sum s_b^2 \le (2N)^2 = 4N^2\). If (1) is nontrivial then \(\sum_\lambda J_\lambda < N^{1/7}\) (using \(J_\lambda \ge 1\)), so total randomized tests across all reads, cuts, signs, and \(O_a(\ell)\) dyadic scales are \(O_a(N^2)\). Because the error-free path is deterministic given \((X, Y, \omega)\) and fresh public coins are used per test, the adaptive union bound holds rigorously; capping and aborting on overflow bounds worst-case communication even on error paths.

---

## 2. Audit of `residue_span.md`, `uniform_grid.md`, and Imported Lemmas

- **[residue_span.md](../residue_span.md)**:
  - Section 1: Cyclotomic norm argument \(p^{M_0} \le \|P\|_1^{p-1}\) for \(P(\zeta_p) \ne 0\) is exact (since \((X-1)^{M_0} \mid P\) in \(\mathbb Z[X]\) and \(\prod_{\nu=1}^{p-1}(1-\zeta_p^\nu) = p\)), and \(R_p(1) = P(1) = 0\) forces all residue sums mod \(p\) to vanish. The Gram bound \((\dim \ker A) t^2 \le \|A^\top A - tI\|_F^2 \le s(s-1)(a\log_2 N)^2\) is valid.
  - Section 3: At \(y_0\), if \(\sum c_j j^i \ne 0\) for a smallest \(m < M_0\), then \(\frac{S^{(m)}(1)}{m!} = \sum c_j \binom{j}{m} \in \frac{1}{D}\mathbb Z \setminus \{0\}\), giving \(|G_0^{(m)}(0)/m!| \ge Q^m / D \ge e^{-O_a(M_0\ell)}\), so the small-scale interpolation of `uniform_grid.md` Section 3 applies cleanly. The alternative \(K = \lceil 1/Q \rceil\) in `uniform_grid.md` Section 4 is also valid.
- **[uniform_grid.md](../uniform_grid.md)**:
  - Section 1: Valid, though weaker by \(\ell^{3/2}\) than Borwein–Erdélyi–Kós (1999).
  - Sections 2–4: Importing Bombieri–Pila ([rational_depth.md](../rational_depth.md#L33-L57)) and the modular derivative test ([grid_depth.md](../grid_depth.md#L19-L56)) is valid; at \(y_\infty\) for \(Q > 1/K\), locating the smallest nonzero index \(j_*\) via binary search with \(\mathbb F_2\) prefix fingerprints and omitting \(j < j_*\) before shifting by \(e^{Q j_* t}\) avoids cancellation amplification cleanly. Note that for \(|b_i(R)| = (R - t_i)/(R + t_i)\) with \(R \ge 4, t_i \in [1, 2]\), \(\frac{2t_i}{R+t_i} \ge \frac{1.6}{R} > \frac{1}{R}\), confirming \(|b_i(R)| \le e^{-1/R}\).
  - *Scope note on line 16*: "The scale and origin of a common key grid can be absorbed in \(q\)" requires a **rational** grid step \(\beta\) of polynomial height for `grid_depth.md` / `uniform_grid.md` Section 3 (which require rational exponents with common denominator \(A \le N^{O_a(1)}\)). By contrast, `window.md` itself would tolerate an irrational \(\beta \in [N^{-a}, N^a]\) provided \(t = |q|/Q\) remains rational of height \(N^a\).
  - Section 6 (Non-disjointness reduction): Exhaustively verified for all \(N \in \{4, \dots, 40\}\) in [test_residue_and_candidates.py](test_residue_and_candidates.py): all \(N\) rows are distinct modulo \(N^4\) and \(\exists u,v\) (allowing reuse) with \(\text{target} + u + v \equiv 0 \pmod{N^4}\) holds **iff** \(\exists i \in [0, n)\) with \(X_i = Y_i = 1\).

---

## 3. Genuine Counterexamples to Dropping Individual Assumptions

Each test below is implemented and verified in `sprint/WindowAnalytic/`:

| Dropped Assumption | Explicit Counterexample | Observed Failure |
|---|---|---|
| **Vanishing band \([b-B, b+B]\)** (Sec. 2) | \(G(z) = (1 - e^{-Qz})^{10}\), \(Q = 0.005\), \(b = 4.75 Q\) | \(\max_{[1,2]}|G| \approx 9.5 \times 10^{-21}\), \(|I_0| \approx 1.0 \times 10^{-25}\), yet \(\sum_{\mu_i < b} d_i = 126 \ne 0\) |
| **Common denominator / integrality** (Sec. 1–3) | 16 distinct prime denominators \(\le 53\) (\(h=50\)); or \(d_0 = 2^{-1000}\) | Cleared LCM \(D > 2^{64.8} > 2^{50}\), breaking \(p^h > \|P\|_1^{p-1}\) even at \(p=2\); non-integer \(d_0\) breaks rounding of \(I_0 = o(1)\) |
| **Rolle gap \(H - \lambda_i > B\)** (Sec. 3) | \(S(t) = (e^{Qt} - 1)^8\), \(Q = 10^{-4}\) | \(|d_{\rm top}| = 1\), \(\max_{[1,2]} |S| \approx 2.6 \times 10^{-30}\), yet \(D_{\rm op}\) ratio between top and nonpositive term is only \(1.0012\) (no contradiction) |
| **Pre-shift Rolle deletion** (Sec. 3, line 101) | Unkilled term with \(H - \lambda_{\rm first} = 1000 K\) | Shifting by \(\lambda_{\rm first}\) gives \(b = 1002K\), flipping \(b\gamma - c u \gamma\) from \(-14977\) to \(+984022\) (contour explodes) |
| **Prime / prime-power modulus** (`residue_span.md`) | \(P(x) = \prod_{a \in \{1,5,7,11,13\}}(x^a - 1)\) at \(m = 6\) | \((x-1)^5 \mid P\), yet \(\Phi_6(1) = 1\) gives no obstruction and \(|N_{\mathbb Q(\zeta_6)/\mathbb Q}(P(\zeta_6))| = 1 \ne 0\) |
| **List threshold \(v \ge \Omega(\sqrt{pu})\)** (Sec. 4) | Reed–Solomon graphs over \(\mathbb F_7\): \(p=49, v=7, u=3\) | \(v = 7 < \sqrt{pu} \approx 12.12\), pairwise intersection \(\le 2 < u\), yet list size \(s' = 7^3 = 343 \gg 2p/v = 14\) |
| **Shared cut list** (Theorem) | Receiver-dependent cut \(\theta(t)\) | Coefficients \(c_i(t) = \tilde{a}_i(v_i - \theta(t))\) vary with \(t\), destroying the single exponential sum \(F(t)\) |

---

## 4. Strongest Sharpenings & Structural Optimality Barriers

### 4.1 Fixed, \(a\)-Independent Log Exponent: \(\log^{O_a(1)}(2N) \to O_a\!\left(\frac{\log^{24/7}(2N)}{(\log\log(4N))^{2/7}}\right)\)

`window.md` never invokes Bombieri–Pila or `grid_depth.md`, so its log exponent is **already independent of \(a\)**: as written, the dominant term is the residue-kernel exchange \(O_a(N^2 \ell^9 / h^2) = O_a(N^{6/7}\ell^9)\) per interval, times \(O_a(\ell)\) dyadic intervals \(= O_a(N^{6/7}\ell^{10})\). We sharpen every factor simultaneously:

1. **Section 2 parameters**: Replace \(A_0 = h\ell^3, B = h\ell^4, u = \lceil K\ell^2\rceil, L = K\ell^5\) by \(A_0 = C_1 h\ell\), \(B = C_2 h\ell\), \(u = \lceil C_3 K \rceil\), \(L = C_4 K\ell\) (for sufficiently large \(C_1, C_2, C_4\) depending on \(a\) and absolute \(C_3 > 200/c\)). Every Section 2 and Section 3 inequality still holds: \(c u \gamma = \frac{c C_3}{100} A_0 > 2 A_0 > \frac{1}{25}A_0 + O_a(h\ell)\), \(B^2/(4A_0) = \frac{C_2^2}{4C_1} h\ell \gg O_a(h\ell)\), and \(L \gg O_a(u\ell)\). This also lowers the asymptotic threshold for \(B \le K\) from \(N \gtrsim 10^{60.1}\) to \(N \gtrsim 10^{21.0}\) (for \(C_2 = 20\)).
2. **Prime cutoff & \(\omega(n)\) bound in the residue matrix**: Since \(\|P\|_1 \le 4 N^{A+1}\), \(p^h > \|P\|_1^{p-1}\) holds for **all** primes \(p \le c_a h\) (with \(c_a = \frac{1}{2(A+2)}\)), not merely \(p \le h/\ell^2\), because \(h \ln(c_a h) = \frac{4}{7}h\ell - O_a(h) > c_a(A+1)h\ell\). Thus \(t = \pi(c_a h) = \Omega_a(h/\ell)\) (saving \(\ell^2\)). Using Robin's/Hardy–Wright's bound \(\omega(|j_i - j_{i'}|) = O_a(\ell/\log\ell)\) (instead of \(a\log_2 N\)) sharpens (6) from \(O_a(s_b^2 \ell^8 / h^2)\) to
   \[
     \dim \ker A \le O_a\!\left(\frac{s_b^2 \ell^4}{h^2 (\log \ell)^2}\right)
   \]
   (and Gershgorin's circle theorem immediately forces \(\dim \ker A = 0\) whenever \(s_b < 1 + t/\Delta = \Omega_a(h\log\ell / \ell^2)\)). Note: prime powers \(q = p^k\) with \(\varphi(p^k) < c_a h\) also satisfy \(P(\zeta_q) = 0\) (verified on Smyth's ideal PTE of order 10 for \(q = 4\)), though adding them increases \(t\) only by \(O(\sqrt{h})\).
3. **Rebalancing \((h, K)\)**: Equating the three per-interval bottlenecks \(\frac{N h \ell^2}{K} = \frac{N^2 \ell^5}{h^2(\log\ell)^2} = \sqrt{NK}\ell^2\) (with \(v = \lceil 2\sqrt{2Nu}\rceil = O(\sqrt{NK})\)) sets
   \[
     h = \Theta_a\!\left(N^{4/7} \ell^{9/7} (\log\ell)^{-6/7}\right), \qquad K = \Theta_a\!\left(N^{5/7} \ell^{6/7} (\log\ell)^{-4/7}\right),
   \]
   giving \(O_a(N^{6/7}\ell^{17/7}(\log\ell)^{-2/7})\) bits per interval and \(O_a(N^{6/7}\ell^{24/7}(\log\ell)^{-2/7})\) bits per cut across \(O_a(\ell)\) dyadic scales—saving over \(\ell^{6.5}\) while keeping \(L\ell^5, h\ell, N^2\ell/(hv)\) strictly lower-order.
4. **Analogous sharpenings in `residue_span.md` and `uniform_grid.md`**: The same prime cutoff \(p \le c_a M_0\) and \(\omega(n)\) bound sharpen the \(y_0\) cut cost in `residue_span.md` from \(O_a(N^{2/3}\ell^9)\) to \(O_a(N^{2/3}\ell^3 (\log\ell)^{-2/3})\). In `uniform_grid.md` Section 1, Borwein–Erdélyi–Kós (1999) sharpens \(m = O_a(\sqrt{U}\ell^2)\) to \(m = O_a(\sqrt{U\ell})\).

### 4.2 \(Q\)-Normalized Rolle Operator
Replacing \(D_{\rm op}\) in Section 3 (line 96) by \(Q^{-(h-2)} D_{\rm op} = \prod_{j:\lambda_j<H,\,j\ne i}(Q^{-1}\partial_t - (j_H - j_j))\) yields integer factors \(\prod_{j\ne i}(j_j - j_i)\) of magnitude \(\ge 1\) on the \(i\)-th term and \(\le U^{h-2} = e^{O_a(h\ell)}\) on all nonpositive-exponent terms—**completely independent of \(Q\)** (verified up to \(Q = 10^{30}\) in [test_rolle_and_tail.py](test_rolle_and_tail.py)).

### 4.3 Why the \(6/7\) Exponent Cannot Be Improved by Generic Matrix or Adaptive-Block Refinements
1. **Gram-matrix tightness**: For any \(s \times s\) nonnegative symmetric PSD matrix \(B\) with \(B_{ii} = 1\), \(0 \le B_{ij} \le \varepsilon\), and \(\ker B \perp \mathbf{1}\), we constructed explicit Sylvester-Hadamard projections \(B = (I_s - P + \alpha J)/(1 - k/s + \alpha)\) (verified for \(s = 64, k \in \{4, 8, 16\}\) in [test_residue_and_candidates.py](test_residue_and_candidates.py)) achieving \(k / (s^2 \varepsilon^2) \approx 0.08\text{–}0.11 = \Theta(1)\). Thus the Frobenius bound \(\dim \ker A \le s_b^2 \Delta^2 / t^2\) is **optimal up to constants/logs** among Gram-matrix bounds.
2. **Adaptive per-block moments**: Allowing each block \(r\) of size \(s_r\) (with \(N_r\) frequencies in its averaging window) to choose its own moment order \(m_r = (s_r^2 K / N_r)^{1/3}\) gives per-block cost \((N_r s_r / K)^{2/3}\). In the adversarial split \(s_1 = N_1 = N/2\), this still reduces to \(N^{4/3}/K^{2/3}\), which balanced against \(v = \sqrt{NK}\) recovers the exact same optimum \(K = N^{5/7}, m_1 = N^{4/7}\), cost \(N^{6/7}\).
3. **Conclusion on the \(6/7\) barrier**: Breaking \(N^{6/7}\) requires either an arithmetic nullity bound for the prime-residue matrix \(A\) beating the generic Gram bound (going beyond pairwise prime overlaps, e.g., when \(s \ll h^2/\ell\)), or avoiding the Johnson/Corrádi barrier \(v = \Omega(\sqrt{pu})\).

---

## 5. Prior Art Citations

- **Zero multiplicity of integer polynomials at \(1\)**: P. Borwein, T. Erdélyi, and G. Kós, *"Littlewood-type problems on \([0,1]\)"*, Proc. London Math. Soc. (3) **79** (1999), 22–46 (sharp \(O(\sqrt{U \log \|P\|_1})\) bound improving `uniform_grid.md` Section 1; also F. Amoroso 1990 / E. Bombieri & J. Vaaler 1987).
- **Rank/nullity of perturbed identity / Gram matrices**: N. Alon, *"Perturbed identity matrices have high rank: proof and applications"*, Combinatorics, Probability and Computing **18** (2009), 3–15 (and N. Alon, *Discrete Math.* **273**, 2003).
- **Number of distinct prime factors**: G. Robin, *"Estimation de la fonction de Tchebychef \(\theta\) sur le \(k\)-ième nombre premier et grandes valeurs de la fonction \(\omega(n)\)"*, Acta Arithmetica **42** (1983), 367–389 (\(\omega(n) \le 1.3841 \ln n / \ln\ln n\)).
- **Set-intersection / list-size bound**: K. Corrádi (1969) and S. M. Johnson (1962), *"A new upper bound for error-correcting codes"*, IRE Trans. Inf. Theory **8** (1962), 203–207.
- **Generalized Rolle's theorem for exponential sums**: G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Part V, Ch. 1, Problem 77.
- **Point location in hyperplane arrangements**: M. Hopkins, D. M. Kane, S. Lovett, and G. Mahajan, *"Point Location and Active Learning: Learning Halfspaces Almost Optimally"*, FOCS 2020 (arXiv:2004.11380), Theorem 1.5.
- **Randomized communication complexity of Set Disjointness**: B. Kalyanasundaram and G. Schnitger, *SIAM J. Discrete Math.* **5** (1992), 545–557; A. A. Razborov, *Theor. Comput. Sci.* **106** (1992), 385–390.
- **Determinant method (imported in `uniform_grid.md`)**: E. Bombieri and J. Pila, *"The number of integral points on arcs and ovals"*, Duke Math. J. **59** (1989), 337–357.
- **Ideal Prouhet–Tarry–Escott witness used in tests**: C. J. Smyth (1991) / P. Borwein and C. Ingalls, *"The Prouhet–Tarry–Escott problem revisited"*, L'Enseignement Mathématique **40** (1994), 3–27.

---

## 6. Reproducibility

Run all verification and counterexample suites with:
```bash
python3 sprint/WindowAnalytic/test_contour_and_blaschke.py
python3 sprint/WindowAnalytic/test_rolle_and_tail.py
python3 sprint/WindowAnalytic/test_residue_and_candidates.py
```
All three scripts exit with code `0` and pass every high-precision and exact assertion.
