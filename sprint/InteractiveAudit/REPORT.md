# Referee Report: `sprint/interactive_depth.md`

**Target:** [interactive_depth.md](../interactive_depth.md)  
**Cross-checked against:** [rational_depth.md](../rational_depth.md), [vector_depth.md](../vector_depth.md), [oscillation.md](../oscillation.md), [curvature.md](../curvature.md), [repeated.md](../repeated.md)  
**Adversarial tests:** [adversarial_tests.py](adversarial_tests.py) (log: [adversarial_tests.txt](adversarial_tests.txt))

---

## Executive Verdict

**Accept with minor protocol fixes.** The main theorems—equations (1), (2), the general vector-prefix bound, and the resulting near-linear \(D=2\) lower bound \(mpHD \ge \widetilde{\Omega}(N)\)—are **mathematically sound** once two concrete protocol omissions in Section 2 are patched (both fixable in \(O(\ell)\) bits per read with no asymptotic loss):

1. **Missing \(w_i\) normalization in Section 2 (lines 40–46):** Unlike Section 3 (line 55), Section 2 omits normalizing the positive sender weights \(w_i\) before applying the absolute tolerance \(e^{-P_2}/10\) to \(G(x)\). Without exchanging each side's \(\max w_i\) (or dividing by the public target weight \(w_*\)), tiny uniform scaling \(w_i \sim 10^{-40}\) flags **all** demands and destroys the rank bound (full rank), while huge scaling \(w_i \sim 10^{30}\) inflates Taylor error past \(e^{-P_2}/10\) and flips signs on unflagged demands (Test 2a).
2. **Missing public filler in Section 2's max-volume basis (line 40):** Line 40 takes each side's max-volume basis of occupied differences \(k_i - k_*\) without explicitly placing the public filler \(k_{\text{filler}} - k_*\) on one side (unlike line 34/108). Omitting it lets an inactive candidate query pass \(|q\cdot(k_j-k_*)|\le B\) on both private bases while blowing up \(|q\cdot(k_{\text{filler}}-k_*)| = \mathrm{poly}(N) \gg dB\) (Test 2b).

We also identify:
- A **sharpening of line 26's barrier**: unrestricted polynomial spread breaks any near-linear (or even \(r=1\)) bound **already at fixed \(d=2\)**, not merely growing dimension (Test 3).
- A **strictly sharper interactive bound for few shared cuts**: applying Section 3's anchor-change protocol directly to `oscillation.md`'s \(K\)-shared-cut setting bypasses the \(h^2\) preliminary step and yields \(C + (rK)^{D-1}\ell^{O_{a,D}(1)} \ge \Omega(N)\) (exponent \(D-1\) vs \(2^{D-1}-1\) for \(D \ge 3\)).
- **Sharpness proofs** for the max-volume factor \(dB\), the Claim's failure probability \(2^{-h}\), and deterministic/high-probability run counts (\(\Theta(\sqrt{a\ell})\) and \(\Theta(\ell)\)).

---

## 1. Near-Linear Lower Bound & Boundary Counterexample

- **Verification at \(D=2\):** For \(r = Hm\) first-layer reads and a general last layer with monotone \(p\)-bit external rounding (\(C = O(1 + Hmp\ell^2)\) by `repeated.md`, or sending Alice's \(n\) bits when \(Hmp > N\)), both (1) (at \(B = \mathrm{poly}(\ell)\)) and (2) (at \(2^{2-1}-1 = 1\), arbitrary spread) give \(Hmp\ell^2 + Hm\,\ell^{O(1)} \ge \Omega(N)\), hence \(mpHD = 2Hmp \ge N/\ell^{O(1)}\). Unlike `rational_depth.md` (eq. 2, which loses a square root via \(r\cdot C\) from guessing the prefix table), interactive computation makes the prefix and last-layer costs **additive** (\(C + r\cdot\mathrm{polylog}\)), yielding exponent \(1\) instead of \(1/2\).
- **Embedding check (line 30, Test 1):** With \(n = \lfloor N/8 \rfloor\), \(K = 4N^2\), tags \(\{1, 7, 3, 10, -4, 16\}\), and \(m_i \in \{1, 2\}\) on the \(2n+1\) ordinary slots, all \(4n+2\) candidate symbols are distinct mod \(N^4\) for \(N \ge 13\), filler multiplicity is \(\ge N/2 - 2 \ge 1\), and the only triple summing to \(0 \pmod{N^4}\) with target \(t = -4K - n + 1\) is \((A_i^1, B_i^1, t)\). Both reuse-allowed and distinct-index Match3 equal \(\mathrm{NonDisj}_n(X, Y)\) (verified across \(N \in \{16, 24, 32, 48, 64\}\)).
- **Counterexample sharpening line 26 (Test 3):** Line 26 states the bounds "do not imply a near-linear bound when the first-layer score dimension grows and the spread is unrestricted." In fact, the failure occurs **already at fixed \(d = 2\)** on Section 1's exact hard distribution:
  - Index all \(4n+2\) candidate symbols as \(1, \dots, 4n+2\) and set \(u(y) = \mathrm{idx}(y)^2\). Because consecutive square gaps \(2j-1 < 2j+1\) are strictly increasing, no two distinct symbols are equidistant from any \(u(y_{\text{want}})\).
  - Use keys \(k(y) = (u(y), u(y)^2) \in \mathbb{Z}^2\) (height \(O(N^4)\)), values \(v(y) = \mathrm{idx}(y)\), queries \(q(s) = (2\alpha u_{\text{want}}, -\alpha)\) with \(\alpha = 30\), and two cuts \(\mathrm{idx}_{\text{want}} \pm 1/2\) for each Alice-1 symbol querying \(y_{\text{want}} = (-t - s) \bmod N^4\).
  - With \(r = 1\) read in layer 1 (\(d=2\), spread \(B = \Theta(N^4)\)) and 1 uniform averaging read in layer 2 (\(C = O(\ell^2)\)), the network computes \(\mathrm{NonDisj}_n(X, Y)\) with 100% accuracy (Test 3: 40/40 at \(N=32, 64, 128\)). Hence bounded \(B\) in Case 1 and \(d=1\) in Case 2 are both sharp requirements.

---

## 2. Actual Protocol Costs (Explicit Accounting)

Let \(\ell = \log(2N)\). Assuming the negation of (1) or (2), all communication budgets, statistic counts \(t\), list sizes \(Q\), and layer parameters \(h_j\) are \(O(N)\) (so \(h_j \le N\) and \(z \le N^{O_a(1)}\) hold automatically at every prefix layer).

| Primitive / Stage | Statistics / Items | Bit Cost | Notes |
| --- | --- | --- | --- |
| Single real comparison (`repeated.md` L97) | \(\le 2^{n+1}\) ranked values | \(O(\ell^2)\) (or \(O(\ell)\) w/ FRPU) | Error \(N^{-20}\) via \(O(\ell)\) prefix rounds \(\times O(\ell)\)-bit equality tests |
| Amplified HKLM Thm 1.5 (line 32) | \(t\) stats, \(Q \le N^{O(1)}\) forms | \(O(t\ell^6)\) (or \(O(t\ell^5)\) w/ FRPU) | \(O(t\ell^3)\) queries/run \(\times O(\ell)\) majority runs \(\times O(\ell^2)\)/query; error \(\le N^{-10}\) |
| Active-column basis protocol (line 34) | active rank \(\le t\) | \(O(t\ell + t\ell^6) = O(t\ell^6)\) | Each side sends \(\le t\) basis indices; point location on \(\le 2t\) span coords |
| **Case 1 (Vector, per read)** | \(G\) deg \(\operatorname{poly}_{a,d}(h,1+B,\ell)\); rank \(\operatorname{poly}_{a,d}(h,1+B,\ell)\) | \(\operatorname{poly}_{a,d}(h,1+B,\ell)\) | Extrema + max-vol basis \(O(d\ell)\) + \(G\) point-loc + flagged basis protocol |
| **Case 2 (Scalar, per read)** | Preliminary \(O_a(\ell)\) intervals \(\times O(U)\) stats; \(U = h^2\ell^{O_a(1)}\) | \(h^2\ell^{O_a(1)}\) | Dominated by preliminary `rational_depth.md` approximation & infrequent cuts |
| — Infrequent cuts (per subinterval \(I\)) | \(\le (d+1) M_{\text{nonhor}} = h^2\ell^{O_a(1)}\) flagged pairs | \(h^2\ell^{O_a(1)}\) | Includes up to \(d = O_a(\ell)\) infrequent horizontal cuts (Test 7b) |
| — Frequent cuts (\(\le d\) per \(I\)) | Top-\(h\) indices \(O(h\ell)\) + \(O_a(h\ell^2)\) stats + \(<z\) direct cmps | \(O_a(h\ell^{10})\) | Strictly cheaper than the \(h^2\ell^{O_a(1)}\) preliminary cost |

- **Layer-1 \(h_1\) check:** In Case 2, `rational_depth.md` Section 1 produces polynomials of degree \(d = O_a(\ell)\) and log-height \(O_a(\ell^4)\), so there are \(2^{O_a(\ell^6)}\) irreducible factors. Taking \(h_1 = \Theta_a(\ell^7)\) beats the union bound at layer 1 (\(s_0 = 0\)), giving layer-1 communication \(r h_1^2 \ell^{O_a(1)} = r \ell^{O_a(1)}\).
- **Recurrence check (line 114):**
  - Case 1: \(s' \le s + r\operatorname{poly}_{a,d}(h, 1+B, \ell) \le r\operatorname{poly}_{a,d}(s+1, 1+B, \ell)\). At \(D=2\), \(s_0 = 0 \implies C + r[(1+B)\ell]^{O_{a,d}(1)} \ge \Omega(N)\).
  - Case 2: \(s' \le s + r h^2\ell^{O_a(1)} \le r(s+1)^2 \ell^{O_a(1)}\). Solving \(e_1 = 1\), \(e_{j+1} = 2e_j + 1\) gives \(e_j = 2^j - 1\), hence prefix cost \(r^{2^{D-1}-1}\ell^{O_{a,D}(1)}\) and equation (2).
- **Total error:** For every fixed \((X, Y)\), averaging over network tape \(\omega\) and public counts \(m\) gives error \(\le 1/3 + (D-1)N^{-3} + 1/100 + 1/100 < 2/5\) (success \(> 3/5\)), and costs are hard-capped on all transcripts. Razborov's randomized disjointness bound gives \(\Omega(n) = \Omega(N)\).

---

## 3. Public/Statistics Choices, Point Location, Ties & Conditioning

1. **Section 2 omissions (Tests 2a–2c):**
   - *Fix for \(w_i\):* Exchange each side's index of maximum active \(w_i\) (cost \(O(\ell)\) bits per read, including public symbols on one side) and divide by \(w_{\max}\), or divide by \(w_{\text{target}}\) (0 bits, enlarging ratio range to \([N^{-a}, N^a]\)).
   - *Fix for filler:* Explicitly include public symbols (target and filler) in Alice's active set for the max-volume basis (line 40) and in Section 3's extrema and top-\(h\) levels (lines 55, 66). Note that the factor \(d\) in \(|q\cdot(k_i-k_*)|\le dB\) is sharp: the standard basis plus \((1,\dots,1)\) achieves \(dB\) tightly (Test 2c).
2. **Additivity & rank-list validity under adaptive communication (line 32):**
   In every point-location call (vector \(G\), active-column basis span \(B_A \cup B_B\), scalar preliminary moments, frequent-cut top-\(h\) levels + tail moments), all anchors, bases, and top-\(h\) levels are **publicly fixed before the call begins**. Given the public transcript, Alice's statistic vector \(a(X)\) depends solely on \(X\) (assigning default \(0\) to strings inconsistent with earlier messages), so \(\langle u, a(X)\rangle\) takes \(\le 2^n\) known real values regardless of entry magnitude (verified at scale \(e^{300}\) in Test 7a).
3. **Exact ternary signs (ties) in HKLM Theorem 1.5 (line 32):**
   Our randomized greater-than returns exact ternary outcomes \(\{<, =, >\}\). Even if HKLM Theorem 1.5 is invoked as a strict binary halfspace oracle on general-position points, because the private input universe is finite (\(\le 2^{2n}\)), both parties can publicly choose \(\eta > 0\) smaller than half the minimum nonzero \(|\langle h_i, x\rangle|\) over all \(i \in [Q]\) and \(x \in \mathcal{X}\) and query the \(2Q\) shifted hyperplanes \(H^\pm = \{(h_i, \pm\eta)\}\) in \(\mathbb{R}^{t+1}\) (verified with exact ties in Test 7a).
4. **Why public counts do not leak description bits (Section 4, lines 108–112):**
   Although the unknown statistics vector \(v(X, Y, m) \in \mathbb{R}^t\) depends on all \(2n+1\) public counts \(m\), the **linear forms** depend only on \((T, \omega)\) and communicated indices—never on \(m\). By the hyperplane arrangement bound, \(Q\) fixed forms in \(\mathbb{R}^t\) realize at most \((2Q+1)^t\) ternary sign patterns as \(v\) ranges over all of \(\mathbb{R}^t\). Thus the reachable table family \(\mathcal{T}_j\) has size \(\le 2^{s_j}\) **independent of \((X, Y, m)\)**, so the union bound at layer \(j+1\) applies to the unconditioned count law.

---

## 4. Quantifiers & Inactive Rows

- **Why the hypothetical-receiver value-cut gap (line 7) is unavoidable (Test 4a):** Because the public demand list must include inactive candidate receivers (otherwise revealing which receivers are active leaks private bits), an inactive receiver's cut \(\theta_{\text{inact}}\) can become frequent. If \(0 < |v_i - \theta_{\text{inact}}| = 10^{-80}\) on the top \(h\) active senders, then \(v_i \ne \theta_{\text{inact}}\) keeps all \(h\) levels, yet \(|S(t)| \le \tau\) at **all** queries with probability \(1\) (Test 4a: 128/128 count vectors), breaking the Claim.
- **Dirichlet obstruction on irrational \(v_i\) (Test 4b):** Requiring nonzero \(|v_i - \theta| \ge N^{-a_2}\) for **every** rational \(\theta\) of height \(\le N^{a_1}\) is **unsatisfiable by any irrational \(v_i\)** if \(a_2 \le a_1\) (by Dirichlet's approximation theorem, \(\exists p/q\) with \(q \le N^{a_1}\) and \(|v_i - p/q| < 1/(q N^{a_1}) \le N^{-a_1}\); verified for \(\pi, \sqrt{2}, \phi\) in Test 4b). Thus line 7's clause allowing **separate fixed constants** for height (\(a_1\)), magnitude (\(a_v, a_w\)), and gap (\(a_2\)) is essential: rational values of height \(N^{a_0}\) work with \(a_2 = a_0 + a_1\), and badly approximable irrationals require \(a_2 \ge 2a_1\).
- **Invalid inactive states (lines 44, 110):** Discarding locally invalid numerical lists (violating height bounds) and assigning fixed defaults is public and sound; any candidate table violating the model hypotheses on **active** entries cannot be the actual table and is skipped in the union bound. Note also that deduplicating identical rational pairs \((q, \theta)\) before forming the Section 2 matrix ensures each 0-dimensional point leaf contributes rank \(\le 1\).

---

## 5. High-Logit Perturbation Arguments (Section 3, eqs (3)–(4) & Claim)

Every step of the anchor-change proof (lines 59–104) verifies cleanly:

- **Necessity of moving anchor from \(x_1\) to \(x_h\) (Test 5a):** With a cancelling pair \((+1, -1)\) at \(x_1\) and \(x_1 - x_2 = 1000\), \(A_1 = 0\) with probability \(1/2\), making naive \(|\widetilde{S}(t)| \le 2 e^{-1000} \ll \tau\) at all nodes with probability \(1/2\) (Test 5a: 4/8 counts).
- **Exact Rolle identity & high-logit stability (Test 5b):** Direct differentiation confirms
  \[
  F_{j+1}(t) - E_{j+1}(t) = e^{(x_j - x_{j+1})t}\,(F_j - E_j)'(t) \qquad (1 \le j < h),
  \]
  verified to \(2\times 10^{-1197}\) in 1200-digit arithmetic. Crucially, because \(x_j \ge x_h\) for all \(1 \le j \le h\), \(\lambda_j = x_j - x_h \ge 0\) and \(t \in [1, 2]\) imply \(e^{-\lambda_j t} \le 1\). Even at \(\lambda_1 = 1000\) (\(e^{\lambda_1 t} \sim 10^{868}\)), \(\sup_{t\in[1,2]} |E_j^{(l)}(t)|\) remains \(\tau\exp(O_a(z\ell)) = 3.57\times 10^{-109}\) with zero exponential blowup.
- **No parameter circularity:** Since \(h \le N\), \(z = \lceil C_a h\ell \rceil \le N^2\) for large \(N\), so the constant \(K_a\) in \(\exp(K_a z\ell)\) (from node spacing \(N^{-3a_1}\), \(|\lambda_p| \le 2N^{2a_1}\), and \(z^z \le N^{2z}\)) is independent of \(C_a, C'_a\). Choosing \(C_a\) first to make \(N^{O_a(h)} 2^{-z+j-1}\) less than a quarter of the minimum count coefficient \(N^{-O_a(h)}\), and then \(C'_a > K_a + 1\), closes the triangular recovery cleanly (Test 5d). Even the identically zero case \(S \equiv 0\) (when \(L \ge h\)) is automatically covered by \((h+1)2^{-(h-1)}\).
- **Minor expositional notes:** (i) Line 93 reuses \(l\) for derivative order after line 82 used \(l \ge j\) as summation index, and line 97 writes \(u = x_j - x_p\) with \(p \ge j\) (should be \(l \ge j\) or \(m \ge j\)); (ii) Line 99 applies the triangle inequality \(|F_j(3/2)| \le |F_j(3/2) - E_j(3/2)| + |E_j(3/2)|\), absorbing \(|E_j(3/2)| \le \tau\exp(O_a(z\ell))\) into the second term; (iii) If a zero of \(F_j - E_j\) lands on \(3/2\), the bound holds immediately via \(|F_j(3/2)| = |E_j(3/2)|\).
- **Claim sharpness (Test 5c):** Placing \(h\) cancelling pairs at levels \(x_1 > \dots > x_h\) with \(x_{h+1} = x_h - 1000\) yields \(|S(t)| \le \tau\) at all nodes with exact probability \(2^{-h}\), matching \((h+1)2^{-(h-1)}\) up to \(2(h+1)\).

---

## 6. Run Sharpness & Interactive Few-Shared-Cuts Sharpening

- **Run sharpness (Tests 6a–6b):**
  1. *Deterministic lower bound (Test 6a):* Taking \(x_j = \Delta j\) with \(\Delta = 10(k-1)\) and parabolic weights \(c_j = \exp(-\Delta(\frac{j^2}{2(k-1)} + j))\) gives alternating signs at \(t_j = 1 + \frac{j}{k-1}\) for **every** \(m \in \{1, 2\}^k\) (256/256 at \(k=8\)), achieving \(k = \Theta(\sqrt{a\ell})\) runs deterministically under \(c_{\max}/c_{\min} \le N^{2a}\). By Cauchy–Schwarz on \((x_{j+1}-x_j)(t_{j+1}-t_j) \ge 2\ln 3\), this \(\Theta(\sqrt{a\ell})\) bound is tight for dominant-term sign changes.
  2. *High-probability lower bound (Test 6b):* Replicating \(M = \Theta(N/k)\) identical ordinary symbols at each of \(k+1\) levels \(x_j = -2j\) with shifted Chebyshev \(T_k\) coefficients on \(u = e^{-2t} \in [e^{-4}, e^{-2}]\) concentrates \(A_j\) tightly around \(\frac{3}{2}M\alpha_j\), producing \(k = \Theta(\ell)\) exact sign changes with probability \(1 - o(1)\) (Test 6b: 200/200 trials at \(k=3, 4, 5\)), matching `oscillation.md`'s \(O_a(\ell)\) expected run bound at \(h = O(1)\).
- **Interactive sharpening for few shared cuts (Test 7c):**
  In the \(K\)-shared-cut setting of `oscillation.md` (with rational heights \(\le N^{a_1}\) and the hypothetical-receiver value-cut gap), one can **omit the \(h^2\) preliminary `rational_depth.md` approximation completely** and run Section 3's change-of-anchor protocol directly on each of the \(K\) shared cuts per read (at cost \(O_a(h\ell^{O(1)})\) bits per cut, **linear** in \(h\)). The description and communication recurrence becomes \(s' \le rK(s + \ell^{c'})\ell^{O_a(1)}\), yielding
  \[
  C + (rK)^{D-1}\ell^{O_{a,D}(1)} \ge \Omega(N),
  \]
  sharpening the exponent of \(r\) from \(2^{D-1}-1\) to \(D-1\) for all \(D \ge 3\) (and matching the near-linear \(D=2\) bound when \(K = \mathrm{poly}(\ell)\)).
