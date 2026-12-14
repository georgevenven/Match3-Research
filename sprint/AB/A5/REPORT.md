# Independent Referee Report: `sprint/DeepUpper/precision.md`

**Target:** [precision.md](../../DeepUpper/precision.md)  
**Checked against Lean interfaces:** [FullHead.lean](../../../work/FullHead.lean), [Grid.lean](../../../work/Grid.lean), [PosFree.lean](../../../work/PosFree.lean), [TraceWords.lean](../../../work/TraceWords.lean), [WindowModel.lean](../../../work/WindowModel.lean), [GridMatrix.lean](../../../work/GridMatrix.lean)  
**Test harness & logs:** [verify_precision.py](verify_precision.py), [test_output.txt](test_output.txt)

---

## 1. Verdict

**SOUND (accept as a valid numerical-model separation, with minor tightening/clarity improvements).**

Every step of the CRT separation (Section 1), single-integer remainder control and probabilistic existence argument (Section 2), three-floor numerical perturbation bound (Section 3), `PosFree.fixed` / `TraceWords.Fits` compliance, and universal two-layer extension survives adversarial checking and certified exact-tick verification. No fatal gap was found.

We also identify:
- Three minor omitted edge-case justifications (all true and easily filled in),
- One loose bound in the theorem statement ($O(M^2 + N^2)$ vs. $O(M^2 + N)$ actually proved),
- Exact defensible vs. non-defensible conclusions regarding "log precision", and
- **Two sound sharper variants**: (A) **single-head** (`|H| = 1`, width 5, rank 2, $|S| = O(M^2 + N)$) universality for 1 and 2 layers, and (B) a **CRT-free Layer 2** identity block that needs no enlargement of $L$ and extends cleanly to arbitrary depth $D \ge 2$ and to `PosFree.outputGrid`.

---

## 2. Detailed Adversarial Audit

### 2.1 Section 1 — CRT Separation of Marked Histograms

1. **Active set & singletons:** With $g(y)=f(y,Ne_y)$ and $b(c)=\mathbf 1[\forall y \in \operatorname{supp}(c),\, g(y)=1]$, every singleton $c=Ne_t$ satisfies $b(Ne_t)=g(t)=f(t,Ne_t)$, so no singleton is active; every active $\lambda=(t,c)$ has $|\operatorname{supp}(c)|\ge 2$.
2. **Non-proportionality of $D_\lambda(A)=\sum_y c_y B_y^t A_y$ over $\mathbb Q$:**
   - Proportional forms share support; singletons force $t=t'$ and $c=c'$.
   - For $|\operatorname{supp}(c)|\ge 2$ and distinct $y,z\in\operatorname{supp}(c)$, proportionality gives $(B_y/B_z)^{t-t'}=c'_y c_z / (c_y c'_z)$.
   - Since $|t-t'|\le M-1$ and $|\ln(B_y/B_z)|\le (M-1)/K$, we have $|\ln(\text{LHS})| \le (M-1)^2/K < M^2/K = 1/(16N^2) \le 1/144$. Because $e^u \le 1 + \frac{u}{1-u} \le 1 + \frac{1}{15N^2} < 1+N^{-2}$ and $e^{-u}\ge 1-u > 1-N^{-2}$, $\text{LHS} \in (1-N^{-2}, 1+N^{-2})$.
   - On the RHS, $c_y, c'_z \le N-1$, so $c_y c'_z \le (N-1)^2 < N^2$; thus any RHS $\ne 1$ differs from $1$ by $\ge 1/(N-1)^2 > N^{-2}$. Equality forces $t=t'$ (since $B_y\ne B_z$), and $\sum c_y = \sum c'_y = N$ forces $c=c'$. **Airtight.**
3. **Prime avoidance & hyperplane covering:**
   - Avoiding all nonzero coefficients and all nonzero $2\times 2$ minors of the finite family $\mathcal H$ guarantees that for every active $\lambda$, $v_\lambda \bmod p_\lambda \ne 0$, every $v_\mu \bmod p_\lambda$ ($\mu \ne \lambda$) is linearly independent of $v_\lambda \bmod p_\lambda$, and (because $|\operatorname{supp}(c)|\ge 2$) every coordinate basis vector $e_y$ is linearly independent of $v_\lambda \bmod p_\lambda$.
   - Crucially, avoiding all $M$ coordinate hyperplanes handles singleton $\mu = (t', Ne_z)$ (where $D_\mu = N B_z^{t'} A_z$), ensuring $p_\lambda \nmid D_\mu(A)$ for *every* $\mu \ne \lambda$ including singletons.
   - The union of at most $(|\mathcal H|-1) + M < p_\lambda$ subspaces of codimension $1$ inside the $(M-1)$-dimensional hyperplane $H_\lambda \subset \mathbb F_{p_\lambda}^M$ covers at most $(|\mathcal H|-1+M)p_\lambda^{M-2} < p_\lambda^{M-1} = |H_\lambda|$ points (including at $M=2$, where $H_\lambda$ is a line and each proper subspace is $\{0\}$).
   - Independent coordinatewise CRT lift into $[2P, 3P)$ works including when the active set is empty ($P=1, A_y=2$). **Airtight.**

### 2.2 Section 2 — Single Integer $V$ and Probabilistic Existence of $j_\lambda$

1. **Weight and probability bounds:** From $2P \le A_y < 3P$ and $1 \le (B_y/K)^t \le e^{1/(16N^2)} \le e^{1/144} < 1.007$, we get $1/2 \le w_{ty} < 0.756 < 4/5$, hence $\frac{5}{8N} \le \pi_{\lambda y} \le \frac{8}{5N}$, comfortably inside $(\frac{1}{2N}, \frac{2}{N})$.
2. **Higher prime powers $p_\lambda^e \mid D_\lambda(A)$ ($e \ge 2$):** Because $p_\lambda \nmid D_\mu(A)$ for all $\mu \ne \lambda$, $v_{p_\lambda}(L_0) = \max_\mu v_{p_\lambda}(D_\mu) = v_{p_\lambda}(D_\lambda) = e$. Hence:
   - For $\mu \ne \lambda$: $v_{p_\lambda}(L_0 / (p_\lambda D_\mu)) = e - 1 - 0 \ge 0$, so $p_\lambda D_\mu \mid L_0$ and the $\lambda$-summand times $\pi_{\mu y}$ is an integer.
   - For $\lambda$: $v_{p_\lambda}(L_0 / D_\lambda) = e - e = 0$, so $p_\lambda \nmid (L_0 / D_\lambda)$. Combined with $p_\lambda \nmid A_y B_y^t$ ($c_y > 0$), the step $(L_0/D_\lambda) A_y B_y^t \bmod p_\lambda$ is nonzero, so $\{V\pi_{\lambda y}\}$ traverses an exact translated $p_\lambda$-point grid of spacing $1/p_\lambda$.
   - Empirically stress-tested in Test [4] with a literal $[2P, 3P)$ CRT lift forcing $p_0^2 \mid D_\lambda(A)$. **Airtight.**
3. **Expectation & bad-event bounds (no independence needed):**
   - For a translated grid $\{\theta + r/p_\lambda : 0 \le r < p_\lambda\}$ with $\theta \in [0, 1/p_\lambda)$, the mean is $\theta + \frac{p_\lambda-1}{2p_\lambda} \ge \frac{p_\lambda-1}{2p_\lambda}$. Linearity of expectation gives $\mathbb E[d_\lambda] \ge N \frac{p_\lambda-1}{2p_\lambda}$ regardless of correlations across $y$ or multiplicities $c_y > 1$.
   - On the circle $\mathbb R / \mathbb Z$, the complement of $[\epsilon, 1-\epsilon]$ is a single arc of length $2\epsilon$, containing at most $\lfloor 2\epsilon p_\lambda \rfloor + 1 \le 2\epsilon p_\lambda + 1$ grid points. Union bound over $|\operatorname{supp}(c)| \le N$ gives $\Pr[\text{bad}] \le N(2\epsilon + 1/p_\lambda) < N(2\epsilon + 2/p_\lambda) < 3/128 < 1/32$.
   - Since $d_\lambda \in \{0, \ldots, N-1\}$ is an integer, if $d_\lambda \le 1$ on every good $j_\lambda$, then $\mathbb E[d_\lambda] \le 1 + N \cdot \Pr[\text{bad}] < 1 + N/32$. For $N \ge 3$ and $p_\lambda > 256N \ge 768$, $N(\frac{p_\lambda-1}{2p_\lambda} - \frac{1}{32}) > 3 \cdot \frac{719}{1536} = \frac{719}{512} > 1$, forcing a good $j_\lambda$ with $d_\lambda \ge 2$ (and automatically $j_\lambda \ge 1$ since $j_\lambda = 0$ gives $d_\lambda = 1$). **Airtight.**
4. **Sharpness of $N \ge 3$:** At $N = 2$, $d_\lambda = \{V\pi_{\lambda y_1}\} + \{V\pi_{\lambda y_2}\} \in (0, 2)$ is an integer whenever fractional parts are nonzero, forcing $d_\lambda \equiv 1$ for every good $j_\lambda$ (verified exhaustively over $\mathbb F_{521}$ in Test [7]). Note, however, that the *theorem statement itself* trivially extends to $N=2$ (even for `PosFree.outputGrid`) without CRT because there are only $M^2$ ordered pairs $(t,y)$ total, which fit directly inside an $O(M^2)$ alphabet.

### 2.3 Section 3 — Internal Floors, `PosFree.fixed`, `TraceWords.Fits`, and Two Layers

1. **Logit, exponential, and normalization error bounds:**
   - Exact coordinates: $q = (1, t/M)$ with $t/M \in [0, 1)$; $k_1 = \log(A_y/(4P)) \in [-\ln 2, \ln(3/4)] \subset [-0.70, -0.28]$; $k_2 = M\log(B_y/K) \in [0, 1/(16N^2)) \subset [0, 1/144)$.
   - Flooring to $1/T$ ($T = \sqrt S = 2^{96L}$) yields $0 \le s(t,y) - \tilde s(t,y) < 3/T < 4/T$, so for $T \ge 10$, $\tilde s(t,y) \in [-\ln 2 - 3/T, \ln(4/5)] \subset [-1, 0]$. Every $\tilde s(t,y) \in (1/S)\mathbb Z$.
   - Since $\exp$ is $1$-Lipschitz on $[-1, 0]$ and $|q(R, u) - u| \le 1/S$, $|\widehat w_{ty} - w_{ty}| \le 4/T + 1/S \le 5/T$.
   - For $T \ge 50$, $\widehat Z_\lambda \ge N/2 - 5N/50 = 2N/5$. Fraction subtraction yields $|\widehat w_{ty}/\widehat Z_\lambda - w_{ty}/Z_\lambda| \le \frac{5/T}{2N/5} + \frac{2}{N}\cdot\frac{5N/T}{2N/5} = \frac{37.5}{NT} < \frac{40}{NT}$, so $|\widehat\pi_{\lambda y} - \pi_{\lambda y}| \le \frac{40}{NT} + \frac{1}{S}$.
   - With strict inequality $V(\frac{40}{NT} + \frac{1}{S}) < \epsilon$ and $\{V\pi_{\lambda y}\} \in [\epsilon, 1-\epsilon]$, we have $\lfloor V\pi_{\lambda y} \rfloor < V\widehat\pi_{\lambda y} < \lfloor V\pi_{\lambda y} \rfloor + 1$, giving exact equality $\lfloor S \widehat\pi_{\lambda y} (V/S) \rfloor = \lfloor V\pi_{\lambda y} \rfloor$. **Airtight.**
2. **Actual Lean interface compliance (`PosFree.fixed` & `TraceWords.Fits`):**
   - `PosFree.fixed (2^L)` calls `FullHead.head`, which performs exactly the three `Grid.q` floors with $S = (2^L)^{192} = 2^{192L}$.
   - `PosFree.Block (Fin 5) (Fin 2)` with `Q 0 0 = select 0 1`, `K 0 0 = select 2 1`, `Q 0 1 = select 1 1`, `K 0 1 = select 3 1`, `V 0 0 = select 0 (V/S)`, `Q 1 = K 1 = 0`, `V 1 1 = select 4 1` realizes Head 0 (score rank 2, slot 0) and Head 1 (score rank 0, slot 1) in disjoint output slots, so `raw` equals the coordinatewise union of `coord` with no new values and all magnitudes $\le 1$.
   - `TraceWords.Fits` checks `embed`, `MatrixOK` (entries and projections of `Q, K, V`), `logits`, `head`, `sum` (`raw`), and post-`act` rows; it explicitly excludes internal `exp` / normalized weights / per-sender product terms of `FullHead.head` and the internal computation of `A.act` ([TraceWords.lean:5-8](../../../work/TraceWords.lean#L5-L8)).
3. **Two-layer extension:** Applying the 1-layer theorem to alphabet $\{0,1\}$ ($M'=2 \ge 2$) with target $f_2(t,c)=t$ and taking a common $L \ge \max(L_1, L_2)$ is valid: `A1.act` outputs `embed_2(y_i) ∈ ([-1,1] ∩ (1/S)ℤ)^5`, and Layer 2 adds only $O(N)$ distinct values to the stored alphabet.

---

## 3. Minor Concerns & Tightness Notes (Non-Fatal)

1. **Alphabet bound is actually $O(M^2 + N)$, not just $O(M^2 + N^2)$:** Counting directly from Section 3 gives:
   - Embeddings: $\le 3M + 2$ distinct values; matrices/projections: adds only $V/S$ ($+1$);
   - Logits: $\le M^2$; Head 0 outputs: $\le N-1$; Head 1 outputs: $\le N+1$; `raw` & final outputs: $0$ new values.
   - Total: $|S| \le M^2 + 3M + 2N + 3 = O(M^2 + N)$ for 1 layer, and $\le M^2 + 3M + 3N + 15 = O(M^2 + N)$ for 2 layers. For $M \ll N$ this is strictly tighter than $O(M^2 + N^2)$.
2. **Three small checks omitted in prose (all true):**
   - *Nonnegativity of $(V - d_\lambda)/S$ (for $|\cdot| \le 1$):* if no pair is active, $V = d_\lambda = 1 \implies V - d_\lambda = 0$; if some pair $\lambda$ is active, $j_\lambda \ge 1$ so $V \ge 1 + L_0/p_\lambda \ge 1 + D_\lambda/p_\lambda \ge 1 + 2N > d_\lambda$.
   - *Uniform $\epsilon$-margin on inactive pairs $\mu$:* $\{V\pi_{\mu y}\} = \pi_{\mu y} \in (1/(2N), 2/N)$, and for $N \ge 3$ both $1/(2N) > 1/(128N) = \epsilon$ and $1 - 2/N \ge 1/3 > \epsilon$.
   - *Empty active set ($V=1$) still satisfies $T \ge 50$ and $S \ge N$:* the single condition $V(40/(NT) + 1/S) < 1/(128N)$ already forces $T > 5120 > 50$, $S > 128N > N$, and $V < S$.
3. **Quantifier phrasing on $L$:** "The construction works for every sufficiently large $L$ depending on the finite problem" means that for every $L \ge L_{\min}(N,M,f)$, a valid model at scale $R = 2^L$ exists (the weights $V/S$ and $1/T$-rounded embeddings depend on $L$, while $V$ and $L_{\min}$ do not).

---

## 4. What Conclusions Are Defensible Regarding "Log Precision"

### Defensible
1. **Model-formalization separation:** Under `PosFree.fixed`, `TraceWords.Fits` with free $R = 2^L$ does **not** capture logarithmic precision. Even with $|S| = O(M^2 + N)$ (so $\log_2 |S| = O(\log N)$ at $M = N^4$), width 5, 1–2 heads, score rank $\le 2$, and entries in $[-1, 1] \cap (1/S)\mathbb Z$, the class is universal for all equivariant Boolean maps on $[M]^N$ ($N \ge 3, M \ge 2$) at depth 1 or 2.
2. **Contrast with `PosFree.outputGrid`:** In [WindowModel.lean:65-74](../../../work/WindowModel.lean#L65-L74), `WindowModel.lower` proves a real 1-layer lower bound for `PosFree.outputGrid` using only `TraceWords.Fits` with free $L$. `precision.md` proves that the same interface cannot yield any lower bound for `PosFree.fixed` (at depth 1 or 2). This directly validates why [WindowModel.lean:76-86](../../../work/WindowModel.lean#L76-L86) and [GridMatrix.lean:29-42](../../../work/GridMatrix.lean#L29-L42) had to use `GridMatrix.safe` (charging the grid scale $R$ / bit-width of internal terms) for `PosFree.fixed`.
3. **Requirement for any two-layer `PosFree.fixed` lower bound:** The two-layer target must bind $L$ (e.g., $L = O(\log N)$ or charge $\log_2 S = 192L$, the actual dyadic bit-width of stored numbers, and/or the threshold precision of `A.act`).

### Not Defensible
1. **Not an $O(\log N)$-bit algorithm:** The true bit-precision $192L$ is enormous — on the full $M = N^4$ domain, $|\mathcal H| = M\binom{N+M-2}{M-1} = N^{\Theta(N)}$, so $P$, $L_0$, $V$, and $L = \Omega(\log_2 V)$ are **doubly exponential** in $N$. Even on our tiny 12-histogram restricted slice of $N=3, M=81$, $\log_2 |S| \approx 12.7$ bits while the required scale is $192L = 16{,}896$ bits (a **$1{,}330\times$ gap**).
2. **Unconstrained `A.act` precision:** `A.act` must distinguish $(V-1)/S$ from $(V-2)/S$, a $2^{-192L}$ gap; any bounded-precision MLP implementation of `A.act` also requires $\Omega(L)$ bits.
3. **Does not transfer to `PosFree.outputGrid`:** Constant $v_j = V/S$ collapses exact softmax mean to $V/S$ on every input (verified in Test [8]).

---

## 5. Sound Sharper Variants

### Variant A: Single-Head Universality (`|H| = 1`, width 5, score rank 2, $|S| = O(M^2 + N)$)
Head 1 (the uniform $g$-head) can be eliminated completely, reducing the block to **one single head**:
- Set the 5th embedding coordinate to $1 - g(t) \in \{0, 1\}$.
- Keep Head 0's `Q 0, K 0, V 0 0` identical to `precision.md`, and add `V 0 1 = select 4 (2N / S)`.
- Since $V \ge 1$ and $V(40/(NT) + 1/S) < 1/(128N)$, we have $2N/S < 1/64 < 1$ and $2N|\widehat\pi_{\lambda y} - \pi_{\lambda y}| < 1/64$.
- Combined with $\frac{5}{8N} \le \pi_{\lambda y} \le \frac{8}{5N}$, every present token with $g(y)=0$ satisfies
  $$2N\widehat\pi_{\lambda y} \in \left(\frac{5}{4} - \frac{1}{64},\, \frac{16}{5} + \frac{1}{64}\right) = (1.234\ldots,\, 3.215\ldots),$$
  so $\lfloor S \widehat\pi_{\lambda y}(2N/S)\rfloor = \lfloor 2N\widehat\pi_{\lambda y}\rfloor \in \{1, 2, 3\}$ with **no margin condition near integers**.
- Hence slot 1 returns $0 \iff b(c) = 1$, and otherwise lies in $\{1/S, 2/S, \ldots, 3N/S\} \subset [0, 1] \cap (1/S)\mathbb Z$ (at most $3N + 1$ distinct values).
- Total alphabet size is $\le M^2 + 3M + 4N + 4 = O(M^2 + N)$ for both 1 layer and 2 layers, with **zero increase in $L$**. Verified across Tests [1]–[6] and [9].

### Variant B: CRT-Free Layer-2 Identity Block (No $L$ Increase, Arbitrary Depth $D \ge 2$)
Rather than invoking CRT a second time on $\{0,1\}$ for Layer 2 (which can increase $L$, e.g. from $L=1$ to $L=2$ in Test [2]), use:
- `embed_2(b) = (b - 1/2, b, 1, -1/4, 0)` (all in $[-1, 1] \cap (1/S)\mathbb Z$ for every $L \ge 1$).
- Head 0 (rank 2, scores in $\{-1/2, 0\}$; or rank 1 with scores $\pm 1/4$): `score = (b_1 - 1/2)(b_2 - 1/2) - 1/4` ($0$ on match, $-1/2$ on mismatch), value $b_2$ in slot 0.
- Head 1 (uniform score $0$): value $b_2$ in slot 1, returning $c_1 \lfloor S/N \rfloor / S$.
- For $c_1 = 0$ output $0$; for $c_1 = N$ output $1$; for $1 \le c_1 \le N-1$, Head 0 output is strictly less than Head 1 output when $b_i = 0$ and strictly greater when $b_i = 1$ (with an $\Omega(1/N)$ gap).
- Requires no CRT, no enlargement of $L$ beyond $S \gg N^2$, works identically for `PosFree.fixed` and `PosFree.outputGrid` for all $N \ge 1$, and stacks identically to any depth $D \ge 2$. Verified in Tests [1], [2], [5], [6].

---

## 6. Adversarial & Exhaustive Test Summary

All 9 suites in [verify_precision.py](verify_precision.py) passed in 21.0s with certified exact `FullHead.head` integer-tick arithmetic and interval-certified `ln`/`exp` floors (full log: [test_output.txt](test_output.txt)):

| # | Test Case | Scope | Key Certified Measurements | Result |
|---|-----------|-------|----------------------------|--------|
| 1 | `N=3, M=2` all 4 non-singletons active | Exhaustive (all 8 seqs $\times$ 3 pos) | $V$ 260b, $L=3$, $|S|_{1L}=13$, $|S|_{2L\text{-CRT}}=18$, $|S|_{1H}=14$, $|S|_{1H,2L}=19$ | PASS |
| 2 | `N=3, M=2` zero active pairs ($P=1, V=1$) | Exhaustive (all 8 seqs $\times$ 3 pos) | $V=1$, $L_{1L}=1$, $L_{\text{CRT-2L}}=2$, $|S|_{1L}=10$, $|S|_{1H}=10$ | PASS |
| 3 | `N=3, M=2` receiver-sensitive non-monotone | Exhaustive (all 8 seqs $\times$ 3 pos) | $V$ 126b, $L=2$, $|S|_{1L}=13$, $|S|_{2L\text{-CRT}}=17$, $|S|_{1H,2L}=18$ | PASS |
| 4 | Adversarial $p_\lambda^2 \mid D_\lambda(A)$ lift | Exhaustive (`N=3, M=2`, literal $[2P,3P)$) | $p_0^2 \mid D_\lambda$, $p_0 \nmid L_0/D_\lambda$, $|S|_{1L}=13$, $|S|_{1H}=14$ | PASS |
| 5 | `N=4, M=2` parity $\oplus$ receiver | Exhaustive (all 16 seqs $\times$ 4 pos) | $V$ 283b, $L=4$, $|S|_{1L}=13$, $|S|_{2L\text{-CRT}}=18$, $|S|_{1H,2L}=20$ | PASS |
| 6 | `N=3, M=3` full 3-symbol alphabet | Exhaustive (all 27 seqs $\times$ 3 pos) | 18 marked hist., $V$ 668b, $L=8$, $|S|_{1L}=19 \le 27$, $|S|_{1H}=22$ | PASS |
| 7 | Adversarial `N=2, M=2` impossibility | Full sweep over $\mathbb F_{521}$ | All $j \in \mathbb F_{521}$ give $d_\lambda \equiv 1$ (no $d_\lambda \ge 2$ exists) | PASS |
| 8 | `outputGrid` separation & undersized $L$ | Exhaustive (`N=3, M=2`) | `outputGrid`: Head 0 constant ($1$ val, fails 3/24); $L=2<3$: fails 9/24 | PASS |
| 9 | **Concrete quartic $M = N^4$ (`N=3, M=81`)** | 12-hist. adversarial family ($t \le 80$, $B_{80}/B_{79}$) + all $81^2$ logits | $K=944{,}784$, $V$ 8,394b, $L=88$ ($192L=16{,}896$b), 28/28 exact in 1L/2L/1H; full 81-token $|S|\le 6{,}650$ ($\log_2|S|=12.70$b, **$1{,}330\times$** precision ratio) | PASS |
