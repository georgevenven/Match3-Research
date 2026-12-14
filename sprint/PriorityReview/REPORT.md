# Referee Report: `sprint/paired_cells.md` — Section `(8)–(11)` and Preliminary Lemmas

All claims, constants, strengthenings, and counterexamples below are independently audited and verified in [`verify_priority_review.py`](verify_priority_review.py) (output log in [`tests.txt`](tests.txt)).

---

## 1. Executive Verdict

- **Mathematical soundness of [`sprint/paired_cells.md`](../paired_cells.md) (preliminary lemmas + NEW `Errors and negative overrides` `(8)–(11)`): SOUND.** Every theorem, constant, finite-word compression step, and exponent recurrence holds as stated asymptotically ("for all large $N$").
- **Three genuine strengthenings** follow directly from the same machinery without extra assumptions (§3):
  1. **Uniform constant in `(8)` up to growing $j(n) = O(\log\log n)$** (super-polylogarithmic $b$ up to $(1-\delta)\log_2\log_2 n$).
  2. **Inverse-polynomial error $\epsilon = N^{-\delta}$ extension of `(8)`** without packing (dropping the $N^{-9}$ requirement).
  3. **Sharpening `(9)–(10)` from $x=(b+\lceil\log_2(10N)\rceil)/\lambda$ to $x_0 = b/\lambda$** ($b \ge 1$).
- **Exact barriers & counterexamples (§4–§5):**
  1. `(10)` + packing **cannot** reach unbounded alternations: an explicit zero-error coupling satisfies all hypotheses of `(10)` and `(283)` at $x=2$ once $j = \lceil \log_2\log_2 n \rceil$.
  2. **Arbitrary weighted thresholds** (and **true 2-layer bidirectional `PosFree.outputGrid` (`RealHead`)**, with zero positions and output-only rounding!) solve `paired_cells.md`'s **exact tagged instance** with **zero error across all $2n-1$ targets jointly** at $b = 6\log_2 n + O(1)$ (paired cells, $0$-bit query cells) and $Hm(p+\log 2N) = O(\log^2 N)$ (`PosFree.outputGrid`, verified end-to-end on 42 shuffled-row runs).
  3. Hence `(1)–(2)` and `(8)–(11)` prove genuine lower bounds for **restricted Layer-2 readouts** (OR, bounded-$\ell_1$ expectation sums, $\le O(\log\log n)$-alternation single-sign priority tiers) over an output-rounded Layer 1—**not** for true 2-layer bidirectional `PosFree` (neither `outputGrid` nor `fixed`) on this tagged family.

---

## 2. Line-by-Line Audit of Assumptions, Constants, Reductions, and Tests

| Component in [`paired_cells.md`](../paired_cells.md) | Verdict | Key Audit Findings (`verify_priority_review.py`) |
|---|---|---|
| Quartic embedding `(3)` (L21–28) | **Sound** | Exhaustively confirmed `(-4,1,3)` is the unique zero-sum tag triple (with reuse) from `{-4,1,7,3,10,13}`; no offset cancellation or wraparound mod $N^4$ for $N \ge 9$ (`Test 1a`, 540 exact strict/reuse checks). |
| Correlation inequality `(4)` (L42–55) | **Sound** | $E[fg] = 1 - xy/(1-\lambda)^2$, Jensen $\ln\|f\|_q \ge (1-\alpha)D(\lambda+x\|\lambda)$, piecewise KL bound $\ge |xy|/(4\lambda)$, $(1-\lambda)^{-2} \le 2$, $n^{2(1-\alpha)} \le e^{1/5}$, and Fubini $L^q$-tensorization with private bits all verified (`Test 1b`, max ratio $0.0964 \le 1$). |
| Finite-word Layer-1 compression (L113–143, L226) | **Sound** | $3U^6 e^{-s\xi} \ll 1$ and $R^{1-\alpha}(2\xi/\lambda)^\alpha < N^{-20}$ hold uniformly for $p \le 10^5$ (`Test 1d`, worst margin $-492.7$ bits). Scale-invariant exact ternary signs survive $10^{-30}$ near-ties and exact ties. Note: the $O(N^{-18})$ simulation error holds on **average** under $P_{11}, P_{01}, P_{10}, P_{00}$; `(8)–(9)` indeed only use average error on $P_+, P_-$ (L219's "per input" is stronger than needed). |
| Middle-query conditioning $d_t \ge n/2$ (L237) | **Sound** | Exact mass $P[d_{i+j} \ge n/2] > 3/4$ for **every** $n \ge 1$ (`Test 1c`, min $0.750001$), so conditioning costs strictly $< 4/3$ (and preserves conditional success $\ge 5/9$ even from average $2/3$). |
| Forward transfer `(10)` & `(9)` (L239–254) | **Sound** | Auxiliary query prefix `(6)` holds up to $s = N > n$ by sampling with replacement. $4|y|\le 1+4y^2$ yields $a_{11} \le \frac{10}{3}v + \frac{16}{3}E[u_{it}^2 v_{jt}^2]$. For $x\sqrt{v+x/n} < 1/2$, $g = \lceil x/\sqrt{v+x/n}\rceil \in [1, n]$ with ceiling factor $\le 1.5$ (`Test 3a`, 53 checks; nontrivial regime begins at $n \gtrsim 10^{11}$ for $\lambda=(80\ln 2n)^{-1}$). $O(N^{-18})$ simulation error is absorbed by $x/n$ even at $\epsilon = 0$. |
| Reverse corruption `(11)` & blocking (L256–278) | **Sound** (test gap in `paired_cells.py`) | **Unpaired slots:** exposed in $M_{-k}$ and cancel identically in $\frac{P_{10}(x,y\mid t)}{P_0(x,y\mid t)} = \frac{2N_{10}}{\lambda m} \le \frac{2}{\lambda}$. Entropy constant $4$ in $U_1^2+U_2^2 \le \frac{4\mu\ln(1/\mu)}{\lambda m}$ is exact. For $\mu \ge e^{-\lambda m/128}$, $0.9\mu \le Z^2 \le \frac{10}{9}\mu$, $P_+ \ge 0.465\mu > \mu/4$, $P_- \le 1.39\mu < 2\mu$, so even $8P_+$ (not just $16P_+$) holds. **Blocking:** $c' = 1/1500$ gives exponent gap $> 0.002\lambda n$; $(2N/\lambda)e^{-0.002\lambda n} < 10^{-11}$ by $n = 10^8$. **Coverage gap found in [`paired_cells.py`](../paired_cells.py#L247-L280):** at $m\in\{2..6\}, \lambda=1/16$, $e^{-\lambda m/128} \ge 0.9971$, so **64/70** random rectangles skipped the $\mu \ge e^{-\lambda m/128}$ check (`Test 2a`). Closed in `Test 2b-d` via exact unpaired enumeration + 243 nontrivial large-$m$ checks (product rectangles & Hamming-ball DP, $\mu \in [0.02, 0.95]$). |
| Alternating recurrence `(8)` (L279–291) | **Sound** | Defining $Y_l = P_+(\text{any flag in first } l \text{ YES levels})$ makes $U_{l+1} \subseteq N_{\le l} \cup \text{err}_-$ and $N_{\le l} \subseteq U_l \cup \text{err}_+$ airtight with zero $l$-accumulation. Packing on $Y_1$ uses $n^{-2}/\lambda \le x/\sqrt{n}$ and only actually needs error $\epsilon \ll \lambda n^{-9/2}$ ($N^{-6}$ for `NO-YES`, $N^{-5}$ for `YES` alone) rather than $N^{-9}$. Single-sign-per-tier (L217) is necessary: mixed signs with index tie-breaking create $N$ sub-tiers. |

---

## 3. Strengthenings of `(8)–(10)`

1. **Uniform constant in `(8)` — strengthens from fixed $j$ to growing $j(n) \le \log_2\log_2 n - O(\log\log\log n)$.**
   In L287, $Y_{l+1} \le C_0 x\sqrt{x Y_l + x/n}$ has an **absolute** constant $C_0$. Writing $Y_l \le K_l x^{3-2^{2-l}} n^{-1/2^l}$ (since $x/n \le x\cdot x^{3-2^{2-l}}n^{-1/2^l}$ for all $l \ge 1$), the constant obeys $K_{l+1} = C_0\sqrt{2 K_l}$, which is bounded by the **universal fixed point** $K^* = \max(K_1, 2 C_0^2) = O(1)$ independent of $j$ (`Test 3b`). Thus `(8)` holds with an **absolute** implicit constant (not $\Omega_j$), forcing:
   - **super-polylogarithmic** $b = \exp(\Omega((\log n)^\delta))$ for all $j \le (1-\delta)\log_2\log_2 n$, and
   - **non-trivial** $b = \omega(1)$ up to $j \le \log_2\log_2 n - \log_2\log_2\log_2 n - O(1)$.
2. **Inverse-polynomial error $\epsilon = N^{-\delta}$ version of `(8)` without packing.**
   Replacing packing on $Y_1$ by forward `(10)` gives $Y_1 = O(x^{3/2}\max(\epsilon, 1/n)^{1/2})$ (even with a preceding NO level $N_0$), solving $e_1 = 3/2, e_{l+1} = (3+e_l)/2 \implies e_l = 3 - 3\cdot 2^{-l}$ (`Test 3c`). Thus for **any** two-sided error $\epsilon = N^{-\delta}$ ($\delta > 0$) and uniform constant in $j$:
   $$x = \Omega\!\left(\min(n, \epsilon^{-1})^{\frac{1}{3\cdot 2^j - 3}}\right) \quad (\text{default NO}), \qquad x = \Omega\!\left(\min(n, \epsilon^{-1})^{\frac{1}{4\cdot 2^j - 3}}\right) \quad (\text{default YES}).$$
3. **Log-free cell parameter $x_0 = b/\lambda$ in `(9)–(10)`.**
   Neither `(6)` nor blocking `(277)` uses the $+\lceil\log_2(10N)\rceil$ packing overhead, so both halves of `(10)` hold with $x_0 = b/\lambda$ ($b \ge 1$), sharpening `(9)` in the cell model to $b = \Omega(\lambda\min(n^{1/3}, 1/\sqrt{\epsilon}))$ (nontrivial even when $b \ll \log N$).
4. **Breach of prior workspace barrier:** Compared to [`sprint/CellPriority/REPORT.md`](../CellPriority/REPORT.md) (Thm 2C / Prop 2D), which stalled at $L=3$ (`YES-NO-YES`) because pairwise marking loses a factor of $N$, `paired_cells.md`'s block-posterior forward transfer `(10)` bypasses $N$-worker stacking completely for all $j \le O(\log\log n)$.

---

## 4. Barriers, Counterexamples, All Targets Jointly & Prior Literature

1. **Exact barrier against unbounded alternations in `(10)`+packing (`Test 3d`):**
   Set $Y_1 = x n^{-1/2}$, $N_l = \min(1, x Y_l)$, $Y_{l+1} = \min(1, x\sqrt{N_l})$ with $x = 2$. Coupling positive/negative ranks via nested intervals $(Y_{l-1}, Y_l]$ and $(N_{l-1}, N_l]$ gives a **zero-error** priority distribution satisfying **every** inequality of `(10)` and `(283)` while reaching $Y_L = 1$ at $L = \lceil \log_2\log_2 n \rceil$. Thus pushing to unbounded alternations ($j = \omega(\log\log n)$) requires a genuinely new tool beyond `(10)`.
2. **Exact Fourier counterexample for arbitrary weighted thresholds across ALL $2n-1$ targets jointly (`Test 4a`):**
   On `paired_cells.md`'s tagged Boolean convolution, storing $2n$-point DFT values $\hat{X}_z, \hat{Y}_z$ at precision $1/(100n^2)$ uses $b = 6\log_2 n + O(1)$ bits per worker and **$0$-bit query cells** to compute $S_t = \frac{1}{2n}\sum_{z=0}^{2n-1}\operatorname{Re}(\omega^{-zt}\hat{X}_z\hat{Y}_z)$ with **zero error on all $2n-1$ targets simultaneously** (both as signed threshold $S_t \ge 1/2$ and as uniform nonnegative softmax $\frac{1}{2n}\sum_z v_{t,z} \ge \frac{1}{2}+\frac{1}{8n^2}$). Parseval gives $\sum_z |g_{t,z}| \le \sqrt{|X||Y|} \approx \lambda n$, explaining why `(5)–(7)` is not contradicted.
   - **Metatheoretic consequence for unbounded alternations:** Any unbounded-alternation priority winner is a linear threshold $\operatorname{sgn}(\sum_z \pm (N+1)^{p_{t,z}})$. Therefore **no** proof method blind to weight magnitude (sign-rank, threshold degree, unbudgeted $\gamma_2$, or counting over all $2n-1$ targets) can prove $b = \omega(\log n)$ on `paired_cells.md`'s Boolean convolution instance.
3. **Prior literature & escaping Fourier (`Test 4c`):**
   - On **all-input** bounded-cancellation sums ($\sum|f_z| \le C$), [`sprint/planted_xor.md`](../planted_xor.md) already gives $Hm(p+\log 2N) = \widetilde{\Omega}(N/C^5)$ (stronger than `paired_cells.md` `(5)–(7)`'s $N^{1/3}/C^{4/3}$ for $C \ll N^{2/11}$; `paired_cells.md` stays non-redundant on 0/1-hit promises and priority overrides).
   - [`sprint/sparse_layers.md`](../sparse_layers.md) gives $KJ = \Omega(\sqrt{N})$ (bounded error) / $\Omega(N)$ (exact) when Layer 2 uses $\le K$ pair-decidable active sources; [`papers/Match3-at-Large-Moduli.typ`](../../foundations/additive-matching-i-v/papers/Match3-at-Large-Moduli.typ) solves all-target Match3 mod $N^4$ in 5 `PosFree` layers at $O(\sqrt{N}\log N)$.
   - Escaping Fourier for arbitrary weighted thresholds requires **super-linear moduli** ($M = N^4$, 3SUM-Indexing regime), where mod-$P$ Fourier ($P \approx 2N$) is buried by $\Theta(n)$ false collisions (`Test 4c`: mean $99.1$, std $9.19 \gg 1$ at $n=200, P=401$).

---

## 5. True Bidirectional `PosFree` vs. Restricted Readouts

| Model on `paired_cells.md`'s Exact Tagged Input ($N=2n+1$, $M=N^4$) | Complexity | Status & Mechanism |
|---|---|---|
| Layer-1 `outputGrid` (`RealHead`) + Layer-2 OR / $j$-tier priority (`j = O(1)` or `<= (1-d) log log n`) | $\Omega(n^{1/(4\cdot 2^j-4)} / \log n)$ | **Lower bound holds** (`paired_cells.md` `(2), (8), (9)` + §3). |
| Layer-1 `outputGrid` + Layer-2 signed sum ($\ell_1 \le C$, expectation gap) | $\Omega(n^{1/3}/(C^{4/3}\log n))$ | **Lower bound holds** (`paired_cells.md` `(5)–(7)`). |
| **True 2-layer `PosFree.fixed` (`FullHead`)** — even with Layer-2 **OR**! | $H=3, m=32, p=O(\log N)$ ($W = O(\log N)$) | **Breaks `(2)` & `(8)`** via Layer-1 internal probability floors (`paired_cells.md` L293–322; `B14`). |
| **True 2-layer `PosFree.outputGrid` (`RealHead`)** — **no positions**, output-only rounding! | $D=2, H=O(\log N), m=O(1), p=O(\log N)$ ($Hm(p+\log 2N) = O(\log^2 N)$) | **Breaks `(2)`, `(8)`, `(9)` with ZERO ERROR on all targets!** Input tags encode role & index $i,j$ position-freely, so [`Two-Layer-Additive-Matching.typ`](../../foundations/additive-matching-i-v/papers/Two-Layer-Additive-Matching.typ)'s exponential-moment DFT compiles directly into 2-layer `PosFree.outputGrid` (`Test 4b`: 42 end-to-end shuffled-row runs, max error $< 10^{-6}$). |

**Bottom line:** `paired_cells.md` (including `(8)–(11)`) is a clean, sound lower bound specifically for **restricted Layer-2 readouts** (no unbounded cancellation across workers) above an output-rounded Layer 1. It does **not** yield a super-polylogarithmic lower bound for true 2-layer bidirectional `PosFree` (`outputGrid` or `fixed`) on this tagged Boolean convolution family; proving a true 2-layer `PosFree.outputGrid` lower bound requires leaving short-range convolution for large-modulus ($M = N^4$) multi-target instances.
