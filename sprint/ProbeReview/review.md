# Independent Audit, Literature Review, Counterexamples, and Strengthenings for `sprint/probes.md`

Verified companion script: `sprint/ProbeReview/verify_review.py` (`ALL REVIEW VERIFICATIONS PASSED`).

---

## 1. Line-by-Line Mathematical Audit of `sprint/probes.md` and `sprint/check_probes.py`

**Overall verdict on `sprint/probes.md`:** The main theorem (`probes.md:7-11`) and the full-query-batch extension (`probes.md:53-62`) are **mathematically sound**. No fatal gap invalidates the stated claims. Below are the exact checks, minor expositional nits, and missing test coverage found across all five audit areas.

### 1.1 Sidon construction and arithmetic encoding (`probes.md:17-26`)
- **Odd prime $n \in (N/8, N/4]$:** Valid for all $N \ge 12$ by Bertrand's postulate applied to $\lfloor N/8 \rfloor$ (verified exhaustively for $N \in [12, 5000]$ in `verify_review.py`).
- **Sidon property of $V = \{2ni + (i^2 \bmod n) : 0 \le i < n\}$:** Valid iff $n$ is an odd prime. *Minor expositional nit (`probes.md:17`):* saying equality of differences forces equality of index differences "by the low digits" slightly glosses over the carry bound: writing $r_i = i^2 \bmod n \in [0, n-1]$, equality $v_i - v_j = v_k - v_\ell$ rearranges to $2n((i-j)-(k-\ell)) = (r_k - r_\ell) - (r_i - r_j)$; since the RHS has magnitude $\le 2n - 2 < 2n$, both sides vanish, giving $i-j = k-\ell$ and $i^2 - j^2 \equiv k^2 - \ell^2 \pmod n$, whence primality and oddness of $n$ force $i=k, j=\ell$.
- **Quartic Match3 encoding ($\bmod N^4$):** With $K = 20n^2$, $a \in [20n^2, 26n^2)$, $b \in [60n^2, 62n^2)$, $c \in [N^4 - 86n^2, N^4 - 82n^2)$, all $N$ tokens are distinct for $n \ge 3$. Checking all 10 unordered triple types (including repeated indices $2a+c$, $3a$, etc.): every sum of three low parts has magnitude $< 18n^2 < K$, every triple sum has magnitude $\le 12K + 18n^2 = 258n^2 < 256n^4 \le N^4$ for $n \ge 3$, and $1 + 3 - 4 = 0$ is the unique vanishing $K$-combination. Hence index reuse vs. distinct indices yield identical answers.
- **Negative-set and fractional-negative bounds (`probes.md:21-26`):** For $m \le n/2$, $|U| = |\bigcup_{u \in T'} (u - V)| \ge mn - \binom{m}{2} \ge \frac{3}{4}mn$, so $\binom{6n^2 - |U|}{n}/\binom{6n^2}{n} \le (1 - m/(8n))^n \le e^{-m/8}$. For $m' = \lceil 127m/128 \rceil$, $\binom{m}{\lfloor m/128 \rfloor} \le e^{m h(1/128)}$ holds for all $m \ge 1$ since $\lfloor m/128 \rfloor / m \le 1/128 < 1/2$, and $h(1/128) - 127/1024 \approx -0.078335 < -1/16$ (verified directly for all $m \in [1, 500]$).

### 1.2 Error-weighted transcript selection (`probes.md:30-45`)
- **Coin fixing & unreachable messages (`probes.md:30`):** Valid. Extending $E(X, m, \omega)$ arbitrarily on unreachable $(X, m)$ and capping decoder paths at $r$ valid addresses defines total deterministic $r$-probe functions agreeing with the true protocol on every reachable $(X, U, \omega)$.
- **Expected weight calculation (`probes.md:38-42`):** With $TN \ge \frac{3}{4}H - FP$, $FP + FN \le \epsilon H$, $\epsilon = 1/2048$, and **equal** completion probability $p = \binom{k}{r}/\binom{S}{r} \ge n/H$ for every query (guaranteed ONLY by padding—see §2.1):
  $$\mathbb{E}_C[W(C)] = p(TN - 256 FN) \ge p\bigl(\tfrac{3}{4}H - 256\epsilon H\bigr) > p\bigl(\tfrac{3}{4} - 257\epsilon\bigr)H = p\cdot\tfrac{1279}{2048}H > \tfrac{n}{2}.$$
  A subset $C$ with $A - 256B > n/2$ satisfies $A + B > n/2 \ge \lfloor n/2 \rfloor = m$ and $B/(A+B) < 1/257$.
- **Markov subsampling (`probes.md:44`):** Sound for all $m \ge 1$. For any fixed set $S_{\text{neg}}$ with $|S_{\text{neg}}| \ge m$ and false fraction $< 1/257$, a fresh uniform $m$-subset $T \subseteq S_{\text{neg}}$ has $\mathbb{E}_T[|T \cap \mathrm{FN}|] < m/257$, so $\Pr_T[|T \cap \mathrm{FN}| > m/128] < 128/257 < 1/2$. Fubini gives $\Pr_X[\text{transcript property}] \le 2 e^{-m/16}$.
- **Algebraic tightening (`probes.md:51`):** Since $k \ge S(n/H)^{1/r} = S(4n)^{-1/r}$, $\log_2(eS/k) \le \frac{1}{r}\log_2(4n) + \log_2 e$ is **independent of $S$** even for super-polynomial $S$. Thus the proof actually gives $S\bigl(b + \frac{1}{r}\log_2(2N)\bigr) = \Omega(N^{1+1/r})$ with an absolute constant for all $1 \le r \le c\log N$ (not just fixed $r$).

### 1.3 Adaptive replay and deterministic padding (`probes.md:32-36`)
- **Soundness:** Sound. If a query halts after reading $d \le r$ distinct cells $P(u)$, appending the smallest $r - d$ addresses in $[S] \setminus P(u)$ produces an $r$-set $\tilde{P}(u)$ determined solely by $(u, P(u), E|_{P(u)})$. Replaying from $(C, y)$ and requiring $\tilde{P}_{\text{sim}}(u) \subseteq C$ matches the true output iff $\tilde{P}(u) \subseteq C$, giving exact capture probability $\binom{k}{r}/\binom{S}{r}$ uniformly across all queries regardless of early stopping or repeated reads.
- **Test gap in `sprint/check_probes.py:53-77`:** `adaptive()` only tests queries that always read **2 distinct cells**; it never tests early termination ($d < r$), repeated reads, deterministic padding, or the failure mode when padding is omitted. All of these are now tested in `verify_review.py`.

### 1.4 Positional slots and distinctness conditioning (`probes.md:30, 46-50`)
- **Soundness:** Sound. For deterministic slot-specific good sets $A_i \subseteq Q$ with $|A_i| < (1-\epsilon)H$,
  $$\Pr_U[\forall i \in [t], u_i \in A_i] \le \frac{H^t}{H(H-1)\cdots(H-t+1)}(1-\epsilon)^t = C_0 (1-\epsilon)^t \le C_0 e^{-\epsilon N/2},$$
  since $t = N - 2n \ge N/2$. Since $t < 6n$ and $H = 4n^2$, $C_0 = \prod_{j=0}^{t-1}(1-j/H)^{-1} \le e^{4.5 + O(1/n)}$ (exact max for $n \ge 3$ is $93.692$; asymptotic limit is $e^{4.5} \approx 90.017$, verified in `verify_review.py`).

### 1.5 Full-query-batch extension (`probes.md:53-62`)
- **Soundness as stated:** Sound. Linearity of expectation across $J = \lfloor cN/(s+1) \rfloor$ disjoint batches drawn from a random permutation of $Q$ (fitting since $Jt \le cN^2 < N^2/16 < H$ for $c \le 1/16$) gives $\mathbb{E}[\sum_{j=1}^J G_j Z_j] \ge (\frac{3}{4} - \frac{1}{3})Jt = \frac{5}{12}Jt$, and reverse Markov gives $\Pr_X[\sum G_j Z_j \ge Jt/4] \ge 2/9$. Because flagged batches succeed with **zero** errors, no probe padding is needed here (probing $d < r$ cells only increases capture probability). Absorbing $J < 2$ into $s = \Omega(N)$ avoids $k = N$.
- **Missing coverage & unnecessary restrictions:** (i) `check_probes.py` has zero tests for Section 4; (ii) the statement restricts to $S = N$ whereas the proof immediately gives $(s+1)S^r(b + \frac{1}{r}\log(2N))^r = \Omega_r(N^{r+1})$ for all $S \ge N$; (iii) more fundamentally, `probes.md:61` asserts "This argument requires the *same memory* across batches" (forbidding $E$ from depending on the $s$-bit message $M$). **Theorem 1 in §4 removes this restriction completely.**

---

## 2. Counterexamples and Tightness Boundaries

All finite constructions below are verified programmatically in `sprint/ProbeReview/verify_review.py`.

1. **Omitting probe padding destroys error-weighted cell sampling:**
   Let $r = 2$, $S = 4000$, $k = 100$, $\epsilon = 1/2048$. Suppose the $3/4$ fraction of true negatives each probe $2$ distinct cells (capture prob $p_2 = \binom{100}{2}/\binom{4000}{2} \approx 6.19 \times 10^{-4}$), while the $\epsilon = 1/2048$ fraction of false negatives each stop after $1$ cell (capture prob $p_1 = 100/4000 = 0.025 \gg p_2$). Without padding, $\mathbb{E}[W(C)] / H = \frac{3}{4}p_2 - 256\epsilon p_1 = -0.002661 < 0$. With deterministic padding to $r=2$, $\mathbb{E}[W(C)]/H = p_2(\frac{3}{4} - 256\epsilon) = +0.000387 > \frac{1}{2}p_2$. Thus padding is **essential**, not an optional convenience.
2. **Naive Section 4 proof (fixing $J$ batches) breaks when $E$ depends on $M$:**
   If $J \le H/t \le N$ disjoint batches $Q_1, \dots, Q_J$ are fixed in advance and $E(X, M)$ can depend on $M \in \{0,1\}^s$, then $s = \lceil \log_2 J \rceil \le \log_2 N$ bits suffice to transmit the batch index $j$, letting $E(X, j)$ store the exact $t$-bit answer vector of $Q_j$ in cells $1, \dots, t$ ($b = 1$ bit/cell, $r = 1$ probe). Overcoming this requires sampling $K = 16 J \cdot 2^s$ i.i.d. batches and pigeonholing a *single* shared message $m^*(X, \omega)$ (Theorem 1).
3. **Adaptive positive-witness clustering at $r = 2$ (obstruction to naive $\log N$ strengthening for one-witness Match3):**
   At $r = 1$, one-witness Match3 has a tight $\log N$ separation over Boolean Match3 (Theorem 3: $S b = \Omega(N^2 \log N)$ vs. $\Theta(N^2)$). For $r = 2$, naive positive-witness cell sampling fails: if Cell $0$ stores $x_1 \in X$ and every query reads Cell $0$ first and routes $u \in x_1 + V$ to Cell $1$, then all $n$ positive queries of $x_1 + V$ share the single pair $\{0, 1\}$. Thus $\mathbb{E}_C[\text{\# captured positive queries}]$ can be $\Omega(n)$ while revealing only $O(1)$ distinct elements of $X$.
4. **Tightness at $r = 1$ (upper bounds matching Boolean and One-Witness bounds):**
   - *Boolean Match3, $r = 1$, $S = N$:* Partition $Q$ into $N$ buckets of $\le 4n$ queries and store each bucket's truth table in one cell: $b = O(N)$, $Sb = O(N^2)$, matching `probes.md` up to constants.
   - *One-witness Match3, $r = 1$, any $S \ge 1$:* Put all of $X$ ($n \log_2(6n^2) = \Theta(N \log N)$ bits) into Cell $1$; every query reads Cell $1$ and computes answers/witnesses with unbounded computation ($b = \Theta(N \log N)$), matching Theorem 3 at $S = N$.
5. **NP vs. coNP cell-probe certificate separation:**
   - *Positive (NP) certificates:* Storing $X$ in cells $1, \dots, n$ ($b = O(\log N)$) lets Merlin certify any positive $u = x_i + v$ with $r = 1$ probe (address $i$).
   - *Negative (coNP) certificates:* Still obey the **full** adaptive lower bounds (Theorems 1–2 below).
6. **Hard-attention $\arg\max$ escapes key-blind cell-probe bounds:**
   For 2SUM/Membership ($u \in X$), $r=1$ deterministic cell probes require $b = \Omega(N)$ at $S = N$, whereas 1-head hard attention ($\arg\max_j -(u-x_j)^2$) solves it in $d = 3$, $b = O(\log N)$ because $\arg\max_j \langle q(u), k_j \rangle$ inspects all $S$ keys simultaneously. Theorem 4 directly addresses this key-aware model for 1-layer threshold/hard attention on Match3.

---

## 3. Literature Audit (Precise Exponents and Constants)

| Paper | Model & Problem | Exact Bound | Comparison with `probes.md` and This Review |
|---|---|---|---|
| Panigrahy–Talwar–Wieder (FOCS 2010), Larsen (FOCS 2012) | Static cell sampling (ANN, polynomial evaluation) | $t = \Omega\!\left(\frac{\log m}{\log(Sw / (n\log m))}\right)$ | Introduces cell sampling; denominator normalizes by $n \log m$ (input entropy), giving $t = \Omega(\log n)$ at linear word space $S = O(n), w = \Theta(\log n)$. |
| Yin (STOC 2010), Pătrașcu–Demaine | Nondeterministic cell-probe proofs / certificates | Richness & cell-sampling bounds for co-nondeterministic verifiers | Explains why negative-query cell sampling automatically covers coNP certificates. |
| Golovnev–Guo–Horel–Park–Vaikuntanathan (STOC 2020); Kopelowitz–Porat (2019) | 3SUM-Indexing over abelian $G$ ($|G| \ge N^2$) | **Lower (non-adaptive only):** $S = \tilde{\Omega}(N^{1+1/T})$, $T = \Omega\!\left(\frac{\log N}{\log(Sw/N)}\right)$. **Upper:** $S^3 T = \tilde{O}(N^6)$ (Fiat–Naor). | Non-adaptive only; leaves adaptive open. Upper bound far from $r=2, S=N, b=\sqrt{N}$. |
| Chung–Larsen (SODA 2023, arXiv:2203.09334) | 3SUM-Indexing over $([m], +)$ ($m = O(n^2)$) & $(\{0,1\}^{2\lg n+O(1)}, \oplus)$ | **Thm 2 (adaptive):** $T = \Omega\!\left(\frac{\lg n}{\lg(Sw/n)}\right)$ for $w = \Omega(\lg n)$. **2-bit-probe non-adaptive ($w=1, T=2$):** $S = \Omega(|G|) = \Omega(n^2)$. | Thm 2 gives adaptive $\Omega(\lg n / \lg(Sw/n))$, which at linear word space $S = O(n), w = \Theta(\lg n)$ yields only $\Omega(\lg n / \lg\lg n)$ and hides the constant $c$ in $N^{1+c/r}$. Does not handle $s$-bit query messages, batch access, or large $b = \sqrt{N}$. Conversely, their $S = \Omega(n^2)$ bound for non-adaptive 2-bit probes **supersedes** cell-sampling's $\tilde{\Omega}(n^{3/2})$ in the $w=1$ non-adaptive bit-probe regime. |
| Dinur–Golovnev (arXiv:2512.04258, Dec 2025 / Apr 2026) | 3SUM-Indexing upper bound | $T S = \tilde{O}(N^{2.5})$ for $N^{3/2} \ll S \ll N^{7/4}$ | Improves Fiat–Naor upper bound, still $T \gg 1$ everywhere; no upper bound approaches constant $r$ at $S = N, b = O(\sqrt{N})$. |
| Sanford–Hsu–Telgarsky (NeurIPS 2023); Peng–Narayanan–Papadimitriou (COLM 2024) | 1-layer multi-head softmax Transformers on Match3 / composition | $m H p = \Omega(N / \log\log N)$ for 1-layer Match3 | Applies to full softmax attention, but critically relies on **finite precision $p$** (gives nothing as $p \to \infty$). Theorem 4 gives $d = \Omega(\sqrt{N})$ at **infinite precision** for 1-layer threshold/hard attention. |
| `sprint/probes.md` | Adaptive $r$-probe Match3 ($\bmod N^4$), $s$-bit msg, randomized | $S(b+\log(2N)) = \Omega_r(N^{1+1/r})$ (or $s=\Omega(N)$); Sec 4: $(s+1)(b+\log(2N))^r = \Omega_r(N)$ for $S=N$, data-only memory | Explicit exponent $1 + 1/r$ (constant $c=1$), handles two-sided error and $s$-bit message. Limitations: only $\Omega(\log N / \log\log N)$ at linear word space; Sec 4 restricted to $S=N$ and data-only memory $E(X)$. |

---

## 4. Original Strengthenings

### Theorem 1 (Unified Full-Batch + Adaptive-Memory + Co-Nondeterministic Lower Bound)
*Model:* Let the common message $M = M(X, U, \omega) \in \{0,1\}^s$ depend arbitrarily on the entire input $(X, U)$ and public coins $\omega$, and let the encoder $E = E(X, M, \omega) \in (\{0,1\}^b)^S$ depend on **both** the data $X$ and the batch-dependent message $M$. Give every query decoder $D_i$ access to the **entire query batch $U$**, its slot $i$, $M$, and $\omega$, and allow either (i) at most $r$ adaptive cell probes into $E(X, M, \omega)$, or (ii) a co-nondeterministic verifier that certifies negative queries using at most $r$ probed cells of $E(X, M, \omega)$ (no false negatives). Suppose joint batch success is $\ge 2/3$ for every input. Then for all $S \ge N$ and fixed $r \ge 1$,
$$(s+1)\, S^r \left(b + \frac{1}{r}\log_2(2N)\right)^r = \Omega_r(N^{r+1}).$$

*Proof (K-batch collision-free packing + shared-message pigeonholing).*
Set $c_0 = \frac{1}{16 \cdot 2^9 \cdot e^7}$ and $c_1 = c_0/4$. If $s \ge c_1 N$, then $(s+1) S^r (b + \frac{1}{r}\log_2(2N))^r \ge c_1 N \cdot N^r \cdot \Omega_r(1) = \Omega_r(N^{r+1})$ trivially. Assume $0 \le s < c_1 N$ and large $N$. Set $J = \lfloor c_0 N / (s + 6) \rfloor \ge 2$ and $K = 16 J \cdot 2^s$. Draw $K$ i.i.d. uniform query batches $U_1, \dots, U_K$ from $\mathcal{U}$ (ordered $t$-tuples of distinct elements of $Q$, $t = N - 2n \ge N/2$, $H = 4n^2 > N^2/16$), independent of $(X, \omega)$.

1. **Collision-free packing across all $\binom{K}{J}$ $J$-tuples:** Fix $1 \le \ell_1 < \dots < \ell_J \le K$. Since $U_{\ell_1}, \dots, U_{\ell_J}$ are independent, the event $|\bigcup_{a=1}^J U_{\ell_a}| \le a_0 := \lfloor \frac{7}{8}Jt \rfloor$ implies all $J$ batches lie inside some $a_0$-subset $A \subseteq Q$:
   $$\Pr\left[\left|\bigcup_{a=1}^J U_{\ell_a}\right| \le a_0\right] \le \binom{H}{a_0}\left(\frac{\binom{a_0}{t}}{\binom{H}{t}}\right)^J \le \left(\frac{eH}{a_0}\right)^{a_0}\left(\frac{a_0}{H}\right)^{Jt} = e^{a_0}\left(\frac{a_0}{H}\right)^{Jt - a_0}.$$
   Since $Jt - a_0 \ge \frac{1}{8}Jt$ and $a_0/H \le Jt/H < 16 c_0$, this is at most $(e^7 \cdot 16 c_0)^{\frac{1}{8}Jt} \le 2^{-\frac{9}{8}Jt}$. Union-bounding over $\binom{K}{J} \le (16e \cdot 2^s)^J \le 2^{J(s+6)}$ choices (as $\log_2(16e) < 6$), event $\mathcal{A}$ ("every $J$-tuple among $U_1, \dots, U_K$ has $> \frac{7}{8}Jt$ distinct queries") fails with probability at most $2^{J(s + 6 - \frac{9}{8}t)} \le 2^{-JN/2}$.
2. **Shared-message batch hitting:** For fixed $(X, \omega)$, let $\mathcal{G}(X, \omega)$ be the batches $U \in \mathcal{U}$ on which the protocol succeeds completely and $U$ has $\ge \frac{5}{8}t$ truly negative queries. Since $|Q \cap (X+V)| \le H/4$, the hypergeometric count $P(U) = |U \cap (X+V)|$ has mean $\le t/4$ and variance $\le \frac{3}{16}t$, so $\Pr_U[P(U) > \frac{3}{8}t] \le 12/t \le 1/12$ (for $t \ge 144$). Combined with worst-case failure $\le 1/3$, $\Pr_{U,\omega}[U \in \mathcal{G}(X,\omega)] \ge 7/12$. By reverse Markov, $\Pr_\omega[\Pr_U[U \in \mathcal{G}(X,\omega)] \ge 1/4] \ge (7/12 - 1/4)/(3/4) = 4/9$. Conditioning on such $(X, \omega)$, pigeonhole over $\{0,1\}^s$ yields a single message $m^*(X,\omega)$ with $p_{\text{hit}} := \Pr_U[U \in \mathcal{G}_{m^*}(X,\omega)] \ge \frac{1}{4}2^{-s}$. Thus $N_{\text{hit}} = |\{\ell \in [K] : U_\ell \in \mathcal{G}_{m^*}\}| \sim \mathrm{Bin}(K, p_{\text{hit}})$ has mean $\mu \ge 4J$, so by Chernoff $\Pr[N_{\text{hit}} < J \mid X, \omega] \le e^{-9J/8} < 1/3$ for all $J \ge 1$. Hence event $\mathcal{B}$ ("$\exists m^* \in \{0,1\}^s$ and $J$ indices in $[K]$ all lying in $\mathcal{G}_{m^*}(X,\omega)$") satisfies $\Pr[\mathcal{B}] \ge \frac{4}{9}\cdot\frac{2}{3} = \frac{8}{27}$, and $\Pr[\mathcal{A} \land \mathcal{B}] > 1/4$ for large $N$.
3. **Single-memory cell sampling and replay:** Fix $(\omega^*, U_1^*, \dots, U_K^*)$ satisfying $\mathcal{A}$ with $\Pr_X[\mathcal{B}(X, \omega^*, \mathbf{U}^*)] > 1/4$. For every such $X$, the $J$ batches $U_{\ell_1}^*, \dots, U_{\ell_J}^*$ share the **exact same message $m^*$** and hence the **exact same memory $E(X, m^*, \omega^*)$**, have zero errors, and by $\mathcal{A}$ contain at least $\frac{5}{8}Jt - \frac{1}{8}Jt = \frac{1}{2}Jt$ **distinct** truly negative queries. Sample $k = \min(S, r + \lceil S(2m/(Jt))^{1/r} \rceil)$ cells of $E(X, m^*, \omega^*)$ (where $m = \lfloor n/2 \rfloor$); in either the adaptive or co-nondeterministic model (checking all $\binom{k}{r}$ subsets of $C$ in the co-nondeterministic case), some $k$-subset $C$ certifies at least $m$ distinct truly negative queries. Scanning $(a, i) \in [J] \times [t]$ in public order and taking the first $m$ distinct certified negative query values determines a fixed $m$-subset $T \subseteq Q$ purely from the transcript $(m^*, \ell_1, \dots, \ell_J, C, y)$, all of whose elements are truly negative for $X$ (probability $\le e^{-m/8}$).
4. **Counting:** There are at most $2^s \binom{K}{J} \binom{S}{k} 2^{kb} \le 2^{s + J(s+6)} \binom{S}{k} 2^{kb}$ transcripts. Since $s + J(s+6) \le 2c_0 N \ll \frac{m}{8}\log_2 e$, we obtain $k(b + \log_2(eS/k)) = \Omega(N)$. Substituting $k = O_r(S((s+1)/N)^{1/r})$ and $\log_2(eS/k) \le \frac{1}{r}\log_2(2N) + O(1)$ yields $(s+1) S^r (b + \frac{1}{r}\log_2(2N))^r = \Omega_r(N^{r+1})$. $\square$

*Attention implication:* Applies directly to multi-stage causal or bidirectional sparse-read architectures where data states update arbitrarily from an $s$-bit query summary while every query token attends freely to all raw query tokens and makes $r$ adaptive sparse reads from the data snapshots ($S = ND$ cells).

---

### Theorem 2 (Singer Difference Set $PG(2,p)$ Strengthening: Seamless $r$-Optimal Bound & $r = \Omega(\log N)$ at Linear Word Space)
Replace the Sidon set in $[0, 6n^2)$ with a **Singer difference set** $V \subset \mathbb{Z}_q$ ($q = p^2 + p + 1$, $p$ prime in $(N/12, N/6]$, $n = p + 1$, $|V| = n$, $m = \lfloor n/4 \rfloor$). Embed $\mathbb{Z}_q$ into quartic Match3 $\bmod N^4$ using $K = 10q$, data tokens $K + x$ ($x \in X$, $|X| = m$), $3K + v$ and $3K + q + v$ ($v \in V$, total $2n + m < N/2$ data tokens), and query tokens $-4K - q - u \bmod N^4$ ($u \in \mathbb{Z}_q$, $t_{\text{batch}} = N - 2n - m \ge N/2$). Then $u$ is positive iff $u \in X + V \pmod q$, and every $X$ leaves $\ge \frac{2}{3}q$ truly negative queries.

Let $A \in \{0,1\}^{q \times q}$ be the incidence matrix $A_{u,x} = \mathbf{1}[u - x \in V]$. Since $V$ is a Singer difference set, $A^T A = pI + J$, so the singular values of $A$ are $n = p+1$ (on $\mathbf{1}$) and $\sqrt{p}$ (on $\mathbf{1}^\perp$). For **any** set $M \subseteq \mathbb{Z}_q$ of negative queries and its uncovered set $R = \mathbb{Z}_q \setminus (M - V)$, the Expander Mixing Lemma gives
$$0 = \mathbf{1}_M^T A \mathbf{1}_R \ge \frac{n}{q}|M||R| - \sqrt{p}\sqrt{|M||R|} \implies |R| \le \frac{q^2 p}{n^2 |M|} < \frac{q}{|M|/n},$$
using $qp < n^3$. Hence for any $t \ge 2$ and $|M| \ge nt$, $\Pr_X[X \subseteq R] = \binom{|R|}{m}/\binom{q}{m} < t^{-m} = 2^{-m \log_2 t}$.

Combining this exact zero-error tail with Theorem 1 (or Section 4's $J = \lfloor q/t_{\text{batch}} \rfloor = \Theta(N)$ disjoint batches for $s = 0$, where the $J$ flags cost $O(N) \ll \Theta(N \log N)$ bits) yields, for **all** $r \ge 1$ (fixed or growing), **all** $S \ge N$, and **all** $s \le O(\log N)$ (adaptive or co-nondeterministic, randomized error $1/3$, full-batch access + adaptive memory):
1. **Simultaneous $t$-family ($t \in [2, \sqrt{n}]$):** $S\bigl(b + \frac{1}{r}\log_2(N/t) + O(1)\bigr) = \Omega\bigl(N^{1+1/r} \cdot \frac{\log_2 t}{t^{1/r}}\bigr)$.
2. **Optimal factor-$r$ gain for $1 \le r \le \frac{1}{2}\log_2 n$ (setting $t = 2^r$):**
   $$S\left(b + \frac{1}{r}\log_2(2N)\right) = \Omega\!\left(r \cdot N^{1 + 1/r}\right).$$
3. **Tight logarithmic lower bound at linear word space (setting $t = \sqrt{n}$):**
   $$r = \Omega\!\left(\frac{\log N}{\log\!\left(\frac{S(b + \log_2(2N))}{N \log_2 N}\right) + 1}\right).$$
   In particular, at linear word space $S = O(N)$, $b = \Theta(\log N)$, this yields **$r = \Omega(\log N)$**, closing the $\log\log N$ gap of both `probes.md` and Chung–Larsen (SODA 2023, Theorem 2) while simultaneously supporting randomized two-sided error, full-batch access, co-nondeterminism, and $s = O(\log N)$ adaptive-memory messages.

---

### Theorem 3 (Tight One-Witness Separation at $r = 1$)
For one-witness quartic Match3 with $r = 1$ probe, $N \le S = o(N^2)$, $s = o(N)$, and joint success $\ge 2/3$:
$$S \cdot b = \Omega(N^2 \log N) \quad (\text{in particular } b = \Omega(N \log N) \text{ at } S = N),$$
strictly separating one-witness from Boolean Match3 ($b = \Theta(N)$) and matching the Cell-1 full-dump upper bound.

*Proof sketch.* Fix coins, message, and good slot $i$ ($\epsilon = 1/1024$). Partition each cell bucket $F_j = \{u : a(u) = j\}$ into disjoint blocks $B_1, \dots, B_L$ of size $m_0 = \min(\lfloor n/2 \rfloor, \lfloor H/(2S) \rfloor) = \Theta(N^2/S)$, covering $\ge H/2$ queries. By the Sidon property, in any fixed block $B$ of size $m_0 \le n/2$, every $u \in B$ has $\ge n - (m_0 - 1) > n/2$ exclusive points $E_u \subseteq u - V$ disjoint across $u \in B$. Defining $I_u = \mathbf{1}[X \cap E_u \neq \emptyset \land X \cap ((u-V)\setminus E_u) = \emptyset]$, we have $\mathbb{E}[I_u] > 1/16$ and $\operatorname{Cov}(I_u, I_{u'}) = O(1/n)$ (negative correlation of disjoint hits without replacement plus $|D_u \cap D_{u'}| \le 1$), so $Z_B = \sum_{u \in B} I_u$ satisfies $\Pr_X[Z_B < m_0/32] = O(1/m_0) = o(1)$. Hence with probability $1 - o(1)$ over $X$, some block $B_\ell$ has both $Z_{B_\ell} \ge m_0/32$ and $\le m_0/64$ errors, forcing the single cell $j(B_\ell)$ to output $\ge d_0 = \lceil m_0/64 \rceil$ distinct true elements of $X$ among at most $m_0$ predicted witnesses. For fixed $(B_\ell, y)$, $\Pr_X[|W(B_\ell, y) \cap X| \ge d_0] \le \binom{m_0}{d_0}(1/(6n))^{d_0} \le (30/n)^{m_0/64}$. Union-bounding over $2^s \cdot N \cdot L \cdot 2^b$ transcripts forces $s + b + O(\log N) = \Omega(m_0 \log N)$, i.e. $S b = \Omega(N^2 \log N)$. $\square$

---

### Theorem 4 (Infinite-Precision 1-Layer Hard/Threshold Attention Lower Bound via Weighted Forster Sign-Rank)
Consider a **key-aware** 1-layer max-inner-product / threshold attention model with **arbitrary real precision ($p = \infty$)** on the Singer $PG(2, p)$ Match3 instance: each data token $x \in \mathbb{Z}_q$ emits a key $k(x) \in \mathbb{R}^d$ (depending on $x$ and the fixed $V$), each query $u \in \mathbb{Z}_q$ emits $q(u) \in \mathbb{R}^d$, and $u$ is classified positive iff $\max_{x \in X} \langle q(u), k(x) \rangle \ge \tau(u)$ (or with key bias $+\beta(x)$). If this solves worst-case deterministic Match3 on all $m$-subsets $X \subset \mathbb{Z}_q$, then
$$d + 1 \ge \frac{p + 1}{\sqrt{p}} > \sqrt{p} = \Omega(\sqrt{N}) \quad (\text{or } d + 2 \ge \frac{p+1}{\sqrt{p}} \text{ with key bias } \beta(x)).$$

*Proof.* For every $(u_0, x_0) \notin E$ (where $E = \{(u,x) : u - x \in V\}$), choosing an $m$-subset $X \ni x_0$ disjoint from $u_0 - V$ forces $\langle q(u_0), k(x_0) \rangle < \tau(u_0)$; for every $(u_0, x_0) \in E$, choosing $X$ with $X \cap (u_0 - V) = \{x_0\}$ forces $\langle q(u_0), k(x_0) \rangle \ge \tau(u_0)$. Augmenting to $\tilde{q}(u) = (q(u), -\tau(u))$ and $\tilde{k}(x) = (k(x), 1)$ in $\mathbb{R}^{d+1}$ (with infinitesimal shift/perturbation for strict separation and general position) gives $\operatorname{sign}(\langle \tilde{q}(u), \tilde{k}(x) \rangle) = 2A_{u,x} - 1$ everywhere.

Define the weighted sign matrix $B = c A - J$ where $c = \frac{q}{p+1}$. For $p \ge 2$, $B_{u,x} = c - 1 = \frac{p^2}{p+1} > 1$ on $E$ and $B_{u,x} = -1$ on $E^c$, so $\operatorname{sign}(B) = 2A - J$ and $|B_{u,x}| \ge 1$ everywhere. Using $A^T A = pI + J$, $c(p+1) = q$, and $c^2 - q = -c^2 p / q$:
$$B^T B = c^2(pI + J) - 2q J + q J = c^2 p \left(I - \frac{1}{q} J\right) \implies \|B\|_{\mathrm{op}} = c\sqrt{p} = \frac{q\sqrt{p}}{p+1}.$$
By Forster's isotropic-scaling lemma (Barthe 1998; Forster 2002), there exist unit vectors $\hat{q}_u, \hat{k}_x \in S^d$ preserving all signs with $\sum_{u} \hat{q}_u \hat{q}_u^T = \frac{q}{d+1} I_{d+1}$. Then:
$$\frac{q^2}{d+1} = \sum_{u,x} \langle \hat{q}_u, \hat{k}_x \rangle^2 \le \sum_{u,x} |\langle \hat{q}_u, \hat{k}_x \rangle| \le \sum_{u,x} |B_{u,x}|\,|\langle \hat{q}_u, \hat{k}_x \rangle| = \sum_{u,x} B_{u,x}\langle \hat{q}_u, \hat{k}_x \rangle \le q \|B\|_{\mathrm{op}},$$
giving $d + 1 \ge q / \|B\|_{\mathrm{op}} = (p+1)/\sqrt{p}$. $\square$

*Honest boundary:* Theorem 4 overcomes finite-precision dependence for 1-layer key-aware attention, but does **not** cover (i) 2-layer unrestricted hard attention where keys $k_j(X)$ depend on all of $X$, or (ii) average-case two-sided error (corrupting $p$ entire keys $k(x_1), \dots, k(x_p)$ creates $|W_+| = qp$ false-positive entries while still succeeding with probability $(1 - p/q)^{p/4} \approx e^{-1/4} > 2/3$ on random $X$).
