# Adversarial Audit of `sprint/DeepUpper/hashes.md`

Target files audited:
- [hashes.md](../../DeepUpper/hashes.md)
- [windows.md](../../DeepUpper/windows.md)
- [PosFree.lean](../../../work/PosFree.lean), [FullHead.lean](../../../work/FullHead.lean), [Grid.lean](../../../work/Grid.lean), [TraceWords.lean](../../../work/TraceWords.lean)

Independent exact test suites and logs:
- [audit_hashes.py](audit_hashes.py)
- [audit_posfree_and_barriers.py](audit_posfree_and_barriers.py)
- [tests.txt](tests.txt)

---

## 1. Executive Verdict

**VERDICT: SOUND (no refutation found).** Every claim in [hashes.md](../../DeepUpper/hashes.md) holds under the genuine [PosFree.fixed](../../../work/PosFree.lean#L24-L26) (`FullHead.head`) and [TraceWords.Fits](../../../work/TraceWords.lean#L31-L32) definitions, and all imported estimates from [windows.md](../../DeepUpper/windows.md) are rigorous.

Key findings:
1. **Both precision exponents are valid and paradigm-tight:** $\log_2 S = N^{1+o(1)}$ (randomized, specifically $N \cdot 2^{\Theta((\log N)^{2/3})}$) and $\log_2 S = N^{2+o(1)}$ (deterministic, specifically $N^2 \cdot 2^{\Theta((\log N)^{2/3})}$). We prove two unconditional lower bounds (Section 4) showing that **neither main exponent ($1$ or $2$) can be reduced** within the Section 1 test interface or within *any* degree-$m$ Taylor-extracted score-polynomial kernel (even signed/complex, arbitrary degree $m \ge 2$).
2. **Subpolynomial improvement & derandomized hashes (deterministic case):** Replacing base-$b$ carry vectors $\Theta$ ($F = 3^d = 2^{\Theta((\log N)^{2/3})}$) with $R = \Theta(N)$ distinct primes $p_\nu \in [P_0, 2P_0]$ ($P_0 = \Theta(N \log N)$, $w \in \{1, 2\}$, $F = 2$) and shifting $q_t$ by $+w_{\text{wrap}} p_\nu$ so $J = G^{4A}$ is a single term reduces the deterministic subpolynomial factor from $N^2 \cdot 2^{\Theta((\log N)^{2/3})}$ to $N^2 \cdot 2^{O(\sqrt{\log N})}$ (limited only by Behrend tags) and eliminates the probabilistic union bound for false collisions.
3. **Bit counts vs. logarithmic precision:** The stored alphabet $|S_{\text{alph}}(\omega)| = O(M^2 \log N) = O(N^8 \log N)$ has logarithmic *index* length $O(\log N)$, whereas the genuine fixed-point fractional bit count $\log_2 S = 192 L$ is polynomial in $N$ ($N^{1+o(1)}$ or $N^{2+o(1)}$). Neither [hashes.md](../../DeepUpper/hashes.md) nor this audit conflates the two.
4. **Minor tightenings / wording notes (non-fatal):**
   - Line 64: $|V| > b^a$ actually forces $\operatorname{rank}_{\mathbb F_p}(V) \ge a+1$ (stronger by $1$ than $\ge a$), and the event is already empty at $a = d$.
   - Lines 68, 75: concrete constants $C_{\text{det}} = 4$ and $C_{\text{rand}} = 10$ satisfy all union bounds for **every** $N \ge 3$ (verified through $N = 2^{340}$), so no finite-initial-range fallback is even needed.
   - Line 134: scales $i \in \{0, 1, 2\}$ never trigger ($5/16 < 1.01$) and $i = 19$ already covers $A_t = NBR/108$; 17 scales (width 35) suffice for all $N \ge 3$, and the single large-$N$ scale $\lambda = 256/(N^2 B R)$ already works for $N \ge 1282$ (so $N \ge 2048$ is safe).
   - Line 165 wording: "a probe other than the self-copy is nonempty" means one of the six non-equality probes ($2t+y=wM$ or $t+2y=wM$), excluding both slots of the self-equality head.

---

## 2. Detailed Adversarial Audit by Topic

### 2.1 Exponents & Parameter Scaling
With $M = N^4$, $b = 2^{\lceil(\log_2 N)^{1/3}\rceil}$, $d = \lfloor \log_b(2M)\rfloor + 1 = \Theta((\log N)^{2/3})$, $F = |\Theta| = 3^d = 2^{\Theta((\log N)^{2/3})}$, $B = 2^{\lceil\log_2 N\rceil} \in [N, 2N)$, $Q = 8p$, $A = 100 Q D_0 = 800 p D_0$, $U_1 = s^2 B$, $G = 2^{60} N^{10} B R (1+U_1)^4$, $T = 2^{96L} \ge G^{8A}$ (least $L$), $S = T^2 = 2^{192L}$:
- Both regimes have $s = (l+1)FR$ polynomial in $N$, so $\log_2 G = O(\log N)$ and $\log_2 S = 16 A \log_2 G + O(1) = O(p D_0 \log N)$.
- **Randomized:** $a = \lceil(\ln(2N))^{1/3}\rceil$, $D = b^a = 2^{\Theta((\log N)^{2/3})}$, $R = \lceil C \eta^{-1} D \ln(2N)\rceil = N^{o(1)}$, $p \in [P, 2P]$ with $P = \lceil 100\eta^{-1} N F (2N)^{30/a}\rceil = N \cdot 2^{\Theta((\log N)^{2/3})}$, $D_0 = s^{1+o(1)} = 2^{\Theta((\log N)^{2/3})}$. Hence $\log_2 S = N \cdot 2^{\Theta((\log N)^{2/3})} = N^{1+o(1)}$.
- **Deterministic:** $p \in [100NF/\eta, 200NF/\eta] = N \cdot 2^{\Theta((\log N)^{2/3})}$, $R = \lceil C\eta^{-1} N \log(2N)\rceil = \Theta(N \log N)$, $s = (l+1)FR = N \cdot 2^{\Theta((\log N)^{2/3})}$, $D_0 = s \cdot 2^{O(\sqrt{\log s})} = N \cdot 2^{\Theta((\log N)^{2/3})}$. Hence $\log_2 S = N^2 \cdot 2^{\Theta((\log N)^{2/3})} = N^{2+o(1)}$.
- In both cases $10b \le 20N < 10^7 N \le p$ holds automatically for every $N \ge 3$.

### 2.2 Randomness Quantifiers
- **Correctness quantifier (randomized):** $\forall N \ge 3,\ \forall x \in [M]^N,\ \Pr_\omega[\forall i \in \mathrm{Fin}\,N,\ \text{output}(\text{fixed }R, T_\omega, x, i) = \text{Match3}(x, i)] \ge 1 - N^{-3}$. Input $x$ is fixed before sampling $\omega$; success is simultaneous across all $N$ rows.
- **`TraceWords.Fits` quantifier:** $\forall \omega,\ \exists S_{\text{alph}}(\omega)$ with $|S_{\text{alph}}(\omega)| = O(M^2 \log N) = O(N^8 \log N)$ such that $\forall x \in [M]^N,\ \text{Uses}(S_{\text{alph}}(\omega), \text{fixed }R, T_\omega.\text{blocks}, T_\omega.\text{embed}\circ x)$.
  - Crucially, `Fits` quantifies over **all** inputs $x \in [M]^N$ for a fixed tape $\omega$, *including inputs where $\omega$ fails*. This holds because eq. (4) (`|\varepsilon_y| < 1/(200N)`) uses only coefficient norms $\|q_t\|_1 \le s$, $\|k_y\|_1 \le sB$, and depth separation—never hash success—and exact centering $\sum_y c_y b_y = 0$ forces $1 - N - \frac{1}{200} < Y - C < 1 + \frac{1}{200}$, hence $Y - C \in [1-N, 1]$ unconditionally (verified on $\alpha_\nu \equiv 0$ in `audit_hashes.py` Test 7).
  - Note also that only `A_1.act` (the lookup table for $\hat q_t(\omega), \hat k_t(\omega)$) depends on $\omega$; all $Q, K, V$ matrices in both layers, `embed`, `A_2.act`, and `read` are deterministic.

### 2.3 Strict vs. Reuse and All Duplicate Multiplicities
- Any witness $(i, j, k)$ at receiver $x_i = t$ falls into one of four disjoint value patterns: (i) pairwise distinct $(t, y, z)$ (Layer 2); (ii) $(t, t, t)$ ($3t \equiv 0$, needs $c_t \ge 3$ for strict); (iii) $(t, t, y)$ with $y \ne t$ ($2t+y \equiv 0$, needs $c_t \ge 2 \land c_y \ge 1$ for strict); (iv) $(t, y, y)$ with $y \ne t$ ($t+2y \equiv 0$, needs $c_y \ge 2$ for strict).
- **Even $M = N^4$ dual roots:** When $N$ is even, $t + 2y \equiv 0 \pmod M$ has two solutions $y_1 = (M-t)/2$ and $y_2 = y_1 + M/2$ for even $t \ge 2$ (and $0, M/2$ for $t=0$). Splitting the Layer 1 probes by $w \in \{0, 1, 2\}$ ($t+2y-wM=0$ and $2t+y-wM=0$) guarantees every head matches **at most one** label $y \in [0, M-1]$.
- **Singleton & 2-symbol supports ($|U| \le 2$):** Partition disjointness of $(T_\nu, Y_\nu, Z_\nu)$ forces $K(t, y, y) = K(t, t, z) = 0$ identically, so $d_y = b_y = 0$, $Y = C$, and Layer 2 outputs $\beta_t$.
- **Skewed multiplicities:** For all $1 \le c_y, c_z \le N \le B$, $w(y, z) = 2^{l - j_0 + 1} - 1 \in [B/(2\max), 2B/\max]$, so $c_z w(y, z) \le 2B$ caps repeated false partners while $\max(c_y w, c_z w) \ge B/2$ forces some $d_{y_0} \ge BR/108$ alongside $d_t = 0$, giving $A_t \ge NBR/108$ even when the unique extremizer has multiplicity $1$.

### 2.4 Moments of Bad Differences & Carry/Subspace Geometry
- **Carry set $\Theta$:** Telescoping $\sum_{i=0}^{d-1} \theta_i b^i = wM$ implies all $3^d$ vectors $\theta$ are distinct and $t+y+z \equiv 0 \pmod M \iff v(t)+v(y)+v(z) \in \Theta$ (unique matching $\theta$). Since $v(t)_i + v(y)_i + v(z)_i - \theta_i \in [-(3b-1), 3b-1]$ and $p > 10b$, nonzero differences stay nonzero mod $p$.
- **Subspace-rank lemma (line 64):** For fixed $(t, y, \theta)$, distinct $z \in U$ give distinct $u_z = v(t)+v(y)+v(z)-\theta \pmod p \in \mathbb F_p^d$. Any subspace $W \le \mathbb F_p^d$ of dimension $r$ projects injectively onto $r$ basis columns, each taking $\le b$ values as $v(z)_i$ varies, so $|V| \le b^r$. Thus $|V| > b^a \implies r \ge a+1$ (and empty for $a \ge d$), yielding $\Pr[X > D] \le \binom{N}{a} p^{-a} \le N^a p^{-a} < (2N)^{-30}$.
- **Tail bounds:**
  - Color lower tail: $\mathrm{Bin}(R, 2/27)$, $\Pr[< R/54] \le \exp(-R/48)$ (exact KL rate $0.03152 > 1/100$).
  - Randomized chord bound: $Z_m = X'_m / D \in [0, 1]$ independent across $FR$ trials, $\mu = \mathbb E[\sum Z_m] \le \eta R/(100D)$; $e^s \le 1 + (e-1)s$ gives $\Pr[\sum X'_m > \eta R] \le \exp(-(1 - (e-1)/100)\eta R / D) < \exp(-0.98 \eta R/D)$.
  - Deterministic exponential moment bound: $\Pr[\mathrm{Bin}(FR, 1/p) > \eta R/N] \le (e\mu/k)^k \le (e/100)^{\eta R / N}$ holds for arbitrary real $k = \eta R/N > 0$.
  - Including all pairs $(\theta, z)$ with $v(t)+v(y)+v(z) \ne \theta$ simultaneously controls false triples (Property 2) and accidental cross-$\theta$ hits on true triples ($K \le (1+\eta)R$).

### 2.5 Finite Code Irreducibility & Tagged Triple Extraction
- **Behrend tags (line 103):** In $[0, b_0-1]^{d_0}$ ($d_0 = \max(3, \lceil\sqrt{\ln(2s)}\rceil)$), Pigeonhole yields a squared-norm sphere of size $\ge b_0^{d_0}/(1 + d_0 b_0^2) \ge s$. Base-$3b_0$ encoding $a(v) = D_0 + \sum v_m (3b_0)^m$ lies in $[D_0, \frac{4}{3} D_0) \subset [D_0, 2D_0)$ and has **no carries** in $v^{(1)}+v^{(2)}+v^{(3)} = 3 v^{(4)}$ (digits $\le 3(b_0-1) < 3b_0$). Strict convexity of $\|\cdot\|_2^2$ forces $v^{(1)}=v^{(2)}=v^{(3)}=v^{(4)}$.
- **Tagged triple extraction in $J u_y u_z$:** In $q_t^2 k_y k_z$ at depth $4A + 2wp$:
  $$Q(-a_{i_1} - a_{i_2} + \sigma_3 a_{i_3} + \sigma_4 a_{i_4}) = \big(h'_{\nu_1}(t)+h'_{\nu_2}(t)+2h_{\nu_3}(y)+2h_{\nu_4}(z)\big) - 2wp \in [-4p, 6(p-1)] \subset (-Q, Q)$$
  for $Q = 8p$, forcing both sides to zero. Sign patterns $(\sigma_3, \sigma_4) = (-1, -1)$ give negative sum; $(+3, +3)$ gives $> 6D_0 - 4D_0 = 2D_0 > 0$; mixed patterns give $a_{i_1}+a_{i_2}+a_{i_3} = 3a_{i_4}$ (or $3, 4$ swapped), forcing $i_1=i_2=i_3=i_4=(\nu, j)$ and $2(h'_\nu(t)+h_\nu(y)+h_\nu(z)) = 2wp$. Summing over $w \in \{0, 1, 2\}$ yields exactly $w(y, z) K(t, y, z)$ (and $0$ when $y=z$).
- **Linear depths & `windows.md` dependencies:** All monomials of $u_y$ have depth in $(1.95 A, 2.05 A) \subset [1.9A, 2.1A]$ (so constant and linear terms miss $4A+2wp$, and cubic terms have depth $> 5.85A > 4A+4p$). Independent expansion confirms $P_y = 2N^2 - 2N^2 u_y + 2NF_1 + N^2 u_y^2 - 2Nu_y F_1 + 2F_1^2 - NF_2$, $\sum_y c_y P_y = 2N^3$, and $[G^0](JP_y) = 2D_t - 2Nd_y = b_y$. Cauchy's estimate on $|z| = 1/(4U_0)$ confirms `windows.md`'s degree-$\ge 3$ tail bound $< 233 N^2 U_0^3 < 300 N^2 U_0^3$.

### 2.6 Rounding Arithmetic & `FullHead.head` Exact Match
- `FullHead.head` in [FullHead.lean](../../../work/FullHead.lean#L14-L17) matches lines 143–145 tick-for-tick, including `Int.floor` toward $-\infty$ and totalized division `0 / 0 = 0` for empty Layer 1 probes.
- **Layer 1 count recovery:** For $1 \le c \le N$, $\lfloor S/c \rfloor (N!-1)/S = N!/c - 1/c - r(N!-1)/(cS)$ ($0 \le r < c$). For $c = 1$, $r = 0$ gives $N!-1$; for $c \ge 2$, $1/c + r(N!-1)/(cS) \in (0, 1/2 + N!/S) \subset (0, 1)$ since $\log_2 S \ge 16 A \log_2 G > 128000 N \log_2 N > 1 + N \log_2 N \ge \log_2(2N!)$. Flooring gives $N!/c - 1$, summing over $c$ hits to $N! - c \ge N! - N \ge 3 > 0$, strictly separated from empty $0$. Self-copy error is $(S \bmod c)t/S < NM/S < 1/2$.
- **Layer 2 error budget (eq. 4):** With $(3/2)^{21}/16 = 311.743 < 312$, $|C+1| \le 1872 N G^{4A+4p} + 1 \le 2000 N G^{4A+4p}$, $G \lambda_i \in \mathbb Z$ (since $2^{i+4} \le 2^{25} \mid 2^{60}$), and $C \in \mathbb Z$. The four error contributions sum to $< 10^{-13}/N \ll 1/(200N)$ for all $N \ge 3$.

### 2.7 Hidden Widths & `PosFree.fixed` / `TraceWords.Fits` Compliance
No hidden widths exist:
- **Layer 1:** `embed` = 3 coords `(1, x, x^2)`, `Q/K` inner dim = 3, 7 heads writing to 8 disjoint output slots (Head 0: count + copy; Heads 1..6: six probe counts), `act_1` outputs 6 coords `(1, t, t^2, \hat q_t, \hat k_t, \beta_t)`.
- **Layer 2 ($N \ge 3$):** Head 0 (rank-1 score $-\hat q_t \hat k_y$) writes to $22 \times 2 = 44$ slots; Head 1 (rank-3 score $-(\log_2 S+1)(t-y)^2$) writes $\beta_t$ to slot 44; Heads 2..6 are identically zero. Width = $\max(8, 45) = 45$, heads = 7.
- **Layer 2 ($N \ge 2048$):** Head 0 writes to 2 slots ($\sigma = \pm 1$, $\lambda = 256/(N^2 B R)$); Head 1 writes to slot 2. Width = $\max(8, 6, 3) = 8$.
- **Grid & magnitudes:** Every entry of `embed, Q, K, V, project, score, coord, raw, step` lies on $\frac{1}{S}\mathbb Z$, all scores are nonpositive, max magnitude is $O(M^2 \log_2 S) = \mathrm{poly}(N)$ (at most $N^{10+o(1)}$), and total bit length including integer part is $O(\log S)$.

---

## 3. Exponent-Reduction Investigation & Unconditional Paradigm Barriers

We investigated whether either main exponent ($1$ randomized, $2$ deterministic) can be reduced, and established two tight lower bounds plus a deterministic subpolynomial sharpening:

### 3.1 Barrier 1: Section 1 Deterministic Interface Requires $p \cdot T_{\text{tot}} = \Omega(N^2/\eta^2)$
For **any** deterministic family $K = \sum_{\nu=1}^{T_{\text{tot}}} w_\nu K_\nu$ of mod-$p$ tests (arbitrary hash functions $h'_\nu, h_\nu: [M] \to \mathbb Z/p\mathbb Z$, arbitrary positive weights $w_\nu$) satisfying Properties 1–2 on $M = N^4$:
- **Case 1** ($\exists \nu$ or all $\nu$ with $\eta R / w_\nu \le N-3$, unweighted $k = \lfloor \eta R \rfloor \le N-3$): Every colliding $Y_\nu, Z_\nu$ bucket has size $\le k + 1$, else an adversary places $k+1$ false elements of that bucket into $U$ ($|U| = k+3 \le N$), violating Property 2. Hence each test hits $\tau_\nu \le 2p^2(k+1)^2$ true triples, forcing $p \cdot T_{\text{tot}} = \Omega(M/\eta) = \Omega(N^4/\eta)$.
- **Case 2** ($\max w_\nu \le \eta R/(N-2)$, unweighted $\eta R > N-3$): Covering $R/54$ weighted hits forces $T_{\text{tot}} \ge (N-2)/(54\eta) = \Omega(N/\eta)$. Averaging Property 2 over all $(N-2)$-subsets bounds total hits $\sum_\nu w_\nu H_\nu \le 2\eta R M^3/N$. Within each residue triple $r_1+r_2+r_3 \equiv 0 \pmod p$, true triples satisfy $\le (|T||Y||Z|)^{2/3}$; applying Hölder twice gives
  $$\frac{R}{54} M(M-3) \le 2^{1/3} p^{2/3} (T_{\text{tot}}\max w_\nu)^{1/3} \left(\frac{2\eta R M^3}{N}\right)^{2/3} \implies p^2 T_{\text{tot}} = \Omega\!\left(\frac{N^3}{\eta^3}\right).$$
  Multiplying by $T_{\text{tot}} = \Omega(N/\eta)$ gives $p \cdot T_{\text{tot}} = \Omega(N^2/\eta^2)$.

### 3.2 Barrier 2: Arbitrary Degree-$m$ Taylor-Extracted Kernels (Even Signed/Complex)
Let $K(t, y, z) = [G^0](J q_t^m k_y^a k_z^{m-a})$ be **any** Taylor-extracted kernel of degree $m \ge 2$ and exponent span $L$ (so $\log_2 S = \Omega(m L \log G)$), allowing arbitrary real/complex signed weights and $O(1)$ heads. By $(2mL+1)$-point DFT on the circle, the $M \times M$ slice $A_t(y, z) = K(t, y, z)$ has $\operatorname{rank}(A_t) \le 2mL + 1$. Set $B_t = P_t^T A_t$ where $P_t(y, z) = [y+z \equiv -t \bmod M]$, so $|B_t(y, y)| \ge c_0$:
- **Deterministic:** If $|\sum_{z \in S} B_t(y, z)| \le \eta$ for every $y$ and every $N$-subset $S \not\ni y$, then in every row at most $N$ positive and $N$ negative off-diagonal entries exceed $\eta/N$ (with fourth-power sum $\le 2\eta^4$), and the remaining $M - 2N$ entries contribute $\le M(\eta/N)^4 = \eta^4$ (for $M = N^4$). Thus $\|B_t \circ B_t\|_F^2 = O(M)$ while $\operatorname{Tr}(B_t \circ B_t) = \Omega(M)$, so
  $$\operatorname{rank}(A_t)^2 \ge \operatorname{rank}(B_t \circ B_t) \ge \frac{(\operatorname{Tr}(B_t \circ B_t))^2}{\|B_t \circ B_t\|_F^2} = \Omega(M) = \Omega(N^4) \implies \log_2 S = \Omega(mL) = \Omega(N^2).$$
- **Randomized:** On a random $U$ of size $N$, bounding the typical false-sum variance $\frac{N}{M}\sum_{z \ne y} B_t(y, z)^2 \lesssim \eta^2$ gives $\|B_t\|_F^2 \lesssim \eta^2 M^2 / N$ (and similarly for $B_t \circ B_t$ under mixed signs), forcing $\operatorname{rank}(A_t) = \Omega(N/\eta^2)$, hence $\log_2 S = \Omega(N)$.

### 3.3 Deterministic Subpolynomial Improvement: $N^2 \cdot 2^{\Theta((\log N)^{2/3})} \to N^2 \cdot 2^{O(\sqrt{\log N})}$
Take $R = \lceil 6\eta^{-1} N \rceil$ distinct primes $p_1 < \dots < p_R$ in $[P_0, 2P_0]$ with $P_0 = \Theta(\eta^{-1} N \log N)$ (so $p_1 > (3N^4)^{1/4}$), and test $t + y + z - wM \equiv 0 \pmod{p_\nu}$ directly for $w \in \{1, 2\}$ ($F = 2$, no digit decomposition or carry set $\Theta$). Every nonzero $|\Delta| \le 3N^4$ has at most $3$ prime divisors $\ge p_1$, so for every $t, y \in U$ the total false hits across all $z \in U$ and $w \in \{1, 2\}$ is deterministically $\le 2 \cdot 3 N = 6N \le \eta R$ with **no** probabilistic union bound on false collisions (only a deterministic 3-coloring for the $M^2$ true triples). To handle heterogeneous primes $p_\nu$ in Section 3, split each index by $w_{\text{wrap}} \in \{0, 1, 2\}$ and shift the $q_t$ exponent to $-A - Q a_i + w_{\text{wrap}} p_\nu - h'_\nu(t)$ with $Q = 8 p_R$ and **single-term** $J = G^{4A}$. Then $s = 6(l+1)R = O(N \log N)$, $D_0 = N \cdot 2^{O(\sqrt{\log N})}$, and $\log_2 S = O(p_R D_0 \log N) = N^2 \cdot 2^{O(\sqrt{\log N})}$.

---

## 4. Summary of Independent Exact Combinatorial Tests

All tests in [audit_hashes.py](audit_hashes.py) and [audit_posfree_and_barriers.py](audit_posfree_and_barriers.py) use exact integer / rational arithmetic and independent guarded integer alternating-series enclosures for $\lfloor S e^{-a/b} \rfloor$ (full output in [tests.txt](tests.txt)):
1. **Digit vectors & carries $\Theta$:** Exhaustive verification on $M \in \{9, 16, 27, 81\}$ ($531{,}441$ triples at $N=3, M=81, b=4, d=4$): $|\Theta| = 3^d$ distinct, exact iff, max difference coordinate $\le 3b-1$.
2. **Subspace-rank lemma & moments:** Exhaustive enumeration over all $11^4 = 14{,}641$ vectors $\alpha \in \mathbb F_{11}^4$ across 54 $(t,y,\theta)$ slices: exact rational $\mathbb E[X] = |\text{diffs}|/p$, $X > b^a \implies \operatorname{rank} \ge a+1$, $\Pr[X > b^a] \le \binom{N}{a} p^{-a}$; global union bound verified up to $N = 2^{340}$ ($C_{\text{det}}=4$, $C_{\text{rand}}=10$ hold for all $N \ge 3$).
3. **Behrend tag irreducibility:** Exhaustive $s^4$-tuple verification for $s \in \{1, 2, 4, 8, 16, 25\}$ (up to $390{,}625$ quadruples).
4. **Weighting $w(y,z)$ & symbolic Laurent extraction:** Exact bounds for all $1 \le c_y, c_z \le N \le 64$; exact sparse polynomial verification of $[G^0](JP_y) = b_y$, $\sum c_y P_y = 2N^3$, linear depths in $(1.95A, 2.05A)$, and $\|P_y\|_1 \le 14N^2(1+U_1)^2$ on both generic and failed ($\alpha_\nu \equiv 0$) hash families.
5. **Scale coverage & integrality:** Verified for every $3 \le N \le 5000$ (22 scales + large-$N$ single scale $\lambda = 256/(N^2BR)$ + $G \lambda_i \in \mathbb Z$).
6. **Layer 1 exact `FullHead.head`:** Exhaustive across 956 multiset/mode cases (odd & even $M$, including dual-root $M=16$ and $M=81$, empty probes $0/0=0$, count recovery $N!-c$, self-copy, reuse & strict $\beta_t$).
7. **Literal 2-layer `PosFree.Model` + `TraceWords.Fits`:** Full 1-to-1 simulation of `PosFree.fixed` (`W=45, H=7`, all 44 packed slots + copy head + 5 zero heads, certifying every matrix/projection/score/coord/raw/step entry lies on $\frac{1}{S}\mathbb Z$ with nonpositive scores) on all 10 $N=3, M=3$ multisets (both Reuse & Strict) plus literal failed-hash verification of $1-N \le Y-C \le 1$.
8. **Distinct-primes alternative & DFT rank identity:** Exact symbolic verification of shifted single-term $J = G^{4A}$ with heterogeneous primes, exhaustive prime-divisor cap ($\le 3$) for $N=3, 4$, and exact DFT rank decomposition of $[G^0](J q_t^2 k_y k_z)$.
