# Referee Audit of `rigidity.md` (Rank-Descending Lower Bound for Match3)

Audited files:
- [rigidity.md](../../Columns/rigidity.md)
- [hybrid.md](../../Columns/hybrid.md)
- [actual.md](../../Columns/actual.md)

Independent exact verification script (all 7 rational/combinatorial suites pass):
- [test_rigidity_audit.py](test_rigidity_audit.py)

---

## 1. Executive Verdict

**Verdict: SOUND (no fatal mathematical bugs), with minor expository gaps to tighten and genuine asymptotic strengthenings available.**

Every core step of the rank-descending proof in [rigidity.md](../../Columns/rigidity.md) holds up under adversarial scrutiny, including wrong passing certificates, the $s=1$ base case, the unbounded real-valued extension $P_I$ on $E_s$, the $\gamma_2$ parity norm of subset-inversion indicators, and non-circularity of the induction constants.

We also prove:
1. **A strictly stronger bound for all $r \ge 1$**:
   $$J^2 U^2 (H_2 m_2 + 1) L \big(1 + H_2 k \log_2(2N)\big)^{r-1} = \Omega_r(N),$$
   which drops $k$ from $B$ for all $r \ge 1$ (not just $r=1$), drops $(\log_2(2N))^{r-1}$ at $k=0$, reduces $H_2(m_2+1)$ to $H_2 m_2 + 1$, eliminates $2^{H(1/8)t_s}$ from eq. (4) via a Hamming-ball sum-swap identity, and cuts the $r$-dependence of $l_s$ from $\prod (2s+1)(s+1) \sim 2^r(r!)^2$ to $3^{r-1}(r+1)!/2$.
2. **A four-obstruction barrier against removing the $t$-loss per rank inside this proof paradigm**, together with an explicit **Canonical $O(R)$-Constraint LP Cell Witness + $m$-th Moment** construction testing the limit of decoupling target subsets from the global face label.

---

## 2. Adversarial Audit of the Five Critical Areas

### 2.1 Quantifiers for Wrong Guesses
**Status: Sound (two minor clarifications recommended).**

Fix a stage $s > 1$ and any description $D = (\mathcal{C}, \phi)$ consisting of a pivot certificate $\mathcal{C}$ and face label $\phi$. On any input $(x,y) \in E_s^c$ (where $\mathcal{R}(s, l_s)$ holds on the full $T H_2 \times N$ matrix $W$):
- **Invalid certificate $\mathcal{C}$**: If any named $s \times s$ submatrix of $W_P$ is singular (which automatically catches repeated pivot rows), or if $\mathcal{C}$ is syntactically invalid (non-disjoint column blocks or out-of-range indices), the predictor outputs a fixed default sign vector $v_0 \in \{-1,+1\}^{t_s}$. Setting $f_I(A; x,y) \equiv \prod_{i \in I} v_{0,i}$ for all $A$ (equivalently forcing $B(x,y)=\varnothing$) makes every nonempty-$S$ Möbius term vanish identically ($\sum_{A \subseteq S} (-1)^{|S|-|A|} = 0$), so $P_I(x,y) = \prod_{i \in I} g_{D,i}(x,y)$ holds everywhere on invalid certificates.
- **Wrong but passing certificate $\mathcal{C}$**: Even if $\mathcal{C}$ names a different $s$-row subset $P$ than the planted basis, or $\phi$ is a wrong/out-of-range face label, $\mathcal{R}(s, l_s)$ guarantees a rank-$\le s$ fit $F$ differing from $W$ in $\le l_s$ entries per row. At most $s l_s$ of the $2(s+1)l_s + 1$ pairwise column-disjoint minors touch a corruption in $P$; thus at least one named minor has $F_{P,M} = W_{P,M}$ nonsingular, forcing $\operatorname{rank}(F_P) = s$. Hence every row $F_{(i,h)}$ is a unique linear combination $\alpha_{(i,h)} F_P$. At most $(s+1)l_s$ disjoint minors touch a corruption in $P$ or row $(i,h)$, so at least $(s+1)l_s + 1$ minors yield the exact $\alpha_{(i,h)}$ (strict majority). Thus $e_{(i,h)} = W_{(i,h)} - \alpha_{(i,h)} W_P$ has $|\operatorname{supp} e_{(i,h)}| \le (s+1)l_s$, and the union $B(x,y)$ over all $(i,h) \in [t_s] \times [H_2]$ has $|B(x,y)| \le (s+1) l_s H_2 t_s = K_s$. Truncated Möbius inversion is therefore **exact** ($P_I = \prod_{i\in I} g_{D,i}$) on all of $E_s^c$, for every $D$ (right or wrong).
- **Clarifications needed**:
  1. Explicitly state that "invalid certificate" includes syntactic invalidity (non-disjoint named column blocks) and specify $f_I(A)$ constant (or $B=\varnothing$) on invalid certificates.
  2. Explicitly state that at stage $s$, "outside senders" means $[N] \setminus [t_s]$ (or all $[N]$), **not** $[N] \setminus [T]$—otherwise reading all $T$ target records would cost $T J$ instead of $t_s J$ in $\gamma_2(P_I)$. Because $W_{(i,h),j} = \sum_{p\in P} \alpha_{(i,h),p} W_{p,j} + e_{(i,h),j}$ holds for all $j \in [N]$, treating the unused $T - t_s$ targets as ordinary outside senders works verbatim (verified in Test 7 of [test_rigidity_audit.py](test_rigidity_audit.py)).

### 2.2 Definitions and Edge Cases at $s = 1$
**Status: Sound.**

- **Rank-0 and zero-column edge cases**: Under $\mathcal{R}(1, l_1)$ on strictly positive $W \in \mathbb{R}_{>0}^{TH_2 \times N}$ with $4 l_1 + 1 \le N$, every row of the fit $F = u v^\top$ agrees with $W > 0$ on at least $N - l_1 \ge 3 l_1 + 1 \ge 1$ entries. Hence $F$ cannot have rank $0$, every $u_i \ne 0$, and every column $j$ with $v_j = 0$ is already counted among the $\le l_1$ corruptions of the reference row $i_0$ (since $F_{i_0, j} = 0 < W_{i_0, j}$). On the first $4 l_1 + 1$ columns, at most $2 l_1$ columns have a corruption in row $i_0$ or row $i$; the remaining $\ge 2 l_1 + 1$ columns have $W_{i,j}/W_{i_0,j} = u_i/u_{i_0}$ (strict majority), and $|\operatorname{supp} e_i| \le 2 l_1$.
- **Structural unity**: Section 2 is literally the $s = 1$ case of Section 3: a $1\times 1$ minor is nonsingular iff its entry is nonzero, so strict positivity of $W$ guarantees that target $1$ and the first $2(1+1)l_1 + 1 = 4 l_1 + 1$ columns **automatically** certify $s = 1$ with zero guessing. Without positivity, the fixed-column $s=1$ rule breaks (Test 1b).
- **Fallback on $E_1$**: For $r \ge 2$, on $E_1$ no strict majority ratio need exist; Section 4 line 57 supplies a fixed fallback scalar (e.g., $\alpha = 1$), keeping $[S \subseteq B]$ and $f_I(A)$ total deterministic functions everywhere.
- **Triviality when $4 l_1 + 1 > N$**: If $k = 0$ then $4 l_1 + 1 = 1 \le N$; if $k \ge 1$ then $4 l_1 + 1 > N \implies k = \Omega_r(N) \implies U^2 = \Omega_r(N^2) = \Omega_r(N)$, so (1) holds trivially (even after dropping $k$ from $B$).
- **Randomized $r = 1$ case (Section 2)**: Reference rows (target $1$ per head) and the first $4k+1$ senders are fixed public indices (no guessing); reading them adds $O(kJ) \le O(U t J)$ to eq. (4) of [hybrid.md](../../Columns/hybrid.md), and the face count in $\mathbb{R}^{H_2(m_2+1)}$ costs $O(H_2(m_2+1) L)$ bits, confirming that $k$ drops from $B$ at $r=1$ with marginal success $2/3$.

### 2.3 Bad Mass Outside Restricted Support
**Status: Sound (and sharpenable by $2^{H(1/8)t_s}$).**

- **Pointwise blowup on $E_s$**: Expanding $P_I = \sum_{|S|\le K_s} \sum_{A \subseteq S} (-1)^{|S|-|A|} [S \subseteq B] f_I(A)$ yields $\sum_{j=0}^{K_s} \binom{N'}{j} 2^j \le \sum_{j=0}^{K_s} \binom{K_s}{j} (2N)^j = (1+2N)^{K_s}$ terms of magnitude $\le 1$. Thus $|P_I| \le (1+2N)^{K_s}$ everywhere (and for $K_s > N$, truncating at $N$ gives $3^N \le (1+2N)^N$). This exponential blowup is tight up to constants in the exponent: for $f_I(A) = (-1)^{|A|}$ and $|B| = N$, $|P_I| = \big|\sum_{j=0}^{K_s} \binom{N}{j}(-2)^j\big| = \Theta(\binom{N}{K_s} 2^{K_s})$ (Test 3b).
- **Spectral pairing for unbounded real $P_I$**: For $|I| \ge t_s/32$, fixing blocks outside $I$ leaves a submatrix $M$ of $P_I$ with $\gamma_2(M) \le \gamma_2(P_I)$. The pairing identity
  $$\left|\mathbb{E}_{\mu^{\otimes |I|}}\Big[\Big(\prod_{i\in I}\tau_i\Big) M\Big]\right| = \frac{|\langle \Psi^{\otimes |I|}, M \rangle_F|}{B_{\rm blk}^{2|I|}} \le \frac{\|\Psi^{\otimes |I|}\|_{\rm op} \cdot B_{\rm blk}^{|I|} \gamma_2(M)}{B_{\rm blk}^{2|I|}} \le 2^{-d|I|/2}\gamma_2(P_I)$$
  uses only $\|UV^\top\|_* \le \|U\|_F \|V\|_F \le B_{\rm blk}^{|I|} \gamma_2(M)$ and **never requires $\|M\|_\infty \le 1$**.
- **Extension error and low-order terms**: Writing $\mathbf{1}_{E_s^c} = 1 - \mathbf{1}_{E_s}$ adds at most $\delta(1+2N)^{K_s}$ per error pattern $\sigma$ after averaging over $2^{t_s}$ subsets $I$. Low-order terms ($|I| < t_s/32$) use $\mathbb{E}|P_I| \le 1 + \delta(1+2N)^{K_s}$, contributing at most $2^{-(1-H(1/32))t_s} + \delta(1+2N)^{K_s}$ per $\sigma$. Summing over $\le 2^{H(1/8)t_s}$ error patterns gives $2^{-t_s/5} + 2^{H(1/8)t_s + 1}\delta(1+2N)^{K_s}$ for $d \ge 256$ and $t_s \ge 18$, matching eq. (4) of [rigidity.md](../../Columns/rigidity.md).
- **Zeros of $\Psi$**: Where $\Psi(x,y) = 0$, $\mu(x,y) = 0$ and $\mu(x,y)\tau(x,y) = 0 = \Psi(x,y)/B_{\rm blk}^2$; eq. (3) of [rigidity.md](../../Columns/rigidity.md) holds on all of $B_{\rm blk}^T \times B_{\rm blk}^T$ without invoking $\mathcal{R}(r,k)$.

### 2.4 Parity Norm of Indicators
**Status: Sound (crucial "expand first" subtlety verified).**

- **First-layer comparison norm ([hybrid.md](../../Columns/hybrid.md), eq. (2))**: On the $T$-block domain of Section 4 ($2 T n \le N$, $u = \lfloor n/4 \rfloor$), Alice and Bob each have $2 u T \le N/4$ bits, so the union of Alice's and Bob's threshold values has size $\le 2^{N/4 + 1}$, giving integer ranks of bit-length $r_{\rm rank} \le N/4 + 1 < N + 2$. By prefix matching (verified explicitly in Test 4c), $\gamma_2(\mathbf{1}[a > b]) \le r_{\rm rank} \le N+2$ and $\gamma_2(\mathbf{1}[a \ge b]) \le N+3$, so each quantization interval indicator has $\gamma_2 \le 2(N+3)$. Disclosing the $a$ input choice bits ($2^a$ cases) and summing over $2^{a H_1 m_1 p_1}$ quantized output tuples gives $\gamma_2(h) \le 2^{a(1 + H_1 m_1 p_1)}(2N+6)^{a H_1 m_1} \le 2^{3 a J}$ for any bounded function $h$ of $a$ specified first-layer records (and similarly via $O(aJ)$-bit partial-sum rectangles for internal-grid layer 1).
- **Why "expand first" and joint evaluation of $T_{S,A}$ are essential**: For each fixed pair $(S, A)$ with $|S| \le K_s$ and $A \subseteq S$, the single term $T_{S,A}(x,y) = (-1)^{|S|-|A|} [S \subseteq B(x,y)] f_I(A; x,y) \in \{-1, 0, +1\}$ is evaluated **jointly** as ONE function of the $a \le t_s + O_r(1+k) + |S| = O_r(U t_s)$ first-layer records (the $t_s$ targets, the $O_r(1+k)$ named rows/columns, and $S$). Crucially, one must **not** factor $[S \subseteq B] = \prod_{j\in S}[j \in B]$ and bound each factor's $\gamma_2$ separately—that would re-charge the $t_s$ target records $|S|$ times, inflating the exponent to $O_r(U t_s^2 J)$ and breaking the cancellation of $t_s$ in $C_r U t_s J \le d t_s / 128$. Applying eq. (2) once per expanded term $T_{S,A}$ and summing over $(1+2N)^{K_s}$ terms gives $\log_2 \gamma_2(P_I) \le K_s \log_2(1+2N) + C_1 O_r(U t_s) J \le C_r U t_s J$.

### 2.5 Exact Exponent, Constants, and Non-Circularity
**Status: Sound.**

- **Analytic & concentration constants** (verified in Test 4d):
  - Markov inequality in [hybrid.md](../../Columns/hybrid.md) line 63: $D \le \frac{1.98/200}{1 - 1/400} \approx 0.009925 < 0.04$.
  - $G, J$ spectrum: $J^\top G = J G^\top = 0$, $(G^\top G)^2 = 8 G^\top G$, $\operatorname{tr}(G^\top G) = 16 \implies \|G\|_{\rm op} = 2\sqrt{2}$, $\|J\|_{\rm op} = 4$ (Test 4b).
  - Entropy & Chernoff: $H(1/32) \approx 0.20062$, $H(1/8) \approx 0.54356$, $1 - H(1/32) - H(1/8) \approx 0.25581 > 1/5$; $D_{\rm KL}(1/8 \,\|\, 0.01) \approx 0.2996 > 0.29$.
- **Non-circularity of constants**: For fixed $r$, $l_s / k$ and $K_s / (U t_s)$ depend only on $r$, as do the description-length constant $C''_r$ and $\gamma_2$ constant $C_{\gamma, r}$. Choosing $c_0 < \min(c, 1/5)/4$ (e.g., $0.04$), then $C_r \ge \max(10 C''_r, 50)$ for $t_1 = \lceil C_r B \rceil$, then $C'_r \ge (2\kappa_r + 3)/c_0$ for $t_{s+1} = \lceil C'_r U \log_2(2N)\, t_s \rceil$ closes the induction from $\Pr(E_r) = 0$ down to $\Pr(E_0) \le 2^{-c_0 t_1} < 1$ without circularity (verified numerically in Test 6 for $r = 1,2,3,4$).
- **Exact exponent**: $T = t_r = \Theta_r(B (U \log_2(2N))^{r-1})$ and $C_{\gamma, r} U J > d/128 = \Omega(\sqrt{N/T})$ yield
  $$J^2 U^2 B \big(U \log_2(2N)\big)^{r-1} = \Omega_r(N).$$
  At $p_i = O(\log N)$, $k = N^{o(1)}$: $J, U, B \le W_{\rm cost} N^{o(1)}$, giving $W_{\rm cost}^{2+2+1+(r-1)} N^{o(1)} = W_{\rm cost}^{r+4} N^{o(1)} \ge \Omega_r(N) \implies W_{\rm cost} \ge N^{1/(r+4) - o(1)}$; at $H_2 = O(1)$, $U = N^{o(1)}$ gives $W_{\rm cost}^3 N^{o(1)} \ge \Omega_r(N) \implies W_{\rm cost} \ge N^{1/3 - o(1)}$.
- **Hidden $r$-constant**: Note that with eq. (2) of [rigidity.md](../../Columns/rigidity.md), $l_1 / k = \prod_{s=2}^r (2s+1)(s+1) \sim 2^{r-1}(r!)^2$, so the implicit constant in $\Omega_r(N)$ degrades as $2^{-\Theta(r^2 \log r)}$. Using the sharper column-deletion lemma (line 51) improves $l_1/k$ to $3^{r-1}(r+1)!/2$ (still $2^{-\Theta(r^2 \log r)}$ across $r-1$ steps, with a much smaller exponent).

---

## 3. Strengthened Theorem & Technical Improvements

We establish four rigorous improvements to [rigidity.md](../../Columns/rigidity.md) (all verified in Tests 3c, 5, and 6 of [test_rigidity_audit.py](test_rigidity_audit.py)):

### Theorem (Tightened Rank-Descending Bound)
In the deterministic exact setting of [rigidity.md](../../Columns/rigidity.md), for every fixed $r \ge 1$ and $k \ge 0$,
$$J^2 U^2 \,(H_2 m_2 + 1) L \,\big(1 + H_2 k \log_2(2N)\big)^{r-1} = \Omega_r(N).$$

**Proof of the four tightenings:**
1. **Shared denominator unknowns ($H_2(m_2+1) \to H_2 m_2 + 1$)**: Since all heads are stacked into one matrix $W$ with a single rank-$s$ fit, the denominator sums $X_{p,0} = \sum_{j \notin [t_s]} W_{p,j}$ do not depend on the head $h$, leaving only $s(H_2 m_2 + 1)$ dense real unknowns instead of $s H_2 (m_2 + 1)$.
2. **Dropping $k$ from $B$ for all $r \ge 1$**: At stage $s = 1$, there is no certificate guess (target $1$ and the first $4 l_1 + 1$ columns are fixed), so the description length at $s = 1$ is only $O(B_0)$ where $B_0 = (H_2 m_2 + 1) L$. Set $t_1 = \lceil C_r B_0 \rceil$. At stage $s \ge 2$, the certificate costs $O_r((1+k)\log_2(2N))$ bits (not $(1+k)L$, avoiding $k p_2$!) and the face label costs $O_r(B_0)$ bits. Since $t_2 = \lceil C'_r (1 + H_2 k \log_2(2N))\, t_1 \rceil$ satisfies $t_2 \ge C_r((1+k)\log_2(2N) + B_0)$ automatically (as $(1+H_2 k \log_2(2N)) \cdot B_0 \ge \frac{1}{2}((1+k)\log_2(2N) + B_0)$), the description length at every stage $s \ge 2$ is absorbed by $t_s/5$ with no $k$ in $B_0$.
3. **Dropping $(\log_2(2N))^{r-1}$ at $k = 0$**: Because $K_s = (s+1) l_s H_2 t_s = O_r(H_2 k t_s)$ vanishes at $k = 0$, the blowup factor $(1+2N)^{K_s}$ equals $1$ at $k = 0$, so $t_{s+1} = \lceil C'_r (1 + H_2 k \log_2(2N))\, t_s \rceil$ needs no $\log_2(2N)$ step multiplier when $k = 0$.
4. **Hamming-ball sum-swap identity (removes $2^{H(1/8)t_s}$ from eq. (4))**: Swapping the sum over the Hamming ball $\mathcal{B} = \{\sigma : \operatorname{wt}(\sigma) \le t_s/8\}$ inside the Möbius expansion gives the exact identity
   $$Q_{\rm ball} := \sum_{\sigma \in \mathcal{B}} \frac{1}{2^{t_s}} \sum_{I \subseteq [t_s]} \Big(\prod_{i\in I} \sigma_i \tau_i\Big) P_I = \sum_{|S|\le K_s} [S \subseteq B] \sum_{A \subseteq S} (-1)^{|S|-|A|} \mathbf{1}\big[\operatorname{dist}(g_D(A), \tau) \le t_s/8\big].$$
   Hence $|Q_{\rm ball}| \le (1+2N)^{K_s}$ pointwise, so $|\mathbb{E}[\mathbf{1}_{E_s} Q_{\rm ball}]| \le \delta (1+2N)^{K_s}$, while the low-order terms in $\mathbb{E}[Q_{\rm ball}]$ contribute at most $2^{-(1-H(1/32)-H(1/8))t_s}(1 + \delta(1+2N)^{K_s}) \le 2^{-t_s/5}(1 + \delta(1+2N)^{K_s})$. Thus eq. (4) tightens to
   $$2^{C''_r B_s}\big(2^{-t_s/5} + 2\delta(1+2N)^{K_s}\big).$$

---

## 4. Attempting to Avoid the $t$-Loss per Rank: New Construction & Four Obstructions

Can one eliminate the multiplicative $t_{s+1} / t_s = \Theta_r(H_2 k \log_2(2N))$ loss per rank to obtain $J^2 U^2 B = \Omega_r(N)$ (giving $W_{\rm cost} \ge N^{1/5 - o(1)}$ independent of $r$)?

### 4.1 Attempt via Canonical $O(R)$-Constraint LP Cell Witness + $m$-th Moment
In [rigidity.md](../../Columns/rigidity.md), every parity $P_I$ reads all $t_s$ targets (hence incurs $K_s = O_r(U t_s)$) because the face label $\phi$ depends on the full arrangement of all $t_s$ targets. We can break this coupling via a new geometric lemma (verified exactly over $\mathbb{Q}$ in Test 5b):

> **Lemma (Canonical $O(R)$-Constraint Cell Witness).** Let $a_1, \dots, a_M : \mathbb{R}^R \to \mathbb{R}$ be affine forms and $X^* \in \mathbb{R}^R$. Choose signs $\sigma_\ell \in \{\pm 1\}$ with $\sigma_\ell X^*_\ell \ge 0$, a maximal independent set of $q \le R$ zero forms $a_j(X^*) = 0$, and consider the compact homogenized max-slack LP in $(x, t, \delta) \in \mathbb{R}^{R+2}$:
> $$\max \delta \quad \text{s.t.}\quad \sum_{\ell=1}^R \sigma_\ell x_\ell + t = 1,\;\; a_j(x,t)=0\;(j\in Z),\;\; \sigma_\ell x_\ell \ge 0,\;\; t \ge \delta,\;\; \operatorname{sgn}(a_j(X^*))\, a_j(x,t) \ge \delta\;(j\notin Z).$$
> Because $(X^*, 1)/(\|X^*\|_1 + 1)$ is feasible with $\delta > 0$, an optimal vertex $(\hat{x}, \hat{t}, \hat{\delta})$ has $\hat{\delta} > 0$, $\hat{t} > 0$, is uniquely specified by at most $R + 1$ forms (hence $\le R+1$ witness targets $W_{\rm wit}$, costing $O(R L)$ bits), and $\hat{X} = \hat{x}/\hat{t}$ has the **exact same ternary sign** on all $M$ forms as $X^*$.

Using this witness, any parity $P_I$ for $|I| \le m_s$ reads only $I \cup W_{\rm wit}$, so $K_s(I) = O_r(U(m_s + R))$ and $|P_I| \le (1+2N)^{O_r(U(m_s + R))}$ independent of $t_s$. Applying Markov's inequality to $S^{m_s} = (\sum_{i=1}^{t_s} \tau_i g_{D,i})^{m_s}$ (even $m_s \ge R$) with $Q = t_s / m_s$ and the exact tuple bound $N(t, m, q) \le \binom{m}{q} t^m (m/t)^{(m-q)/2}$ (Test 5c) yields
$$\Pr\big[E_s^c \wedge S \ge \tfrac{3}{4} t_s\big] \le 2^{-(\frac{7}{16}\log_2 Q - 1) m_s} + 2^{-d m_s / 64} + (4/3)^{m_s} \delta_s (1+2N)^{C_r U m_s}.$$
Setting $m_{s+1} = \lceil \frac{C'_r H_2 k \log_2(2N)}{\log_2 Q} m_s \rceil$ gives
$$T = t_r = Q m_r = Q m_1 \left(\frac{C'_r H_2 k \log_2(2N)}{\log_2 Q}\right)^{r-1}.$$
Note that $Q / (\log_2 Q)^{r-1}$ is $\Omega_r(1)$ for every $Q \ge 2$ at fixed $r$ (minimized at $Q = e^{r-1}$, which only improves the $r$-constant when $r$ grows, not the asymptotic $H_2 k \log_2(2N)$ loss; making $\log_2 Q \ge H_2 k \log_2(2N)$ forces $Q = (2N)^{H_2 k} \gg N$).

### 4.2 Four Structural Obstructions to Avoiding the $t$-Loss per Rank
Any proof inside the current $\gamma_2$ / truncated-Möbius / union-bound-over-descriptions paradigm faces four coupled barriers:
1. **Local certificate fooling (Test 1c)**: Any rank-$s$ ($s < r$) certificate inspecting $q \ll N$ columns is fooled with 100% agreement by a rank-$(s+1)$ matrix whose $(s+1)$-th direction vanishes on those $q$ columns and is positive on all remaining $N - q$ columns, forcing $|B_{\mathcal{C}}| = N - q$. Hence single-stage local certification cannot control $|B_{\mathcal{C}}|$ on all $\mathcal{R}(r,k)$ inputs.
2. **Truncated degree-$K_s$ blowup (Test 3b)**: Any degree-$K_s$ function of $[j \in B]$ matching $f_I(B) = (-1)^{|B|}$ on $|B| \le K_s$ reaches $\Theta(\binom{N}{K_s} 2^{K_s}) = 2^{\Theta(K_s \log(N/K_s))}$ at $|B| = N$. Even adding $q$ public random test columns $\mathbf{1}[R \cap B = \varnothing]$ gives $\max_M e^{-qM/N}(2eM/K_s)^{K_s} = (2N/q)^{K_s}$, which still requires $q = \Omega(N)$ (violating the $\gamma_2$ budget $q J \ll d t_s$) to kill $\log N$.
3. **Spectral cancellation (Test 5a)**: For $\Psi$ orthogonal to degree $< d$, a low-$\gamma_2$ function $P$ matching $F$ on $E^c$ can satisfy $\langle \Psi, P \rangle = 0$ identically as soon as $\mu(E) \cdot \max_E |P| \ge 1$ (explicitly witnessed by $p(z) = 2|z|-1$ on $\{0,1\}^u$ with $E = \{|z|\ge 2\}$).
4. **Mode probability barrier**: For any distribution $\mu$ on $t$ Boolean outputs, $\max_v \Pr_\mu[F = v] \ge 2^{-t}$. Since a fixed description $D$ can output a constant vector $v$, no union bound over $\Pr[E_s^c \wedge g_D \approx F]$ on $t_{s+1}$ targets can prove $\Pr(E_s) < 2^{-t_{s+1}}$. Combining Obstructions 2–4 forces $t_{s+1} \gtrsim K_s \log(N/K_s) = \Theta_r(H_2 k \log(N/K_s)\, t_s)$.

*Conclusion on strengthening*: Removing the $(U \log_2(2N))^{r-1}$ factor would require a genuinely non-black-box departure from per-description $\gamma_2$ union bounds—e.g., an exact algebraic/rank method that avoids both truncated Möbius inversion and charging $\Pr(E_s)$ through constant-output-vulnerable union bounds.

---

## 5. Minor Editorial Fixes Recommended for `rigidity.md`
1. Line 55–67: Clarify that "outside senders" at stage $s$ means $[N] \setminus [t_s]$ (not $[N] \setminus [T]$), and that invalid certificates include non-disjoint named column blocks and set $f_I(A)$ constant (or $B = \varnothing$) in $P_I$.
2. Line 17 & 26: Drop $k$ from $B$ for all $r \ge 1$, replace $H_2(m_2+1)$ by $H_2 m_2 + 1$, and replace $(U \log_2(2N))^{r-1}$ by $(1 + H_2 k \log_2(2N))^{r-1}$.
3. Line 76: Note that swapping the Hamming-ball sum inside the Möbius expansion removes the $2^{H(1/8)t_s}$ factor from the bad-mass term in eq. (4).
