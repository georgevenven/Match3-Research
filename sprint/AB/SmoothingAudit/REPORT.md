# Independent Referee Audit of `sprint/Columns/smoothing.md` (Track A)

**Target document:** [smoothing.md](../../Columns/smoothing.md)  
**Regression suite:** [test_smoothing_audit.py](test_smoothing_audit.py) ([tests.txt](tests.txt))

---

## Executive Verdict

**Core Theorem: SOUND (no fatal flaw in Sections 1–6 or Section 8).**  
Every step of the main lower-bound proof—the Match3 hard family with independent counts (Section 2), the real-precision moving-cut dissociation compression via the 2D quotient maximum-volume basis (Section 3), the random-group signed-measure smoothing, overlap submeasure, marked-point geometric expansion, and telescoping/negative-letter expansions (Section 4), the common subspace assembly (Section 5), the decoupled Rademacher chaos / hypercontractive projection lower bound (Section 6), and the fresh-target 1-layer counterexample (Section 8)—checks out rigorously with valid quantitative constants.

**Required Repairs (non-fatal to the stated Theorem, substantive for model scope and Section 7):**
1. **Substantive scope overclaim (Section 1 line 25 & Section 7 line 179):** The claim that clearing the denominator of a second-layer normalized read puts it into (1) omits a required **layer-2 denominator / weight dynamic-range bound**. We give an explicit counterexample (an $L$-level alternating decision list with constant margin $\ge 1/2$ on a single layer-2 softmax read whose *every* additive threshold representation with gap $1$ requires weights $\ge 2 F_L = \Omega(\phi^L)$, super-polynomial for $L = \Theta(\log^2 N)$).
2. **Expositional contradiction in the randomized variant (Section 7 line 181):** *"Include the tape in the averaging after applying the small-space bound for each fixed tape"* is false as written because $\mathcal{S}_\omega$ depends on the tape $\omega$; the immediately following Yao fixing argument (*"choose one tape..."*) is the valid proof.
3. **Minor hygiene gaps:** Explicitly justify $|c_t| \le |\mathcal{Z}|N^a$ for the allowed constant term (used implicitly in $|G_t| \le O(n)N^a$ in Sections 6 and 7), clarify *"fixed positive denominator"* (fixed affine rule across addresses, strictly positive value on all actual inputs) and *"nonzero/positive scaling"*, and note the $s e^{-cR} \le O_K(R^{-K/2})$ assumption if Section 4's Lemma is read standalone.

**Sharper Exponent:** **YES — substantially.**  
- Pure parameter retuning of the *unmodified* proof already raises $\beta$ from $0.01$ to **$1/35 \approx 0.02857$** at $a=1$, **$1/67 \approx 0.01493$** at $a=5$, and $\sim \frac{1}{8a}$ (vs. $\frac{0.075}{a}$) for large $a$.
- Adding four clean, self-contained refinements—(i) decoupling quantizer outcome exponent $a_q$ from output magnitude/gap exponent $a_{\text{out}}$, (ii) Bessel/Parseval Frobenius error ($n^{3/2}$ instead of $n^2$), (iii) 3-uniform discrete quadratic B-spline counts $L_i = U_1 + U_2 + U_3 - 2$ (reducing $T = \Omega(s)$ to $T = \Theta(\sqrt{s})$, proved optimal via Hardy's inequality), and (iv) total-degree truncation on nonexceptional pairs—raises $\beta$ to **$0.03623$** at $a_{\text{out}} = 1$ (**$3.6\times$** larger) and **$0.05063$** at $a_{\text{out}} = 0$ (**$5\times$** larger, for arbitrary poly($N$) first-layer quantizers).
- However, $\beta \sim \frac{1}{8 a_{\text{out}}}$ (large $a_{\text{out}}$) is a **structural barrier** of the random-group finite-difference smoothing architecture.

---

## 1. Section-by-Section Verification of Proof & Quantitative Constants

### Section 2: Hard family with independent counts
- **Parameters:** $T = \lfloor N^{0.03}\rfloor$, $n = \lfloor N/(4T)\rfloor = \Theta(N^{0.97})$, $h = n^2$, $M = N^4$.
- **Room & wrap-around:** Total non-filler tokens $\le 2nT + 1 \le N/2 + 1 < N$ for $N \ge 3$, so filler $F = 30h$ has multiplicity $L_F \ge N/2 - 1 > 0$. Every symbol has signed representative in $[-11h+1, 30h]$, so any 3-sum has signed magnitude $\le 90h \le 5.625 N^2/T^2 \ll N^4 = M$, ruling out wrap-around mod $M$.
- **Both Match3 index conventions (distinct vs. repeated positions):**
  - Any triple using $F$ has sum $\ge 30h + 2(-11h+1) = 8h+2 > 0$.
  - $3t \le -30h < 0$; $2t + B \le -11h - n < 0$; $2t + A \le -17h + n - 1 < 0$; $t + 2A \le -4h + 2n - 2 < 0$; $t + 2B \ge 3h + 1 > 0$.
  - Remaining case $t_{uv} + A_i + B_j = (i-u) + n(j-v) + h(X_i - Y_j) = 0$: since $|(i-u) + n(j-v)| \le n^2 - 1 = h - 1 < h$, this forces $X_i = Y_j$, then $i = u$ and $j = v$.
  - $A_u, B_v, t_{uv}$ are three pairwise distinct symbols (all $4n+1$ possible data/filler symbols and $n^2$ targets are pairwise distinct) and $L_u, L'_v \ge 1$, so $\operatorname{sign} G_{uv} = x_u y_v$ holds on every realization under both conventions. **Verified.**

### Section 3: Dissociation compression at unknown real precision and moving cuts
- **Affine cut form (3):** Substituting $L_F = N - 1 - \sum L_i - \sum L'_j$ converts any normalized positive weighted mean test $\mathrm{Num}/\mathrm{Den} \gtrless \theta$ into the sign (including equality) of $c(t,\theta) + S(u - \theta v)$ where $u, v \in \mathbb{R}^{4n}$ are fixed across all $t, \theta$, and target-dependent numerator/denominator offsets enter solely via $c(t,\theta)$.
- **Minimal radius $\rho_w \ge 0$ (line 55):** $S(w)$ has finite support (size $\le (2T)^{2n}$), so $r \mapsto \sup_x \Pr[S(w) \in [x-r, x+r]]$ is a right-continuous step function reaching $1 \ge N^{-D}$. Hence $\rho_w = \min\{r \ge 0 : Q(w, r) \ge N^{-D}\}$ exists, scales homogeneously ($\rho_{\alpha w} = |\alpha|\rho_w$), and for $\rho_w > 0$ every interval of radius $< \rho_w$ has probability $< N^{-D}$.
- **Pairing bound (line 57):** Pairing $\{1,\dots,T\}$ as $(1,2),(3,4),\dots$ leaves at most one singleton (if $T$ is odd), so for $T \ge 2$ the pair probability is $2\lfloor T/2\rfloor / T \ge 2/3$. Combined with the independent $1/2$ sign choice, each chosen index independently retains a fair binary increment in its selected entry with probability $p \ge 1/3$. Conditioned on $l$ retained increments and all other randomness, pairwise separation $> 2\rho_w$ of all $2^k$ subset sums implies at most one of the $2^l$ outcomes falls in any closed interval of radius $\rho_w$ (valid also at $\rho_w = 0$, where pairwise separation $> 0$ means distinct subset sums and diameter $0$ means a point). Averaging gives $N^{-D} \le \mathbb{E}[2^{-l}] = (1 - p/2)^k \le (5/6)^k$, hence $k \le \frac{D \ln N}{\ln(6/5)} = O_D(\log N)$.
- **Outside indices & selected indices (line 57):** For $j \notin \{j_1,\dots,j_k\}$ and either sign $\tau$, appending $w_{j,\tau}$ keeps underlying indices distinct; maximality yields two distinct subsets within $\le 2\rho_w$, necessarily one containing $w_{j,\tau}$ and one not, giving $|w_{j,\tau} - \sum_{r=1}^k \eta_r a_r| \le 2\rho_w$ with $\eta_r \in \{-1,0,1\}$ (exact at $\rho_w = 0$). Putting both signs' coefficients for selected indices into the dictionary ($2k$ sums with $\{-1,0,1\}$ weights) yields deterministic error $\le (2n-k)\cdot T \cdot 2\rho_w \le 4nT\rho_w$ (0 at $\rho_w = 0$).
- **2D quotient maximum-volume basis (lines 59–63):** Since each address has $\le N^a$ relevant cuts (handling any endpoint convention via trichotomy $\{<,=,>\}$), the pooled cut set $W = \{u - \theta v\}$ over all $n^2$ addresses is finite ($|W| \le n^2 N^a$) and spans $V \subseteq \operatorname{span}(u, v)$ of dimension $\le 2$. All six cases of $(\dim V_0, \dim(V/V_0))$ work cleanly:
  - Notably, even if some $w \in \operatorname{span}(W_0)$ has $\rho_w > 0$ (which *can* happen when two zero-radius directions combine into a positive-radius sum—tested in `test_smoothing_audit.py`), expressing $w$ in the $W_0$-basis gives $\sum |c_{w'}|\rho_{w'} = 0 \le 2\rho_w$ and **zero** reconstruction error regardless of how large $|c_{w'}|$ is.
  - Likewise in the mixed case $(\dim V_0 = 1, \dim(V/V_0) = 1)$, lifting $w/\rho_w - \beta w_1/\rho_{w_1} \in V_0$ ($|\beta| \le 1$) gives an arbitrarily huge $c_0$ multiplying $w_0$, which multiplies $\rho_{w_0} = 0$ and error $0$, so total error is $|\beta| \cdot 4nT\rho_w \le 4nT\rho_w \le 8nT\rho_w$.
  - In $(\dim V_0 = 0, \dim V = 2)$, finiteness of $W_+$ guarantees attainment of the max-volume pair $(\tilde{w}_1, \tilde{w}_2)$ with $\tilde{w} = w/\rho_w$, and Cramer's rule gives $|\beta_1|, |\beta_2| \le 1$, hence $\sum |c_{w'}|\rho_{w'} \le 2\rho_w$ and error $\le 8nT\rho_w$.
- **Covering & union bound (lines 65–73):** Any comparison error at $(t, \theta)$ with $\rho_w > 0$ forces $S(w) \in [-c(t,\theta) - 8nT\rho_w, -c(t,\theta) + 8nT\rho_w]$, covered by $16nT + 1$ closed intervals of radius $\rho_w/2 < \rho_w$, each of probability $< N^{-D}$. Union over $n^2$ addresses, $\le N^a$ cuts, and $\le 2b \le 2N$ reads per summand gives failure probability $O(N^{4+a-D}) \le N^{-B}$ for $D = B + a + 5 = 11a + 25$ (independent of $b, N$). Worker multiplicity ($L_i \mathbf{1}_{x_i=\pm}$, $L'_j \mathbf{1}_{y_j=\pm}$, or $L_F = N - 1 - \sum L_i - \sum L'_j$) costs 1 coordinate in $\{-1,0,1\}$. Clipping to $[-N^a, N^a]$ yields entrywise correlation error $\le 2N^{a-B}$ per summand. **Verified.**

### Section 4: Signed measures, random groups, and marked-point expansion
- **Dissociated size bound (line 99):** Subset sums of $k$ vectors in $\{-1,0,1\}^d$ (with $k \le 2n$) lie in $\{-2n,\dots,2n\}^d$, giving $2^k \le (4n+1)^d \implies k \le \lceil(d+1)\log_2(4n+1)\rceil = s$. (Note: using $\{-k,\dots,k\}^d$ gives $O(d\log(2d))$, same exponent.)
- **Random group expectation without conditioning bug (line 101):** Crucially, for a fixed candidate dictionary $D$ ($|D| \le s$) with $m = n_1 + 2n_2$ potential signed columns outside $\operatorname{sspan}(D)$, the proof does *not* condition on $D \subseteq C_g$; it uses the inclusion $\{D_g = D\} \subseteq \mathcal{E}(D)$ ("group $g$ sees none of the $m$ missing columns"), where $\Pr[\mathcal{E}(D)] = (1 - \frac{1}{2R})^{n_1}(1 - \frac{1}{R})^{n_2} \le \exp(-m/(2R))$ by exact independence across all $n$ indices. Union bound over $\le (2n+1)^s$ candidates at threshold $m_0 = 10Rs\ln(2N)$ gives $(2n+1)^s(2N)^{-5s} \le (2N)^{-4s}$, so $\mathbb{E}[M_g] \le 10Rs\ln(2N) + 2n(2N)^{-4} = O(Rs\log(2N))$. **Verified.**
- **Fixed partition & exponential moment bound (lines 103–108):** Averaging fixes one partition with $\sum_g \mathbb{E}_x[M_g] = O(R^2 s \log(2N))$. Markov gives $O(Rs\log(2N))$ exceptional indices. For any nonexceptional column, group-missing indicators $I_g$ are independent across the fixed disjoint groups with $\sum \mathbb{E}[I_g] \le R/8$; with $\lambda = \ln 2$,
  $$\Pr\Big[\sum_{g=1}^R I_g \ge R/2\Big] \le 2^{-R/2}\prod_{g=1}^R(1 + p_g) \le 2^{-R/2}e^{R/8} = \exp\Big(-R\big(\tfrac{\ln 2}{2} - \tfrac{1}{8}\big)\Big) \le e^{-0.2215 R}.$$
  Union over $p \le s$ dictionary directions $a_1,\dots,a_p$ gives failure probability $\le s e^{-cR}$. Sampling a dummy sign $x_i$ and discarding its group leaves $\ge R/2 - 1$ groups per $a_r$. **Verified.**
- **Smoothing & higher differences (lines 110–120):**
  - Greedy allocation of $g = \lfloor R/(4K)\rfloor$ disjoint groups per slot ($l \le K$) uses $\le (K-1)g + g \le R/4 < R/2 - 1$ groups (for $R \ge 4$).
  - Translating $\{1,\dots,T\}^{B_g}$ by a signed sum of $\le s$ distinct group elements gives overlap $(1 - 1/T)^s \ge 1 - s/T \ge 3/4$ under $T \ge 4s$. Pushforward $\Phi_\#$ cannot decrease overlap.
  - Submeasure $\lambda(z) = \min(\pi(z), \pi(z+a))$ satisfies $(t_a \lambda)(z) = \lambda(z-a) = \min(\pi(z-a), \pi(z)) \le \pi(z)$, so $(\lambda + t_a \lambda)/2 \le \pi$ pointwise with mass $\sum \lambda = c' \ge 3/4$.
  - Across $g$ independent groups, $\Pr[m < g/4] = \Pr[\sum F_r > 3g/4] \le 2^{-3g/4}e^{g/4} \le e^{-0.2698 g}$ (using $\lambda = \ln 2$).
  - Unimodality of binomial coefficients gives $\|(t_a - 1) * (\frac{1+t_a}{2})^{*m}\|_1 = 2\binom{m}{\lfloor m/2\rfloor}2^{-m} \le \sqrt{8/(\pi m)} = O(1/\sqrt{g}) = O_K(R^{-1/2})$.
  - Submultiplicativity across the $l$ disjoint slots + bad sign event yields $\|D_{j_1}\cdots D_{j_l}\xi\|_1 \le (C'_K)^l R^{-l/2} + 2^l s e^{-cR} \le C_K R^{-l/2}$ (since $s \le T/4 \le N^{0.03} \ll R = \lfloor N^{0.45}\rfloor$). **Verified.**
- **Marked-point & word expansions (lines 121–140):**
  - Exact identity: $\xi_i - \nu_i \sum_{j=0}^{K-1}(1-\mu_i)^j \mu = \nu_i(1-\mu_i)^K \prod_{h\ne i}\mu_h$. Each $1 - \mu_i$ averages translates of $\le sT$ terms $\pm D_r$ (using $t_{-a} - 1 = -t_{-a} D_a$), giving error $O_K((sT/\sqrt{R})^K)$. *(Minor note: since $\nu_i$ itself already has degree $\ge 1$ in the $D_r$'s, the $j=K-1$ term in $\widetilde{\xi}_i$ has zero low-degree part and could be dropped, saving a factor of $2$ in the constant without changing asymptotics.)*
  - Total absolute weight of $\nu_i \sum_{j=0}^{K-1}(1-\mu_i)^j$ is $\le \sum_{j=0}^{K-1} 2^j = 2^K - 1 < 2^K$; max word length is $sT + (K-1)sT = KsT$.
  - Telescoping identity $\prod_{r=1}^m T_r = \sum_{|S|<K}\prod_{r\in S} d_r + \sum_{|S|=K}(\prod_{r\in S} d_r)\prod_{q>\max S} T_q$ is **exact** (grouping every subset $A$ of size $\ge K$ by its $K$ smallest indices $S$).
  - Negative-letter identity $t_{-a} = \sum_{b=0}^{r-1}(-D_a)^b + (-D_a)^r t_{-a}$ is **exact** (multiply by $1 + D_a = t_a$). Stopping each low term ($|S| = l < K$) at total degree $K$ produces at most $\binom{K-1}{l} \le 2^{K-1}$ exact degree-$K$ remainders per low term, each a unit-norm translate of $D_{j_1}\cdots D_{j_K}$, for $O_K((1+m)^K)$ remainders total (and $0$ remainders at $m=0$).
  - Stars-and-bars count of $\{D_1^{e_1}\cdots D_p^{e_p}\mu : \sum e_j < K\}$ is $\binom{p+K-1}{K-1} \le \binom{s+K-1}{K-1}$. **Verified.**

### Sections 5 & 6: Subspace dimension, error bounds, and hypercontractive step
- **Quantitative checks:** With $K = \lceil 6(a+2)\rceil$ and $\beta = \min\{0.01, 0.45/K\}$:
  - For $1 \le a \le 5$: $K \le 42 \implies 0.45/K \ge 0.01071 > 0.01$, so $\beta = 1/100$.
  - $T = \lfloor N^{0.03}\rfloor \gg 4s = N^{\beta + o(1)}$ since $\beta \le 0.01 < 0.03$.
  - $\dim U_z, \dim V_z \le O(Rs\log N) + \binom{s+K-1}{K-1} \le N^{\max(0.45+\beta,\; (K-1)\beta) + o(1)} \le N^{0.46+o(1)}$ since $\beta \le 0.01$ and $(K-1)\beta < 0.45$.
  - $\dim \mathcal{S} \le O(n) N^{0.92+o(1)} = O(n^2 N^{-0.05+o(1)}) = o(n^2/\log^2 N)$ since $n = \Theta(N^{0.97})$.
  - Entrywise tensor error: $\|\xi_i \otimes \xi'_j - \widehat{\xi}_i \otimes \widehat{\xi}'_j\|_1 \le \epsilon_0 \cdot 1 + (1+\epsilon_0)\epsilon_0 \le 3\epsilon_0$ (for $\epsilon_0 \le 1$). Summing over $|\mathcal{Z}| = O(n)$ workers and taking Frobenius norm over $n^2$ entries gives $O(n^2 N^a (N^{-B} + \epsilon_0))$.
  - $sT/\sqrt{R} \le N^{0.01 + 0.03 - 0.225 + o(1)} = N^{-0.185 + o(1)}$, and $0.185 K \ge 1.11(a+2) > a+2$, while $B = 10(a+2)$, so the Frobenius error is $o(1)$.
- **Hypercontractive step (Section 6):**
  - Exact pairing bound: $\mathbb{E}[(\sum a_i x_i)^{2l}] \le (2l-1)!! \|a\|_2^{2l} \le (2l)^l \|a\|_2^{2l}$.
  - Conditioning on $y$ and applying $L_l$-triangle inequality to $\sum_i (Ay)_i^2$ yields $\|x^\top A y\|_{2l} \le 2l \|A\|_F$.
  - Markov gives $\Pr(|x^\top A y| > 2el) \le e^{-2l}$ for $\|A\|_F = 1$; Cauchy–Schwarz gives $|x^\top A y| \le n$ everywhere.
  - With $l = \lceil(a+4)\ln(2N)\rceil$ and $|G_{uv}| \le O(n)N^a$, the tail contributes $\le O(n^2 N^a)(2N)^{-2(a+4)} = O(N^{-a-6}) = o(1)$, yielding $\|H^{uv}\|_F \le C_a \log(2N)\,m_{uv}$.
  - Projection inequality $\|\operatorname{proj}_{\mathcal{S}} e_{uv}\|_F \ge \frac{1}{2(C_a+1)\log(2N)}$ summed over $n^2$ orthonormal basis matrices gives $\dim \mathcal{S} = \Omega_a(n^2/\log^2 N)$, contradicting Section 5. **Verified.**

### Section 8: Fresh-target counterexample
- With $k(A_i^\pm) = i$, sentinel $k = -1$ for all other symbols, $v = \mathbf{1}[A_i^+]$, score $-C(k-u)^2$ ($3$-term dot product, or $2$-term after softmax shift invariance), and $C \ge 4\ln N$, the wanted symbol has total weight $L_u \ge 1$ while all other tokens have total weight $\le N e^{-C} \le N^{-3}$, separating $R_A \ge (1+N^{-3})^{-1} > 1/2$ (when $X_u = 1$) from $R_A \le N^{-3} < 1/2$ (when $X_u = 0$). A second head reads $Y_v$.
- The equidistant-neighbor remark is also verified: when $A_u^+ = 3h+u$ is missing but $A_{u-1}^+ = 3h+u-1$ and $A_{u+1}^+ = 3h+u+1$ are present with equal counts $L_{u-1} = L_{u+1}$, raw value-$y$ softmax averaging outputs $3h+u$ to within $O(e^{-C})$, fooling an unsafeguarded equality test. **Verified.**

---

## 2. Findings, Counterexamples, and Exact Repairs

### Finding 1 (Substantive Scope Overclaim): Layer-2 Denominator Dynamic Range in Section 1 (line 25) & Section 7 (line 179)

- **Location:** [smoothing.md:25](../../Columns/smoothing.md#L25) (*"The second layer may compare one dense normalized read against a cut... Clear its positive denominator... Polynomial bounds in a different normalization give a possibly larger fixed $a$"*) and [smoothing.md:179](../../Columns/smoothing.md#L179) (*"The polynomial ratio of summand size to decision gap is needed only at the final decision."*).
- **Issue:** Clearing the positive denominator $\mathrm{Den}_t = \sum_z m_z w_{t,z}(Z_z, Z_*)$ of a second-layer normalized read $R^{(2)}_t = \mathrm{Num}_t / \mathrm{Den}_t$ with bounded values $v_{t,z} \in [-1,1]$, cut $\theta$, and **constant** margin $\delta = 1/2$ produces $G_t = \sum_z m_z w_{t,z}(v_{t,z} - \theta)$ whose gap is $\frac{1}{2}\mathrm{Den}_t(x)$, which **varies with the input $x$**. Because the Theorem requires a *single* global ratio $\sup_{x,z}|f_{t,z}(x)| / \inf_x |G_t(x)| \le N^a$ (up to a positive rescaling $\alpha(t, Z_*)$ depending only on $(t, Z_*)$—note $\alpha(t, Z_*)$ *can* be absorbed into $f_{t,z}(Z_z, Z_*)$!), clearing the denominator fails whenever worker-dependent layer-2 weights cause $\mathrm{Den}_t$ to vary super-polynomially across inputs.
- **Concrete Counterexample (inherent, not merely a scaling artifact):** Consider an $L$-level alternating decision list on $L$ binary worker predicates $b_1(Z_{z_1}),\dots,b_L(Z_{z_L}) \in \{0,1\}$ (output $+1$ if the largest $k$ with $b_k=1$ is odd, $-1$ if even or none).
  1. A **single layer-2 normalized softmax read** with $v \in \{-1,+1\}$, cut $\theta = 0$, default sentinel weight $1$ ($v=-1$), and worker weight $w_k = (2L)^k$ when $b_k = 1$ (layer-2 score spread $O(L \log L)$) achieves **constant margin $\ge 1/2$** on every input.
  2. Yet by a Fibonacci witness argument ($a_1 = w_1 \ge 2$, $a_2 = -w_2 \ge 2$, $a_k \ge 2 + \sum_{j<k,\, j \not\equiv k \pmod 2} a_j$ for odd $k$ and $2 + \sum_{3 \le j < k \text{ odd}} a_j$ for even $k$), **every** additive threshold representation $\sum_{k=1}^L w_k b_k + c$ with gap $1$ satisfies $\max_k |w_k| \ge 2 F_L = \Omega(\phi^L)$. At $L = \Theta(\log^2 N)$ (layer-2 score spread $\Theta(\log^2 N \log\log N)$), **no** polynomial $a$ covers this single layer-2 normalized read (verified in `test_layer2_decision_list_weight_explosion`).
- **Exact Repair:** In Section 1 (line 25) and Section 7 (lines 179–180), explicitly state the denominator dynamic-range condition (matching `late-queries.md` line 55): clearing the layer-2 denominator yields (1) iff there exists a scale $\alpha(t, Z_*) > 0$ such that on all actual inputs,
  $$\frac{\sup_{x \text{ matching } Z_*,\, z} m_z w_{t,z}(Z_z, Z_*)\,|v_{t,z}(Z_z, Z_*) - \theta(t, Z_*)|}{\inf_{x \text{ matching } Z_*} \big(\delta_t \cdot \mathrm{Den}_t(x)\big)} \le N^a,$$
  which in particular holds whenever layer-2 values/cuts/inverse-margin are $\mathrm{poly}(N)$ and layer-2 weights have polynomial dynamic range across inputs (layer-2 score spread $O(\log N)$).

### Finding 2 (Expositional Contradiction): Randomized Variant in Section 7 (line 181)

- **Location:** [smoothing.md:181](../../Columns/smoothing.md#L181): *"Include the tape in the averaging **after** applying the small-space bound for each fixed tape. More explicitly choose one tape with average error at most $N^{-a-5}$ over the uniform addresses, counts and signs."*
- **Issue:** You **cannot** average over the random tape $\omega$ *after* applying the small-space bound, because the subspace $\mathcal{S}_\omega$ depends on $\omega$ and a mixture of matrices from different subspaces does not remain in a small subspace. The second sentence (*"choose one tape..."*) fixes a single deterministic tape $\omega^*$ via Yao's principle *before* constructing $\mathcal{S}_{\omega^*}$—which is completely valid.
- **Secondary precision points on line 181:**
  - The constant term $c_{uv}$ on a good address $(u,v)$ (conditional error $\le 2N^{-a-5} < 1/2$) still satisfies $|c_{uv}| \le |\mathcal{Z}|N^a$ because at least one YES and one NO realization must be answered correctly, giving $|G_{uv}| \le 2|\mathcal{Z}|N^a = O(n)N^a$.
  - With $m_{uv} := \mathbb{E}|G_{uv}|$, equation (8) actually loses nothing from errors; the diagonal loses at most $2 \cdot O(n N^a) \cdot 2N^{-a-5} = O(N^{-4}) = o(1)$ (note even error $o(N^{-a-1})$ already suffices).
- **Exact Repair:** Delete the sentence *"Include the tape in the averaging after applying the small-space bound for each fixed tape."* Start directly with: *"By averaging over uniform addresses, counts, and signs, fix one deterministic tape $\omega^*$ with average error at most $N^{-a-5}$ (in fact $o(N^{-a-1})$ suffices), and apply Sections 3–6 to that fixed tape."* Add one clause noting that on every good address, existence of correct YES and NO realizations bounds $|c_{uv}| \le |\mathcal{Z}|N^a$.

### Finding 3 (Minor Hygiene / Clarity Repairs)
1. **Automatic bound on the constant term $c_t$ (Section 1 line 16 & Section 6 line 167):** Adding a constant term $c_t$ to (1) contributes $0$ to $H^{uv}_{ij} = \mathbb{E}[x_i y_j G_{uv}]$, and Section 6 uses $|G_{uv}| \le O(n)N^a$ without noting why $|c_{uv}|$ cannot be huge. *Exact repair:* Add one sentence in Section 6 noting that since both YES ($G_{uv} \ge 1$) and NO ($G_{uv} \le -1$) inputs exist for every $(u,v)$, $|c_{uv}| \le |\mathcal{Z}|N^a - 1$, hence $|G_{uv}| \le 2|\mathcal{Z}|N^a = O(n)N^a$.
2. **Standalone hypothesis in Section 4 Lemma (line 95):** In (7), the bad sign event $2^l O(s e^{-cR})$ is absorbed into $C_K R^{-l/2}$. This holds automatically for the paper's fixed $T = \lfloor N^{0.03}\rfloor$, $R = \lfloor N^{0.45}\rfloor$ with $T \ge 4s$, since $s \le T/4 \ll R$. If Section 4's Lemma is extracted abstractly, explicitly require $s e^{-cR} = O_K(R^{-K/2})$ (e.g., $s \le e^{cR/2}$).
3. **Wording precision in Section 1 (lines 9, 16):** Clarify *"fixed positive denominator"* $\to$ *"denominator given by a fixed affine rule across addresses that is strictly positive on every actual input"*, and *"scaling and shifting by any known functions of $t$"* $\to$ *"positive scaling (or nonzero scaling of known sign) and shifting by known functions of $t$"* (and in fact any positive scaling $\alpha(t, Z_*)$ depending on $(t, Z_*)$ is also absorbed into $f_{t,z}$).

---

## 3. True Model Scope Summary

| Model Feature | Covered? | Exact Reason / Boundary |
|---|---|---|
| Position-free (multiset) input with multiplicities | **Yes** | Required; positional encodings would make weights depend nonlinearly on prefix sums $\sum_{k<i} L_k$. |
| Arbitrary layer-1 logit dim, score rank, score spread, value magnitude, real precision, moving cuts | **Yes** | Section 3 compresses each read using only $\le N^{a_q}$ monotone outcomes per address and exact affine Num/Den. |
| Address-dependent offsets in layer-1 Num & Den (e.g., target token contribution to data workers) | **Yes** | Absorbed into $c(t,\theta)$ in (3); $u, v$ stay fixed across addresses. |
| Worker symbol & multiplicity in $Z_z$ (including filler $L_F$) | **Yes** | Costs 1 coordinate in $\{-1,0,1\}$ per worker in (4). |
| Arbitrary local maps / MLPs on worker records $Z_z$ and shared record $Z_*$ | **Yes** | Decoders $f_{t,z}(Z_z, Z_*)$ are unrestricted real functions subject to $|f_{t,z}| \le N^a$. |
| Shared layer-1 read list $Z_*$ (up to $b$ fixed rules across all $t$) | **Yes** | Charged inside $d = O(1 + b\log N)$ for each summand. |
| Exact ties on integer poly-magnitude sums | **Yes** | $2G_t \pm 1$ produces gap $\ge 1$ with constant term $\pm 1$. |
| Single layer-2 normalized read with **bounded denominator dynamic range** (layer-2 score spread $O(\log N)$) & poly margin | **Yes** | Clearing denominator satisfies (1) with a fixed $a$ (after Finding 1 repair). |
| Single layer-2 normalized read with **unbounded layer-2 score spread** (e.g., $\Theta(\log^2 N)$ priority tiers) | **No** | Finding 1 counterexample: $L$-level decision list forces super-polynomial cleared weights $\Omega(\phi^L)$. |
| Target-specific layer-1 reads (unrestricted $Z_t$ in a standard 2-layer transformer) | **No** | Section 8 solves this family in 1 layer with $b = 2$ heads and 2 outcomes per head. |
| Two layer-2 reads + nonlinear readout (Boolean function of $\ge 2$ thresholds) | **No** | Even at $b=0$ (no layer 1), Section 8's 2-head readout at layer 2 solves $x_u y_v$ directly. |
| Per-term rounding inside layer-1 sums (rounded $\exp$/probabilities/products) | **No** | Breaks the 2D affine form (3), as correctly noted in line 178. |
| Constant-error randomized models | **No** | Large-magnitude errors can cancel or invert $H^{uv}_{uv}$; proof needs error $o(N^{-a-1})$ (line 181 uses $N^{-a-5}$). |

---

## 4. Can Smoothing Yield a Sharper Exponent?

**Yes—by $2.8\times$ to $5\times$ for small $a$ and $1.67\times$ for large $a$—up to a structural $\frac{1}{8 a_{\text{out}}}$ barrier.**

Write $b = N^\beta$, $T = \lfloor N^\tau \rfloor$, $n = \Theta(N^{1-\tau})$, $R = \lfloor N^\rho \rfloor$, and decouple the two roles of $a$ into:
- **$a_q$**: first-layer monotone quantizer outcome bound $N^{a_q}$. Notice $a_q$ enters *only* the constant $D = B + a_q + 5$ inside $d = O_{a_q, a_{\text{out}}}(1 + b\log N)$, so **$a_q$ has ZERO effect on the achievable exponent $\beta$!**
- **$a_{\text{out}} \ge 0$**: second-layer summand-to-gap bound $|f_{t,z}| \le N^{a_{\text{out}}}$ (e.g. $a_{\text{out}} = 0$ for $O(1)$ summands with constant gap).

### Progressive Exponent Improvements

1. **Tier 1 — Pure parameter retuning (zero proof changes):**  
   In `smoothing.md`, fixing $\tau = 0.03$ and $\rho = 0.45$ leaves large slack. Setting $\tau = \beta + \varepsilon$ (just enough for $T \ge 4s$) and $\rho = \frac{1-\tau}{2} - \beta - \varepsilon$ turns the constraints into:
   $$\beta < \frac{1}{2K-1} \quad\text{(from } s^{K-1} \ll \sqrt{n}\text{)}, \qquad \beta < \frac{K - 4(a_{\text{out}}+2)}{11K - 8} \quad\text{(from } n^2 N^{a_{\text{out}}}(sT/\sqrt{R})^K = o(1)\text{)}.$$
   Optimizing $K \in \mathbb{Z}_+$ immediately gives $\beta < \frac{1}{35} \approx 0.02857$ at $a_{\text{out}} = 1$ ($K=18$), $\frac{1}{67} \approx 0.01493$ at $a_{\text{out}} = 5$ ($K=34$), and $\beta \sim \frac{1}{8 a_{\text{out}}}$ for large $a_{\text{out}}$ (vs. $\frac{0.075}{a_{\text{out}}}$ in `smoothing.md`).

2. **Tier 2 — Bessel / Parseval Frobenius bound in Section 5:**  
   Write $\xi_i \otimes \xi'_j - \widehat{\xi}_i \otimes \widehat{\xi}'_j = \Delta_i \otimes \xi'_j + \xi_i \otimes \Delta'_j - \Delta_i \otimes \Delta'_j$. Fixing $i$ and setting $g_i(S_B) := \int \tilde{f}(S_A, S_B)\,d\Delta_i(S_A)$ (with $\|g_i\|_\infty \le N^{a_{\text{out}}}\epsilon_0$), the entries $\int \tilde{f}\,d(\Delta_i \otimes \xi'_j) = \mathbb{E}_y[y_j \mathbb{E}_{L'}[g_i(S_B)\mid y]]$ are level-1 Walsh coefficients of a function bounded by $N^{a_{\text{out}}}\epsilon_0$. By Bessel's inequality,
   $$\sum_{j=1}^n \Big(\int \tilde{f}\,d(\Delta_i \otimes \xi'_j)\Big)^2 \le (N^{a_{\text{out}}}\epsilon_0)^2 \implies \Big\|\Big(\int \tilde{f}\,d(\Delta_i \otimes \xi'_j)\Big)_{i,j}\Big\|_F \le \sqrt{n}\,N^{a_{\text{out}}}\epsilon_0.$$
   Symmetrically for $\xi_i \otimes \Delta'_j$, and summing over $|\mathcal{Z}| = O(n)$ workers, the Frobenius error drops from $O(n^2 N^{a_{\text{out}}}\epsilon_0)$ to **$O(n^{3/2} N^{a_{\text{out}}}\epsilon_0 + n^2 N^{a_{\text{out}}}\epsilon_0^2)$** (and similarly Section 3's error drops to $O(n N^{a_{\text{out}}-B/2})$). This replaces $2(1-\tau)+a_{\text{out}}$ by $\frac{3}{2}(1-\tau)+a_{\text{out}}$, lifting $a_{\text{out}}=1$ to $\beta < \frac{1}{31} \approx 0.03226$ ($K=16$).

3. **Tier 3 — Smooth 3-uniform B-spline count distribution (optimal by Hardy's inequality):**  
   Replace $L_i \sim \mathrm{Unif}(\{1,\dots,T\})$ by the 3-fold uniform convolution $L_i = U_{i,1} + U_{i,2} + U_{i,3} - 2 \in \{1,\dots,3r-2\}$ with $U_{i,q} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(\{1,\dots,r\})$, $r = \lfloor(T+2)/3\rfloor$:
   - **Section 2** is unchanged ($1 \le L_i \le T$).
   - **Section 3** is unchanged verbatim: expose $U_{i,2}, U_{i,3}$ and pair $U_{i,1}$ to keep the exact $\ge 1/3$ fair binary increment probability.
   - **Section 4.2** improves dramatically: direct summation over the three quadratic B-spline segments gives Hellinger affinity $1 - H(p, t_1 p) = \frac{1}{2}\sum_k (\sqrt{p(k)} - \sqrt{p(k-1)})^2 \le \frac{5}{4r^2} \le \frac{15}{T^2}$ (for $T \ge 10$). By product multiplicativity of Hellinger affinity and $d_{\mathrm{TV}} \le \sqrt{1 - H^2}$, taking **$T = \lceil 22\sqrt{s}\rceil$** (so $\tau = \beta/2$ instead of $\beta$!) already guarantees $s$-coordinate translation overlap $c' \ge 1 - \sqrt{1 - (1 - 15s/T^2)^{2s}} \ge 3/4$.
   - **Optimality barrier:** By discrete Hardy's inequality ($\sum_{k\ge 1} f(k)^2/k^2 \le 4\sum_{k\ge 1}(f(k)-f(k-1))^2$ for $f(0)=0$) and Hölder's inequality with exponents $(3, 3/2)$, *every* distribution $p$ on $\mathbb{Z}_{\ge 1}$ with mean $\mu$ satisfies $1 - H(p, t_1 p) \ge \frac{1}{8\mu^2}$, so $T = \Theta(\sqrt{s})$ is optimal up to a constant factor.
   - This reduces $sT/\sqrt{R}$ from $s^2/\sqrt{R}$ to $s^{3/2}/\sqrt{R}$ and lifts $a_{\text{out}} = 1$ to $\beta < \frac{2}{57} \approx 0.03509$ ($K=15$). *(Note: using length-$M$ uniform increments $U_M$ inside each group gives smoothing $O(\sqrt{s}/(T\sqrt{R}))$, whose $T$ cancels with $sT$ to yield the same ratio $s^{3/2}/\sqrt{R}$, already attained at minimal $T = \Theta(\sqrt{s})$.)*

4. **Tier 4 — Total-degree truncation on nonexceptional pairs:**  
   For nonexceptional $(i, j)$, expand $\xi_i = \sum_{a=1}^{K-1} \xi_i^{[a]} + \Delta_i^{(K)}$ and $\xi'_j = \sum_{b=1}^{K-1} \xi_j'^{[b]} + \Delta_j'^{(K)}$ into homogeneous degrees in $D_r$ and $D'_{r'}$, and drop cross terms $\xi_i^{[a]} \otimes \xi_j'^{[b]}$ with $a + b > L$ (picking $L \ge K-1$ so $n^2 N^{a_{\text{out}}}\eta^{L+1} = o(1)$, typically $L = K+2$ or $K+3$). The $\Delta_i^{(K)} \otimes \xi'_j$ and $\xi_i \otimes \Delta_j'^{(K)}$ errors still enjoy the Bessel bound $\sqrt{n}\,N^{a_{\text{out}}}\eta^K$. This replaces the quadratic $\text{nonexc}_A \otimes \text{nonexc}_B$ cost $s^{2(K-1)} \ll n$ by $\max(s^L,\; R s \cdot s^{K-1}) \ll n$, turning $(K-1)\beta < \frac{1-\tau}{2}$ into the relaxed constraint $\rho + K\beta < 1 - \tau$ (while keeping $L\beta < 1-\tau$).

### Quantitative Comparison Table (verified in [tests.txt](tests.txt))

| $a_{\text{out}}$ | `smoothing.md` $\beta$ | Tier 1: Retune only | Tier 2: +Bessel | Tier 3: +3U B-spline | Tier 4: +Total-deg +Bessel +3U |
|---:|---:|---:|---:|---:|---:|
| $0$ | $0.01000$ | $0.03704\;(K=13)$ | $0.04348\;(K=11)$ | $0.04878\;(K=10)$ | **$0.05063\;(K=11)$** |
| $1$ | $0.01000$ | $0.02857\;(K=18)$ | $0.03226\;(K=16)$ | $0.03509\;(K=15)$ | **$0.03623\;(K=15)$** |
| $2$ | $0.01000$ | $0.02326\;(K=22)$ | $0.02564\;(K=20)$ | $0.02740\;(K=19)$ | **$0.02817\;(K=19)$** |
| $3$ | $0.01000$ | $0.01961\;(K=26)$ | $0.02128\;(K=24)$ | $0.02247\;(K=23)$ | **$0.02303\;(K=23)$** |
| $5$ | $0.01000$ | $0.01493\;(K=34)$ | $0.01587\;(K=32)$ | $0.01653\;(K=31)$ | **$0.01685\;(K=31)$** |
| $10$ | $0.00625$ | $0.00935\;(K=54)$ | $0.00971\;(K=52)$ | $0.00995\;(K=51)$ | **$0.01008\;(K=51)$** |
| $20$ | $0.00341$ | $0.00535\;(K=94)$ | $0.00546\;(K=92)$ | $0.00554\;(K=91)$ | **$0.00558\;(K=91)$** |
| $50$ | $0.00144$ | $0.00234\;(K=214)$ | $0.00236\;(K=212)$ | $0.00238\;(K=211)$ | **$0.00239\;(K=211)$** |

*(In every row, $\beta$ is the supremum of strictly achievable exponents; any $\beta' < \beta$ works for sufficiently large $N$.)*

### Why $\beta \sim \frac{1}{8 a_{\text{out}}}$ Is a Structural Barrier of This Method
Even with all four improvements, three intrinsic bottlenecks lock the large-$a_{\text{out}}$ scaling at $\frac{1}{8 a_{\text{out}}}$:
1. **Exceptional-index budget:** With $d$ orthogonal columns appearing $R/10$ times each, $\Omega(R d)$ indices cannot be represented in $R/2$ disjoint groups. Since the $\text{exc}_A \otimes \text{exc}_B$ block of each worker contributes $(R s)^2$ dimensions and $|\mathcal{Z}| = \Theta(n)$ workers have independent read tables, $n(Rs)^2 \ll n^2$ forces **$R \ll \sqrt{n}/s \le N^{1/2}$** (rectangular $n_A \ne n_B$ is strictly worse since $\min(n_A, n_B) \le N/(4T)$).
2. **CLT smoothing rate:** Summing $R$ independent bounded steps smooths at rate $R^{-1/2} \gtrsim N^{-1/4}$ per difference order (and Hardy's inequality prevents $T$ from improving this rate), forcing degree **$K > 4 a_{\text{out}}$** to suppress $N^{a_{\text{out}}}$.
3. **Veronese / mixed-block dimension:** Even after total-degree truncation, the mixed block $\text{exc}_A \otimes \text{nonexc}_B$ has dimension $R s \cdot \binom{s+K-1}{K-1} \approx N^{\rho + K\beta} \ll n$. Balancing $\rho \le \min(\frac{1}{2}, 1 - K\beta)$ against $K \cdot \frac{\rho}{2} > a_{\text{out}}$ maximizes $\frac{K - 2 a_{\text{out}}}{K^2}$ at $K = 4 a_{\text{out}}$, $\rho = 1/2$, giving **$\beta \le \frac{1}{8 a_{\text{out}}}$**. Breaking this requires bypassing either per-worker subspace summation (exploiting shared structure across workers) or finite-difference Taylor expansion in $\mathbb{Z}^d$.
