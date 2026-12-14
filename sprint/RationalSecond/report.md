# Referee Report: `sprint/rational_depth.md`

## 1. Verdict

The main theorems (1) and (2) of [rational_depth.md](../rational_depth.md) are **mathematically sound** after two minor, easily fixed repairs in Section 4 and one local clarification in Section 2. No counterexample refutes (1) or (2).

**Repairs required:**
1. **Non-actual rational cuts (Section 4, line 162 — genuine local bug, trivial fix).** Line 162 applies `oscillation.md` (3) to *"all possible rational cuts, of which there are $N^{O_a(1)}$"*. However, bullet 3 (line 16) and line 18 impose $|v_i - \theta| \ge N^{-a}$ (or polynomial ratio of nonzero $|w_i(v_i-\theta)|$) only on *actual* receiver cut lists. An adversary can put $v_1 = \theta_0 + 2^{-2^N}$ at a non-actual rational $\theta_0$ of height $\le N^a$, breaking `oscillation.md`'s ratio hypothesis at $\theta_0$ (confirmed in [test_proof_mechanics.py](test_proof_mechanics.py), Test C). **Fix:** For fixed $(X, \omega, T)$, take the union in line 162 only over cuts $\theta$ appearing in the fixed actual receiver lists (still $\le 3N^{2a}$). Any horizontal factor $q y - p$ covering an actual flagged pair $(t,\theta)$ has $p/q = \theta$ in that actual set.
2. **Duplicate cuts / cut-index bit count (lines 12, 168).** Line 12 allows *"an ordered list of cuts"* without requiring strict monotonicity (unlike [scalar_depth.md](../scalar_depth.md) line 12). Exponentially repeated cuts would make a cut index exceed $O_a(\ell)$ bits. **Fix:** Require strictly increasing (or deduplicated) cut lists, or encode each flagged rational pair $(q,\theta)$ directly by numerators/denominators in $O_a(\ell)$ bits (no representative label or cut index needed).
3. **Section 2 specialization & disk-wide leading coefficient (lines 63, 100–102).** Two details are true as stated but deserve one sentence: (a) $\operatorname{Res}_y(P, W)|_{t=t_0} \ne 0$ and $\operatorname{lead}_y(P)(t_0) \ne 0$ imply $W(t_0,y) \not\equiv 0$ and $\operatorname{Res}_y(P_0, W_0) \ne 0$ even if $\deg_y W_0 < \deg_y W$; (b) $|\operatorname{lead}_y(P)(t)| \ge e^{-L_1}$ holds on the full disk $|t-t_0|\le e^{-L_1}$ (used in (8)) once $L_1$ dominates the derivative bound of $\operatorname{lead}_y(P)$ on $I$.

---

## 2. Exact Relation to Sibling Files

| File | Exact relationship to `rational_depth.md` |
|---|---|
| [oscillation.md](../oscillation.md) | Supplies constant-cut zero bound (3) with $a_{\mathrm{osc}} = 3a+1$ (rational key gap $\ge N^{-2a}$, range $\le 2N^a$; nonzero $|w_i(v_i-\theta)|$ ratio $\le 2N^{3a}$) and the $n=\lfloor N/8\rfloor$, $\{1,2\}$-multiplicity scheme. `oscillation.md` achieves a **linear** recurrence $s_{d+1} \le C_a r K(L+1)\ell^2(s_d+\ell)$ ($r=\widetilde\Omega(N^{1/D})$ for small $K$), whereas `rational_depth.md` eliminates the $K$ dependence at the cost of $(s+1)^2$ ($r=\widetilde\Omega(N^{1/(2^D-1)})$). |
| [scalar_depth.md](../scalar_depth.md) | Supplies the position-free model, ternary hyperplane-arrangement bound $(2Q+2)^{O(p+1)}$, Match3 tag construction, and Section 5 $t$-block reduction. Bombieri–Pila replaces `scalar_depth.md`'s $(4n+1)^h$ receiver-tuple union bound with $2^{\mathrm{polylog}(N)}$ irreducible curves, dropping count alphabet size from $b=\Theta(\sqrt{N})$ to $b=2$, lifting $n$ from $\Theta(\sqrt{N})$ to $\Theta(N)$, and doubling the exponent ($N^{1/(2(2^D-1))} \to N^{1/(2^D-1)}$; $\sqrt{N} \to N$ in (2)). |
| [direct-product.md](../direct-product.md) (+ [gt-product.md](../gt-product.md)) | Supplies Klauck's worst-input strong direct product reduction for (2). Public multiplicities with $\sum m_i = N$ preserve both exact-mean rank-comparison simulation ($C=Hmp\log(2N)$, or $C=Hmp$ via `gt-product.md`, using $t=\max(t_0, \lceil(s_{D-1}+2)/\alpha\rceil)$) and fixed-grid partial sums. |
| [PosFree.lean](../../work/PosFree.lean) | **Not automatically covered.** (a) `PosFree.fixed R` (`FullHead.head R`) applies `Grid.q R` inside softmax to $\exp(t_j)$, $e_j/Z$, and summands — explicitly outside `rational_depth.md`. (b) `PosFree.outputGrid R` (`RealHead.head R`) uses exact softmax + floor grid $R^{-192}$ (polynomially bounded rational cuts when $R=N^{O(1)}$) and $r \le |H||F|$, but `PosFree.Model` allows arbitrary rank-$|F|$ scores and arbitrary real maps `embed`, `Q`, `K`, `V`, `act`. Applying `rational_depth.md` to `PosFree.outputGrid R` additionally requires: (i) rank-1 scores (plus at most $O(\log N)$ sender bias; unconstrained rank-2 $2xy-y^2$ routes $T_i\to A_i$ in 1 head, whereas constraining $w_i=e^{-y_i^2}\in[N^{-a},1]$ flattens the peak to $1+O(\frac{\log N}{N^2})$, verified in Test D); (ii) `embed`, `Q`, `K`, `act` keep queries and keys rational of height $\le N^a$ at **every** layer; (iii) nonzero $|v_i-\theta| \ge N^{-a}$ at actual grid cuts; (iv) Match3 modulus $N^4$ (vs `Network.lean`'s $2N$ and positional `RealHead.keep`). |

---

## 3. Whole-Proof Audit

### Section 1 (Bombieri–Pila & Factor Heights)
- Disk $D(c, 1/2)$ around midpoint $c$ of $I\subset[1,2]$ ($|I|=1/8$) has $\operatorname{Re}(z)\ge 9/16>0$, so $|T|,|Z|\le N^{a+1}$ and $Z\ge N^{-a}$ on $\mathbb{R}_{\ge 0}$.
- Determinant bound $(b!)^2 M^b (8/7)^b 8^{-b(b-1)/2}$ with $b=(d+1)^2$, $d=\lceil C_a\ell\rceil$ is exact: $b^2\sim C_a^4\ell^4$ dominates $bd\ell\sim C_a^3\ell^4$ for large $C_a$, and $L_0=\Theta_a(\ell^4)$ (or $\ell^5$) makes the perturbation $\exp(O_a(bd\ell+b\log b)-L_0)$ smaller than the minor lower bound $\exp(-O_a(bd\ell))$. Fewer than $b$ rows have rank $<b$ automatically.
- Kronecker substitution $t=x, y=x^{2d+1}$ has no monomial collisions for $\deg_t,\deg_y\le d$; factor height is $d_0=O_a(\ell^6)$ (tightenable to $O_a(\ell^4)$ via Mahler measure / Mignotte's bound), giving $\le 2^{O_a(\ell^8)}$ irreducible factors independent of $h$.

### Section 2 (Quantitative Derivative Test)
- **Nonvanishing (even if $P$ is $\mathbb{C}$-reducible):** If $P(t,y)\in\mathbb{Q}[t,y]$ is irreducible and depends on $t$, no constant $\alpha\in\mathbb{C}$ can vanish on all $t$-coefficient polynomials $c_i(y)$ (else its minimal polynomial over $\mathbb{Q}$ would divide $P$). Hence no branch is constant or a ratio of exponential sums, so $P\nmid W$ in $\mathbb{Q}[t,y]$ and $\operatorname{Res}_y(P,W)\not\equiv 0$.
- **Implicit differentiation:** $B_j(t,\phi)/P_y(t,\phi)^{2j} = \phi^{(j)}(t)$ is exact (verified symbolically to $1.5\times 10^{-149}$ for $y^3+ty-1=0$, $j\le 6$, in Test B). Clearing $q_i^{2m}$ and $P_y^{4m}$ **per column** keeps $\deg W, \log\|W\|_1 = O(m^2 d_0)$, giving exclusion degree $O(m^2 d_0^2)\le N^{O_a(1)}$, rational $t_0$ in the middle half of $I$ of log height $O_a(\ell)$, and $\|M^{-1}\|_\infty \le \exp(m^2 L_1)$ with $L_1=O_a(\ell^{14})$.

### Section 3 (Near Hits Force Independent Counts)
- **Count-independence:** Since $2(3n)<N$, all $3n+1$ actual symbols always have positive multiplicity; hence occupied keys, $k_*$, near levels ($-20M_0\le\lambda\le 0$), $m$, $t_0$, and the $\le d_1$ branches $\phi$ are completely fixed before drawing multiplicities.
- **Interpolation & derivatives:** $G(t)$ is real-valued on $I$, so real Lagrange remainder gives $|G(t)|\le \exp(\mathrm{polylog})4^{-u} + u\exp(O_a(u\ell)-L_2+\mathrm{polylog})$ and (7)–(8). Because $t_0\ge 1+1/32$, the disk $|t-t_0|\le e^{-L_1}$ satisfies $\operatorname{Re}(t)\ge 1$, justifying $|e^{\lambda t}|\le e^{-20M_0}$ for omitted terms in Case 1 ($m<h$, probability $0$).
- **Case 2 ($m=h$):** Freezing unselected ordinary counts leaves $\le h+1$ filler counts. Subtracting (9) for two count vectors with identical filler count cancels all unselected symbols (including filler and far levels $\lambda<-20M_0$) **exactly**. Using the second coefficient ($-\sum m_i w_i$, all positive) avoids any cancellation from signed $v_i$, giving uniqueness per $(\phi, m_F)$ and bound (6). Uniform slack holds for all $2\le h\le N$.

### Section 4–5 (Quantifiers, Table Compression, Iteration)
- **Quantifier discipline:** For fixed $(X, \omega)$, the union bound over $T\in\mathcal{F}_d$ applies the *unconditioned* count law to each valid candidate table separately (no conditioning on reaching $T$). Since $s_D < c_0 n$ in the contradiction regime, $2\le h\le N$ holds at every layer. For (2) with $D=1$, $r\le N$ is not needed and $s_0=0$ directly gives $C=\Omega(N)$.
- **Decoder independence of $X$:** Because $k_*$ is the *largest* occupied key, all $\lambda_i\le 0$, so $\widehat Z(t), \widehat T(t)$ are pure polynomials in $t=q/Q$ of degree $\lceil 20 U\rceil$. The hyperplane arrangement linear forms $\widehat T(t)-(\theta+\delta)\widehat Z(t)$ ($\delta\in\{0,\pm\epsilon/2\}$) depend **only** on receiver $(q,\Theta)$ from the prior table $T$ — never on sender $(k_i, w_i, v_i)$, $k_*$, or $X$. Priority rule (named constant cuts $>$ individual corrections $>$ $\widehat f$) and extending active runs across inactive receivers reconstruct exact true signs on all actual symbols.
- **Match3 arithmetic with $n=\lfloor N/8\rfloor$:** Max 3-offset sum $< 3N^2/64 < K=4N^2$ and max triple $< 193 N^2 < N^4/2$ ($N\ge 20$); verified exhaustively for both 1-bit and $t$-block encodings in Test A.

---

## 4. Attempt to Remove the Square in (10)

Recurrence (10) is $s' \le r(s+1)^2 \ell^{O_a(1)}$, causing the doubly exponential depth exponent $N^{1/(2^D-1)}$ instead of $N^{1/D}$. We dissect both the probabilistic/compression layer and the analytic layer.

### 4.1 Probabilistic Barrier Under Repeated Demands & Arbitrary Hidden $X$
Any proof whose per-table cost $K(T,m)$ has only a **sub-Weibull($1/2$)** tail $\Pr_m[K(T,m) \ge B] \le 2^{-\Omega(\sqrt{B/\mathrm{polylog}})}$ **cannot** remove the square in (10) via probabilistic or encoding tricks:
- **Adversarial coupling / Gibbs barrier:** Partition the count space into $2^s$ cells $E_T$ of probability $2^{-s}$ reached by table $T$. Because $2^{-s} = 2^{-\sqrt{s^2}}$, a $2^{-\sqrt{B}}$ tail permits $K(T,m) = s^2$ on all of $E_T$ for every $T$, forcing $K(T^*(m), m) = \Omega(s^2)$ with probability $1$ and in expectation (Test F). Via Donsker–Varadhan, $I(T^*; m)\le s$ only yields $\mathbb{E}[\sqrt{K(T^*,m)}] = O(s)$.
- **Variable-length budgets fail for hidden $X$:** Assigning budget $B_T = (\log_2(1/(\delta p_T)))^2$ requires knowing $p_T = \Pr_m[T^*(X,m)=T]$, which depends on the arbitrary hidden $X$ (and still yields $B_T=\Omega(s^2)$ for uniform $p_T=2^{-s}$).
- **Small Hamming distance / larger count alphabet $b$:** Ruling out count vectors at Hamming distance $1$ (via $m=2$ pair swaps keeping $m_F$ fixed) only bounds density by $1/2$ (even parity); ruling out distance $2t$ over $M\le N$ near levels gives $(t/M)^t = 2^{-t\log(M/t)}$, still requiring $t\ge s/\ell$ and $t^2\ge s^2/\ell^2$. Increasing counts to $\{1,\dots,b\}$ only saves $(\log b)^2\le\ell^2$ while shrinking $n=\Theta(N/b)$.
- **Fresh multiplicities per layer fail:** Layer 1 attention depends on all $N$ rows, correlating $T_1$ with every $m_i$.

*(Note: at layer 1 alone, $s_0=0$ already has no square.)*

### 4.2 Analytic Bottleneck: Section 2 Is the Sole Source of $h^2$
Every step of Sections 1, 3, 4, 5 **already works linearly in $h$** with $M_0 = h L_1$:
- In Section 3 lines 136–143, $\delta = \exp(-200 M_0/h) = e^{-200 L_1}$ gives Taylor remainder $\le e^{-700 h L_1}$ and $|R^{(l)}(t_0)| \le e^{-100 h L_1}$ for $0\le l<2h$.
- Case 1 ($m<h$) has omitted contribution $\le (2m)! e^{(2m+2)L_1 - 20 h L_1} < e^{-10 h L_1}$.
- Case 2 ($m=h$) has $e^{\lambda_j t_0} \ge e^{-40 h L_1}$ for near levels $\lambda_j \ge -20 h L_1$.
- Hence **improving Section 2 from $\|M^{-1}\|_\infty \le \exp(m^2 L_1)$ to $\exp(m L_1)$ (or $\sup_{t\in J}|A(t)-\phi(t)B(t)| \ge e^{-m L_1}\|b\|_\infty$) immediately yields $s' \le r(s+1)\ell^{O_a(1)}$, $r=\widetilde\Omega_{a,D}(N^{1/D})$, and $r^{D-1}C=\widetilde\Omega_{a,D}(N)$** even under repeated demands and arbitrary worst-case $X$.

### 4.3 Numerical Evidence & Partial Linear-in-$m$ Proofs
Stress tests in [test_conditioning.py](test_conditioning.py), [test_adversarial.py](test_adversarial.py), and Test E show that across all tested curves ($\sqrt{t}$, $(t^2+1)^{1/3}$, near-pole $1/(t-t_*)$, Taylor-mimic of $e^{-t}$, distant branch point $\sqrt{1-t/10^4}$) and all exponent spacings (unit, tight $10^{-5}$, wide, growing $-mj$, harmonic, geometric, two-cluster, and Sidon/random with $|2\Lambda|=\binom{m+1}{2}$):
- **$\log\|M_{\mathrm{til}}^{-1}\|_\infty = \Theta(m)$** (and $\log\|\mathrm{Eval}^{-1}\|_\infty = \Theta(m)$), while **$-\log|\det M_{\mathrm{til}}| = \Theta(m^2)$** (Test 6: at $m=12$, $-\log|\det|/m^2 = 8.05$ vs $\log\|\mathrm{inv}\|/m = 9.09$).
- Thus the $m^2$ in Section 2 is a **Cramer-rule artifact** (bounding cofactors and $1/|\det|$ separately discards $\exp(\Theta(m^2))$ cancellation).

**Two classes where we CAN remove the square completely:**
1. **All rational curves ($\deg_y P = 1$, $\phi(t)=p(t)/q(t)$ of degree $\le d=O_a(\ell)$):** Multiply $R(t)=A(t)-\phi(t)B(t)$ by $q(t)$; if $\deg p=\deg q$, shift $\phi \leftarrow \phi - p_{\mathrm{lead}}/q_{\mathrm{lead}}$ (absorbing into $A$) so $\deg p \ne \deg q$. Let $k=\max(\deg p,\deg q)\le d$ and apply $\mathcal{L}_m^k = \prod_{j=1}^m (\frac{d}{dt}-\lambda_j)^k$ (order $km = O_a(m\ell)$). This annihilates the lower-degree side and leaves a pure $m$-term exponential sum with explicit nonzero factor $\prod_{l\ne j}(\lambda_j-\lambda_l)^k \ge \exp(-O_a(m d\ell))$ (verified to $5\times 10^{-151}$ in Test E.3). Applying `scalar_depth.md` (2) (linear in $m$) yields the $\exp(-O(m\cdot\mathrm{polylog}))$ lower bound!
2. **Bounded-distance isolated branch points (e.g., $\phi(t)=\sqrt{t}$):** Continuing $R(t)=A(t)-\phi(t)B(t)$ along a fixed-radius loop around the branch point maps $R \mapsto A-\tilde\phi B$. Hadamard three-circles over $O(1)$ disks keeps the loss $\exp(O(m L_1))$; subtracting isolates $(\phi-\tilde\phi)B(t)$, and `scalar_depth.md` (2) finishes linearly in $m$.

**Exact remaining obstruction for general $\deg_y P \ge 2$:** For arbitrary irreducible $P$ of degree $O_a(\ell)$ and height $\exp(\mathrm{polylog}(N))$:
- Branch points can sit at radius $R=\exp(\mathrm{polylog}(N))$ (making $\sup_{|t|\le R}|e^{\lambda_j t}|$ doubly exponential $\exp(m e^{\mathrm{polylog}(N)})$ in monodromy) or within distance $\exp(-\mathrm{polylog}(N))$ of each other (requiring a Harnack chain of length $\mathrm{polylog}(N)$, shrinking Hadamard's exponent to $2^{-\mathrm{polylog}(N)}$).
- Algebraic norm elimination $B(t)^{d_1}P(t,A(t)/B(t))$ blows up the exponent count to $\binom{m+d_1-1}{d_1}$.
- Single-point Wronskian Cramer bounds hit the genuine $|\det M|=\exp(-\Omega(m^2\ell))$ floor.

Proving $\sup_{t\in J}|A(t)-\phi(t)B(t)| \ge \exp(-m\cdot\mathrm{polylog}(N))\|b\|_\infty$ for arbitrary algebraic branches of degree $\ge 2$ and height $\exp(\mathrm{polylog}(N))$ is therefore the exact open analytic bottleneck separating $r=\widetilde\Omega_{a,D}(N^{1/(2^D-1)})$ from $r=\widetilde\Omega_{a,D}(N^{1/D})$.

---

## 5. Stress Tests Produced (all in `sprint/RationalSecond/`)
- [test_conditioning.py](test_conditioning.py): 120-digit tests of $M_{\mathrm{til}}$, $M$, and `Eval` across 6 spacing regimes for $\sqrt{t}$ and $(t^2+1)^{1/3}$.
- [test_adversarial.py](test_adversarial.py): 180-digit tests of Taylor-mimic curves (identifying exact singularity for $m\le d-1$), near-pole, geometric, ultra-tight, two-cluster exponents, and Cramer $\det$ vs $\mathrm{inv}$ cancellation.
- [test_proof_mechanics.py](test_proof_mechanics.py): Exhaustive Match3 mod $N^4$ ($n=\lfloor N/8\rfloor$, 1-bit & $t$-block), symbolic $B_j/P_y^{2j}$ check, non-actual cut counterexample to line 162, rank-2 $2xy-y^2$ vs $w_i$ ratio, Sidon & distant-branch conditioning, rational-curve $\mathcal{L}_m^k$ check, and sub-Weibull($1/2$) repeated-demands barrier.
