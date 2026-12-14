# Independent Referee Report: `normalization.md` and `planted_xor.md` (lines 246–289)

**Verdict: SOUND.** No genuine counterexample exists under the stated hypotheses. Both [normalization.md](../normalization.md) and the updates in [planted_xor.md](../planted_xor.md#L246-L289) (distinct-symbol reduction, joint adaptive comparison simulation, and sparse-layer corollary) hold up under independent verification and exact/high-precision stress testing ([stress_test.py](stress_test.py), [stress_test.txt](stress_test.txt)). Below we record all verified details, minor expositional omissions, genuine sharpenings of degree and hypotheses, literature positioning, and answers to the two structural questions.

---

## 1. Line-by-Line Verification & Minor Expositional Notes

### 1.1 `normalization.md`
- **Telescoping broad estimator (5):** Since $F(x) = (\sin(h\theta)/(h\sin\theta))^2 \in [0,1]$ on $x \in [0,1]$ with $F(0)=1$, the majority polynomial $P(T) \in [0,1]$ on $[0,N]$ with $P(0)=1$. Because $1-P(T)$ and $P(T/2)-P(T)$ vanish at $T=0$, the quotients in (5) are genuine polynomials; $\|D\|_1 \le L$ holds unconditionally (even under gap/tier violations or $Z=0$). For $R \ge b$ and $W \in (u_k/2, u_k]$, the terms $l \le k$ telescope to $(1-P(T_k))w/Z$ and all arguments for $l > k$ satisfy $T_l/2 \ge T_k/2 > b/4$, yielding $\|D - w/Z\|_1 \le L\delta \le (L+1)\delta$.
- **Concentrated estimator & combination (6):** For $R \le s$, $1 \le n_k < 2R \le 2s \le a = \lceil 2s\rceil$ (valid for non-integer $s$ too) forces $E_a(n_k)=0$ exactly, so $I_l = \mathbf{1}[l=k]$ regardless of arbitrarily large lower-tier occupancies. Combined with $1/2 < T_k \le s$, $\|S_k - w/Z\|_1 \le \epsilon/4$ and $\|\sigma - w/Z\|_1 \le \epsilon/4 + (L+1)\delta$. On broad inputs, $I_l = 0$ for $l < k$ and $P(T_l) \le \delta$ for $l \ge k$ suppresses $|I_l|\|S_l - D\|_1 \le 2(2N)^{aL}(2(2N)^r + L)$ below $\epsilon/2$.
- **Cutoff constants & coefficient norms (lines 72–79):** Verified formally in exact `Fraction` arithmetic ([stress_test.py](stress_test.py), Section 1): $h\theta \le 9\sqrt{N/b}\cdot 2\sqrt{s/N} = 18\sqrt{s/b} < 1/4$ for $b \ge 8192s$, $(1-1/96)^2 > 15/16$, $F \le 1/16$ on $T \ge b/4$, and $2^v(1/16)^{v/2} = 2^{-v} \le \delta$. Coefficient norms satisfy $\|\mathcal{T}_h(1-2x)\|_1 \le 7^h$, $\|F\|_1 \le 7^h$, $\|P\|_1 \le (1+2\cdot 7^h)^v$, $\|E_a\|_1 = a+1 \le 2^a$. *Minor omission:* line 79 omits explicitly stating the coefficient norm of $(1-(1-T/s)^r)/T = \frac{1}{s}\sum_{j=0}^{r-1}(1-T/s)^j$, which is at most $2^r$ (since $s \ge 1$), giving total expanded bound $\le N(2N)^r$ over all $i$ and leaving $\exp(O(d\log(2N)))$ intact.
- **Sampling-to-decision reduction (lines 83–85):** Because the decoder $D_{\mathrm{dec}}(\mathrm{recv}, \widehat\mu) \in \{-1, +1\}$ is kept inside the bounded branch label and only the $Hr_0$ categorical distributions are replaced by $\sigma$, *any* discontinuous, non-monotone, receiver-dependent decoder works with total error $\le 1/100 + 1/500 = 0.012$. Verified end-to-end by exact multinomial enumeration on an adversarial discontinuous 2-head decoder ([stress_test.txt](stress_test.txt), Section 4). The reduction to (14) ($K^5 J \log^5(2N) = \Omega(N)$) and the $\gamma_2$ norm bound ($KJ = \Omega(\sqrt{N})$) are both valid; the special cases in line 24 (always $R \le s$; always $R \ge b$ with $L \le N$) and the internal-grid rounding error $2N/S$ in line 9 check out.

### 1.2 `planted_xor.md` (lines 246–289)
- **Interpolation & Markov wrap-up (lines 246–248):** Exact Newton forward-difference remainder holds; $P(0)=q(0)$ and $P(1)=q(1)$ hold with zero error since $k \ge 7 > 1$. The nontrivial regime $N \ge 16r$ ensures $C_* \le N/16000$, making $O(C_*/N^2) = O(1/N)$, and Markov's inequality yields $\|P'\|_\infty \le 4/999 < 1$, contradicting $P(1)-P(0) > 1$.
- **All-distinct encoding & private injectivity check (lines 249–259):** Representatives $4R+x \in [4R,5R)$, $12R-y \in (11R,12R]$, $q=-16R$, $p=25R$ have maximum absolute triple sum $75R < 100R \le N^4$ (for $N \ge 4$), disjoint residue classes, and zero-sum triples exclusively of the form $(q, 4R+x, 12R-x)$ even with index reuse (exhaustively verified for $N=4\dots 19$ in Section 7). Because the $j$-planted law allows coincident planted values, each party's $m_0$ symbols remain i.i.d. uniform on $[0,R)$ at every $j$; privately checking injectivity, exchanging 2 bits, and outputting $0$ on failure avoids ever invoking the network outside the all-distinct promise and preserves unconditioned product laws in (12).
- **Joint adaptive comparison protocol (lines 260–275):** Every piece holds. Note two implementation details implicit in lines 268–274: (i) equality testing via "twelve independent public parity fingerprints and one returned bit" means Alice sends 12 inner-product bits and Bob replies with 1 equality bit (13 bits total, error $0$ on equal strings, $2^{-12}$ on unequal strings); (ii) at a singleton $\ell < d$, if a bad step lands off the true path and the two parties send identical next bits $(c,c)$, the tree must either move to an explicit invalid child (caught by Condition 1 on the next step) or immediately reject and move up. Under either rule, necessity/sufficiency of Conditions 1–3 holds by induction, every good step increases progress $\Phi$ by $+1$, every bad step drops $\Phi$ by at most $1$, at most 3 fingerprint tests occur per step (error $\le 3/4096$), and $2(3/4096)^{1/4} < 1/2$ gives failure $< 2^{-u} < \delta$. Verified over 200 simulated trials including 100 adversarial worst-case fault schedules ([stress_test.txt](stress_test.txt), Section 6).

---

## 2. Stress Tests: Empty Heads, Invalid Tiers, and Promise Violations

Summary of Section 2–3 in [stress_test.txt](stress_test.txt):

| Case | Behavior of `normalization.md` $\sigma$ | Mathematical diagnosis |
|---|---|---|
| Empty head ($Z = 0$) | $\sigma = 0$ ($\sum_i \sigma_i = 0$) | Fails as a categorical distribution if a head can have $Z=0$ with nonzero default output (excluded by $Z>0$ in line 3). **Exact fix below.** |
| $W > u_0$ (above cover) | $\|\sigma - w/Z\|_1 = 1.0000$ | $c_{0i}$ clips weights above $u_0$; $W$'s tier is missed. |
| $0 < W \le u_{L-1}/2$ (below cover) | $\|\sigma - w/Z\|_1 = 1.0000$ | All $n_l = 0 \implies I_l = 0$, while $P(T_l) \approx 1 \implies D \approx 0$. |
| Non-dyadic ratio ($u_{l-1}=3u_l$) | $\|\sigma - w/Z\|_1 = 0.9963$ | $T_{l-1} = T_l/3 \ne T_l/2$ breaks telescoping whenever $T_l/3, T_l/2$ straddle $P$'s transition. |
| Gap violation ($R=150 \in (1, 8192)$) | $\|\sigma\|_1 = 1.314 \times 10^{67}$ | Catastrophic blowup of $I_l S_l$ where $P(T_l)$ is not small; proves why (1) **must** hold on *every* tape, not just w.h.p. |
| Sub-cover positive weights ($w_j \le u_{L-1}/2$ while $W \in (u_{L-1}/2, u_0]$) | $\|\sigma - w/Z\|_1 < 10^{-32}$ | **Succeeds!** See Sharpening 1 below. |

### Exact zero-asymptotic-cost extension to empty heads ($Z=0$)
If a head may have $Z=0$ with an arbitrary receiver-dependent default value $v_{\mathrm{empty}} \in [-1,1]^m$ (or arbitrary decoder behavior on an empty-head flag), augment the categorical domain $\{1,\dots,N\}$ with a virtual index $0$ carrying signed mass
$$
\sigma_0 \;=\; P(T_{L-1}) \prod_{l=0}^{L-1} E_a(n_l).
$$
- When $Z=0$: $T_{L-1}=0$ and all $n_l=0$, so $\sigma_0 = 1$ and $\sigma_{1\dots N} = 0$ **exactly**.
- When $Z>0, R \le s$: $E_a(n_k)=0$, so $\sigma_0 = 0$ **exactly**.
- When $Z>0, R \ge b$: $P(T_{L-1}) \le \delta$ and $|\prod E_a(n_l)| \le (2N)^{aL}$, so $|\sigma_0| \le \delta (2N)^{aL} \ll \epsilon$.

Degree is $\deg(P) + aL \le d$ with no increase in asymptotic degree or coefficient norm (verified in [stress_test.txt](stress_test.txt), Sections 2–3).

---

## 3. Sharpenings of Assumptions and Polynomial Degree

1. **One-sided dyadic cover (sharpening line 7):** The proof only requires $W = \max_i w_i \in (u_{L-1}/2, u_0]$, **not** that every positive weight $w_i$ lies in $(u_{L-1}/2, u_0]$. Tiny weights $0 < w_j \le u_{L-1}/2$ still satisfy $c_{lj} = w_j/u_l$ for all $l \le k$, preserve $c_l/T_l = w/Z$ and $T_l/2 = T_{l-1}$ for $l \le k$, do not affect $n_k$, and keep $T_l$ nondecreasing. Thus for real exponentials with a known positive reference weight (e.g. self-attention $w_{\mathrm{self}}$), $L = O(1 + \max_i (s_i - s_{\mathrm{self}})_+)$ depends only on the **one-sided excess** above the self-score, with no lower bound on $\min_i s_i$.
2. **Saving a log factor and Chebyshev $S_l$:** In line 70, $\log(1/\delta) = O((Ls + s\log(1/\epsilon))\log(2N))$ already saves a $\log(2NL/\epsilon)$ factor on the $Ls$ term over (3)'s $O(Ls\sqrt{N/b}\log^2(2NL/\epsilon))$. Replacing the geometric series $S_l$ ($r = \lceil 2s\ln(4/\epsilon)\rceil$) by the minimax Chebyshev polynomial on $[1/2, s]$,
   $$
   1 - g(T) = \frac{\mathcal{T}_{r'}\!\big(\frac{s+1/2-2T}{s-1/2}\big)}{\mathcal{T}_{r'}\!\big(\frac{s+1/2}{s-1/2}\big)}, \qquad r' = O\!\big(\sqrt{s}\log(1/\epsilon)\big),
   $$
   reduces the $r$ term from $s$ to $\sqrt{s}$ (21.5$\times$ speedup at $s=64, \epsilon=10^{-5}$ in Section 5), giving
   $$
   d = O\!\Big(\sqrt{N/b}\,\big(Ls + \sqrt{s}\log(1/\epsilon)\big)\log(2N)\Big).
   $$
3. **Optimal degree for $L=1$ via potential theory (and why multiplicative $\sqrt{Ns/b}$ is unavoidable):** For a single tier ($L=1$, e.g. binary weights $w_i \in \{0,1\}$ with $Z \in [1,s]\cup[b,N]$), we need $R(Z) = 1 - Z g(Z)$ with $R(0)=1$ and $|R| \le \epsilon$ on $K = [1,s] \cup [b,N]$.
   - *Upper bound:* Multiplying two Chebyshev polynomials $R(Z) = Q_1(Z) Q_2(Z)$ (suppressing $[1,s]$ to $\epsilon$ with $d_1 = O(\sqrt{s}\log(1/\epsilon))$ and suppressing $[b,N]$ by $(4N/s)^{-d_1}$ with $d_2 = O(\sqrt{N/b}\,d_1\log(2N/s))$) achieves
     $$
     d = O\!\left(\sqrt{\frac{Ns}{b}}\log(1/\epsilon)\log(2N/s)\right),
     $$
     sharpening $s \to \sqrt{s}$ (1400$\times$ smaller at $N=10^6, s=100, b=10^4$ in Section 5).
   - *Matching lower bound:* By the Bernstein–Walsh theorem, $\liminf \epsilon^{1/d} \ge \exp(-g_K(0))$, where the Green's function derivative of $\mathbb{C}\setminus([1,s]\cup[b,N])$ is $g_K'(z) = (z-c)/\sqrt{(z-1)(z-s)(z-b)(z-N)}$ with $\int_s^b g_K' = 0$. For $1 \ll s \ll b \ll N$, $c \approx 2b/\ln(2b/s)$ and
     $$
     g_K(0) = \int_0^1 |g_K'(x)|\,dx = \Theta\!\left(\frac{1}{\log(2b/s)}\sqrt{\frac{b}{Ns}}\right),
     $$
     forcing $d = \Omega(\sqrt{Ns/b}\log(2b/s)\log(1/\epsilon))$ even without bounding $R$ on the gap $(s,b)$! (Numerically verified in Section 5: $d_{\mathrm{lower}} \ge 2085.8$ vs $Q_1Q_2$ degree $3286$.) Thus an additive bound $\sqrt{s} + \sqrt{N/b}$ is **impossible** even for $L=1$.
   - *Why $L \ge 2$ stays linear in $Ls$:* For $L \ge 2$, any approximate zero $\widetilde{E}(n_k) \le \epsilon'$ of degree $d_E \approx \sqrt{s}\log(1/\epsilon')$ grows like $(N/s)^{d_E}$ at $n_{k+1} = N-1$, making $\epsilon' (N/s)^{d_E} \ll 1$ self-defeating unless $\epsilon' = 0$ (exact annihilation $E_a$ of degree $2s$).
4. **Sharpening $b \ge 8192s$ and the example exponent:** Because $T_k \le s$ and $T_l/2 > b/4$ separate $[0,s]$ from $[b/4, N]$ for any $b \ge (4+\gamma)s$, the factor $8192$ is purely an artifact of using the single-Chebyshev $F(x)$ (which empirically stays $>1/2$ down to $b/s \approx 34$ and can be replaced by a Jackson/Chebyshev step kernel for any $b \ge (4+\gamma)s$, or $(1+\gamma)$-adic tiers for any $b \ge (1+\gamma)s$, at constant-factor cost). In line 26, $Q^5 J = \widetilde\Omega(N)$ at $J = \widetilde O(\sqrt{N})$ actually rules out any symmetric gap $(N^{1/15-\epsilon}, N^{14/15+\epsilon})$ (since $5(1/15+1/30)+1/2 = 1$), wider than $(N^{1/20}, N^{19/20})$. The hidden-pair bound dominates the $\gamma_2$-norm bound for $J \gg N^{3/8}$ and the norm bound dominates for $J \ll N^{3/8}$.

---

## 4. Relevant Literature Context

- **Approximate degree of symmetric & gap functions:** Paturi (STOC 1992) characterized $\widetilde{\deg}$ of total symmetric Boolean functions; **Nayak & Wu (STOC 1999)** extended this to *partial* (gap) symmetric functions, establishing $\Theta(\sqrt{Nb}/(b-s))$ for distinguishing weight $\le s$ from $\ge b$ (so $\Theta(\sqrt{N/b})$ when $b \ge 2s$). By contrast, our potential-theory analysis shows approximating $1/Z$ on $[1,s]\cup[b,N]$ costs an extra $\sqrt{s}$ factor ($\Theta(\sqrt{Ns/b}\log(b/s)\log(1/\epsilon))$) because of the pole/jump between $0$ and $1$.
- **Chebyshev approximation of $1/x$ & two-interval Zolotarev/Green problems:** Uniform polynomial approximation of $1/x$ on $[a,b]$ has optimal degree $\Theta(\sqrt{b/a}\log(1/\epsilon))$ (Sachdeva–Vishnoi 2014); the two-interval problem on $[1,s]\cup[b,N]$ falls under Akhiezer/Widom/Totik potential theory.
- **Dual polynomials & communication lifting:** Sherstov's pattern matrix method (2008/2011) and Bun–Thaler's dual polynomial framework (2013+) underpin the $\gamma_2$ lower bound in [sparse_layers.md](../sparse_layers.md).
- **Transformer & softmax lower bounds:** Sanford–Hsu–Telgarsky (NeurIPS 2023) introduced Match3 for 1- vs 2-layer Transformers; Alman–Song (NeurIPS 2023) linked subquadratic attention to low-degree polynomial approximations of softmax under bounded entry norms. Unlike Alman–Song (which requires small logit/entry range so $\exp$ itself is low-degree), `normalization.md` allows arbitrary pairwise weights $w_i$ (e.g. arbitrary keys/queries and $O(\log N)$ logit range) and isolates the *normalization scale* $R = Z/W$ as the exact algebraic obstruction.

---

## 5. Structural Questions

### 5.1 Can we drop the scale gap (1) using multi-target or multi-layer?
**No** — neither modification drops (1) within this proof framework:
1. **Block-disjoint multi-target families fail outright:** On the $t$-target disjointness family of [direct-product.md](../direct-product.md) — and even on unaligned $t$-block hidden-pair families where each data row belongs to a known target block $q_i$ — a 2-layer network with $H=1, m=1, p=O(\log N), \eta=\Omega(1), L=O(\log N)$ solves *all* $t$ targets simultaneously: Layer 1 checks whether each data row has a matching partner for its block's target $q_i$ (1-to-many equality lookup), and Layer 2 applies the $N^2$-vs-$1$ intermediate-scale softmax OR of line 89. Thus any scale-gap-free lower bound *requires* a truly coupled multi-target family where each data row participates in $\omega(J)$ targets simultaneously.
2. **Even on fully coupled all-target Match3, the polynomial method cannot drop (1):** For any fixed target, approximating $w_i / \sum_j w_j$ over all $R \in [1, N]$ without a gap has per-head polynomial degree $\Omega(\sqrt{N})$ (by Paturi 1992, since $\mathrm{OR}_N$ reduces to $w/Z$). This forces $K \ge d = \Omega(\sqrt{N})$, which immediately vacates both $K^5 J = \widetilde\Omega(N)$ (saturates at $K = N^{1/5}$) and $KJ = \widetilde\Omega(\sqrt{N})$ (saturates at $K = \sqrt{N}$).
3. **Multi-layer ($D \ge 3$) only weakens lower bounds:** Composing the polynomial expansion inductively across layers $2,\dots,D$ requires the scale gap (and $\eta$-stability) at *every* layer $a \ge 2$ and multiplies $K$ exponentially to $K_{\mathrm{layer}}^{D-1}$.

### 5.2 Can we exploit intermediate scale $R \in (s, b)$ to get an unrestricted sub-$1/2$ construction?
**No via per-row detection/OR — it hits $\widetilde{O}(\sqrt{N})$ tightly, not $N^{1/2-\epsilon}$:**
- **What intermediate scale *does* give ($\widetilde{O}(\sqrt{N})$):** Partition the $N$ rows into $B = \sqrt{N}$ blocks of size $\sqrt{N}$, and assign each of the $N$ rows a distinct block pair $(G_a, G_b)$. Layer 1 stores all $2\sqrt{N}$ values of $G_a \cup G_b$ in each row ($J = \widetilde{O}(\sqrt{N})$). In Layer 2, target $q$ assigns weight $N^2$ and value $+1$ to row $(a,b)$ if $\exists u \in G_a, v \in G_b$ with $x_q + x_u + x_v = 0$, and weight $1$, value $-1$ otherwise. This solves **all-target** Match3 with $H=1, L=O(\log N), \eta=\Omega(1), J=\widetilde{O}(\sqrt{N})$, and sweeps through every intermediate scale $R \approx j \in [1, N]$.
- **Why this cannot drop below $1/2$:** Any construction where individual Layer-2 source rows detect a witness and Layer 2 aggregates them via a sound (or $o(1/N)$-false-positive) intermediate-scale OR is blocked at $J = \Omega(\sqrt{N})$ by the 3-way hidden-triple bound of [one_hit.md](../one_hit.md) (line 15). Likewise, modular bucketing mod $P = N^\beta$ needs $P^2 \le N$ rows to cover all bucket pairs, forcing $\beta \le 1/2$ and bucket size $J \ge N/P \ge \sqrt{N}$.
- **Remaining window for any hypothetical sub-$1/2$ 2-layer solver:** It must simultaneously (i) operate at intermediate scales $R \in (N^{1/15}, N^{14/15})$ (by `normalization.md`), (ii) use noisy two-sided row signals with $\Omega(1/N)$ false-positive rate (to evade `one_hit.md`), and (iii) aggregate them via a genuinely nonlinear intermediate-scale threshold/reweighting (to evade `planted_xor.md`'s signed-sum bound). No such construction is known, and naive noisy-threshold variants fail signal-to-noise against the 3-way $O(J^2/N^2)$ advantage bound.
