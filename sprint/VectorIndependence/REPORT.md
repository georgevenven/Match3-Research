# Independent Audit of `sprint/vector_depth.md` and Growing-Dimension Extensions

All finite checks, adversarial edge-case tests, and exact `PosFree.outputGrid` constructions are verified in [verify_vector_independence.py](verify_vector_independence.py) (log: [tests.txt](tests.txt)).

---

## 1. Independent Audit of `sprint/vector_depth.md`

**Verdict (fixed $d, D, a$):** The core proof of [vector_depth.md](../vector_depth.md) is **mathematically sound** for fixed $(d, D, a)$ and subpolynomial spread $B = N^{o(1)}$, subject to **two minor fixable technical omissions** and **major scope/quantitative gaps** relative to `PosFree.outputGrid` and growing score dimension $d$.

### 1.1 Section-by-Section Attack (§§1–5)

1. **Grid–manifold (GM) incidence & covering (§1–§2, lines 31–54):**
   - Binyamini–Novikov Theorem 1 ([arXiv:1802.07577](https://arxiv.org/abs/1802.07577), *Annals of Math.* 2019) covers semialgebraic $Y \subset (0,1)^p$ of dimension $\mu$ and format/degree-sum $\beta$ by $\operatorname{poly}_p(\beta) R^\mu$ charts with $\|D^\alpha \phi\|_\infty \le 1 \le \alpha!$. The Leibniz bound $\binom{j+K-1}{j} \le K^j \le (bL+1)^j$ (Test 2a), Taylor remainder $4^{-R}$ on open-cube segments, rank-$M/2$ determinant upper bound $4^M M! 2^{-RM/2}$ vs nonzero lower bound $\exp(-O_{a,p}(ML\ell))$, and $\beta$-independent scale $\rho = \exp(-\operatorname{poly}(\ell))$ all hold.
   - Block-triangular descent via minimal nonzero derivative $\partial^\gamma P(\pi x) \ne 0$ preserves $\operatorname{poly}(\ell)$ degree/height independent of $h, B$ and descent depth. The nearby real level trick ($W = \pm\delta$, $G = \pm\delta$) avoids semialgebraic component inequalities and stays codimension-$1$ on all of $U$ even if $W \equiv 0$ on another component $V' \ne V$ (since $\delta \ne 0$ makes $W = \pm\delta$ empty on $V'$; Test 1c).

2. **Wronskian & denominator clearing (§3, lines 72–94):**
   - Grid $\{1,\dots,h^2+2\}^b$ avoids $\le \binom{h}{2}+1$ forbidden hyperplanes. The derivation proof of $\operatorname{trdeg}_{\mathbb{C}(t)} = 0$ works without assuming irreducibility of $P_r$. Linear independence of $\{e^{g_j}, \theta e^{g_j}\}$ holds even when $\theta$ is algebraically dependent on $g_j$ (Test 1a).
   - **Minor omission 1 (line 86):** Substituting the local inverse $t = \psi(w)$ into a polynomial relation $Q_2(t, e^{\beta(t)}) = 0$ requires first dividing out $\mathbb{C}[t]$-content so the leading $u$-coefficient is nonzero at $t = \psi(w)$ (valid since $\psi$ is nonconstant).
   - Clearing by $\Delta^{2l} d_i^l$ matches the exact analytic lift (Test 1d) and keeps $\deg W, \log\|W\|_1 = O(h^2\operatorname{poly}(\ell))$ and $\|A(x)^{-1}\|_\infty = \exp(O(h^2\operatorname{poly}(\ell)))$.

3. **Count forcing (§3, lines 97–108):**
   - Freezing unselected ordinary counts and fixing the filler count $m_F$ ($\le h+1$ values) cancels all unselected terms in $F_m - F_{m'}$, leaving $\ge h-1$ selected ordinary counts. Nonzero constant exponent differences $g_i - g_j \equiv c \ne 0$ on $V$ are absorbed into $a_j, b_j$ for $< h$ groups and never affect $A(x)$ for $\ge h$ groups.
   - The constant-cut deletion rule ($v_i = \theta_0$) is strictly load-bearing: retaining $v_i = \theta_0$ collapses the count difference to $0$ (Test 1b).

4. **Tape/template dependence & inactive labels (§3 line 107, §5 lines 136–148):**
   - Quantifier order is sound: $\mathcal{T}_j(\omega)$ depends only on the tape $\omega$ (not on $X, m$); for fixed $(X, \omega, T)$, validity of numerical hypotheses, grouping, $z$, and $W$ depend only on the set of present symbols (invariant across all $m \in \{1,2\}^{3n}$ since $m_i \ge 1, m_F \ge N/4 \ge 1$), avoiding conditioning bias.
   - **Minor omission 2 (lines 68, 142):** Unlike [scalar_depth.md:172](../scalar_depth.md#L172), `vector_depth.md` omits filtering/deduplicating inactive candidate queries and cuts to $\mathbb{Q}_{\le N^a}^p$ before forming the hyperplane arrangements. Without this filter, a garbage default state on an inactive label could emit $> \operatorname{poly}(N)$ or non-rational cuts; filtering to $\mathbb{Q}_{\le N^a}^p$ (defaulting invalid inactive entries) fixes it cleanly.

5. **Component membership (§2 line 47, §5 line 144):**
   - Each system $U$ and its canonical component enumeration $V_1, \dots, V_K$ are defined solely by integer polynomials $P_1,\dots,P_{p-b}$, $\Delta \ne 0$, and the open box (independent of $X, m$), so membership $x \in V$ is information-theoretically well-defined for the decoder, and overlapping terminal statements agree on all actual demands.

6. **Prior-result citations & scope caveat (line 150–153):**
   - Citations to [oscillation.md](../oscillation.md), [scalar_depth.md](../scalar_depth.md), and [rational_depth.md](../rational_depth.md) are mathematically valid, **except** the $t$-block last-layer bound (lines 150–153) inherits two unstated caveats from [direct-product.md:12](../direct-product.md#L12): (i) it requires worst-input correctness on **repeated** inputs (whereas `direct-product.md` uses distinct padding), and (ii) for `PosFree.fixed` (`FullHead`), $C = O(H_D(m_D+1)(p_D+\log N))$ requires bounded internal integer ticks $\le 2^{p_D}$, not merely stored state size (whereas `PosFree.outputGrid` satisfies $C = O(H_D m_D p_D)$ via `gt-product.md`).

---

## 2. Actual `PosFree.outputGrid` Scope ([PosFree.lean](../../work/PosFree.lean), [TraceWords.lean](../../work/TraceWords.lean))

`vector_depth.md` does **not** cover general `TraceWords.Fits S (PosFree.outputGrid R) T N B` networks unless four extra restrictions are imposed:

1. **Width/rank mismatch:** `PosFree.score` sums over `a : F`, so native score dimension is $d = |F| = m$. Fixing $d = O(1)$ either fixes total width $m = O(1)$ (giving only a head-count bound on $H$) or assumes an unstated rank-$d$ factorization of $Q_h^\top K_h$.
2. **Rational height & grid denominator:** `TraceWords.Fits` allows arbitrary finite $S \subset \mathbb{R}$ ($|S| \le 2^p$) and arbitrary $R$. `vector_depth.md`'s height-$N^a$ condition holds for `outputGrid R` (`Grid.q R t = ⌊t R^{192}⌋ / R^{192}`) only when $R$ is rational/integer with $R^{192} \le N^a$ and $S \subset \frac{1}{R^{192}}\mathbb{Z} \cap [-N^a, N^a]$.
3. **Logit-spread vacuity:** `PosFree.outputGrid` permits polynomial spread (e.g., `RealHead.keep_eq` has spread $\Theta(N^2 \log N)$; `TraceWords.BlockOK` allows `score ∈ S` up to $N^a$). Because Eq. (2) has exponent $\ge (3(d+1))^D$ (from $G$'s monomial count alone, before BN18 branching), it is vacuous whenever $B \ge N^{1/C(a,d,D)}$.
4. **Dimension blowup:** In §1, $L = \Theta(\ell^{d+1}), M = \Theta(\ell^{(d+1)^2})$ gives bit-length $\ell^{\Omega(d^2)}$ per polynomial, forcing $h \ge \ell^{\Omega(d^2)}$ and $\binom{J+1+p}{p} \ge \ell^{\Omega(d^3)}$ monomials for $G$. Thus `vector_depth.md` collapses for all $d \ge (\frac{\log N}{\log \log N})^{1/3}$—far below $d = \Theta(\log N)$ (Test 2c)—and additionally requires repeated inputs.

---

## 3. Sharp Barriers for Growing Score Dimension $d$ (Including $d = \Theta(\log N)$)

### Barrier Theorem 1 (ECC / Sphere-Packing Collapse of `vector_depth.md`'s Hard Instances)
*On the exact hard inputs of `vector_depth.md` (`oscillation.md` tags, $n = \lfloor N/8 \rfloor$ bits, arbitrary multiplicities $m_i \in \{1,2\}$ and filler $m_F \ge N/4$):*
1. **Arbitrary $d \ge 2$:** Packing $n$ well-separated rational unit vectors on $S^{d-1}$ with pairwise dot product $\le 1 - \Omega(N^{-2/(d-1)})$ gives a **$D = 1$, $r = 1$, 1-cut ($\theta = 1/2$), margin $\ge 1/4$** solver with error $0$ and spread $B = O(N^{2/(d-1)} \log N)$.
2. **Log word-length $d = \Theta(\log N)$:** Using a constant-weight binary ECC $c(0),\dots,c(n-1) \in \{0,1\}^d$ with $d = 16\lceil\log_2 N\rceil$, weight $w = d/2$, and pairwise dot product $\le \frac{3}{8}d$, setting $q(T_i) = c(i)$, $k(A_j) = c(j)$, $v(A_j) = X_j$, and $k = \mathbf{0}, v = 0$ on $B_j, T_j, F$ achieves:
   - $D = 1$, $r = 1$, 1 cut $\theta = 1/2$, $\{0,1\}$ operands (height $1$, $a = 1$), spread $B = d/2 = O(\log N)$, **only $L \le d/2 + 1 = O(\log N)$ distinct logit levels**, margin $> 1/2 - N^{-1.5}$, and **0 error in exact `PosFree.outputGrid` at $R = 4$** (Test 3).
   - For §5's **$t$-block two-party hard instance**, **$D = 2$, $r = 1$** with the same ECC (Layer 1: $A_z$ reads $Y_z$ from $B_z$ and forms $X_z \land Y_z$; Layer 2: $q_i$ takes passive-mass OR over block $i$) solves all $t$ blocks jointly with 0 error in exact `PosFree.outputGrid` at $R = 4$ (Test 3b).

**Consequences:**
- No lower bound on `vector_depth.md`'s hard inputs can survive at $d = \Theta(\log N), B = \Theta(\log N)$.
- "Few dominant/top levels per receiver" with unshared winning keys cannot yield a lower bound (in Barrier 1, each receiver has only 1 dominant key $A_i$).
- **JL / random-projection barrier:** Johnson–Lindenstrauss needs target dimension $d' = O(\varepsilon^{-2}\log N)$: for zero-margin precision $\varepsilon = N^{-a}$ this gives $d' = \Omega(N^{2a}\log N) \gg N$; even for constant margin $\varepsilon = \Theta(1)$ it leaves $d' = \Omega(\log N)$, still blowing up $\binom{J+d'}{d'} = N^{\Omega(1)}$.

---

## 4. Two Rigorous Improvements Reaching Growing Score Dimension $d$

### Theorem 1 (Exact Few-Levels Lagrange Lower Bound — Growing $d$, Zero Margin, $B = \infty$, Real Alphabet)
Consider any $D$-layer bidirectional position-free attention network on $N$ rows with $r$ scalar reads/layer, arbitrary local maps & retained state, input-independent randomness, **arbitrary real** $q_i, k_j \in \mathbb{R}^d$, $v_j \in \mathbb{R}$, $w_j > 0$, and at most $K_{\text{cut}}$ distinct real cuts per receiver (**no rationality, no height bound, no value gap, no margin, no spread bound $B$**). Assume at every layer/read on every valid input and tape, either:
- **(a) Global few levels:** $|\{q_i \cdot k_j : i,j \text{ actual}\}| \le L$ (the $L$ real values may depend arbitrarily on $X$), or
- **(b) Receiver-known shifted menu:** for each receiver $i$, $\{q_i \cdot k_j - \mu_i : j \text{ actual}\} \subseteq \Lambda_i$ with $|\Lambda_i| \le L$ and $(\Lambda_i, \mu_i)$ determined by the receiver state.

Then solving Boolean all-row Match3 mod $N^4$ on **distinct inputs** (no repetitions required) with marginal success $\ge 2/3$ per row requires
$$D \, r \, \binom{d + L - 1}{L - 1} \log(2 N K_{\text{cut}}) = \Omega(N),$$
and with an unrestricted last layer of one-target communication cost $C$ and joint success $\ge 2/3$,
$$\Big(1 + (D - 1)\, r \, \binom{d + L - 1}{L - 1} \log(2 N K_{\text{cut}})\Big) C = \Omega(N).$$

**Proof.** On any fixed tape $\omega$, prior table $T$, and input $X$, let $P(t) = \sum_{u=0}^{L-1} c_u t^u$ be the exact degree-$(L-1)$ Lagrange interpolant of $e^t$ on $\Lambda_{\text{read}}$ (in case (b), $P_i(t) = \sum_{u=0}^{L-1} c_{i,u} t^u$ on $\Lambda_i$, factoring out $e^{\mu_i} > 0$). Expanding $(q_i \cdot k_j)^u = \sum_{|\alpha|=u} \frac{u!}{\alpha!} q_i^\alpha k_j^\alpha$ gives the exact identity (zero error, arbitrary ties):
$$F(q_i, \theta) = \sum_{|\alpha| \le L-1} (A_\alpha - \theta B_\alpha)\, \psi_{i,\alpha}, \qquad R := \binom{d + L - 1}{L - 1},$$
where in (a) $\psi_{i,\alpha} = q_i^\alpha$, $A_\alpha = c_{|\alpha|}\frac{|\alpha|!}{\alpha!}\sum_j m_j w_j v_j k_j^\alpha$, $B_\alpha = c_{|\alpha|}\frac{|\alpha|!}{\alpha!}\sum_j m_j w_j k_j^\alpha$ (in (b), $c_{i,|\alpha|}$ moves into $\psi_{i,\alpha} = c_{i,|\alpha|} q_i^\alpha$, known from $T$). In both cases the coefficients $\psi_{i,\alpha}$ depend only on $(T, \omega)$ (independent of $X$ and $\Lambda_{\text{read}}$ in (a)), while $(A_\alpha, B_\alpha)$ are $2R$ unknown reals. By the hyperplane-arrangement bound ([scalar_depth.md, §3](../scalar_depth.md#L146)) on the $\le O(N K_{\text{cut}})$ candidate forms, all exact ternary signs of a read cost $O(R \log(2 N K_{\text{cut}}))$ bits. Summing additively across $r$ reads and $D$ layers gives $s_D = O(D r R \log(2 N K_{\text{cut}}))$ (no exponential depth blowup). The Hamming-ball bound on $n = \lfloor N/3 \rfloor$ distinct hard inputs yields $s_D = \Omega(N)$ (and `direct-product.md` gives $(s_{D-1}+1)C = \Omega(N)$). $\square$

**Scope & sharpness:**
- **Directly covers `PosFree.outputGrid` under `TraceWords.Fits`:** $d = m$, $r \le Hm$, $K_{\text{cut}} \le |S| \le 2^p$, $L \le |S|$ with zero extra hypotheses: $D H m \binom{m + L - 1}{L - 1}(p + \log(2N)) = \Omega(N)$.
- **Reaches growing $d$:** At $d = c_1 \log_2 N$, it yields $D r = N^{1 - o(1)}$ for all $L = o(\log N / \log\log N)$ and $D r = \widetilde{\Omega}(N^\varepsilon)$ up to $L = \alpha \log_2 N$ whenever $(c_1+\alpha) H_2(\frac{\alpha}{c_1+\alpha}) < 1 - \varepsilon$—matching Barrier Theorem 1's $L = \Theta(\log N)$ threshold up to constants! At fixed $L$, it even reaches polynomial $d = N^\alpha$ for $\alpha(L-1) < 1$ (Test 4).

---

### Theorem 2 (Adaptive Compressed-Projection Reduction — Arbitrary $d \le N^a$ on Common Fixed-Point Grids)
Assume $q_i, k_j \in \frac{1}{Q}\mathbb{Z}^d \cap [-N^a, N^a]^d$ share a **common denominator** $Q \le N^a$ (matching `PosFree.outputGrid R` with $Q = R^{192} \le N^a$), with ambient score dimension **$d \le N^a$** (including $d = \Theta(\log N)$ and $d = \operatorname{poly}(N)$), plus the remaining hypotheses of `vector_depth.md`. Suppose at each layer and read, on every valid input and tape, either the actual shifted keys $\{k_j - k_*\}$ span an **adaptive** (input/state-dependent) subspace of dimension $\le k$, or the actual queries $\{q_i\}$ lie in a union of $J$ adaptive $k$-dimensional subspaces. Then:
1. **(General $k \ge 2$, spread $B$):** $N \le [r J (1 + B) \ell]^{O_{a,k,D}(1)}$ (exponent independent of $d$).
2. **(Adaptive rank $k = 1$, arbitrary polynomial spread $B$):** $r J = \widetilde{\Omega}_{a,D}(N^{1/(2^D - 1)})$ (and $(rJ)^{2^{D-1}-1} C = \widetilde{\Omega}_{a,D}(N)$ with unrestricted last layer).

**Proof.** Fix $(X, \omega, T)$. Because every actual symbol has multiplicity $m_i \ge 1$, the adaptive subspace(s), a basis of $k$ actual sender labels $j_1,\dots,j_k$ (or receiver labels per subspace), and $k$ pivot coordinates $c_1,\dots,c_k \in [d]$ giving a nonsingular $k \times k$ submatrix $B_{\text{piv}}$ depend only on $(X, \omega, T)$, **not on $m$**. Naming them in the layer description costs $O(J k \ell)$ bits per read (independent of $X$ as indices in $[4n+1]$ and $[d]$). For each candidate receiver $r$ and sender $i$, the decoder computes
$$\tilde{q}_s(r) := q_r \cdot (k_{j_s} - k_*) \in \frac{1}{Q^2}\mathbb{Z}, \qquad \alpha(i) := B_{\text{piv}}^{-1} (k_i - k_*)_{\{c_1,\dots,c_k\}} \in \mathbb{Q}^k,$$
so $q_r \cdot (k_i - k_*) = \tilde{q}(r) \cdot \alpha(i)$ identically on all actual pairs. By the common denominator $Q \le N^a$, $|\tilde{q}_s| \le 2 d N^{2a} \le 2 N^{3a}$ with denominator $\le Q^2 \le N^{2a}$ (independent of $d$), and Cramer's rule on $Q B_{\text{piv}} \in \mathbb{Z}^{k\times k}$ bounds the rational height of $\alpha(i)$ by $k!(2N^{2a})^k = N^{O(ak)}$ (Test 5a; Test 5b shows coprime per-coordinate denominators suffer $N^{\Omega(d)}$ blowup, so the common-grid condition is necessary). Applying `vector_depth.md` (for $k \ge 2$) or `rational_depth.md` (for $k = 1$, dropping the spread bound $B$) to the compressed $k$-dimensional system proves (1) and (2). $\square$

---

## 5. Remaining Open Frontier
For **zero-margin** networks at $d = \Theta(\log N)$ with **tiny spread $B = O(1)$** and **$L = \omega(\log N)$** high-rank levels: Barrier 1 needs $B = \Omega(\log N)$, row importance sampling (`direct-product.md`) gives a dimension-free bound $D W_0 e^B \gamma^{-2} (b_{\text{state}}+\log N)\log(2NDr) = \Omega(N)$ only when $\gamma \gg N^{-1/2}$ (failing at polynomial grid spacing $\gamma \le N^{-a}$), and Minkowski pigeonhole spacing $N^{-d}$ defeats Mahler separation at precision $N^{-a}$. Resolving $(d = \Theta(\log N), B = O(1), \gamma = 0)$ remains genuinely open.
