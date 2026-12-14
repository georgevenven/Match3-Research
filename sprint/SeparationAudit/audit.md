# Adversarial Audit & Sharpening: Probabilistic-Separation Switching Lemma for Stable Softmax

Independent test suite: [test_separation_audit.py](test_separation_audit.py) (all 5 test suites pass).

---

## 1. Verdict on the Proposed Proof

**Core proof: VALID**, with three minor rigor fixes and one scope boundary:

1. **Zero-mass (dummy) tail terms**: To guarantee probability-$1$ separation when `old receiver(x) != old receiver(y)` even if total source mass is $0$, each decision list must end with one width-$u$ term per receiver leaf outputting `(dummy, old_receiver)` (not a single unconditioned default).
2. **Summing over block counts $v \in \{1, \dots, a\}$ without an extra factor of $a$**: Either view the sampled lists as an infinite i.i.d. tape $\mathbf{L} = (L_1, L_2, \dots) \sim \mathcal{D}^{\otimes \infty}$ (since `aux` encodes block boundaries, $(\rho, v, \beta) \mapsto (\rho^*, \text{aux})$ is injective across all $v$ simultaneously for fixed $\mathbf{L}$), or count per-$v$ block partitions explicitly as $\binom{a-1}{v-1}(2w)^a$, yielding $\sum_{v=1}^a \delta^{-v}\binom{a-1}{v-1} = \delta^{-1}(1+\delta^{-1})^{a-1} \le 2^{a-1}\delta^{-a}$ and $\frac{1}{2}(8pw/(\delta(1-p)))^a$.
3. **Probe clock indexing**: On the constant-size cube $\{0,1\}^3$, probe clocks must be indexed by `(head h, copy r, source j)` (or `(h, r, j, old_state_i, old_state_j)`), **not** by restriction-dependent decision-tree leaves, so that $P_i^{(l)}$ is independent of the cube and satisfies `ranked.md` line 92's face-to-cube lifting. (Note: `old self history` is optional; keeping only `true state` also works.)
4. **Scope boundaries**:
   - **State-level vs. final-answer stability**: Unlike `ranked.md`'s Hoeffding simulation, this proof requires *state-level* stability (preserving the next state), not merely final-answer stability—low-order state jitter of size $2^{-p} \ll \eta$ can break layer-1 separation.
   - **Why probes are required (and why (2) does not directly follow)**: Naive face-to-cube lifting fails for stable softmax—e.g. a 3-source uniform head with threshold $0.8$ and $\eta = 0.1$ computes $\mathrm{AND}(x_1, x_2, x_3)$ while being identically $0$ on all three base 2-switch faces (verified in Test 3). Similarly, `ranked.md` (2)'s deterministic reveal rule on $\{0,1\}^{2r}$ fails for softmax without the $O(\eta^{-2}\log(NDHm))$ ranked simulation.

---

## 2. Sharpening 1: Disjoint-Box Factor-of-2 Separation & Variable $V_{h,c}(x)$

If `old_state(x) == old_state(y)` and `new_state(x) != new_state(y)`, then by stability at **both** $x$ and $y$, the axis-aligned boxes
$$B(x) = \prod_{h,c}[\tilde\mu_{h,c}(x) \pm \eta V_{h,c}(x)], \qquad B(y) = \prod_{h,c}[\tilde\mu_{h,c}(y) \pm \eta V_{h,c}(y)]$$
must be **disjoint**, forcing a single coordinate $(h^*, c^*)$ with
$$|\tilde\mu_{h^*,c^*}(x) - \tilde\mu_{h^*,c^*}(y)| > \eta\bigl(V_{h^*,c^*}(x) + V_{h^*,c^*}(y)\bigr).$$
Since $|\mu(x) - \mu(y)| \le (V_x + V_y)\, d_{\mathrm{TV}}(p_{h^*}(x), p_{h^*}(y))$ (any coupling of $(J, h_J)$ has disagreement probability $\ge d_{\mathrm{TV}}$):
- **Variable $V_{h,c}(x)$**: Works even when $V_{h,c}(x) \ge 1$ varies simultaneously with input $x$ and $(h,c)$ (fixing a gap if only one-sided stability at $x$ were used).
- **Exact softmax**: $d_{\mathrm{TV}} > \eta$ (so per-head $\delta_0 = \eta$, uniform-head $\delta = \eta/H$; probe $L = \lceil 3/\eta \rceil$).
- **Internal grid**: Error per input is $\le N(V+1)/S \le 2NV/S$. At $S \ge 4N/\eta$ (matching `ranked.md` line 161 rather than $8N/\eta$), $|\mu(x)-\mu(y)| > \frac{\eta}{2}(V_x+V_y)$, so $d_{\mathrm{TV}} > \eta/2$ (per-head $\delta_0 = \eta/2$, uniform-head $\delta = \eta/(2H)$; probe $L = \lceil 6/\eta \rceil$).
- **Zero dependence on $m$**: Neither the switching lemma nor the probe depends on the value dimension $m$ (not even $\log m$).

---

## 3. Sharpening 2: Monotone Head-Scanning Switching Lemma (Eliminating $T/\log N$ Losses)

Instead of mixing heads uniformly into $\delta = \delta_0/H$, keep the $H$ per-head list distributions $\mathcal{D}_1, \dots, \mathcal{D}_H$ separate, where every $f(x) \ne f(y)$ has some $h \in [H]$ with $\Pr_{L\sim\mathcal{D}_h}[L(x) \ne L(y)] \ge \delta_0$.

- **Monotonicity Lemma**: For each $h$, let $E_h(\tau) = \{L : \text{first nonfalsified term of } L|_\tau \text{ is unresolved}\}$ and $q_h(\tau) = \Pr_{\mathcal{D}_h}[E_h(\tau)]$. Whenever $\tau'$ extends $\tau$, every falsified or already-satisfied term stays so, hence $E_h(\tau') \subseteq E_h(\tau)$ and $q_h(\tau') \le q_h(\tau)$.
- **Monotone Head-Scanning Tree $T(\rho)$**: Maintain a head cursor $h_{\mathrm{cur}}$ (initially $1$). At any nonconstant node $(\tau, h_{\mathrm{cur}})$, every $h' < h_{\mathrm{cur}}$ was passed only when $q_{h'} < \delta_0$, so by monotonicity $q_{h'}(\tau) < \delta_0$. Since $f|_\tau$ is nonconstant, some $h \in [H]$ has $q_h(\tau) \ge \delta_0$, and necessarily $h \ge h_{\mathrm{cur}}$. Pick the smallest such $h$, sample $L \sim \mathcal{D}_h(\cdot \mid E_h(\tau))$, query its free block, and recurse with cursor $h$.
- **Tail bound**: Along any $v$-block prefix, $1 \le h_1 \le \dots \le h_v \le H$ has $\binom{H+v-1}{v} \le 2^{H+v-1}$ choices, while each block pays only $\delta_0^{-1}$ (not $H/\delta_0$!). Summing with the per-$v$ encoding bound gives
  $$\Pr_{\rho \sim \mathcal{R}_p}[\mathrm{DT}_{\min}(f|_\rho) \ge s] \le \sum_{a \ge s} \left(\frac{4pw}{1-p}\right)^a \sum_{v=1}^a \delta_0^{-v}\binom{a-1}{v-1}\binom{H+v-1}{v} \le 2^H \sum_{a \ge s} \left(\frac{12pw}{\delta_0(1-p)}\right)^a.$$
  At $p = \delta_0 / (100w)$ (independent of $H$), this is $< 2^H \cdot 8^{-s}$ (verified in Test 2 & Test 5).
- **Iterated bound**: Setting $s = H_a + T$ gives failure probability $\le 8^{-T}$ per row (and $T = \lceil \log_2(2N^3 D)/3 \rceil$ suffices for $N^2 \cdot ND \cdot 8^{-T} \le 1/2$). Using `ranked.md` (4) for the probe on the last step $l$, we replace $\tilde A_l = O(1)^l T^{l-1}\prod_{a=1}^l(H_a/\eta)$ by
  $$A''_l = O(1)^l \cdot \frac{H_l}{\eta_l} \prod_{a=1}^{l-1} \frac{H_a + T}{\eta_a}.$$
  For fixed $D \ge 2$ and uniform $(H, \eta)$, $(A''_{D-1})^2 + A''_D = \Omega(N)$ yields $H/\eta = \Omega_D(N^{1/(2D-2)})$ with **zero logarithmic loss** whenever $H \ge \log N$ (in particular, unconditionally for constant $\eta$!). Note: Håstad/IMP multi-switching ($t \cdot N^{c/t}$) still bottoms out at $t = \Theta(\log N)$ for width $N$, so this monotone head-scan is strictly better in $H$.

---

## 4. Sharpening 3: Weaker-than-Uniform Separation

1. **Good-set / high-probability stability ($G \subseteq \{0,1\}^n$)**: If stability holds only on a subset $G$ (e.g., $\Pr[x \notin G] \le 1/100$ under i.i.d. uniform and planted-triple inputs), stop $T(\rho)$ whenever $f|_{\tau \cap G}$ is constant. The switching lemma bounds $\mathrm{DT}_{\min}(f|_G; \rho)$ with zero loss; on $\{0,1\}^3$, all 8 vertices fall in $G$ with probability $\ge 1 - 8/100$, so (3) and (1) carry over without worst-case stability on all $M^N$ inputs (Test 4A).
2. **Hamming-1 (edge-only) separation**: On all of $\{0,1\}^n$, every subcube $\tau$ is connected under single-bit flips, so separation is needed **only** on adjacent pairs $(x, x \oplus e_j)$ with $f(x) \ne f(x \oplus e_j)$—both for the switching lemma and for the 3-cube probe (Test 4B).
3. **$\ell_1$ (sum-of-heads) separation**: If only $\sum_{h=1}^H d_{\mathrm{TV}}(p_h(x), p_h(y)) \ge \gamma$ (each head moving by $\gamma/H$), the uniform-head switching lemma still gives $\delta = \gamma/H$, and the probe with $L = \lceil 3/\gamma \rceil$ clocks per head still misses with probability $\prod_h (1 - d_{\mathrm{TV}})^L \le e^{-L\gamma} \le e^{-3}$ (Test 4D).
4. **Average-case pairwise separation FAILS**: $f(x) = (x_1, \mathrm{XOR}(x_2, \dots, x_n))$ has average separation $2/3$ under width-1 list `x_1`, yet $\mathrm{DT}_{\min}(f|_\rho) = \Omega(pn)$ (Test 4C).

---

## 5. Literature Check

- **Decision-list switching lemmas**: Rossman (2020, arXiv:2012.05132, *Shrinkage of Decision Lists and DNF Formulas*); Lovett–Wu–Zhang (*Decision list compression by mild random restrictions*).
- **Multi-list / top-$k$ switching**: Ding (2026, arXiv:2611.39147, *Average-Case Lower Bounds For Sparse-Attention LLMs*, Lemma 5.1); Impagliazzo–Matthews–Paturi (2012) & Håstad (2014) multi-switching lemmas.
- **Transformer Match3 lower bounds**: Sanford–Hsu–Telgarsky (2023/2024); Kozachinskiy et al. (2025, *Strassen Attention*, 1-layer split-VC).
- **Weighted sampling / exponential clocks**: Gumbel-max / Consistent Weighted Sampling (Manasse–McSherry–Talwar; Ioffe).
- **Novelty**: The conditional-resampling switching lemma for probabilistically separating decision lists (plus the monotone head-scanning multi-family sharpening above) appears genuinely new in the switching-lemma literature.
