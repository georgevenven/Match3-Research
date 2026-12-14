# Independent Mathematical Review of `sprint/paired_cells.md` and Extensions

## 1. Executive Audit Summary

We independently audited every theorem, lemma, and numerical construction in [`sprint/paired_cells.md`](../paired_cells.md), cross-checked against [`sprint/planted_xor.md`](../planted_xor.md) and the exact Lean arithmetic definitions in [`output/FullHead.lean`](../../work/FullHead.lean) and [`output/Grid.lean`](../../work/Grid.lean), and verified all claims and new results in [`verify_review.py`](verify_review.py) (output in [`verify_review.txt`](verify_review.txt)).

| Component of `paired_cells.md` | Verdict | Key Finding |
|---|---|---|
| Abstract cell lower bound (lines 34–109) | **Sound** | All steps verified. Correlation inequality (4) holds even at $\alpha = 1 - 5\lambda$ (constant improvement only). |
| Simultaneous sign-cell compression of exact real softmax (lines 111–141) | **Sound** | **Immune to adversarial near-ties and exact ties** (details in §2). Uniformly valid in $p$. |
| Dense signed expectation bound (lines 143–211) | **Sound, partially superseded on all-input promise** | On all-input Match3, [`planted_xor.md`](../planted_xor.md) already yields $\widetilde\Omega(N/C^5)$ (stronger for $C \ll N^{2/11}$). `paired_cells.md` stays genuinely non-redundant on **0/1-hit promises** and $C \in [N^{2/11}, N^{1/4})$. Random partitioning sharpens $C^{-4/3}$ to $C^{-2/3}$ under $|f_{t,z}| \le 1$ and removes $\ell_1$ cancellation (§3). |
| Exact $B^{192}$ floor control (lines 213–242) | **Sound** | Verified directly with 2400-digit exact $a = \lfloor S \ln D_0 \rfloor$ and exact `FullHead.head B` ($S = B^{192}$), plus Head 3 copy and Layer 2 OR (§4). |
| Extension: unconstrained-normalizer relative-margin softmax | **New theorem + exact barriers** | Random-block + adaptive-prefix proof yields $b = \Omega(\min(n\lambda/C^2, \lambda/(C^3\tau)))$ (sharpened to $C^{-2}$ via clipping) for dispersed/bounded-tail unconstrained softmax, plus an unconditional spike dichotomy and 3 explicit finite barriers (§5). |

---

## 2. Audit of Simultaneous Sign-Cell Compression (Near-Ties & Exact Ties)

In [`paired_cells.md` lines 111–141](../paired_cells.md#L111-L141), each first-layer head coordinate is written as
$$\frac{A_1(X) + B_1(Y) + c_1(t)}{A_2(X) + B_2(Y) + c_2(t)}, \qquad A_2(X) + B_2(Y) + c_2(t) > 0.$$
A monotone $p$-bit quantizer partitions $\mathbb{R}$ into at most $2^p$ intervals (open, closed, half-open, or singletons), determined by at most $2^p - 1$ boundary thresholds $\tau_r$. Recording the **ternary sign** $\operatorname{sgn}(A_1 - \tau A_2 + B_1 - \tau B_2 + c_1(t) - \tau c_2(t)) \in \{-1, 0, +1\}$ determines the quantized output under **either** equality convention and even when an output level is a singleton $\{\tau\}$.

**Can adversarial comparisons near ties break the compression?** **No.** Four properties make the argument completely scale- and perturbation-invariant:

1. **Exact relative-interior pieces.** Adding a bounding box and triangulating convex faces of the sampled arrangement $\mathcal{L}_S$ strictly via diagonals between existing vertices partitions the box into open triangles, open edges, and vertices. For any sampled line $\ell \in \mathcal{L}_S$ and any piece $d$:
   - if $d$ is a vertex, it has one point so no two points are distinguished;
   - if $d$ is an open edge of an arrangement line, $\ell$ either contains $d$ (constant sign $0$ on $d$) or misses $d$ (else $\ell \cap d$ would be a vertex splitting $d$);
   - if $d$ is an open triangle or triangulation diagonal inside an open face $F$ of $\mathcal{L}_S$, then $\ell \cap F = \emptyset$ so $\ell$ has constant nonzero sign on $d$.
   Hence every actual piece has strictly constant ternary sign on every sampled Bob string, even if Alice points sit on sampled lines, coincident lines, or concurrent vertices.
2. **Scale-invariant candidate count.** Every conceivable line belongs to a fixed universe $U$ of size at most $2^n(2n)2^p + 4$ (constant tests need no lines; notice $A_1 - \tau A_2$ always has coefficient $1$ on $A_1$). Every vertex is the intersection of two non-parallel lines in $U$, and every candidate piece is determined by at most $3$ vertices, giving $\le 3|U|^6$ candidates regardless of how close Alice points lie to Bob's lines (even $10^{-10^{100}}$). Thus $s = \lceil 100(N+p+1)/\xi \rceil$ forces $3|U|^6 e^{-s\xi} \ll 1$ for all $N, p$.
3. **Soundness of representative decoding.** Alice sends her piece ID $d$; Bob sends his sign cell in the arrangement of all menu tests for the $\le R$ fixed piece representatives $a^{(d)} \in d$. Whenever the true ternary sign at $A(X) \in d$ differs from that at $a^{(d)} \in d$ (including $+1$ vs $0$, $-1$ vs $0$, or $+1$ vs $-1$), the Bob-only event $F_d$ ("some menu test distinguishes two points in $d$") necessarily occurs.
4. **Adversarial alignment under mask correlation.** Even if an adversary deliberately places near-ties on correlated $(X, Y)$ pairs, (4) and Hölder's inequality on the disjoint events $\{E_d\}$ give
   $$P[\text{simulation error}] \le \sum_{d=1}^R (P(E_d)P(F_d))^\alpha \le R^{1-\alpha}(2\xi/\lambda)^\alpha.$$
   Since $R = O((N+p+1)^2 (2^p \cdot 10N)^{202})$, $1-\alpha = (10\ln(2n))^{-1}$, and $\xi = (2^p \cdot 10N)^{-100}$, the exponent on $(2^p \cdot 10N)$ is $\le -100 + 30.4/\ln(2n) < -89$ for $2n \ge 20$, keeping the error strictly below $N^{-20}$ uniformly in $p \ge 0$.

Verified on exact rational `Fraction` adversarial instances with $10^{-30}$ near-ties, exact ties, coincident lines, concurrent intersections, and singleton quantizer levels, plus asymptotic checks up to $N = 10^6, p = 10^5$ in [`verify_review.py`](verify_review.py).

---

## 3. Audit of Dense Signed Expectation, Overlap with `planted_xor.md`, and Sharper $C, m, H$ Dependence

### 3.1 Verification and Comparison with `sprint/planted_xor.md`
All steps in [`paired_cells.md` lines 143–211](../paired_cells.md#L143-L211) are sound. (Minor exposition note: line 153 assumes $C \le n^{1/10}$, though the TV bound $O(C/\sqrt{n\lambda}) = o(1)$ and simulation error $O(CN^{-17}) = o(1)$ remain valid across the entire nontrivial range $C = o(n^{1/4}\lambda^{3/4})$.)

However, inspecting [`sprint/planted_xor.md`](../planted_xor.md#L208-L226) reveals an important scope overlap that must be stated clearly to avoid a weaker rederivation:
- **If** the hypothesis of `paired_cells.md` line 149 ($\sum_z |f_{t,z}| \le C$ and $E[S] \ge 1$ on positives, $E[S] \le -1$ on negatives) holds on **all** Match3 inputs (including multi-hit inputs with $r$ planted groups), then in `planted_xor.md` each term satisfies $|f_z| \le C$, giving total static budget $B = NC$. On $r$ planted groups, $L(A) = E[S \mid \text{plant } A]$ obeys $|L(A)| \le C$, $L(\emptyset) \le -1 + O(CN^{-2})$, and $L(A) \ge 1$ for $A \ne \emptyset$.
- Applying `planted_xor.md` eq. (12) with $k = \lceil \log_2(16NC) \rceil + 6$ and $r = 10 C k^2$, dropping degrees $\ge k$ leaves a symmetrized degree-$(k-1)$ polynomial $P$ on $[0, r]$ with $|P(j)| \le 2C$ on $j = 0, \dots, r$ and $|P(1) - P(0)| \ge 1$. Markov's inequality ($P_* \le 2C + P_*'/2$, $P_*' \le (2k^2/r)P_*$) gives $P_*' < 0.5 < 1$, a contradiction. Thus `planted_xor.md` eq. (12) **already implies**
  $$h + C \log^3(NC) = \Omega\!\left(\frac{N}{C^5 \log^{10}(NC)}\right) \implies Hm(p + \log(2N)) = \widetilde\Omega\!\left(\frac{N}{C^5}\right)$$
  (via `planted_xor.md` line 222's interactive rank-comparison simulation with $K = 2$).
- **Where `paired_cells.md` Section 4 remains strictly non-redundant:** (i) on **0/1-hit promises** (where inputs have at most one match, so `planted_xor.md`'s $r$-group multi-hit test cannot run), and (ii) in the large-$C$ regime $N^{2/11} \ll C \ll N^{1/4}$ where $N^{1/3}/C^{4/3} > N/C^5$.

### 3.2 Sharper Dependence on $C$ via Random Partitioning ($\ell_2$ + Total Score Bound)
In `paired_cells.md` line 187, deterministic blocking bounds $\sum_G F_G^2 \le (\sum_z |f_{t,z}|)^2 \le C^2$. Replace the deterministic partition by a **uniformly random partition** $G_1, \dots, G_M$ of $[N]$ into blocks of size $s$ (padding with $< s$ zero workers to $N' = Ms < 2N$). For any real vector $(f_1, \dots, f_N)$ with $S = \sum_z f_z$:
$$E_{\text{part}}\left[\sum_{r=1}^M F_{G_r}^2\right] = \left(1 - \frac{s-1}{N'-1}\right)\sum_{z=1}^N f_z^2 + \frac{s-1}{N'-1} S^2 \le C_2^2 + \frac{s}{N} C_0^2,$$
where $C_2^2 := \sum_{z=1}^N f_{t,z}^2$ and $|S| \le C_0$. (In simulation transfer, clip each $|f_z| \le C_2$ so failure prob $O(N^{-18})$ adds $O(N^{-16}C_2^2)$ to both moments.) Substituting into Cauchy–Schwarz over $(r, \text{part}, \text{mix})$ yields
$$\frac{1}{18} \le \left(C_2^2 + \frac{s}{N} C_0^2\right) \cdot O\!\left(\frac{b}{s\lambda} + \frac{s b^2}{n\lambda^2}\right).$$
Three immediate strengthenings follow:
1. **Eliminates the $\ell_1$ cancellation budget.** Only $C_2 = (\sum_z f_{t,z}^2)^{1/2}$ and $|S| \le C_0$ matter. Even dense canceling sums like $f_z = \pm 1/\sqrt{N}$ ($\sum |f_z| = \sqrt{N}$, $C_2 = C_0 = 1$) force $b = \Omega(n^{1/3}\lambda)$.
2. **Quadratic $C$-sharpening under per-worker bound $|f_{t,z}| \le B_0$.** Since $C_2^2 \le B_0 C$ (with $\sum |f_z| \le C$), choosing $s = \lceil\sqrt{n\lambda/b}\rceil$ gives
   $$1 = O\!\left(\frac{B_0 C b^{3/2}}{\sqrt{n}\lambda^{3/2}} + \frac{C_0^2 b}{n\lambda}\right) \implies b = \Omega\!\left(\min\!\left(\frac{n^{1/3}\lambda}{(B_0 C)^{2/3}},\; \frac{n\lambda}{C_0^2}\right)\right).$$
   In particular, when $|f_{t,z}| \le 1$ ($B_0 = 1$, $C_0 \le C \le \sqrt{n}$), `paired_cells.md`'s **$C^{-4/3}$ sharpens to $C^{-2/3}$**. When $B_0 = C/N$ (flat sums), taking $s = 1$ gives **$b = \Omega(n\lambda/C^2)$** (nearly linear in $N$).
3. **Tightness of $C^{-4/3}$ when $B_0 = C$.** In the abstract per-block energy bound $\sum_i E_*[u_i^2] \le sb$, $u_i^{(r)}, v_j^{(r)} \in \{0, \eta\}$ with $\eta^2 = \sqrt{s}b/(\sqrt{n}\lambda)$ achieves $E[\max_r |u_i^{(r)} v_j^{(r)}|] = \Theta(\sqrt{s}b/(\sqrt{n}\lambda))$, showing the Cauchy–Schwarz step cannot improve $C^{-4/3}$ for single-spike sums ($B_0 = C$) without stronger multi-block structure; meanwhile constructive block covering gives $b = O(\sqrt{n/C})$.

### 3.3 Dependence on $m, H$
In simultaneous sign-cell compression, all $m$ coordinates of one head share the same denominator $A_{h,2}(X)+B_{h,2}(Y)+c_{h,2}(t)$, but each coordinate has an independent numerator and $2n$-entry worker menu (so even at $p = 1$, each coordinate's planar arrangement has $\ge n^2$ cells and requires $\Omega(\log N)$ bits). Thus $b = O(Hm(p+\log(2N)))$ is linear in $Hm$ with no avoidable polynomial loss in $m$ or $H$.

---

## 4. Audit of Exact $B^{192}$ Floor Control

We audited [`paired_cells.md` lines 213–242](../paired_cells.md#L213-L242) directly against [`output/FullHead.lean`](../../work/FullHead.lean#L14-L17) (`head R t v = ∑ j, q R (q R (q R (exp (t j)) / Z) * v j)`) and [`output/Grid.lean`](../../work/Grid.lean#L16) (`q R x = ⌊x * R^192⌋ / R^192`) with $R = B$, $S = B^{192}$:

- **Exactness of scores & dot products:** Using 2D/3D vectors with entries in $\{0, 1, 16j/S, 16(-i+d)/S, (a+16t-8)/S\}$, every coordinate and every inner-product term is an exact integer multiple of $1/S$ (zero dot-product rounding error).
- **Tighter residual bound:** In $\frac{S(Z-B)}{B} - (16u - 8) = \frac{16n(n-1)}{B} + (\frac{D_0}{B}-1)d' + (a - S\ln D_0) + \frac{S}{B}\text{err}_{\text{target}}$, for all $N \ge 9$ (both odd $N$ with $0$ pads and even $N$ with $1$ pad): the four terms lie in $[0, 1/64]$, $(-17/256, 17/256)$, $(-1, 0]$, and $(-1/B, 1/256)$, respectively, giving total residual in $(-1.09, +0.09) \subset (-2, 2)$.
- **Exact arbitrary-precision check (not just intervals):** Unlike `paired_cells.py`, [`verify_review.py`](verify_review.py) computes exact $a = \lfloor S \ln D_0 \rfloor$ and exact $\lfloor S \exp(\text{score}) \rfloor$ at 2400-digit decimal precision for $S = B^{192}$ ($N \in \{9,10,11,12,17,18\}$), confirming exact $q - \mathbf{1}_{j < u}$ probability ticks, exact Head 3 symbol copying ($-C(x-y)^2$ with $C = \lceil \ln S \rceil + 1$), and exact Layer 2 uniform-head OR.

---

## 5. Extension to Relative-Margin Normalized Softmax with Unconstrained Normalizer

Consider a Layer-2 normalized softmax head (in the cell model, transferred from exact real Layer-1 softmax with zero second-moment blow-up because $|R| \le C$ pointwise after clipping $v_{t,z}$ to $[-C, C]$):
$$R(X, Y, t) = \frac{\sum_{z=1}^N w_{t,z}(Z_{\text{target}}, Z_z)\, v_{t,z}(Z_{\text{target}}, Z_z)}{\sum_{z=1}^N w_{t,z}(Z_{\text{target}}, Z_z)}, \qquad w_{t,z} \ge 0,\; W = \sum_{z=1}^N w_{t,z} > 0 \text{ unconstrained},\; |v_{t,z}| \le C.$$

Note first why **`planted_xor.md` cannot cover unconstrained normalizers** (Barrier 3 in [`verify_review.py`](verify_review.py)): with a public target $a$, a 2-layer transformer with $H = O(1), m = O(\log N)$ checks for mates in Layer 1 and sets $w_z = N^6, v_z = +1$ on a mate vs $w_z = 1, v_z = -1$ otherwise, achieving $R = -1$ on negatives and $R > 0.999$ on **every** positive (1-hit and multi-hit) with $C = 1$. An input-dependent target (as in `paired_cells.md`) is therefore necessary.

### 5.1 Theorem (Random-Block Approximation & Spike Dichotomy for Unconstrained Normalizers)
Let $p_z := w_{t,z}/W$, $H_\tau := \{z \in [N] : p_z > \tau\}$, $p(H_\tau) := \sum_{z \in H_\tau} p_z$. Draw a **single uniformly random block** $G \subseteq [N]$ of size $s$ independent of $(X, Y, t)$ and define the block-restricted softmax $R_G := \sum_{z \in G} w_{t,z} v_{t,z} / \sum_{z \in G} w_{t,z}$ ($0$ if denominator is $0$).

**Lemma (Scale-Free Random-Block Bound).** *For every $w \in (0,\infty)^N$, $v \in [-C, C]^N$, $\tau > 0$, and $1 \le s \le N$,*
$$E_G[|R_G - R|] \le 8 C \sqrt{\frac{N\tau}{s}} + \frac{32 C N\tau}{s} + 16 C\, p(H_\tau).$$
*If $\phi(r) := \operatorname{clip}_{[-1, 1]}(r)$, then the middle term sharpens to $32 N\tau/s$:*
$$E_G[|\phi(R_G) - \phi(R)|] \le 8 C \sqrt{\frac{N\tau}{s}} + \frac{32 N\tau}{s} + 16 C\, p(H_\tau).$$

*Proof.* If $p(H_\tau) > 1/2$, then $|R_G - R| \le 2C < 4C p(H_\tau)$. Otherwise $p(L_\tau) = 1 - p(H_\tau) \ge 1/2$ for $L_\tau = [N] \setminus H_\tau$. Set $V_L = \frac{N}{s}\sum_{z \in G \cap L_\tau} p_z$, $V_H = \frac{N}{s}\sum_{z \in G \cap H_\tau} p_z$, $U_L = \frac{N}{s}\sum_{z \in G \cap L_\tau} p_z(v_z - R)$, and $U_H = \frac{N}{s}\sum_{z \in G \cap H_\tau} p_z(v_z - R)$. Since $|U_H| \le 2C V_H$, on $\{V_L \ge 1/4\}$ we have $|R_G - R| = |U_L + U_H|/(V_L + V_H) \le 4|U_L| + 8C V_H$, while on $\{V_L < 1/4\}$ we have $|R_G - R| \le 2C$ (and $|\phi(R_G) - \phi(R)| \le 2$). Under sampling without replacement:
- $E_G[V_H] = p(H_\tau)$,
- $\Pr_G[V_L < 1/4] \le 16 \operatorname{Var}_G(V_L) \le \frac{16 N}{s}\sum_{z \in L_\tau} p_z^2 \le \frac{16 N\tau}{s}$,
- $|E_G[U_L]| = |\sum_{z \in H_\tau} p_z(v_z - R)| \le 2C p(H_\tau)$ and $\operatorname{Var}_G(U_L) \le \frac{4C^2 N}{s}\sum_{z \in L_\tau} p_z^2 \le \frac{4C^2 N\tau}{s}$, so $E_G[|U_L|] \le 2C p(H_\tau) + 2C\sqrt{N\tau/s}$.
Combining yields both inequalities, independent of $W$. $\square$

**Theorem (Consequences via Block-Adaptive Posterior Estimates).** For each realization of $G$, select its adaptive query prefix $Q_G^A, Q_G^B$ of size $\le s$ satisfying eq. (6) of `paired_cells.md`, yielding block posteriors $u_{it}^{(G)}, v_{jt}^{(G)}$ with $E_{\text{mix}}[(u_{it}^{(G)})^2 (v_{jt}^{(G)})^2] = O(b/(n\lambda) + (sb/(n\lambda))^2)$.
1. **Expectation margin ($E_{11}[R] \ge 1$, $E_{10},E_{01},E_{00}[R] \le -1$):** Since $R_G$ is $\mathcal{F}_G$-measurable and $|R_G| \le C$,
   $$\frac{1}{3} \le E_{\text{mix}}[R\sigma_i\tau_j] \le O\!\left(C\sqrt{\frac{b}{n\lambda}} + \frac{Csb}{n\lambda}\right) + 8C\sqrt{\frac{N\tau}{s}} + \frac{32CN\tau}{s} + 16C\,E_{\text{mix}}[p(H_\tau)].$$
   - **Unconditional Spike Dichotomy:** For $b \ll n\lambda/C^2$, setting $s = \lfloor n\lambda/(K_0 C b)\rfloor$ and $\tau = \Theta(\lambda/(C^3 b))$ forces $E_{\text{mix}}[p(H_\tau)] \ge \frac{1}{96C}$ (so $\ge \frac{1}{96C}$ mass must concentrate on at most $O(C^3 b/\lambda)$ workers).
   - **Dispersed Unconstrained-Normalizer Lower Bound:** Whenever $E_{\text{mix}}[p(H_\tau)] \le \frac{1}{200C}$ (in particular whenever $E_{\text{mix}}[\sum_z p_z^2] \le \tau$),
     $$b = \Omega\!\left(\min\!\left(\frac{n\lambda}{C^2},\; \frac{\lambda}{C^3\tau}\right)\right),$$
     giving $Hm(p + \log(2N)) = \widetilde\Omega(N/C^3)$ when $\tau = O(1/N)$ — **nearly linear in $N$** even on 0/1-hit inputs with arbitrarily varying $W \in (0, \infty)$.
2. **High-probability margin ($\Pr_{11}[R \ge 1] \ge 3/4$, $\Pr_{10,01,00}[R \le -1] \ge 3/4$):** Applying $\phi = \operatorname{clip}_{[-1,1]}$ yields $|\phi(R)| \le 1$, eliminating $C$ from both the TV contrast error ($O(1/\sqrt{n\lambda})$) and $|E[\phi(R_G)\sigma_i\tau_j]| \le O(\sqrt{b/(n\lambda)} + sb/(n\lambda))$, sharpening the bound to
   $$b = \Omega\!\left(\min\!\left(n\lambda,\; \frac{\lambda}{C^2\tau}\right)\right)$$
   and the spike threshold to $\tau = \Theta(\lambda/(C^2 b))$.

### 5.2 Exact Barriers for General Spiky Softmax & Max-Priority Overruling
What remains open in the fully general spiky regime (where $E_{\text{mix}}[p(H_\tau)] \ge \Omega(1/C)$ and negative overruling is allowed) is precisely explained by two explicit finite counterexamples verified in [`verify_review.py`](verify_review.py):
- **Barrier 1 (2-tier giant counterexample):** On positives $w_1 = 10^{10} (+1)$, rest $1 (-1)$; on negatives $w_1 = 10^{20} (-1)$, $w_2,\dots,w_{101} = 10^{10} (+1)$, rest $1 (-1)$. Here $R_{\text{pos}} > 0.99, R_{\text{neg}} < -0.99$, yet for a random block $G$ of size $s = 5$ ($N = 500$), $E_G[R_G]_{\text{neg}} > E_G[R_G]_{\text{pos}} + 0.5$ and the linear-in-$z$ residual $\widetilde{R}_G = R_G + \sum_{z \notin G} \frac{w_z(v_z - R_G)}{W_G + w_z}$ has $E_G[\widetilde{R}_G]_{\text{neg}} > 50$. Thus no single-block ratio or additive-in-$z$ residual preserves the sign or contrast under multi-tier spikes.
- **Barrier 2 (2-worker one-time-pad overruling):** On fair $(X_1, X_2)$ with Worker 1 seeing $X_1 \oplus X_2$ ($w_1 = 10^{10}, v_1 = +1$ on $1$; $1, -1$ on $0$) and Worker 2 seeing $X_2$ ($w_2 = 10^{20}, v_2 = -1$ on $1$; $10^5, -1$ on $0$), the softmax achieves **zero false positives** ($R < -0.99$ whenever $X_1 = 0$) and $R > 0.99$ on $(1,0)$, while **every individual worker has identically zero posterior** $u_{1,1} = u_{1,2} = 0$. This rules out extending `paired_cells.md`'s single-worker marking directly to max-priority receivers with negative overruling; any proof for the general spiky regime must track multi-worker joint posteriors (e.g., via adaptive stopping/conditioning).

---

## 6. Literature Context
- **Match3 and shallow transformer lower bounds:** Sanford, Hsu, & Telgarsky (NeurIPS 2023, *Representational Strengths and Limitations of Transformers*; ICML 2024) introduced Match3 and proved depth-1 communication bottlenecks; Peng, Narayanan, & Papadimitriou (2024, *On Limitations of the Transformer Architecture*) and subsequent finite-precision/splitting-VC works study pairwise attention vs. higher-order reasoning.
- **Correlation inequalities & hypercontractivity:** Eq. (4) of `paired_cells.md` is a self-contained two-point hypercontractive correlation inequality in the lineage of Ahlswede–Gács (1976), Bonami–Beckner, and Mossel–O'Donnell–Regev–Steif–Sudakov for weakly negatively correlated disjoint-support Bernoulli pairs.
- **Planar arrangement $\varepsilon$-nets:** The simultaneous sign-cell compression mirrors Haussler–Welzl (1987) $\varepsilon$-nets / Clarkson–Shor triangulated arrangements (here using an explicit finite line universe $U$ rather than abstract VC dimension).
- **Bounded-score multi-hit OR degree:** The Markov polynomial inequality in §3.1 matches Paturi's (1992) $\Theta(\sqrt{r})$ approximate degree of $\text{OR}_r$ scaled to value range $C$ ($r = \Theta(C k^2)$).
