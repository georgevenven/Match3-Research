# InteriorAudit Summary

Scope: `sprint/checkerboard.md` ("Inspect a small fraction" through (8)), intersecting `sprint/normalization.md` ("Several dense layers"), `stability.md`, `ranked.md`, `sparse_layers.md`. Verified by `audit_tests.py`.

## Audit Findings

1. **Gap (fixable): unbounded value dimension $m_a$ in `normalization.md` (7) & `checkerboard.md` (8).**
   - `normalization.md` line 109 invokes $r_0 = \lceil 2\eta_a^{-2}\ln(C H_a m_a)\rceil$ and writes $d_a = C_0 Q_a \ell^3$ claiming all displayed parameters are $\le N$, but $m_a$ ($a\ge2$) is absent from $Q_a$, $K$, and $J$ (which charges only the unrestricted layer).
   - Counterexamples (`audit_tests.py`): for $m_a=\binom{N}{r_0}$ under uniform attention ($R=N, Q_a=O(1)$), Hoeffding fails w.p. $1$ (error $>1$); for a constant-distance code of $2^{cN}$ half-subsets ($R=N/2, \eta_a=1/2, Q_a=O(1)$), Gershgorin's theorem forces any degree-$d_a$ signed-measure approximation with $\|M-\delta_y\|_1<1/2$ to have $d_a=\Omega(N)$.
   - Fix: assume $m_a\le N^{O(1)}$ or multiply $d_a$ by $\log_2(2 H_a m_a)/\ell$ (replacing one $\ell$ by $\log_2(2 N m_a)$ in $Q_a$/$d_a$).

2. **Verified sound (no fatal gaps):**
   - Full-cube public thinning & adaptive reveal charging (`checkerboard.md` lines 135–158): entry-cube radius-2 capture avoids path conditioning; pre-sampled clocks avoid conditioning on survival; public enumeration tests no undisclosed bits; exact $j=1$ coupling with varying $m(\pi)\in[0.99n,n]$.
   - Two neighboring settings & mates: on survival of non-actual $u$ ($B_u=B_{\bar u}=0$), retained mass still pointwise dominates $\sum_{v\neq u} m_v B_v$; edge mean bound $2V\max(p,q)\le 16V\theta_a/\beta$ is sharp; 5-position charging cube has pairwise independent alternatives across all $\binom52$ pairs.
   - $\gamma_2$ spectral bound (7), deterministic exact case, and failure-tape hypotheses all check out.

## Usable Improvements

1. **Joint truncation $T=v$ in `normalization.md` (lines 109–133):** Choose polynomial one-row error $e=(2N)^{-C_2}$ with absolute $C_2=c_1+16$ ($C_0=7, C_1=15, c_1=17$ are independent of $C_2$, no circularity). Then $\|M_r-\delta_y\|_1\le (2N)^{-(C_2-2)r}$, $\sum_{j\ge0} (2N)^{(C_2-5)j}\|D_j\|_1\le2$, allowing truncation at $T=v$ with $v'=3d_a v$. Drops $\ell$ per dense layer unconditionally ($K=\prod_{a=2}^D(C Q_a\ell^3)$, and $\ell^2$ per all-broad or $L_a\ge\ell$ mixed layer).
2. **Geometric thinning & min-$\theta_a$ in `checkerboard.md` (8):** Set $\beta_a=c_0 2^{-(d-a)}$ and $\theta_a=\min(\beta_a\eta_a/64,\beta_a/(160L))$. Since $B_{a+1}/B_a\ge 4096 T$, $\sum_a (B_a/\beta_a)^2=O(B_d^2)$ and $\sum_a 2n\beta_a\le 4c_0 n$. Removes $(d+1)$ completely from $A$ and sharpens $A$ from $C_2(d+1)L^2 B_d$ to $C_2 L(1+\eta_d L)B_d$.
3. **Internal grid & ranked $A'_d$:** Internal grid avoids the $\ell$ factor in $h=O(KJ)$, giving $A^2 K^3(J+\ell^2)\ell^2=\Omega(N)$; `ranked.md` (4)'s $A'_d$ also applies in (8).
