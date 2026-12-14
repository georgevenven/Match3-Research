# Adversarial Audit of `sprint/grid_depth.md`

**Verdict:** The core proof of [`sprint/grid_depth.md`](../grid_depth.md) (modular Artin–Schreier jet obstruction at $0$, Hermite interpolation from $[1,2]$ to $|z|\le 1$, and linear-in-$B$ depth recurrence yielding $C + (1+B)r^{D-1}\ell^{O_{a,D}(1)} \ge \Omega(N)$) is **mathematically sound after one concrete arithmetic repair** (tying the common-denominator rescaling of $w_i$ to its magnitude bound) and **four minor protocol/exposition fixes**. Below are the explicit counterexamples, repairs, tightened/alternative precision bounds, higher-dimensional Frobenius analysis, and independent test results ([`verify_audit.py`](verify_audit.py), [`test_output.txt`](test_output.txt)).

---

## 1. Arithmetic Assumptions & Explicit Counterexamples

### Gap A1 (Real specification bug): Unbounded numerator under rescaling (`grid_depth.md:9, 27, 72, 87`)
- **Issue:** Line 9 allows rescaling sender factors $w_i$ by a common positive number to obtain a common denominator $\le N^a$ for $k_i, w_i, w_i v_i$, while `rational_depth.md:15` only constrains the *ratio* of $w_i$ to $\le N^a$ (rescaling to $[N^{-a}, 1]$). The text does not require the **same** rescaling to achieve both $w_i \in [N^{-a}, 1]$ and the common denominator $\le N^a$.
- **Explicit counterexample** (verified in Test 2A): Take $w_i = 2^M + i$ ($M \gg \log N$, e.g. $N=64, M=80$), $v_i \in \{0,1\}$, $k_i = i/N$.
  - Satisfies `rational_depth.md:15` (ratio $< 2 \le N^a$) and `grid_depth.md:9` as literally stated (common denominator $1 \le N^a$ for $w_i, w_i v_i$; $N$ for $k_i$).
  - **Breaks four steps simultaneously:**
    1. $y_0 = T(0)/Z(0)$ has reduced denominator $\Theta(N 2^M)$ (82 bits for $M=80$), violating the $O_a(\ell)$-bit height/announcement claim (lines 27, 87).
    2. Normalizing by $w_{\max} = 2^M + N - 1$ (line 87) produces $w'_i = (2^M + i)/(2^M + N - 1)$ with exponential denominator $2^M + N - 1$ (81 bits).
    3. $|T(z)|, |Z(z)| \le N^{a+1} e^{8B}$ (line 72) fails by $2^M$.
    4. $A^d c_j$ has logarithmic height $\Theta(dM)$ instead of $\operatorname{polylog}(N)$, breaking the prime bound $p \le \ell^{O(1)}$ (line 43).
- **Repair:** Require a **single** common positive rescaling under which simultaneously $N^{-a} \le w_i \le 1$ (or $w_i \le N^a$) and $k_i, w_i, w_i v_i$ share a common denominator $D \le N^a$. Then $w_{\max} = M/D$ with $1 \le M \le D \le N^a$, so dividing by $w_{\max}$ keeps $w'_i \in [N^{-a},1]$, multiplies denominators by at most $M \le N^a$, and keeps $\operatorname{denom}(y_0) \le N \cdot D \le N^{a+1}$ (verified in Test 2A).

### Confirmation A2: Necessity of common grid & sharpness of Section 1 Lemma (`grid_depth.md:29–55, 97`)
- **Separate key denominators fail catastrophically** (Test 2B): For $m$ keys $k_i = 1/p_i$ (first $m$ primes), $A = \prod_{j=1}^m p_j = \exp(\Theta(m \log m))$ (227 bits at $m=40$), forcing every prime $p \le p_m$ to divide $A$ and collapsing $A^{-(d+pj)}$.
- **Modular jet identity & sharpness** (Test 1): Verified eqs. (2)–(4) in exact `Fraction` arithmetic on 10 random grid instances; every witness derivative satisfies $|G^{(l)}(0)| \ge A^{-(d+l)}$ with $l \le pj$. The order bound $l \le pj$ is **exact/sharp**:
  - Attention Padé witness: $Z(t)=1+e^{-t}$, $T(t)=1-e^{-t}$, $P(t,y)=t-2y$ ($y_0=0, j=1, p=3$) has $G^{(0..2)}(0)=0, G^{(3)}(0)=1$.
  - General prime witness ($p=3,5,7$): $G(t) = t + \sum_{k=0}^{p-1} a_k e^{kt}$ with $A \mid (p-1)!$ ($p \nmid A$) has $G^{(0..p-1)}(0) = 0$ and $G^{(p)}(0) = (p-1)! \equiv -1 \pmod p$.

---

## 2. Analytic Truncation, Contour Bounds & Tightened Exponents

- **Dividing out $(y - y_0)^k$ (`grid_depth.md:66`):** Valid; clearing $q_0^{\deg_y P}$ suffices (tighter than $q_0^{2\deg_y P}$). Edge case $\deg \tilde P = 0$ forces (5) to be empty.
- **Hermite contour bound on $|w|=8, |z|\le 1$ (`grid_depth.md:77–81`):** Airtight ($|z-t_i|/|w-t_i| \le 3/6 = 1/2$, $8/|w-z| \le 8/7 < 2$; verified in Test 3A). Moreover, mapping $\{\operatorname{Re}(w) > -\delta\}$ to $\mathbb{D}$ via $\phi(w)=w/(w+2\delta)$ shows $u/(dB) \ge \delta/\log(1+\delta) \ge 1$ for every $\delta > 0$ (Test 3C), so linear $B$-dependence $u = \Omega(dB)$ is intrinsic to analytic continuation from $[1,2]$ to $0$.
- **Taylor truncation (`grid_depth.md:87`):**
  - If terms with $\lambda_i < -U$ are dropped (`rational_depth.md:164`, $U = L + (2a+1)\ell + 4$, $J = \lceil 20 U \rceil$), error $\le e^{-L}/8$ holds in $O(L+\ell)$ moments **even without** $L \ge B+1$.
  - Without dropping, degree $J = O(L+\ell)$ fails catastrophically when $L \ll B$ (Test 3B: at $B=50, L=10, J=200$, error is $4.22\times 10^{24}$ vs $3.72\times 10^{-44}$ with dropping). Line 87 avoids this only because $L \ge B+1$ ensures $2B < 2L$.
- **Tightened precision exponents (`grid_depth.md:83`):** Tracking `rational_depth.md` Sec. 1 ($d=O_a(\ell)$, $H(\tilde P)=O_a(\ell^4)$) through Sec. 1 ($p = O_a(\ell^4\log\ell)$, $l \le pj = O_a(\ell^5\log\ell)$, $|G^{(l)}(0)| \ge \exp(-O_a(\ell^6\log\ell))$) decouples $B$ from $\ell^6$:
  $$u = O_a(B\ell + \ell^6\log\ell), \qquad L_{\min} = O_a(B\ell^2 + \ell^7\log\ell),$$
  tightening the $B$-term from $(1+B)\ell^9$ to $B\ell^2$ (Test 5).

---

## 3. Alternative Worst Precision

1. **Single-point worst precision vs. multi-point barrier (Test 4):** Even at $B=1$, common grid $A=N$, $w_i=1$, $v_i\in\{0,2\}$, and $\theta=1\ne y_0$ ($H(0)=T(0)-Z(0)=1$), meet-in-the-middle constructions achieve $0 < |f(1)-1| \le 2^{-\Omega(N)}$ (e.g., $1.57\times 10^{-2}$ at $N=13$, $1.68\times 10^{-5}$ at $N=17$, $8.72\times 10^{-9}$ at $N=21$, $3.89\times 10^{-10}$ at $N=25$), while Mahler's transcendence measure only guarantees $\exp(-O(A^2 B^2 \ell))$. Hence uniform Taylor precision without exact flagged-pair comparisons is impossible ($\Omega(N)$ moments), whereas Hermite interpolation caps the *count* of $e^{-L}$-hits at $(1+B)\ell^{O_a(1)}$.
2. **Polylog-bit common grid precision ($A \le 2^{b_{\text{prec}}}$, $b_{\text{prec}}=\ell^{O(1)}$):** Replacing $\ell$ by $\ell + b_{\text{prec}}$ throughout (and taking $h = \lceil c(s + b_{\text{prec}} + \ell^{c'})\rceil$ to union-bound over $2^{O(b_{\text{prec}})}$ cuts, with poly-sized per-receiver cut lists) preserves the bound $C + (1+B)r^{D-1}(\ell + b_{\text{prec}})^{O_D(1)} \ge \Omega(N)$ (Test 5), breaking only at polynomial precision $b_{\text{prec}} = \Omega(N^{1/7})$.

---

## 4. Recurrence & Public Communication Audit (`grid_depth.md:85–95`)

- **Recurrence:** $s_{j+1} \le r(s_j + 1 + B)\Lambda$ unrolls exactly to $s_{D-1} \le (1+B)\sum_{k=1}^{D-1}(r\Lambda)^k = (1+B)r^{D-1}\ell^{O_{a,D}(1)}$ (Test 5). $B$ enters strictly linearly (not $B^{D-1}$), giving $r = \widetilde\Omega_a(N^{1/2})$ at $D=3$ for $B=\ell^{O(1)}$ and $C \le r\ell^{O(1)}$.
- **Minor public-communication repairs:**
  1. *Order of normalization:* Exchanging the maximizing-factor index and normalizing by $w_{\max}$ (end of line 87) must precede computing/sending the four zero-subtotals $T_A(0), Z_A(0), T_B(0), Z_B(0)$ (otherwise unrescaled $w_i$ may be irrational or huge).
  2. *Public symbols:* Target and filler must be included in the extremal-key exchange, $w_{\max}$ exchange, and one party's zero-subtotals (inheriting `interactive_depth.md:108`).
  3. *Hard cap on subtotals:* Enforce an explicit $O_a(\ell)$-bit cap on the four subtotals (aborting on overflow if an earlier protocol error reached an invalid preceding table lacking a common denominator).
  4. *Zero queries:* Once $y_0$ is public, zero-query signs are computed locally at $0$ bits (point location in 2 statistics in line 87 is redundant).
  5. *Count independence verified:* Including $y_0$ ($O_a(\ell)$ bits) in the candidate table description keeps the $2^{s'}$ family independent of $(X,Y,m)$, so union-bounding the change-of-anchor test over all $\le 3N^{2a}$ permitted cuts *before* selecting $y_0$ is valid on the original count law. (If $\operatorname{height}(y_0) > N^a$, $y_0$ cannot appear in the filtered candidate cut list.)

---

## 5. Higher-Dimensional Logit Scores ($k \ge 2$) via Frobenius Obstruction

### Positive extension (First-order / jet obstruction, verified in Test 6A & 6C)
For $k$-dimensional scores $\boldsymbol{\lambda}_i \cdot \mathbf{t}$ with $\boldsymbol{\lambda}_i \in \frac{1}{A}\mathbb{Z}^k$ and $P(\mathbf{t}, y) \in \mathbb{Z}[\mathbf{t}, y]$ satisfying $P(\mathbf{t}, y_0) \not\equiv 0$, choose $\boldsymbol{\alpha}$ with $c_{\boldsymbol{\alpha}} = [\mathbf{t}^{\boldsymbol{\alpha}}] Z(\mathbf{0})^d P(\mathbf{t}, y_0) \ne 0$ and $p > \max_r \deg_{t_r} P$ with $p \nmid A(A^d c_{\boldsymbol{\alpha}})$.
1. **Multivariate Artin–Schreier operator:** Since $D_1,\dots,D_k$ commute and $(D_r^p - D_r)(u e^{\boldsymbol{\lambda}\cdot\mathbf{t}}) \equiv (-\partial_r u)e^{\boldsymbol{\lambda}\cdot\mathbf{t}} \pmod p$,
   $$\left[\prod_{r=1}^k (D_r^p - D_r)^{\alpha_r} G\right](\mathbf{0}) \equiv (-1)^{|\boldsymbol{\alpha}|}\boldsymbol{\alpha}!\,c_{\boldsymbol{\alpha}} \not\equiv 0 \pmod p,$$
   yielding $|\partial^{\boldsymbol{\beta}} G(\mathbf{0})| \ge A^{-(d + p|\boldsymbol{\alpha}|)}$ for some $\boldsymbol{\beta} \le p\boldsymbol{\alpha}$.
2. **Directional first-order Frobenius:** By Schwarz–Zippel, pick $\mathbf{v} \in \{0,\dots,\deg P\}^k$ with $P(s\mathbf{v}, y_0)\not\equiv 0$; then $(D_{\mathbf{v}}^p - D_{\mathbf{v}})^j G(\mathbf{0}) \equiv (-1)^j j! c_j(\mathbf{v}) \not\equiv 0 \pmod p$ with prime $p$ independent of $k$ (verified for $k=2,3$ in Test 6A).
3. **Product-grid & ray-wise consequences:** Telescoping 1D Hermite interpolation across coordinates $G - (\bigotimes_r L_r)G = \sum_r (L_1\otimes\cdots\otimes L_{r-1})\otimes(I-L_r)\otimes I_{>r}(G)$ with $u_r = \lceil C_a \ell u_{r-1}\rceil = (1+B)\ell^{O_{a,k}(1)}$ rules out any $u_1\times\cdots\times u_k$ product grid of non-$y_0$ near-hits (Test 6C), and bounds near-hits on every rational ray $\mathbf{t}=s\mathbf{v}$ with $P(s\mathbf{v}, y_0)\not\equiv 0$.

### Negative obstruction (Why Frobenius alone does not bound total near-hits in $k \ge 2$, Test 6B)
Take the 1D near-hit $H_1(t_1)$ from Test 4 ($H_1(0)=1$, $|H_1(1)/Z_1(1)| \le 2^{-\Omega(N)}$) and form the product attention head
$$T(\mathbf{t}) - Z(\mathbf{t}) = H_1(t_1)\prod_{r=2}^k (1 + e^{-t_r}),$$
realized with full-rank keys in $\frac{1}{N}\mathbb{Z}^k$, $w_i=1$, $v_i\in\{0,2\}$, $\theta=1$ (no sender has $v_i=\theta$), $B \le k$, and $T(\mathbf{0}) - Z(\mathbf{0}) = 2^{k-1} \ne 0$ ($y_0 \ne 1$). Then **all $\Omega(N^{2a(k-1)})$ rational points** on the codimension-1 fiber $\{1\}\times [1,2]^{k-1}$ satisfy $|f(\mathbf{t})-1| \le 2^{-\Omega(N)}$ (verified across 500 rational points at $k=2$, all $\le 3.89\times 10^{-10}$). Algebraically, $P(\mathbf{t}, y) = t_1 - 1$ already vanishes on the fiber with $P(\mathbf{t}, y_0) \not\equiv 0$, so Frobenius is strictly a **first-order (full-dimensional / product-grid / ray-wise) obstruction** and cannot by itself rule out codimension-1 near-hit fibers.
