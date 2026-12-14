# Constant-Depth Polynomial Lower Bounds and Routing Barriers for Degree-2 Curve and Rank-2 Attention Heads

We extend the arbitrary-constant-depth polynomial lower bound of [`sprint/scalar_depth.md`](../scalar_depth.md) from scalar product scores \(s(q,k)=qk\) to rank-two vector dot-product heads where keys or queries lie on a degree-2 polynomial curve—specifically \(s(q,k)=qk+b(k)\), \(s(q,k)=qk\pm k^2\), \(s(q,k)=qk\pm q^2 k^2\), arbitrary 2D queries against parabolic keys \(s(q,k)=q_1 k + q_2 k^2\), and parabolic queries against arbitrary 2D keys \(s(q,k)=q k_1 + q^2 k_2\).

Two distinct phenomena govern what transfers from the scalar proof and what fails:

1. **Equality/routing geometry (concave upper hull):** Scores whose key maximizer can sweep through every key as the query varies—such as \(qk-k^2 = q^2/4-(k-q/2)^2\) or \(qk_1+q^2k_2\) with \(k_j=(-\alpha^2 j^2,\alpha j)\)—implement exact equality routing in **one layer, one head (\(r=1\)), with constant margin**, defeating the `scalar_depth.md` hard distribution (and `direct-product.md` in two layers, \(r=1\)) once the logit spread is \(\Omega(N\log N)\). Conversely, whenever \(b(k)\) is **convex** (e.g. \(qk+k^2\)), the upper hull collapses to two ends, so `scalar_depth.md` transfers with **no spread bound** and the **exact same exponent**.
2. **Failure of total positivity without equality routing:** For \(s(q,k)=qk+q^2 k^2\), the score is convex in \(k\) for every \(q\) (no equality routing), and \(e^{qk+q^2 k^2}\) is strictly totally positive on \(q>0,k>0\). Yet total positivity fails on \(q>0,k<0\) at \(2\times 2\), and **even on \(q>0,k>0\)** the two-block cross-sum kernel \(e^{(q_i+p_l)k_j+(q_i^2+p_l^2)k_j^2}\) used to eliminate unknown values fails total positivity at \(3\times 3\); general \(e^{a_i k_j+b_i k_j^2}\) with strictly increasing \(a,b,k>0\) can be **exactly singular**. Across **moderate spread \(B=O(\log N)\)**, we bypass total positivity altogether via a self-contained **Wronskian–Cauchy exp-polynomial interpolation theorem** and a **dual column-block Cauchy–Binet transfer**, proving unconditional polynomial lower bounds at every constant depth \(D\ge 1\) for all rank-two degree-2 curve heads (both orientations, both index conventions).

---

## 0. Model, Conventions, and Summary of Results

We work in the exact model of [`sprint/scalar_depth.md`](../scalar_depth.md): bidirectional, position-free attention on \(N\) input rows over \(\mathbb{Z}_{N^4}\), computing Boolean Match3 modulo \(N^4\) on every input (repetitions allowed, **both index conventions**: index reuse allowed or three distinct rows required) with success probability at least \(2/3\). Local row maps and retained states are unbounded; repeated rows evolve identically; network coins are independent of the input and fixed to a deterministic tape during the encoding analysis.

In each layer, each scalar read compares an exact normalized softmax mean
\[
f(q)=\frac{\sum_j v_j \exp\bigl(s(q,k_j)\bigr)}{\sum_j \exp\bigl(s(q,k_j)\bigr)}
\]
against a public ordered cut list (possibly receiver-dependent) with arbitrary deterministic tie-breaking and **no margin**. Values \(v_j\) depend only on the sender state (and may be vectors across multiple reads of a head); \(r\ge 1\) bounds the total number of scalar reads per layer before mixing heads (\(r\le Hm\)). Per-receiver additive shifts in \(s(q,k)\) cancel in softmax. The model captures `PosFree.outputGrid` (`RealHead`) with polynomially bounded denominator and appropriately spaced operands; internal flooring in `FullHead` is outside this theorem.

**Baseline numerical assumptions (parameter \(a\ge 1\)).** On every valid input and every tape, at every layer:
- All query coordinates, key coordinates, values, and cuts have magnitude at most \(N^a\).
- Distinct query vectors of a head differ in \(\ell_\infty\) by at least \(N^{-a}\); distinct key vectors differ in \(\ell_\infty\) by at least \(N^{-a}\).
- Distinct cuts of a scalar read (taken across receivers) differ by at least \(N^{-a}\), and each value \(v\) is either equal to a cut or at distance at least \(N^{-a}\) from it.

For **Theorem 5** (parabolic queries, arbitrary 2D keys), we additionally assume:
- **Value separation:** distinct sender values of a scalar read differ by at least \(N^{-a}\) (automatically satisfied on any \(O(\log N)\)-bit fixed-point grid).

**Moderate-spread assumption (parameter \(B\ge 1\), default \(B=c\log(2N)\) for fixed \(c>0\)).** For every active receiver query \(q\) of a head on a valid input, the logit spread across occupied keys satisfies
\[
\max_j s(q,k_j)-\min_j s(q,k_j)\le B. \tag{0.1}
\]

### Dichotomy Table (Constant Depth \(D\ge 1\), Both Index Conventions)

| Score family \(s(q,k)\) | Unbounded spread (poly \(|q|,|k|\le N^a\)) | Moderate spread \(B\le c\log(2N)\) | Proof mechanism |
|---|---|---|---|
| \(qk+b(k)\), **convex** \(b\) (e.g. \(qk+k^2\)) | **Lower bound:** \(r\ge \widetilde\Omega_{a,D}(N^{\frac{1}{2(2^D-1)}})\) (Thm 1) | Same | Total positivity + two-end convex hull (no \(|b|\) bound) |
| \(qk+b(k)\), **arbitrary** \(b\) (incl. \(qk-k^2\)) | **Fails:** \(D=1,r=1\) equality routing on `scalar_depth` & \(D=2,r=1\) on `direct-product` (Thm 2a) | **Lower bound:** \(r\ge \widetilde\Omega_{a,c,D}(N^{\frac{1}{2(2^D-1)}})\) (Thm 3) | Shift by \(q_0\) \(\Rightarrow |(q-q_0)(k-k_0)|\le 2B\) + TP |
| \(c_1 qk + c_2 q^2 k^2\) (\(c_2\ne 0\)), e.g. \(qk\pm q^2 k^2\) | TP breaks at \(2\times 2\) (\(qk<0\)) and \(3\times 3\) cross-sum even on \(q,k>0\) (Thm 2c) | **Lower bound:** \(r\ge \widetilde\Omega_{a,c,D}(N^{\frac{3}{2(4^D-1)}})\) (Thm 4b) | Wronskian–Cauchy exp-quadratic interpolation (no TP) |
| \(q_1 k + q_2 k^2\) (arbitrary 2D query, degree-2 key curve) | **Fails** (contains \(qk-k^2\)) & TP breaks at \(3\times 3\) | **Lower bound:** \(r\ge \widetilde\Omega_{a,c,D}(N^{\frac{5}{2(6^D-1)}})\) (Thm 4a) | \(\delta_{\mathrm{tiny}}\)-clustering + Wronskian–Cauchy + univariate moments |
| \(q k_1 + q^2 k_2\) (degree-2 query curve, arbitrary 2D key) | **Fails:** \(D=1,r=1\) equality routing via \(k_j=(-\alpha^2 j^2,\alpha j)\) (Thm 2b) | **Lower bound:** \(r\ge \widetilde\Omega_{a,c,D}(N^{\frac{3}{7^D-1}})\) (Thm 5, w/ value sep.) | Dual column-block elimination + Cauchy–Binet + Hermite moments |

All positive theorems (Theorems 1, 3, 4, 5) require only **marginal** accuracy per row, hold for **both index conventions**, extend to an **unrestricted last layer** with \((s_{D-1}+1)C=\Omega(\sqrt N)\) under joint accuracy (Section 6), and extend to \(J\) public curve/direction families by replacing \(r\) with \(rJ\).

---

## 1. Theorem 1: Convex Key Bias \(s(q,k)=qk+b(k)\) at Unbounded Spread

**Theorem 1.** *Let each scalar read have score \(s(q,k)=qk+b(k)\) where \(b:\mathbb R\to\mathbb R\) is an arbitrary fixed convex function (possibly head-dependent, with **no magnitude bound** on \(b\) and **no spread bound** on \(s\)). Under the baseline numerical assumptions (no nonzero-query gap is needed), computing Boolean Match3 modulo \(N^4\) with marginal accuracy \(2/3\) at every row at constant depth \(D\ge 1\) (either index convention) requires*
\[
r \ \ge\ \widetilde\Omega_{a,D}\!\left(N^{\,\frac{1}{2(2^D-1)}}\right). \tag{1.1}
\]

### Proof of Theorem 1

Fix a prior table, tape, \(X\), and one scalar read. Write \(g_q(k):=qk+b(k)\), which is convex in \(k\) for every \(q\in\mathbb R\). Let \(h\ge 2\) with \(2h^2\le N\). Let \(k_1<k_2<\cdots<k_m\) be the occupied distinct key levels. If \(m<2h^2\), encode all \(m\) occupied levels exactly using one representative label per level and \(2m<4h^2\) unknown reals (counts and count-weighted values), costing \(O_a(h^2\log(2N))\) bits with zero approximation error.

Assume \(m\ge 2h^2\). Set \(k_L:=k_{h^2}\) and \(k_R:=k_{m-h^2+1}\) (so \(k_L<k_R\)), and let \(T_L:=\{k_1,\dots,k_{h^2}\}\) and \(T_R:=\{k_{m-h^2+1},\dots,k_m\}\). Partition active queries into two classes, decidable by the decoder from the prior table once \(k_L,k_R\) are named by two representative labels:
- **Class R:** \(g_q(k_R)\ge g_q(k_L)\), with anchor \(k_*=k_R\).
- **Class L:** \(g_q(k_L)>g_q(k_R)\), with anchor \(k_*=k_L\).

We analyze Class R; Class L is the exact reflection \(k\mapsto -k, q\mapsto -q\).

**Lemma 1.1 (Convex two-end dominance and monotone bulk factorization).** *For every \(q\in\text{Class R}\):*
1. *For every \(k_j\in T_R\) (all \(h^2\) right-tail keys), \(g_q(k_j)\ge g_q(k_R)\), so \(e^{g_q(k_j)-g_q(k_R)}\ge 1\).*
2. *For every bulk key \(k\in(k_L,k_R)\), \(g_q(k)\le g_q(k_R)\).*
3. *Let \(q_{\min,R}:=\min\{q:\text{active in Class R}\}\). Then for every \(q\in\text{Class R}\) and every \(k\in(k_L,k_R)\),*
\[
g_q(k)-g_q(k_R) \;=\; \underbrace{\bigl(g_{q_{\min,R}}(k)-g_{q_{\min,R}}(k_R)\bigr)}_{\le 0,\ \text{depends only on } k} \;-\; \underbrace{(q-q_{\min,R})}_{\in[0,\,2N^a]} \cdot \underbrace{(k_R-k)}_{>0}. \tag{1.2}
\]

*Proof.* (1) For \(k>k_R>k_L\), write \(k_R=(1-\lambda)k_L+\lambda k\) with \(\lambda=(k_R-k_L)/(k-k_L)\in(0,1)\). Convexity gives \(g_q(k_R)\le(1-\lambda)g_q(k_L)+\lambda g_q(k)\le(1-\lambda)g_q(k_R)+\lambda g_q(k)\), so \(g_q(k)\ge g_q(k_R)\). (2) Every \(k\in[k_L,k_R]\) is a convex combination of \(k_L,k_R\), so \(g_q(k)\le\max(g_q(k_L),g_q(k_R))=g_q(k_R)\). (3) Algebraic identity: \(g_q(k)-g_q(k_R) = [g_{q_{\min,R}}(k)-g_{q_{\min,R}}(k_R)] + (q-q_{\min,R})(k-k_R)\); the first term is \(\le 0\) by (2) applied to \(q_{\min,R}\in\text{Class R}\), and \(0\le q-q_{\min,R}\le 2N^a\), \(k_R-k>0\). \(\square\)

**Step 1 (Signed matrix lower bound on \(T_R\)).** Consider \(A_{ij}=(v_j-\theta_i)e^{g_{q_i}(k_j)-g_{q_i}(k_R)}\) for Class R queries. Call a cut \(\theta\) *exceptional* for Class R if fewer than \(h\) keys in \(T_R\) have a sender with \(v_j\ne\theta\); at most one cut is exceptional since \(2(h-1)<h^2\). For any collection of \(>4h^2\) Class R rows with distinct queries, none at the exceptional cut, we claim some \(h\)-subset \(I\) satisfies
\[
\|\lambda^\top A_I\|_\infty \ge N^{-C_a h^2}\|\lambda\|_\infty \qquad\forall \lambda\in\mathbb R^h. \tag{1.3}
\]
- If one cut \(\theta\) occurs on \(\ge h\) rows, choose \(h\) such rows and \(h\) keys in \(T_R\) with \(v_j\ne\theta\). Writing \(y_j=k_j-k_R\ge 0\) and \(w_j=e^{b(k_j)-b(k_R)}>0\), equation (2) of [`sprint/scalar_depth.md`](../scalar_depth.md) multiplied by \(w_j\) yields a key \(k_j\in T_R\) with
\[
\left|(v_j-\theta)\sum_i \lambda_i w_j e^{q_i y_j}\right|
\ge N^{-a} N^{-O_a(h)}\max_i |\lambda_i| e^{g_{q_i}(k_j)-g_{q_i}(k_R)}
\ge N^{-a-O_a(h)}\|\lambda\|_\infty,
\]
using Lemma 1.1(1) (\(e^{g_{q_i}(k_j)-g_{q_i}(k_R)}\ge 1\)).
- Otherwise, construct the two \(h\)-row blocks with disjoint cuts and \(N^{-a}/2\)-separated cross-sums \(q_i+q_l\) exactly as in `scalar_depth.md` Section 2. If both blocks fail (1.3) with \(\eta=N^{-C_a h^2}\), let \(M_\lambda(j):=\max_i|\lambda_i|e^{g_{q_i}(k_j)-g_{q_i}(k_R)}\ge 1\) and \(M_\mu(j):=\max_l|\mu_l|e^{g_{q_l}(k_j)-g_{q_l}(k_R)}\ge 1\) on each \(k_j\in T_R\). Cross-multiplying cancels \(v_j\) and yields
\[
w_j^2\left|\sum_{i,l}\lambda_i\mu_l(\theta_l-\theta_i)e^{(q_i+q_l)y_j}\right|
\le h\eta\bigl(M_\lambda(j)+M_\mu(j)\bigr)
\le 2h N^a\eta\cdot w_j^2 \max_{i,l}\bigl|\lambda_i\mu_l(\theta_l-\theta_i)\bigr| e^{(q_i+q_l)y_j}.
\]
Dividing out \(w_j^2>0\) gives relative error \(\le 2h N^a\eta\) at all \(h^2\) distinct keys \(y_j=k_j-k_R\) of \(T_R\), contradicting `scalar_depth.md` (2) with \(u=h^2, A=a+2\) once \(C_a\) is large enough. Notice that \(|b(k)|\) never enters the constant \(C_a\).

For the at-most-one exceptional cut \(\theta_{\mathrm{exc},R}\), restrict to \(S_{\mathrm{nz}}=\{k_j:\exists\text{ sender at }k_j\text{ with }v\ne\theta_{\mathrm{exc},R}\}\). If \(|S_{\mathrm{nz}}|<2h\), retain all keys of \(S_{\mathrm{nz}}\) exactly (zero error, zero amendments). Otherwise apply the exact same two-end split to \(S_{\mathrm{nz}}\) using its \(h\)-th smallest key \(k'_{L}\) and \(h\)-th largest key \(k'_{R}\): every key outside \(S_{\mathrm{nz}}\) contributes \(0\) to the signed numerator, while the full softmax denominator scaled at \(k'_R\) (or \(k'_L\)) still satisfies \(Z(q)\ge m_{k'_R}\cdot 1\ge 1\).

**Step 2 (Exact tails + dyadic bulk Taylor approximation).** Retain all \(2h^2\) keys in \(T_L\cup T_R\) **exactly** (grouping by key: \(4h^2\) unknown reals, so arbitrarily large left-tail weights \(e^{g_q(k_1)-g_q(k_R)}\) cause zero error). On the bulk \((k_L,k_R)\), fold the \(q\)-independent weight \(w_j^{\mathrm{bulk}}:=\exp(g_{q_{\min,R}}(k_j)-g_{q_{\min,R}}(k_R))\in(0,1]\) into each sender, leaving \(e^{-(q-q_{\min,R})(k_R-k_j)}\) by (1.2). Place \(q=q_{\min,R}\) in one bucket \([0,N^{-a}]\) (where \(0\le(q-q_{\min,R})(k_R-k_j)\le 2\)), and partition \((q-q_{\min,R})\in[N^{-a},2N^a]\) into \(O_a(\log(2N))\) dyadic intervals \([Q_0,2Q_0)\). On each interval, discard bulk keys with \(Q_0(k_R-k_j)>\log(1/\zeta)\) (their contribution is \(\le w_j^{\mathrm{bulk}}\zeta\le\zeta\)), and expand \(e^{-(q-q_{\min,R})(k_R-k_j)}\) to Taylor degree \(O(\log(1/\zeta))\) using moments \(\sum m_j w_j^{\mathrm{bulk}}(k_R-k_j)^t\) and \(\sum m_j v_j w_j^{\mathrm{bulk}}(k_R-k_j)^t\).

With \(\tau=N^{-(C_a+10)h^2}\) and \(\zeta=\tau/(8N^{a+1})\), \(\log(1/\zeta)=O_a(h^2\log(2N))\), so across \(O_a(\log(2N))\) dyadic buckets there are \(O_a(h^2\log^2(2N))\) statistics and \(O_a(h^2\log^3(2N))\) description bits.

**Step 3 (Coarse list, union bound, and iteration).** For the coarse list, apply the same construction with \(h=1\) (\(k_{\min}=k_1, k_{\max}=k_m\)): on \(g_q(k_{\max})\ge g_q(k_{\min})\), \(k_{\max}\) is the **global** maximizer over all occupied keys, so every weight is \(\le 1\) and the denominator is \(\ge 1\); additive error \(N^{-4a-10}\) per weight uses \(O_a(\log^2(2N))\) statistics and \(O_a(\log^3(2N))\) bits and pins down at most one close cut per receiver. Any fine-approximation sign flip implies \(|f(q)-\theta|\le\tau/Z(q)\le\tau\), so its cut lies in the coarse list. Applying the integer-count anti-concentration bound of `scalar_depth.md` Section 3 (annihilating the filler \(F\) via an \((h-1)\times h\) orthonormal matrix \(U\)), taking \(h=\lceil c_a(s+\log^3(2N))\rceil\) makes the failure probability \(\le N^{-3}\). The layer recurrence is
\[
s_{d+1}=\left\lceil C'_a r\ell^3(s_d+\ell^3)^2\right\rceil, \qquad \ell=\log_2(2N),
\]
yielding \(s_D\le C_{a,D}r^{2^D-1}\ell^{O_D(1)}\). Comparing with \(s_D=\Omega(\sqrt N)\) proves (1.1). \(\square\)

---

## 2. Theorem 2: Equality-Routing Upper Bounds and Failure of Total Positivity

We now prove sharp negative results explaining **precisely** why unbounded spread fails for \(qk-k^2\) and \(qk_1+q^2k_2\), and why total positivity breaks even *without* equality routing for \(qk+q^2 k^2\).

**Theorem 2.**
- **(a) Concave quadratic bias \(s(q,k)=qk-k^2\) breaks unbounded-spread lower bounds at \(r=1\).** On the `scalar_depth.md` Match3 hard instances (\(n=\lfloor\sqrt N/100\rfloor\), arbitrary \(X\in\{0,1\}^n\), arbitrary positive multiplicities summing to \(N\), both index conventions), a **1-layer, 1-head (\(r=1\))** exact softmax network with \(s(q,k)=qk-k^2\), \(|q|,|k|=O(\sqrt{N\log N})\), score spread \(B=\Theta(N\log N)\), and a single cut \(\theta=1/2\) solves every target \(T_i\) deterministically with **margin \(\ge 1/2 - N^{-4}\)**. On the two-party \(t\)-block `direct-product.md` instances (arbitrary \(X,Y\) and positive multiplicities), a **2-layer, \(r=1\)** network with \(s(q,k)=qk-k^2\) solves every target \(q_i\) deterministically with margin \(\ge 1/4\).
- **(b) Parabolic queries with 2D keys \(s(q,k)=qk_1+q^2k_2\) break unbounded-spread lower bounds at \(r=1\).** On the same `scalar_depth.md` hard instances, a **1-layer, 1-head (\(r=1\))** network with \(s(q,k)=qk_1+q^2k_2\), \(|q|=O(\sqrt N(\log N)^{1/3})\), \(|k_1|=O(N(\log N)^{2/3})\), \(|k_2|=O(\sqrt N(\log N)^{1/3})\), score spread \(B=\Theta(N^{3/2}\log N)\), and cut \(\theta=1/2\) solves every target \(T_i\) deterministically with **margin \(\ge 1/2 - N^{-3}\)** (and solves `direct-product.md` in **2 layers, \(r=1\)**).
- **(c) Separation of total positivity failure from equality routing for \(s(q,k)=qk+q^2k^2\).**
  1. For every \(q\in\mathbb R\), \(g_q(k)=qk+q^2k^2\) has \(g_q''(k)=2q^2\ge 0\), so it is **convex in \(k\)** and cannot route to interior keys (all top-\(h^2\) keys lie in \(T_L\cup T_R\)).
  2. On \((0,\infty)\times(0,\infty)\) (and \((-\infty,0)^2\)), \(K(q,k)=e^{qk+q^2k^2}=\sum_{d=0}^\infty a_d q^d k^d\) with \(a_d=\sum_{r\le d/2}\frac{1}{(d-2r)!r!}>0\) is **strictly totally positive** (\(STP_\infty\)) by Cauchy–Binet.
  3. On \((0,\infty)\times(-\infty,0)\), \(K(q,k)\) **fails total positivity at \(2\times 2\)**: for \(0<q_1<q_2\) and \(k_1<k_2<0\), \(\log\frac{K_{11}K_{22}}{K_{12}K_{21}}=(q_2-q_1)(k_2-k_1)(1+(q_1+q_2)(k_1+k_2))\), which is negative whenever \((q_1+q_2)|k_1+k_2|>1\) (e.g. \(q=(1,2), k=(-2,-1)\)).
  4. **Even on \((0,\infty)\times(0,\infty)\)**, the two-block cross-sum kernel \(M_{(i,l),j}=\exp((q_i+p_l)k_j+(q_i^2+p_l^2)k_j^2)\) **fails total positivity at \(3\times 3\)**: e.g. with \(q=(0.008,0.009)\), \(p=(7.009,7.71)\) (so both \(\alpha=q_i+p_l\) and \(\beta=q_i^2+p_l^2\) are strictly increasing) and \(k=(0.05,0.06,0.2)\), the \(3\times 3\) minor on rows \(\{(q_1,p_1),(q_1,p_2),(q_2,p_2)\}\) is strictly negative (\(-1.839\times 10^{-4}\)). By the intermediate value theorem, there exist strictly increasing \(0<a_1<a_2<a_3\), \(0<b_1<b_2<b_3\), \(0<k_1<k_2<k_3\) for which \(\det[e^{a_i k_j+b_i k_j^2}]=0\) (**exact singularity**).

### Proof of Theorem 2

*(a)* Set \(\alpha=\sqrt{5\ln N}\). On `scalar_depth.md`'s tagged input, each symbol locally identifies its type (\(A_j,B_j,T_i,F\)), index \(j\in\{0,\dots,n-1\}\), and bit \(X_j\in\{0,1\}\) (for \(A_j\)). Assign keys and values:
- Sender \(A_j\) (\(0\le j<n\)): \(k=\alpha j\), \(v=X_j\in\{0,1\}\).
- All other senders (\(B_j,T_j,F\)): \(k=-\alpha\), \(v=0\).
- Receiver \(T_i\) (\(0\le i<n\)): query \(q=2\alpha i\).

Then \(s(q,k)=qk-k^2=\alpha^2 i^2 - \alpha^2(k/\alpha-i)^2\). The shift \(\alpha^2 i^2\) cancels in softmax. Only \(A_i\) attains \(k/\alpha=i\) (weight \(1\), multiplicity \(m_{A_i}\ge 1\)); every other row has \(|k/\alpha-i|\ge 1\), hence weight \(\le e^{-\alpha^2}=N^{-5}\). Since the total multiplicity of all other rows is \(<N\),
\[
\bigl|f(q)-X_i\bigr|\le\frac{N\cdot N^{-5}}{1+0}=N^{-4}.
\]
Comparing with \(\theta=1/2\) recovers \(X_i\) with margin \(\ge 1/2-N^{-4}\). For `direct-product.md` (\(t\) blocks of \(r\) bits, \(P=tr\)): in layer 1, \(A_z\) sends \((k,v)=(\alpha z, X_z)\), all other rows send \((k,v)=(-\alpha,0)\), and \(B_z\) queries \(q=2\alpha z\) to learn \(X_z\) and compute \(Z_z=X_z\wedge Y_z\in\{0,1\}\). In layer 2, each \(B_z\) with \(Z_z=1\) in block \(i=\lfloor z/r\rfloor\) sends \((k,v)=(\alpha(2i+1),1)\); each target \(q_i\) sends \((k,v)=(\alpha(2i),0)\); all remaining rows (including \(B_z\) with \(Z_z=0\)) send \((k,v)=(-\alpha,0)\); and target \(q_i\) queries \(q=2\alpha(2i+1)\). If some \(Z_z=1\) in block \(i\), key \(\alpha(2i+1)\) has weight \(1\) (multiplicity \(\ge 1\)) while all other keys have distance \(\ge 1\) (weight \(\le N^{-5}\)), giving \(f(q)\ge 1-N^{-4}\). If all \(Z_z=0\) in block \(i\), the closest occupied key to \(2i+1\) is \(q_i\) itself at \(2i\) with value \(0\) and weight \(e^{-\alpha^2}=N^{-5}\), while every \(B_{z'}\) with \(Z_{z'}=1\) belongs to another block \(i'\ne i\) at distance \(|(2i'+1)-(2i+1)|\ge 2\) (weight \(\le e^{-4\alpha^2}=N^{-20}\)), giving \(f(q)\le N\cdot N^{-15}=N^{-14}\). Comparing with \(\theta=1/2\) yields **margin \(\ge 1/2-N^{-4}\)** for every multiplicity vector.

*(b)* Set \(\alpha=(4\ln N)^{1/3}\). Assign sender \(A_j\) (\(0\le j<n\)) 2D key \(k_j=(-\alpha^2(j+1)^2,\ \alpha(j+1))\) and value \(v=X_j\); assign all other senders \(k=(0,0)\) and \(v=0\); assign receiver \(T_i\) query \(q_i=2\alpha(i+1)>0\). Then
\[
s(q_i,k_j)=q_i(k_{j,1}+q_i k_{j,2}) = 2\alpha^3(i+1)\bigl(2(i+1)(j+1)-(j+1)^2\bigr) = 2\alpha^3(i+1)^3 - 2\alpha^3(i+1)(j-i)^2,
\]
and at \(k=(0,0)\), \(s(q_i,(0,0))=0 = 2\alpha^3(i+1)^3 - 2\alpha^3(i+1)^3\). The shift \(2\alpha^3(i+1)^3\) cancels in softmax. Only \(A_i\) has exponent \(0\); every other row has exponent \(\le -2\alpha^3(i+1)\le -2\alpha^3=-8\ln N\) (or \(-2\alpha^3\) at \(k=(0,0)\)), so total off-target weight is \(\le N\cdot N^{-8}\ll N^{-3}\). Margin is \(\ge 1/2-N^{-3}\). The same two-layer odd/even-index encoding solves `direct-product.md` with \(r=1\) and margin \(\ge 1/2-N^{-3}\).

*(c)* Follows directly from the formulas above; exact high-precision rational/decimal witnesses for (3), (4), and the \(\det=0\) singularity are verified in `verify_curve_vector.py`. \(\square\)

---

## 3. Theorem 3: Arbitrary Key Bias \(s(q,k)=qk+b(k)\) Across Moderate Spread

**Theorem 3.** *Let each scalar read have score \(s(q,k)=qk+b(k)\) for an **arbitrary** function \(b:\mathbb R\to\mathbb R\) (including concave \(b(k)=-k^2\)), satisfying the baseline numerical assumptions and moderate spread (0.1) with bound \(B\ge 1\). For constant depth \(D\ge 1\) (both index conventions, marginal accuracy \(2/3\)), if \(B\le c\log(2N)\) for a fixed constant \(c>0\), then*
\[
r \ \ge\ \widetilde\Omega_{a,c,D}\!\left(N^{\,\frac{1}{2(2^D-1)}}\right). \tag{3.1}
\]
*More generally, tracking \(B\) explicitly gives \(s_{d+1}=\lceil C'_a r \ell^2 (s_d+(B+\ell)\ell)^2\rceil\), yielding the same exponent whenever \(B=N^{o(1)}\).*

### Proof of Theorem 3

Fix a prior table, tape, \(X\), and one scalar read. If fewer than \(h^2\) distinct keys are occupied, encode them all exactly in \(O_a(h^2\log(2N))\) bits. Otherwise fix one occupied key \(k_0\) and one active query \(q_0\) (named by two representative labels). Define
\[
\tilde b(k):=s(q_0,k)-s(q_0,k_0), \qquad \tilde q:=q-q_0, \qquad \tilde k:=k-k_0.
\]
By (0.1) applied to \(q_0\), \(|\tilde b(k)|\le B\) for every occupied key \(k\), so \(w_j:=e^{\tilde b(k_j)}\in[e^{-B},e^B]\). For every active query \(q\) and every occupied key \(k\),
\[
s(q,k)-s(q,k_0)=\tilde q\tilde k+\tilde b(k),
\]
so by (0.1) applied to \(q\),
\[
|\tilde q\tilde k|=\bigl|(s(q,k)-s(q,k_0))-\tilde b(k)\bigr|\le 2B. \tag{3.2}
\]

**Step 1 (Signed matrix lower bound).** Pick any \(h^2\) distinct occupied keys \(T\). Let \(A_{ij}=(v_j-\theta_i)w_j e^{\tilde q_i\tilde k_j}\). At most one cut is exceptional (\(<h\) keys in \(T\) with \(v_j\ne\theta\)). For \(>4h^2\) rows with distinct queries (none exceptional):
- If \(\ge h\) rows share cut \(\theta\), pick \(h\) such rows and \(h\) keys in \(T\) with \(v_j\ne\theta\). By `scalar_depth.md` (2) (applied to \(\tilde q_i,\tilde k_j\in[-2N^a,2N^a]\) with gaps \(\ge N^{-a}\)), some key \(k_j\) satisfies
\[
\left|(v_j-\theta)w_j\sum_i\lambda_i e^{\tilde q_i\tilde k_j}\right|
\ge N^{-a-O_a(h)} w_j \max_i|\lambda_i| e^{\tilde q_i\tilde k_j}
\ge N^{-a-O_a(h)} e^{-3B}\|\lambda\|_\infty,
\]
since \(w_j\ge e^{-B}\) and \(e^{\tilde q_i\tilde k_j}\ge e^{-2B}\) by (3.2).
- Otherwise form the two \(h\)-row blocks with disjoint cuts and \(N^{-a}/2\)-separated cross-sums \(\tilde q_i+\tilde q_l\). At each \(k_j\in T\), write \(M_\lambda(j)=\max_i|\lambda_i|e^{\tilde q_i\tilde k_j}\ge e^{-2B}\) and \(M_\mu(j)\ge e^{-2B}\). Dividing the cross-eliminated sum by \(w_j^2\ge e^{-2B}\) gives relative error at most
\[
\frac{h e^B\eta(M_\lambda(j)+M_\mu(j))}{N^{-a}M_\lambda(j)M_\mu(j)}\le 2h N^a e^{3B}\eta
\]
at all \(h^2\) keys of \(T\), contradicting `scalar_depth.md` (2) for \(\eta=e^{-3B}N^{-C_a h^2}\).

For the exceptional cut \(\theta_{\mathrm{exc}}\), if fewer than \(h\) occupied keys have \(v_j\ne\theta_{\mathrm{exc}}\), encode them exactly; otherwise pick \(h\) such keys and apply the single-cut bound above.

**Step 2 (Single Taylor expansion — no dyadic splitting).** By (3.2), \(|\tilde q\tilde k_j|\le 2B\) on every occupied key. Thus the degree-\((d-1)\) Taylor polynomial \(T_{d-1}(\tilde q\tilde k_j)=\sum_{t=0}^{d-1}\frac{\tilde q^t}{t!}\tilde k_j^t\) approximates \(w_j e^{\tilde q\tilde k_j}\) to additive error at most \(e^{3B}(2B)^d/d!\). Setting \(\tau=e^{-3B}N^{-(C_a+10)h^2}\) and \(\zeta=\tau/(8N^{a+1})\), degree
\[
d=\left\lceil 4e(2B)+2\log_2\!\left(\frac{e^{3B}}{\zeta}\right)\right\rceil = O_a\bigl(B+h^2\log(2N)\bigr)
\]
suffices, using only \(2d\) shared sender moments \(\sum m_j w_j\tilde k_j^t\) and \(\sum m_j v_j w_j\tilde k_j^t\) (\(0\le t<d\)), i.e. \(O_a((B+h^2\ell)\ell)\) description bits.

**Step 3 (Coarse list and iteration).** With \(d_{\mathrm{coarse}}=O_a(B+\ell)\), we approximate every weight to \(N^{-4a-10}\) (since the denominator \(Z(q)=\sum m_j e^{s(q,k_j)-s(q,k_0)}\ge m_{k_0}\cdot 1\ge 1\)), costing \(O_a((B+\ell)\ell)\) bits. Taking \(h=\lceil c_a(s+(B+\ell)\ell)\rceil\) makes the union bound \(\le N^{-3}\) and yields
\[
s_{d+1}=\left\lceil C'_a r\ell^2\bigl(s_d+(B+\ell)\ell\bigr)^2\right\rceil.
\]
For \(B\le c\log(2N)\), \(B+\ell=O_c(\ell)\), giving \(s_D\le C_{a,c,D}r^{2^D-1}\ell^{O_D(1)}\) and hence (3.1). \(\square\)

---

## 4. Core Engine: Wronskian–Cauchy Exp-Quadratic Non-Cancellation

To handle genuine rank-two scores \(s(q,k)=q_1 k+q_2 k^2\) (and \(qk\pm q^2 k^2\), and \(qk_1+q^2k_2\)) where total positivity fails at \(3\times 3\), we replace the cofactor-inversion argument of `scalar_depth.md` Section 1 by a quantitative lower bound for exponential-quadratic linear combinations.

### 4.1 Exact Leading Term of the Quadratic-Exponential Wronskian

Let \(H_j(x,b)\) be the Hermite polynomial defined by \(\frac{d^j}{dz^j}e^{az+bz^2}=H_j(a+2bz,b)e^{az+bz^2}\), explicitly
\[
H_j(x,b)=j!\sum_{p=0}^{\lfloor j/2\rfloor}\frac{x^{j-2p}b^p}{(j-2p)!p!}, \qquad H_0=1,\ H_1=x,\ H_{j+1}(x,b)=xH_j(x,b)+2bjH_{j-1}(x,b).
\]

**Lemma 4.1 (Exact Wronskian Leading Term).** *Let \((a_1,b_1),\dots,(a_u,b_u)\in\mathbb R^2\) be \(u\ge 1\) distinct pairs. Group them by distinct values \(B_1,\dots,B_G\) of \(b\), with multiplicities \(m_1,\dots,m_G\) (\(\sum m_g=u\)) and distinct values \(a_{g,1},\dots,a_{g,m_g}\) within group \(g\). Then the polynomial part of the Wronskian,*
\[
P(z):=\det\Bigl[H_j(a_r+2b_r z,\,b_r)\Bigr]_{r=1..u,\ j=0..u-1},
\]
*has exact degree \(D_W=\sum_{1\le g<g'\le G} m_g m_{g'}\le\binom u2\) and leading coefficient*
\[
\operatorname{lc}(P)=\pm\left(\prod_{1\le g<g'\le G}\bigl(2(B_{g'}-B_g)\bigr)^{m_g m_{g'}}\right)\left(\prod_{g=1}^G\prod_{1\le p<q\le m_g}(a_{g,q}-a_{g,p})\right)\ne 0. \tag{4.1}
\]
*In particular, when all \(b_r\) are distinct (\(m_g=1\)), \(D_W=\binom u2\) and \(|\operatorname{lc}(P)|=2^{\binom u2}\prod_{r<s}|b_s-b_r|\).*

*Proof.* Order the rows by group \(g=1,\dots,G\). Within each group \(g\), \(b_r=B_g\) is constant, so \(a\mapsto H_j(a+2B_g z,B_g)\) is a polynomial in \(a\) of degree \(j\). Replace the \((s+1)\)-st row of group \(g\) (\(0\le s<m_g\)) by the \(s\)-th Newton divided difference in \(a\) at the nodes \(a_{g,1},\dots,a_{g,s+1}\). These row operations multiply \(\det\) by \(\prod_g\prod_{p<q}(a_{g,q}-a_{g,p})^{-1}\). Applying the \(s\)-th divided difference in \(a\) to \((a+2B_g z)^j\) yields \(\binom js(2B_g z)^{j-s}+O(z^{j-s-1})\), while every lower term \(\frac{j!}{(j-2p)!p!}B_g^p(a+2B_g z)^{j-2p}\) (\(p\ge 1\)) drops to degree at most \(j-2p-s\le j-s-2\) in \(z\).

Now factor \(z^j\) out of column \(j\) and \(z^{-s}\) out of row \((g,s)\); the net power of \(z\) is \(\binom u2-\sum_g\binom{m_g}{2}=\sum_{g<g'}m_g m_{g'}=D_W\). As \(z\to\infty\), the remaining matrix converges to the confluent Vandermonde matrix \(V^{\mathrm{conf}}_{(g,s),j}=\binom js(2B_g)^{j-s}=\frac{1}{s!}\frac{d^s}{dt^s}\big|_{t=2B_g}t^j\). Taking the limit of the ordinary Vandermonde determinant as \(m_g\) nodes coalesce to \(2B_g\) via the same divided differences gives \(\det V^{\mathrm{conf}}=\prod_{g<g'}(2B_{g'}-2B_g)^{m_g m_{g'}}\). \(\square\)

**Lemma 4.2 (Chebyshev Monic Lower Bound).** *For any polynomial \(P(z)=\operatorname{lc}(P)z^D+\cdots\) of degree \(D\ge 0\) on \([0,1]\), there exists \(z_*\in[0,1]\) with \(|P(z_*)|\ge 2\cdot 4^{-D}|\operatorname{lc}(P)|\) (for \(D=0\), \(|P(z_*)|=|\operatorname{lc}(P)|\)).*

*Proof.* For \(D\ge 1\), \(Q(z):=2^{1-2D}T_D(2z-1)\) is monic of degree \(D\) and alternates between \(\pm 2^{1-2D}\) at \(D+1\) points \(0=u_0<u_1<\cdots<u_D=1\). If \(|P(z)/\operatorname{lc}(P)|<2^{1-2D}\) everywhere on \([0,1]\), then \(Q(z)-P(z)/\operatorname{lc}(P)\) has strictly alternating signs at \(u_0,\dots,u_D\), hence at least \(D\) real roots—impossible since its degree is \(\le D-1\). \(\square\)

### 4.2 Shorter-Half Normalization and Quantitative Non-Cancellation

**Lemma 4.3 (Shorter-Half Bound).** *Let \(k_1<\cdots<k_M\) (\(M\ge 4\)) be real nodes, and let \(s_r(k)=a_r k+b_r k^2\) satisfy \(|s_r(k_j)-s_r(k_1)|\le B'\) for all \(j=1,\dots,M\). Set \(m=\lceil M/2\rceil\), \(L_1=k_m-k_1\), \(L_2=k_M-k_m\). After replacing \(k\mapsto -k, a_r\mapsto -a_r\) if \(L_2<L_1\) so that \(L_1\le L_2\), define \(t_j:=(k_j-k_1)/L_1\in[0,1]\) (\(1\le j\le m\)) and write \(s_r(k_1+L_1 t)-s_r(k_1)=\alpha_r t+\beta_r t^2\), where \(\alpha_r=(a_r+2b_r k_1)L_1\) and \(\beta_r=b_r L_1^2\). Then*
\[
|\beta_r|\le \tfrac32 B'\le 2B', \qquad |\alpha_r|\le \tfrac52 B'\le 3B'. \tag{4.2}
\]

*Proof.* Write \(\tilde s_r(x)=s_r(k_1+x)-s_r(k_1)=\tilde a_r x+b_r x^2\). At \(x=L_1\) and \(x=L_1+L_2\), \(|\tilde s_r|\le B'\) and \(L_2\ge L_1\), so
\[
|\beta_r|=|b_r|L_1^2=\left|\frac{\tilde s_r(L_1+L_2)}{L_1+L_2}-\frac{\tilde s_r(L_1)}{L_1}\right|\frac{L_1^2}{L_2}\le\left(\frac{B'}{2L_1}+\frac{B'}{L_1}\right)L_1=\frac32 B',
\]
and \(|\alpha_r|=|\tilde s_r(L_1)-\beta_r|\le B'+\frac32 B'=\frac52 B'\). \(\square\)

**Lemma 4.4 (Quantitative Exp-Quadratic Non-Cancellation).** *Fix \(A\ge 1\), \(B'\ge 1\), \(0<\delta_b\le 1\), and integer \(u\ge 1\). Let \((a_1,b_1),\dots,(a_u,b_u)\in[-N^A,N^A]^2\) satisfy \(|b_r-b_s|\ge\delta_b\) for all \(r\ne s\). Let \(k_1<\cdots<k_M\) in \([-N^A,N^A]\) have gaps \(\ge N^{-A}\), and let \(k_0\in[-N^A,N^A]\) be an anchor such that \(\max_{j,j'}|s_r(k_j)-s_r(k_{j'})|\le B'\) and \(|s_r(k_j)-s_r(k_0)|\le B'\) for all \(r,j\) (where \(s_r(k)=a_r k+b_r k^2\)). Set*
\[
m_0(u,B',\delta_b):=\left\lceil 4\left(u^2\log(2u)+(19u+189)B'+\binom u2\log\!\left(\frac{2N^{2A}}{\delta_b}\right)+10\right)\right\rceil. \tag{4.3}
\]
*If \(M\ge 2m_0\) (with \(m=\lceil M/2\rceil\ge m_0\)), then for every nonzero \(c\in\mathbb R^u\),*
\[
\max_{1\le j\le M}\left|\sum_{r=1}^u c_r e^{s_r(k_j)-s_r(k_0)}\right|
\ \ge\ \varepsilon_{\mathrm{WQ}}(u,B',\delta_b,m)\,\|c\|_\infty, \tag{4.4}
\]
*where*
\[
\varepsilon_{\mathrm{WQ}}(u,B',\delta_b,m)
:=\frac{e^{-B'}}{2\,u!\,m\,(6N^{2A})^m}\left[u^{u^2+1}e^{19uB'}\left(\frac{2N^{2A}}{\delta_b}\right)^{\binom u2}\right]^{-1}. \tag{4.5}
\]

*Proof.* Apply Lemma 4.3 to \(k_1,\dots,k_M\) using \(|s_r(k_j)-s_r(k_1)|\le B'\).

Shift the anchor from \(k_0\) to the shorter-half endpoint \(k_1\) (or \(k_M\) after reflection): writing \(\tilde c_r:=c_r e^{s_r(k_1)-s_r(k_0)}\), we have \(\|\tilde c\|_\infty\ge e^{-B'}\|c\|_\infty\) and
\[
g(z):=\sum_{r=1}^u \tilde c_r e^{\alpha_r z+\beta_r z^2}
\]
satisfies \(g(t_j)=\sum_{r=1}^u c_r e^{s_r(k_j)-s_r(k_0)}\) at \(0=t_1<\cdots<t_m=1\). Since \(L_1\in[(m-1)N^{-A}, 2N^A]\), the rescaled nodes satisfy \(t_{j+1}-t_j\ge\frac12 N^{-2A}\), and the rescaled quadratic coefficients satisfy \(|\beta_r-\beta_s|=|b_r-b_s|L_1^2\ge\delta_b N^{-2A}\).

1. **Wronskian lower bound at \(z_*\in[0,1]\).** Let \(W(z)=[g_r^{(q)}(z)]_{r=1..u,\,q=0..u-1}\) with \(g_r(z)=e^{\alpha_r z+\beta_r z^2}\). By Lemmas 4.1–4.2, there exists \(z_*\in[0,1]\) with \(|P(z_*)|\ge 2\cdot 4^{-\binom u2}\cdot 2^{\binom u2}(\delta_b N^{-2A})^{\binom u2}=2(\frac{\delta_b}{2N^{2A}})^{\binom u2}\). Since \(|\alpha_r z_*+\beta_r z_*^2|\le 5B'\) by (4.2), \(|\det W(z_*)|\ge 2e^{-5uB'}(\frac{\delta_b}{2N^{2A}})^{\binom u2}\). On the circle \(|w-z_*|=1\) we have \(|w|\le 2\) and \(|\alpha_r w+\beta_r w^2|\le 6B'+8B'=14B'\), so by Cauchy's derivative bound \(|W_{r,q}(z_*)|\le u!e^{14B'}\). By Hadamard's inequality for cofactors, every entry of \(W(z_*)^{-1}\) has magnitude at most
\[
\frac{(u-1)^{(u-1)/2}(u!e^{14B'})^{u-1}}{|\det W(z_*)|}\le u^{u^2}e^{19uB'}\left(\frac{2N^{2A}}{\delta_b}\right)^{\binom u2}.
\]
Since \(\tilde c^\top=(g^{(0)}(z_*),\dots,g^{(u-1)}(z_*))W(z_*)^{-1}\),
\[
\max_{0\le q<u}|g^{(q)}(z_*)|\ge \Lambda_W \|\tilde c\|_\infty, \qquad \Lambda_W:=\left[u^{u^2+1}e^{19uB'}\left(\frac{2N^{2A}}{\delta_b}\right)^{\binom u2}\right]^{-1}. \tag{4.6}
\]

2. **Cauchy–Lagrange interpolation from \(t_1,\dots,t_m\in[0,1]\).** Suppose \(|g(t_j)|\le\varepsilon\) for all \(1\le j\le m\), and let \(Q(z)=\sum_{j=1}^m g(t_j)\prod_{l\ne j}\frac{z-t_l}{t_j-t_l}\). For every \(z\in\mathbb C\) with \(|z-z_*|=1\) (hence \(|z|\le 2\) and \(|z-t_l|\le 3\)):
\[
|Q(z)|\le m\varepsilon\,(6N^{2A})^{m-1}.
\]
By Cauchy's integral formula for the Lagrange remainder on \(|w|=9\) (where \(|w-z|\ge 7\), \(|w-t_j|\ge 8\), and \(|\alpha_r w+\beta_r w^2|\le 27B'+162B'=189B'\)):
\[
|g(z)-Q(z)|=\left|\frac{1}{2\pi i}\oint_{|w|=9}\frac{g(w)}{w-z}\prod_{j=1}^m\frac{z-t_j}{w-t_j}\,dw\right|
\le\frac{9}{7}\,u\|\tilde c\|_\infty e^{189B'}\left(\frac{3}{8}\right)^m
\le 2u\|\tilde c\|_\infty e^{189B'}\left(\frac{3}{8}\right)^m.
\]
Hence by Cauchy's derivative bound on \(|z-z_*|=1\), for every \(0\le q<u\),
\[
|g^{(q)}(z_*)|\le u!\left[m\varepsilon(6N^{2A})^m + 2u\|\tilde c\|_\infty e^{189B'}\left(\frac{3}{8}\right)^m\right].
\]
Since \(\ln(8/3)>0.98>1/2\), the choice \(m\ge m_0(u,B',\delta_b)\) in (4.3) guarantees \(2u\cdot u!e^{189B'}(3/8)^m\le \frac12\Lambda_W\). Combining with (4.6) and \(\|\tilde c\|_\infty\ge e^{-B'}\|c\|_\infty\) gives \(\varepsilon\ge \varepsilon_{\mathrm{WQ}}(u,B',\delta_b,m)\|c\|_\infty\). \(\square\)

---

## 5. Deep Unconditional Bounds for Rank-2 Degree-2 Curve Heads Across \(O(\log N)\) Spread

### 5.1 Theorem 4: Parabolic Keys with Arbitrary 2D Queries \(s(q,k)=q_1 k+q_2 k^2\)

Any score \(\langle q,\psi(k)\rangle\) where keys lie on a fixed degree-2 polynomial curve \(\psi(k)=(c_{10}+c_{11}k+c_{12}k^2,\ c_{20}+c_{21}k+c_{22}k^2)\) reduces, after absorbing the \(k\)-independent shift \(q_1 c_{10}+q_2 c_{20}\) and applying the fixed linear map to \(q\), to \(s(q,k)=q_1 k+q_2 k^2\).

**Theorem 4.** *Under the baseline numerical assumptions and moderate spread (0.1) with \(B\le c\log(2N)\) (fixed \(c>0\)), for constant depth \(D\ge 1\) (both index conventions, marginal accuracy \(2/3\)):*
- **(a) Arbitrary 2D queries, parabolic keys (\(s(q,k)=q_1 k+q_2 k^2\)):**
\[
r \ \ge\ \widetilde\Omega_{a,c,D}\!\left(N^{\,\frac{5}{2(6^D-1)}}\right). \tag{5.1}
\]
- **(b) Bilinear degree-2 curve (\(s(q,k)=c_1 qk + c_2 q^2 k^2\), fixed \(c_2\ne 0\), e.g. \(qk\pm q^2 k^2\), all signs of \(q,k\)):**
\[
r \ \ge\ \widetilde\Omega_{a,c,D}\!\left(N^{\,\frac{3}{2(4^D-1)}}\right). \tag{5.2}
\]

### Proof of Theorem 4

Fix a prior table, tape, \(X\), and one scalar read. Fix one occupied key \(k_0\) (named by a label) and set \(\tilde k_j:=k_j-k_0\). For every active query \(q=(q_1,q_2)\) and occupied key \(k_j\), \(x_{q,j}:=s(q,k_j)-s(q,k_0)=\tilde q_1\tilde k_j+q_2\tilde k_j^2\) (with \(\tilde q_1=q_1+2q_2 k_0\)) satisfies \(|x_{q,j}|\le B\). Write \(A_{ij}=(v_j-\theta_i)e^{x_{q_i,j}}\).

**Step 1 (Non-circular \(\delta_{\mathrm{tiny}}\)-clustering and signed matrix lower bound).**
Let \(C_0=C_0(a)\) be the constant from Theorem 3's 1D bound on \(s(q,k)=q_1 k + B_0 k^2\) at spread \(B+1\) (so \(\|\lambda^\top \hat A_I\|_\infty\ge N^{-C_0 h^2}e^{-4B}\|\lambda\|_\infty\)). Define **before** invoking Lemma 4.4:
\[
\delta_{\mathrm{tiny}}:=\frac{1}{32 h N^{3a}}N^{-C_0 h^2}e^{-5B} \quad\text{(for Theorem 4a)}, \qquad
\delta_{\mathrm{tiny}}:=|c_2|N^{-2a} \quad\text{(for Theorem 4b, after splitting } q>0 \text{ vs } q<0\text{)}.
\]
Set \(m_*:=\max(h^2,\, m_0(h^2, 2B, \delta_{\mathrm{tiny}}/2))\) from (4.3) with \(A=a+2\), and \(M:=4m_*\). Note:
- For Theorem 4a: \(\log(1/\delta_{\mathrm{tiny}})=O_{a,c}(h^2\log(2N))\), so \(m_*=O_{a,c}(h^6\log(2N))\).
- For Theorem 4b: \(\log(1/\delta_{\mathrm{tiny}})=O_a(\log(2N))\), so \(m_*=O_{a,c}(h^4\log(2N))\).

If fewer than \(M\) distinct keys are occupied, encode all of them exactly using \(<2M\) unknown reals (\(O_{a,c}(m_*\log(2N))\) bits). Otherwise fix any \(M=4m_*\) occupied keys \(T\). Call a cut \(\theta\) *exceptional* if fewer than \(2m_*\) keys in \(T\) have a sender with \(v_j\ne\theta\); at most one cut is exceptional since \(2(2m_*-1)<4m_*\).

Consider any collection of \(>37 h^4\) rows with distinct 2D queries \((q_{i,1},q_{i,2})\), none at the exceptional cut (for Theorem 4b, within a fixed query sign \(q>0\) or \(q<0\), \(>4h^2\) rows already suffice because distinct same-sign queries automatically satisfy \(|c_2 q_i^2 - c_2 q_l^2|\ge |c_2|N^{-2a}=\delta_{\mathrm{tiny}}\), skipping the clustering step!).

**Case 1 (Some \(\delta_{\mathrm{tiny}}\)-interval of \(q_{i,2}\) contains \(\ge 4h^2+1\) rows, say \([B_0, B_0+\delta_{\mathrm{tiny}}]\)).**
Within these rows, since \(|q_{i,2}-q_{l,2}|\le\delta_{\mathrm{tiny}}<N^{-a}\), the first coordinates \(q_{i,1}\) are pairwise separated by at least \(N^{-a}\). Replace each \(q_{i,2}\) by \(B_0\), obtaining \(\hat s(q_i,k)=q_{i,1}k+B_0 k^2\) and \(\hat A_{ij}\). For every occupied key \(k_j\),
\[
|x_{q_i,j}-\hat x_{q_i,j}|=|(q_{i,2}-B_0)(k_j^2-k_0^2)|\le 2\delta_{\mathrm{tiny}}N^{2a}\le\tfrac12,
\]
so \(|A_{ij}-\hat A_{ij}|\le 8\delta_{\mathrm{tiny}}N^{3a}e^B\). Applying Theorem 3's signed-matrix bound to \(\hat A\) (spread \(\le B+1\), on \(h^2\) keys of \(T\), handling single-cut or two-block as in Theorem 3) yields an \(h\)-subset \(I\) with \(\|\lambda^\top \hat A_I\|_\infty\ge N^{-C_0 h^2}e^{-4B}\|\lambda\|_\infty\). By our choice of \(\delta_{\mathrm{tiny}}\), \(8h\delta_{\mathrm{tiny}}N^{3a}e^B\le\frac14 N^{-C_0 h^2}e^{-4B}\), hence
\[
\|\lambda^\top A_I\|_\infty \ge \tfrac34 N^{-C_0 h^2}e^{-4B}\|\lambda\|_\infty \qquad\forall\lambda\in\mathbb R^h.
\]

**Case 2 (Every \(\delta_{\mathrm{tiny}}\)-interval of \(q_{i,2}\) contains \(\le 4h^2\) rows).**
Greedily pick rows whose \(q_{i,2}\) values are pairwise separated by at least \(\delta_{\mathrm{tiny}}\). Each picked row eliminates at most \(2\cdot 4h^2=8h^2\) others (within \(\pm\delta_{\mathrm{tiny}}\)), so \(>37h^4>(8h^2+1)\cdot 4h^2\) rows yield a subset \(S\) of \(4h^2+1\) rows with \(|q_{i,2}-q_{l,2}|\ge\delta_{\mathrm{tiny}}\) for all \(i\ne l\) in \(S\).
- If some cut \(\theta\) occurs on \(\ge h\) rows of \(S\): take \(h\) such rows \(I\) and \(2m_*\) keys in \(T\) with \(v_j\ne\theta\). Applying Lemma 4.4 with \(u=h, B'=B, \delta_b=\delta_{\mathrm{tiny}}\) and multiplying by \(|v_j-\theta|\ge N^{-a}\) gives \(\|\lambda^\top A_I\|_\infty\ge N^{-a}\varepsilon_{\mathrm{WQ}}(h,B,\delta_{\mathrm{tiny}},m_*)\|\lambda\|_\infty\).
- Otherwise every cut occurs \(<h\) times in \(S\). Apply the shortest-span two-block picker of `scalar_depth.md` Section 2 to the **second coordinates \(q_{i,2}\)** (with gap \(\delta_{\mathrm{tiny}}\)), yielding two \(h\)-row blocks \(B_1,B_2\subset S\) with disjoint cuts and \(h^2\) cross-sums \(b_{il}=q_{i,2}+q_{l,2}\) pairwise separated by at least \(\delta_{\mathrm{tiny}}/2\). If both blocks fail \(\|\lambda^\top A_I\|_\infty\ge\eta\|\lambda\|_\infty\) (witnessed by sup-norm-one \(\lambda,\mu\)), cross-multiplying cancels \(v_j\) at every \(k_j\in T\):
\[
\left|\sum_{i\in B_1,\, l\in B_2}\lambda_i\mu_l(\theta_l-\theta_i)e^{x_{q_i,j}+x_{q_l,j}}\right|
\le 2h^2 e^B \eta \qquad\forall k_j\in T.
\]
Here \(c_{il}=\lambda_i\mu_l(\theta_l-\theta_i)\) has \(\|c\|_\infty\ge N^{-a}\), and \(x_{q_i,j}+x_{q_l,j}\) is the quadratic score for \((q_{i,1}+q_{l,1},\ q_{i,2}+q_{l,2})\) with spread at most \(2B\). Applying Lemma 4.4 on \(T\) (\(M=4m_*\ge 2m_*\)) with \(u=h^2, B'=2B, \delta_b=\delta_{\mathrm{tiny}}/2\) yields a contradiction once
\[
\eta := \frac{N^{-a}}{4h^2 e^B}\,\varepsilon_{\mathrm{WQ}}(h^2, 2B, \delta_{\mathrm{tiny}}/2, m_*).
\]
Notice \(\eta\ll\frac34 N^{-C_0 h^2}e^{-4B}\), so setting \(\tau:=N^{-10}\eta\) covers **both** Case 1 and Case 2 with zero circularity! Specifically:
\[
\log(1/\tau) = \begin{cases}
O_{a,c}\bigl(h^6\log^2(2N)\bigr) & \text{(Theorem 4a)},\\
O_{a,c}\bigl(h^4\log^2(2N)\bigr) & \text{(Theorem 4b)}.
\end{cases}
\]

For the exceptional cut \(\theta_{\mathrm{exc}}\), if fewer than \(2m_*\) occupied keys have \(v_j\ne\theta_{\mathrm{exc}}\), encode them exactly; otherwise any \(>2h^2\) distinct queries at \(\theta_{\mathrm{exc}}\) yield \(h\) rows either within \(\delta_{\mathrm{tiny}}\) (Case 1) or \(\delta_{\mathrm{tiny}}\)-separated (Case 2 single-cut) on \(2m_*\) nonzero keys.

**Step 2 (Univariate-moment Taylor approximation and iteration).**
Because \(|x_{q,j}|=|\tilde q_1\tilde k_j+q_2\tilde k_j^2|\le B\) for every active \(q\) and occupied \(k_j\), the degree-\((d-1)\) Taylor polynomial
\[
T_{d-1}(\tilde q_1\tilde k_j+q_2\tilde k_j^2)=\sum_{t=0}^{d-1}\frac{(\tilde q_1\tilde k_j+q_2\tilde k_j^2)^t}{t!} = \sum_{p=0}^{2d-2}\Phi_{p,d}(\tilde q_1,q_2)\,\tilde k_j^p,
\qquad
\Phi_{p,d}(\alpha,\beta):=\sum_{r=\max(0,p-d+1)}^{\lfloor p/2\rfloor}\frac{\alpha^{p-2r}\beta^r}{(p-2r)!r!}, \tag{5.3}
\]
achieves pointwise error \(\le e^B B^d/d!\le\zeta:=\tau/(8N^{a+1})\) with \(d=\lceil 4eB+2\log_2(e^B/\zeta)\rceil=O_{a,c}(h^6\ell^2)\) (Thm 4a) or \(O_{a,c}(h^4\ell^2)\) (Thm 4b). Crucially, every approximate comparison is a linear form in just \(4d-2\) **univariate** sender moments \(\sum m_j\tilde k_j^p\) and \(\sum m_j v_j\tilde k_j^p\) (\(0\le p\le 2d-2\)), costing \(O(d\ell)\) description bits!

The coarse list uses degree \(d_{\mathrm{coarse}}=O_{a,c}(\ell)\) (\(O_{a,c}(\ell^2)\) bits) with denominator \(Z(q)\ge m_{k_0}\cdot 1\ge 1\). Setting \(h=\lceil c_{a,c}(s+\ell^2)\rceil\) makes the union bound \(\le N^{-3}\) and produces:
- Theorem 4a: \(s_{d+1}=\lceil C'_{a,c}r\ell^3(s_d+\ell^2)^6\rceil \implies s_D\le C_{a,c,D}r^{(6^D-1)/5}\ell^{O_D(1)} \implies\) (5.1).
- Theorem 4b: \(s_{d+1}=\lceil C'_{a,c}r\ell^3(s_d+\ell^2)^4\rceil \implies s_D\le C_{a,c,D}r^{(4^D-1)/3}\ell^{O_D(1)} \implies\) (5.2). \(\square\)

---

### 5.2 Theorem 5: Parabolic Queries with Arbitrary 2D Keys \(s(q,k)=q k_1 + q^2 k_2\)

Any score \(\langle\phi(q),k\rangle\) where queries lie on a fixed degree-2 polynomial curve \(\phi(q)=(c_{10}+c_{11}q+c_{12}q^2, c_{20}+c_{21}q+c_{22}q^2)\) reduces (after absorbing the fixed linear map into \(k\) and noting any \(q\)-independent key bias \(c_{10}k_1+c_{20}k_2\) stays in \([-B,B]\) by shifting by \(q_0\)) to \(s(q,k)=q k_1+q^2 k_2\) (plus optional \(b(k)\) if needed). We state and prove the canonical form \(s(q,k)=qk_1+q^2k_2\).

**Theorem 5.** *Let each scalar read have score \(s(q,k)=qk_1+q^2 k_2\) (1D query \(q\), arbitrary 2D key \(k=(k_1,k_2)\)). Under the baseline numerical assumptions, **value separation** (distinct sender values differ by at least \(N^{-a}\)), and moderate spread (0.1) with \(B\le c\log(2N)\), computing Boolean Match3 modulo \(N^4\) at constant depth \(D\ge 1\) (both index conventions, marginal accuracy \(2/3\)) requires*
\[
r \ \ge\ \widetilde\Omega_{a,c,D}\!\left(N^{\,\frac{3}{7^D-1}}\right). \tag{5.4}
\]

### Proof of Theorem 5

Fix a prior table, tape, \(X\), and one scalar read. Fix one occupied 2D key \(k_0\) and set \(\tilde k_j=k_j-k_0=(\tilde k_{j,1},\tilde k_{j,2})\). Then \(x_{q,j}:=s(q,k_j)-s(q,k_0)=q\tilde k_{j,1}+q^2\tilde k_{j,2}\) satisfies \(|x_{q,j}|\le B\) for all active \(q\) and occupied \(k_j\). Write \(E_{ij}=e^{x_{q_i,j}}\) and \(A_{ij}=(v_j-\theta_i)E_{ij}\).

**Step 1 (Dual column-block elimination + Cauchy–Binet singular-value transfer).**
If fewer than \(37 h^4\) distinct 2D keys are occupied, encode all of them exactly in \(O_a(h^4\log(2N))\) bits. Otherwise fix a pool \(K_{\mathrm{pool}}\) of \(37 h^4\) distinct occupied 2D keys, choosing one actual sender symbol per key. Let \(\delta_{\mathrm{tiny}}:=\frac{1}{32 h N^{3a}}N^{-C_0 h^2}e^{-5B}\) (from Theorem 3 applied with roles of \(q\) and \(k\) swapped), and set \(m_1:=m_0(h,B,\delta_{\mathrm{tiny}})\), \(m_2:=m_0(h^2,2B,\delta_{\mathrm{tiny}}/2)\) from (4.3). Note \(m_2=O_{a,c}(h^6\ell)\).

We use the following elementary transfer lemma.

**Lemma 5.1 (Cauchy–Binet Row-to-Column Transfer).** *Let \(A\in\mathbb R^{M\times K}\) (\(M,K\ge h\ge 1\)). Suppose every \(h\)-subset \(I\subset\{1,\dots,M\}\) of rows admits \(\lambda\in\mathbb R^h\) with \(\|\lambda\|_\infty=1\) and \(\|\lambda^\top A_I\|_\infty\le\eta\). Then for every \(h\)-subset \(J\subset\{1,\dots,K\}\) of columns, there exists \(w\in\mathbb R^h\) with \(\|w\|_\infty=1\) such that*
\[
\|A_{:,J} w\|_\infty \le \sqrt{h}\,M\,K^{1/(2h)}\,\max(1,\|A\|_F)\,\eta^{1/h}. \tag{5.5}
\]

*Proof.* For each \(I\) with \(|I|=h\), \(\|\lambda\|_2\ge 1\) and \(\|\lambda^\top A_I\|_2\le\sqrt K\,\eta\), so \(\sigma_h(A_I)\le\sqrt K\,\eta\) and hence \(\det(A_I A_I^\top)=\prod_{t=1}^h\sigma_t(A_I)^2\le\|A\|_F^{2(h-1)}K\eta^2\). By Cauchy–Binet,
\[
\det(A_{:,J}^\top A_{:,J})\le\sum_{|J'|=h}\det(A_{:,J'}^\top A_{:,J'})=\sum_{|I|=h}\det(A_I A_I^\top)\le\binom{M}{h}\|A\|_F^{2(h-1)}K\eta^2.
\]
Since \(\sigma_h(A_{:,J})^{2h}\le\det(A_{:,J}^\top A_{:,J})\) and \(\binom M h^{1/(2h)}\le M^{1/2}\le M\), taking \(2h\)-th roots yields a unit vector \(u\in\mathbb R^h\) with \(\|A_{:,J}u\|_2\le M K^{1/(2h)}\|A\|_F^{1-1/h}\eta^{1/h}\le M K^{1/(2h)}\max(1,\|A\|_F)\eta^{1/h}\). Rescaling \(w=u/\|u\|_\infty\) (so \(\|w\|_\infty=1\) and \(\|w\|_2\le\sqrt h\)) proves (5.5). \(\square\)

Now split into two cases depending on value multiplicities in \(K_{\mathrm{pool}}\):

- **Case A (Some value \(v_0\) occurs on \(\ge 2h^2\) keys of \(K_{\mathrm{pool}}\)).**
  1. *Cut \(\theta=v_0\):* If fewer than \(2h^2\) occupied 2D keys have some sender with \(v_j\ne v_0\), encode those \(<2h^2\) keys exactly (zero error for cut \(v_0\)). Otherwise pick \(2h^2\) such keys (one sender with \(v_j\ne v_0\) per key) and apply \(\delta_{\mathrm{tiny}}\)-clustering on \(\tilde k_{j,2}\) to extract \(h\) columns \(J_{\mathrm{nz}}\) (either all \(\tilde k_{j,2}\) within \(\delta_{\mathrm{tiny}}\) or pairwise separated by \(\ge\delta_{\mathrm{tiny}}\)). For any \(M_1=2m_1\) rows \(R\) with distinct queries \(q_i\) at cut \(\theta=v_0\), Lemma 5.1 applied to the \(M_1\times h\) matrix \(A_{R,J_{\mathrm{nz}}}\) yields a vector \(w\in\mathbb R^h\) (\(\|w\|_\infty=1\)) with \(\max_{i\in R}|\sum_{j\in J_{\mathrm{nz}}}w_j(v_j-v_0)E_{ij}|\le\eta_1:=2\sqrt h M_1\max(1,\|A_{R,J_{\mathrm{nz}}}\|_F)\eta^{1/h}\). Since \(|v_j-v_0|\ge N^{-a}\), Lemma 4.4 (with \(q_i\) as the 1D variable, \(u=h, B'=B\)) or the perturbed 1D bound gives a contradiction once \(\eta_1<\frac12 N^{-a}\varepsilon_{\mathrm{WQ}}(h,B,\delta_{\mathrm{tiny}},m_1)\).
  2. *All cuts \(\theta_i\ne v_0\):* From the \(\ge 2h^2\) keys in \(K_{\mathrm{pool}}\) with \(v_j=v_0\), extract \(h\) columns \(J_0\) (clustered or \(\delta_{\mathrm{tiny}}\)-separated in \(\tilde k_{j,2}\)). On any \(M_1=2m_1\) rows \(R\) with distinct queries \(q_i\) and \(\theta_i\ne v_0\), \(|v_0-\theta_i|\ge N^{-a}\) factors out of \(\sum_{j\in J_0}w_j(v_0-\theta_i)E_{ij}=(v_0-\theta_i)\sum_{j\in J_0}w_j E_{ij}\). Applying Lemma 5.1 to \(A_{R,J_0}\) and Lemma 4.4 / perturbed 1D bound again gives a contradiction for the same \(\eta_1\).

- **Case B (Every value \(v\) occurs on \(<2h^2\) keys of \(K_{\mathrm{pool}}\)).**
  Apply the \(\delta_{\mathrm{tiny}}\)-clustering + two-block picker of Theorem 4 to \(K_{\mathrm{pool}}\) (with values \(v_j\) playing the role of cuts) to obtain two \(h\)-column blocks \(J_1,J_2\subset K_{\mathrm{pool}}\) with **disjoint value sets** (so \(|v_j-v_{j'}|\ge N^{-a}\) by value separation!) whose \(h^2\) cross-sums are either clustered in \(\tilde k_{j,2}\) within \(2\delta_{\mathrm{tiny}}\) with \(\tilde k_{j,1}+\tilde k_{j',1}\) separated by \(\ge N^{-a}/2\), or have \(\tilde k_{j,2}+\tilde k_{j',2}\) separated by \(\ge\delta_{\mathrm{tiny}}/2\).
  Take any \(M_2=2m_2\) rows \(R\) with distinct queries \(q_i\) (all cuts together). Apply Lemma 5.1 to the \(M_2\times 2h\) matrix \(A_{R,J_1\cup J_2}\): if every \(h\)-subset of rows in \(R\) fails \(\|\lambda^\top A_I\|_\infty\ge\eta\|\lambda\|_\infty\), then there exist \(c\in\mathbb R^{J_1}, d\in\mathbb R^{J_2}\) with \(\|c\|_\infty=\|d\|_\infty=1\) such that for every \(i\in R\),
  \[
  \left|\sum_{j\in J_1}c_j(v_j-\theta_i)E_{ij}\right|\le\eta_2, \qquad
  \left|\sum_{j'\in J_2}d_{j'}(v_{j'}-\theta_i)E_{ij'}\right|\le\eta_2,
  \]
  where \(\eta_2:=2\sqrt h M_2\max(1,\|A_{R,J_1\cup J_2}\|_F)\eta^{1/h}\) (since \((2h)^{1/(2h)}\le 2\)). Cross-multiplying by \(\sum_{j'\in J_2}d_{j'}E_{ij'}\) and \(\sum_{j\in J_1}c_j E_{ij}\) cancels \(\theta_i\) identically, yielding
  \[
  \left|\sum_{j\in J_1,\,j'\in J_2} c_j d_{j'}(v_j-v_{j'}) E_{ij} E_{ij'}\right|\le 2h e^B \eta_2 \qquad\forall i\in R.
  \]
  Since \(|v_j-v_{j'}|\ge N^{-a}\), this contradicts Lemma 4.4 (applied to the \(M_2=2m_2\) queries \(q_i\) with \(u=h^2, B'=2B, \delta_b=\delta_{\mathrm{tiny}}/2\)) or the perturbed 1D bound once \(\eta_2<\frac{N^{-a}}{4he^B}\varepsilon_{\mathrm{WQ}}(h^2,2B,\delta_{\mathrm{tiny}}/2,m_2)\).

Solving for \(\eta\) from \(\eta_2\) raises \(\varepsilon_{\mathrm{WQ}}\) to the \(h\)-th power, giving
\[
\log(1/\tau)=\log(N^{10}/\eta)=O_{a,c}\bigl(h\cdot h^6\log^2(2N)\bigr)=O_{a,c}\bigl(h^7\log^2(2N)\bigr).
\]
Outside the count-vector failure event, at most \(M_2=O_{a,c}(h^6\ell)\) distinct queries need an amendment.

**Step 2 (Truncated Hermite moments and iteration).**
Because \(|q\tilde k_{j,1}+q^2\tilde k_{j,2}|\le B\) for every active \(q\) and occupied \(k_j\), expanding the degree-\((d-1)\) Taylor polynomial in powers of \(q\) gives
\[
T_{d-1}(q\tilde k_{j,1}+q^2\tilde k_{j,2})=\sum_{p=0}^{2d-2} q^p\,\Phi_{p,d}(\tilde k_{j,1},\tilde k_{j,2}), \tag{5.6}
\]
with \(\Phi_{p,d}\) as in (5.3) (agreeing with \(H_p(\tilde k_{j,1},\tilde k_{j,2})/p!\) for \(p<d\)). With \(d=\lceil 4eB+2\log_2(e^B/\zeta)\rceil=O_{a,c}(h^7\ell^2)\), all fine comparison signs are linear forms in \(4d-2=O_{a,c}(h^7\ell^2)\) shared Hermite moments \(\sum m_j\Phi_{p,d}(\tilde k_j)\) and \(\sum m_j v_j\Phi_{p,d}(\tilde k_j)\), costing \(O_{a,c}(h^7\ell^3)\) bits. The coarse list again takes \(O_{a,c}(\ell^2)\) bits, \(h=\lceil c_{a,c}(s+\ell^2)\rceil\), and
\[
s_{d+1}=\left\lceil C'_{a,c}r\ell^3(s_d+\ell^2)^7\right\rceil
\ \Longrightarrow\ s_D\le C_{a,c,D}r^{(7^D-1)/6}\ell^{O_D(1)},
\]
proving (5.4). \(\square\)

---

## 6. Extensions: Unrestricted Last Layer and Multiple Families

1. **Unrestricted last layer (joint accuracy).** Following [`sprint/scalar_depth.md`](../scalar_depth.md) Section 5 verbatim, suppose layers \(1,\dots,D-1\) satisfy the hypotheses of any of Theorems 1, 3, 4a, 4b, or 5, and layer \(D\) is an arbitrary multidimensional attention layer with one-target two-party cost \(C\ge 1\) (e.g. \(C=O(1+H_D m_D p_D\log(2N))\) for monotone per-coordinate rounding). If the network succeeds on all rows jointly with probability at least \(2/3\) (either index convention), then
\[
(s_{D-1}+1)\,C=\Omega(\sqrt N). \tag{6.1}
\]
In particular, at depth \(D=2\) with an unrestricted second layer and \(s_1=O_{a,c}(r\ell^{O(1)})\), **every** score family in Theorems 1, 3, 4, 5 gives \(rC=\widetilde\Omega(\sqrt N)\), hence \(W=mpHD=\widetilde\Omega(N^{1/4})\).

2. **Multiple public curves/directions.** If each head exposes a public menu of \(J\) curves or projection families (chosen per receiver from its state), apply the corresponding theorem to each family separately and replace \(r\) by \(rJ\) in every recurrence and lower bound.

---

## 7. Executable Stress Tests

All algebraic identities, separation counterexamples, exact routing solvers, Wronskian leading-term formulas, shorter-half/Chebyshev/non-cancellation bounds, \(\delta_{\mathrm{tiny}}\)-clustering, univariate/Hermite moment approximations, and Cauchy–Binet singular-value transfers are verified in [`verify_curve_vector.py`](verify_curve_vector.py) (standard library only, exact `Fraction` and 100-digit `Decimal` arithmetic), with output logged in [`tests.txt`](tests.txt).
