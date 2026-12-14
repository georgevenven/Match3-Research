# Sprint C9: Adversarial Audit and Unrestricted Lower Bounds for Bidirectional Match3 mod $N^4$

All proofs and checks below target exact $N$-row bidirectional Match3 modulo $M = N^4$ with index reuse, arbitrary token-local maps (`embed`, `act`, `read`), public randomness (worst-input error $\le 1/3$), and the finite-alphabet attention model `work/PosFree.lean` + `work/TraceWords.lean` (width $m = |F|$, heads $H$, depth $D$, stored real alphabet $S \subset \mathbb{R}$ with $|S| = K \le 2^p$, cost $W = m p H D$, primitives `outputGrid R` = `RealHead.head` and `fixed R` = `FullHead.head`). All finite checks and simulations are in `sprint/C9/verify_c9.py`.

---

## 1. Adversarial Audit of `sprint/direct-product.md` and `sprint/late-queries.md`

### 1.1 `sprint/direct-product.md`
Core argument (arithmetic embedding, LCP noisy-tree comparison, grid tick exchange, histogram consequence, Chebyshev/median sampling, interactive-prefix strengthening) is mathematically sound. Every numerical constant was checked independently (`verify_c9.py` §1):
- **Arithmetic (lines 18–27)**: Low terms have magnitude $\le Pt - 1 \le N^2/8$ (by AM-GM on $2P + t \le N$), so 3-term low sum $< 3N^2/8 < 4N^2 = K$. Max triple magnitude $\le 192N^2 + 3N < N^4$ for all $N \ge 16$. Only tags $1 + 3 - 4 = 0$ cancel (even with reuse).
- **LCP noisy-tree protocol (line 36)**: 12-bit public fingerprint sent + 1 response bit (13 bits/test, 39 bits/step); at root, failed check stays at root ($\Delta\Phi = 0 \le 1$). Tail $2^u (3/4096)^{u/4} = (3/256)^{u/4} < 2^{-3u/2}$, so $u \ge \max(2\lceil\log_2(b+1)\rceil+2, \lceil\log_2(1/\delta)\rceil)$ gives error $\le \delta$. On the valid path, joint success $\ge \frac{2}{3} \cdot 2^{-s} \cdot \frac{9}{10} = 0.6 \cdot 2^{-s} > 2^{-s}/2$ exceeds $2^{-\alpha t} \le 2^{-(s+2)}$.
- **Sampling constants (lines 48–62, 72–74)**: With $B = \lceil 256\Lambda/\eta^2\rceil$, Chebyshev gives $\Pr[\bar{W} < 1/2] + \Pr[|\bar{Z}| > \eta V/2] \le 4/256 + 16/256 = 20/256$. Ratio error $\le (\eta V/2)/(1/2) = \eta V$. Median failure $\le (5/16)^{K/2}$. Interactive-prefix cost $a = \widetilde{O}(D m p \Lambda \eta^{-2})$ yields $W = \widetilde{\Omega}(N\eta^2/\Lambda)$ when $s = 0$; the hypothesis "$W$ polynomially bounded" is actually redundant because $W \ge N$ already implies the bound trivially.

**Precise errors / gaps found in `sprint/direct-product.md`:**
1. **Small-$r$ gap in invoking Klauck Theorem 3 (line 38)**: Setting $t = \lceil(s+2)/\alpha\rceil$, $r = \lfloor(N-t)/(2t)\rfloor$, and branching only on $t > N/6$ leaves $r = 2$ in the "otherwise" branch (e.g., $t = N/6 \implies r = 2$). However, Klauck's Theorem 3 (arXiv:0908.2940, p. 7) rests on the Intersection Sampling Lemma (Lemma 5) over Razborov-style subset distributions of size $\Theta(r)$, which requires $r \ge r_0$ for a sufficiently large absolute constant $r_0$. **Fix**: branch on $t > N/(2r_0 + 1)$ instead of $t > N/6$; $s + 1 = \Omega(N)$ still follows asymptotically.
2. **Degenerate $C = 0$ edge case (lines 5–12, 38, 70)**: If $H = 0$, $m = 0$, or $p = 0$ (constant chosen layer), then $C = 0$ in the exact-softmax branch, so $(s+1)C = 0 \ne \Omega(N)$ even when $s = N$ (Branch 1 of line 38 proves $s + 1 = \Omega(N)$, not $(s+1)C = \Omega(N)$). **Fix**: state $(s+1)\max(1, C) = \Omega(N)$ and $a + (s+1)\max(1, C) = \Omega(N)$ (or explicitly assume $H, m, p \ge 1$).

### 1.2 `sprint/late-queries.md`
Both the signed ($C$-bounded) and positive-sum / OR proofs are completely airtight:
- **Rademacher moment bound (lines 26–30)**: $(2k-1)!! \le (2k)^k \implies \|\sum a_i x_i\|_{2k} \le \sqrt{2k}\|a\|_2$; conditioning on $y$, Minkowski in $L_k$, and Markov at $2ek\|A\|_F$ give $\Pr(|x^\top A y| > 2ek\|A\|_F) \le e^{-2k}$ exactly for all $k \ge 1$.
- **Signed union & batch bounds (lines 32–39)**: $G 2^{s+gb} e^{-2k} \le 10^{-4}/G < 0.01$; batch size $N - 2n \ge N/2$ gives miss probability $\le \exp(-N/(16CG)) \le \exp(-g/(32C))$. Log term $C\sqrt{G}\log N \le \sqrt{2CN}\log(200N) = O(N^{2/3}\log N) = o(n)$ whenever $C \le N^{1/3}$.
- **Positive-sum / OR substitution & AM-GM (lines 43–51)**: All-ones matrix at $k=4$ gives $|N_+ - N_-| \le 8en$ with error $\le e^{-8}$. Since $1 - \delta/4 > 0$ and $-(1 + \delta/4) < 0$, substituting lower bound on $P$ and upper bound on $L$ with $\delta n \ge 256e$ and $GE \le \delta n^2/32$ gives $(1-\delta/4)P - (1+\delta/4)L \ge (\frac{1}{4} - \frac{1}{32} - \frac{1}{16})\delta n^2 = \frac{5}{32}\delta n^2 > \frac{1}{8}\delta n^2$. AM-GM ($2ek\sqrt{G}\sqrt{P+L} \le \frac{\delta}{4}(P+L) + \frac{4e^2k^2G}{\delta}$) cancels $\frac{\delta}{4}(P+L)$ cleanly, yielding $\delta n \le 4\sqrt{2}ek\sqrt{G}$.

**Precise minor edge cases in `sprint/late-queries.md`:**
1. **Finite-$N$ batch-size feasibility (lines 3, 16)**: With $n = \lfloor N/4 \rfloor$, the remaining batch size $N - 2n$ exceeds the total query universe $n^2$ for $N \in \{4, 5, 6, 7, 9, 10, 11\}$ (only $N = 8$ and $N \ge 12$ satisfy $N - 2n \le n^2$). Asymptotically harmless.
2. **Scope clarity (line 3)**: Worker words must depend on the query batch *only* through the $s$-bit message (otherwise line 39's union bound over $2^s$ messages fails); line 55 confirms this intended model.

---

## 2. Unrestricted New Theorem I: Randomized Embedding / State-Size Lower Bound

**Theorem I (Unconditional $\chi^2$-Degeneracy Bound).** *Every randomized (public-coin) algorithm for 1-bit global existence Match3 mod $N^4$ (with reuse, worst-input error $\le 1/3$) whose first stage encodes each input token $x_i \in \mathbb{Z}_{N^4}$ independently via arbitrary (possibly positional) maps $f_i : \mathbb{Z}_{N^4} \to \Sigma$ of alphabet size $|\Sigma| = K$—followed by arbitrary unlimited computation on $(f_1(x_1), \dots, f_N(x_N))$—must satisfy*
$$K \ge 1 + \frac{4}{9}\big(1 - 2\varepsilon_N\big)^2 \binom{N}{3}, \qquad \varepsilon_N := \frac{1}{6N} + \frac{1}{N^2} + \frac{3}{N^3}.$$
*In `work/PosFree.lean` + `work/TraceWords.lean`, $|\Sigma| = |S|^m \le 2^{mp}$, giving unconditionally (for all $D, H$, even positional):*
$$m p \ge 3 \log_2 N - \log_2\!\left(\frac{27}{2}\right) - O\!\left(\frac{1}{N}\right) = 3 \log_2 N - 3.755 - O\!\left(\frac{1}{N}\right).$$

**Proof.** Let $M = N^4$. Define two input distributions on $\mathbb{Z}_M^N$:
- $\mathcal{D}_{\mathrm{NO}}$: $X_1, \dots, X_N \stackrel{\mathrm{iid}}{\sim} \mathrm{Unif}(\mathbb{Z}_M)$. By a union bound over reuse triples ($3X_i \equiv 0$: $\le 3N/M$; $2X_i + X_j \equiv 0$: $\le N(N-1)/M$; distinct $X_i+X_j+X_k \equiv 0$: $\le \binom{N}{3}/M$), $\Pr[\mathcal{D}_{\mathrm{NO}}\text{ is YES}] \le \varepsilon_N$.
- $\mathcal{D}_{\mathrm{YES}}$: Sample $X_1, \dots, X_N \stackrel{\mathrm{iid}}{\sim} \mathrm{Unif}(\mathbb{Z}_M)$, independently choose a uniform triple $\{I, J, L\} \in \binom{[N]}{3}$ ($I < J < L$), and overwrite $X_L \leftarrow (-X_I - X_J) \bmod M$. Every sample is YES.

By Yao's minimax principle, some fixed coin yields deterministic maps $f_1, \dots, f_N : \mathbb{Z}_M \to [K]$ such that $P = f(\mathcal{D}_{\mathrm{NO}})$ and $Q = f(\mathcal{D}_{\mathrm{YES}})$ satisfy $\mathrm{TV}(Q, P) \ge \frac{2}{3} - (\frac{1}{3} + \frac{2}{3}\varepsilon_N) = \frac{1}{3}(1 - 2\varepsilon_N)$.
Let $p_i(a) = \Pr_U[f_i(U)=a]$ and $q_{ijk}(a,b,c) = \Pr_{X,Y}[f_i(X)=a, f_j(Y)=b, f_k(-X-Y)=c]$. Then $P(y) = \prod_i p_i(y_i)$ and
$$\frac{Q(y)}{P(y)} - 1 = \frac{1}{\binom{N}{3}} \sum_{i < j < k} g_{ijk}(y_i, y_j, y_k), \qquad g_{ijk}(a,b,c) := \frac{q_{ijk}(a,b,c)}{p_i(a)p_j(b)p_k(c)} - 1.$$
Because $(X, Y)$, $(X, -X-Y)$, and $(Y, -X-Y)$ are pairwise independent and marginally uniform on $\mathbb{Z}_M$, all 1-coordinate conditional expectations of $g_{ijk}$ vanish identically: $\mathbb{E}_{Y_k \sim p_k}[g_{ijk}(a,b,Y_k)] = 0$ (and symmetrically for $i, j$). Hence every cross term $\{i,j,k\} \ne \{i',j',k'\}$ has covariance $0$ under $P$, yielding the exact identity
$$\chi^2(Q \| P) = \frac{1}{\binom{N}{3}^2} \sum_{i < j < k} \mathbb{E}_P[g_{ijk}^2].$$
For each triple, $q_{ijk}(a,b,c) \le \Pr[f_i(X)=a, f_j(Y)=b] = p_i(a)p_j(b)$, so
$$\mathbb{E}_P[g_{ijk}^2] + 1 = \sum_{a,b,c:\, p_k(c)>0} \frac{q_{ijk}(a,b,c)^2}{p_i(a)p_j(b)p_k(c)} \le \sum_{c:\, p_k(c)>0} \frac{\sum_{a,b} q_{ijk}(a,b,c)}{p_k(c)} = \sum_{c:\, p_k(c)>0} \frac{p_k(c)}{p_k(c)} \le K.$$
Thus $\chi^2(Q \| P) \le (K - 1)/\binom{N}{3}$. Applying $\mathrm{TV}(Q, P) \le \frac{1}{2}\sqrt{\chi^2(Q \| P)}$ completes the proof. $\square$

*Remarks*: (1) Tight up to $O(\log\log N)$: hashing $x \mapsto x \bmod P$ for a random prime $P = \Theta(N^3 \log N)$ avoids all false-positive triples on any fixed $N$-element input with high probability ($mp = 3\log_2 N + O(\log\log N)$). (2) Generalizes verbatim to Match-$k$ mod $N^{k+1}$: $mp \ge k\log_2 N - O(1)$. (3) Verified exactly in rational arithmetic in `verify_c9.py` §2.

---

## 3. Unrestricted New Theorem II: Multi-Layer Polynomial-Rank Communication and Precision-vs-Width Tradeoff

**Theorem II (Unconditional Multi-Layer Polynomial-Rank Lower Bound).** *Consider any randomized (public-coin, worst-input error $\le 1/3$) $D$-layer bidirectional network in `work/PosFree.lean` + `work/TraceWords.lean` (even with arbitrary per-position embeddings, local maps `act_i`, and per-position $Q, K, V$ matrices) solving 1-bit global existence Match3 mod $N^4$ (with reuse), using width $m$, $H$ heads, arbitrary real stored alphabet $S \subset \mathbb{R}$ of size $K = |S| \le 2^p$, and **any** permutation-invariant attention primitive $P$ (including both `outputGrid R` = `RealHead.head` and `fixed R` = `FullHead.head`). Put $R := \binom{m + K - 1}{K - 1}$. Then*
$$(2D - 1) H \Big[\lceil \log_2(R+1) \rceil + R m \lceil \log_2 K \rceil + \big(m(K-1) + R(K-1) + R m (K-1)^2\big)\lceil \log_2(N+1) \rceil\Big] = \Omega(N).$$
*In particular, for $K \ge 2$:*
$$D H m K^2 \binom{m + K - 1}{K - 1} \log_2(2N) = \Omega(N).$$

**Proof.** Embed 1-copy $\mathrm{NDISJ}_r$ with $r = \lfloor(N-1)/2\rfloor$ into Match3 mod $N^4$ ($N \ge 16$) via `direct-product.md` at $t = 1$: Alice owns $I_A$ ($r$ rows $A_z$, public target $q_0$, and optional padding row); Bob owns $I_B$ ($r$ rows $B_z$). Global Match3 existence equals $\mathrm{NDISJ}_r(X, Y)$.

Sample the network's public coins $\omega$, fixing $T_\omega$ and $S$ ($|S| = K$). We simulate all $D$ layers **with zero simulation error** inductively so that after layer $\ell$, Alice knows exact $X^{(\ell)}_i$ for all $i \in I_A$ and Bob knows exact $X^{(\ell)}_j$ for all $j \in I_B$. Base case $\ell = 0$ is local.

At layer $\ell \in \{1, \dots, D\}$, head $h \in [H]$, Alice holds $q_i = (\mathrm{project}(X^{(\ell-1)}_i, A.Q\,h\,a))_{a \in F} \in S^m$ ($i \in I_A$) and Bob holds $k_j \in S^m$, $v_{j, o} \in S$ ($j \in I_B, o \in F$). By `BlockOK.logits`, $\langle q_i, k_j \rangle \in S$ for all $(i, j) \in I_A \times I_B$ on the realized input.

For each $s \in S$, the Lagrange interpolant $P_s(z) = \prod_{s' \in S \setminus \{s\}} \frac{z - s'}{s - s'}$ has degree $K - 1$ and satisfies $P_s(\langle q_i, k_j \rangle) = \mathbf{1}[\langle q_i, k_j \rangle = s]$. Expanding $P_s(\sum_{a=1}^m q_{i,a} k_{j,a})$ by the multinomial theorem gives
$$\mathbf{1}[\langle q_i, k_j \rangle = s] = \sum_{|\alpha| \le K-1} \gamma_{s,\alpha}\, q_i^\alpha k_j^\alpha.$$
Let $\Phi : \mathbb{R}^m \to \mathbb{R}^R$ be the feature map $\Phi(q) = (q^\alpha)_{|\alpha| \le K-1}$, where $R = \binom{m + K - 1}{K - 1}$. For any $J \subseteq I_B$, the count $N_J(q_i; s) := \#\{j \in J : \langle q_i, k_j \rangle = s\}$ is an **exact linear functional** of $\Phi(q_i)$:
$$N_J(q_i; s) = \langle w_{J, s},\; \Phi(q_i) \rangle, \qquad w_{J, s} := \left(\gamma_{s, \alpha} \sum_{j \in J} k_j^\alpha\right)_{|\alpha| \le K-1} \in \mathbb{R}^R.$$
**Two-message exact transfer (Alice's side):**
1. Privately, Alice finds a basis $\{\Phi(q_{i_1}), \dots, \Phi(q_{i_{r'}})\}$ ($r' \le \min(|I_A|, R)$) of $\mathrm{span}\{\Phi(q_i) : i \in I_A\}$, together with exact coefficients $\Phi(q_i) = \sum_{t=1}^{r'} \lambda_{i, t} \Phi(q_{i_t})$. Alice sends $r'$ ($\lceil\log_2(R+1)\rceil$ bits) and $q_{i_1}, \dots, q_{i_{r'}} \in S^m$ ($r' m \lceil\log_2 K\rceil$ bits).
2. Fix $s_0, v_0 \in S$. Bob computes and sends the exact integer counts (each in $\{0, \dots, N\}$, $\lceil\log_2(N+1)\rceil$ bits):
   - $C_{I_B, o}(v) := \#\{j \in I_B : v_{j,o} = v\}$ for $o \in F, v \in S \setminus \{v_0\}$ ($m(K-1)$ integers);
   - $N_{I_B}(q_{i_t}; s)$ for $t \in [r'], s \in S \setminus \{s_0\}$ ($r'(K-1)$ integers);
   - $N_{I_B, o}(q_{i_t}; s, v) := \#\{j \in I_B : \langle q_{i_t}, k_j \rangle = s \land v_{j,o} = v\}$ for $t \in [r'], o \in F, s \ne s_0, v \ne v_0$ ($r'm(K-1)^2$ integers).
3. For every $i \in I_A$, Alice reconstructs $N_{I_B}(q_i; s) = \sum_t \lambda_{i,t} N_{I_B}(q_{i_t}; s)$ and $N_{I_B, o}(q_i; s, v) = \sum_t \lambda_{i,t} N_{I_B, o}(q_{i_t}; s, v)$ **exactly**, obtains the remaining $(s_0, \cdot)$ and $(\cdot, v_0)$ entries by subtraction from $|I_B|$ and $C_{I_B, o}(v)$, and adds her own local counts over $I_A$. Knowing the exact multiset $\{(L_{ij}, v_{j,o}) : j \in \mathrm{Fin}\,N\}$ determines `coord P A X i h o` for **any** permutation-invariant primitive $P$ (both `RealHead.head` and `FullHead.head`), hence `raw` and $X^{(\ell)}_i$ exactly.

Repeat symmetrically for Bob on layers $1, \dots, D-1$ (on layer $D$, Alice alone owns $q_0$). Since $K = 1$ gives $0$ bits (impossible), and public-coin $R_{1/3}(\mathrm{NDISJ}_r) = \Omega(r) = \Omega(N)$ (Razborov 1992; Bar-Yossef–Jayram–Kumar–Sivakumar 2004), the worst-case transcript bound is $\Omega(N)$. $\square$

### Corollaries of Theorem II (all completely unrestricted)
1. **Binary alphabet $p = 1$ ($K = 2$) hits the $\widetilde{\Omega}(\sqrt{N})$ barrier**: $R = m + 1$, so $D H m^2 \log(2N) = \Omega(N)$ and $W = m p H D \ge \Omega(\sqrt{N / \log N})$ across **all depths $D$**! (In contrast, Theorem I only gave $m \ge 3\log_2 N$.)
2. **Constant precision $p = O(1)$**: $D H m^{2^p} \log(2N) = \Omega(N) \implies W = \widetilde{\Omega}(N^{1/2^p})$ for all depths $D$.
3. **Unconditional width-vs-precision forcing**: From $\log_2(D H m K^2 \log(2N)) + (K-1)\log_2\frac{e(m+K-1)}{K-1} \ge \log_2 N - O(1)$, any network with $D H m = \operatorname{polylog}(N)$ must satisfy
   $$K = |S| = \Omega\!\left(\frac{\log N}{\log \log N}\right) \implies p \ge \log_2 \log_2 N - \log_2 \log_2 \log_2 N - O(1).$$
   Thus precision $p$ **cannot** be traded for polylogarithmic width/heads/depth.
4. **Exact layer-wise conditional mutual information bottleneck**: For any cut $(A, B)$ and any layer $\ell$, conditioned on $(X^{(\ell-1)}_B, \omega)$, the entire vector $X^{(\ell)}_B$ is determined by Bob's input and a transcript of $O(H m K^2 \binom{m+K-1}{K-1}\log(2N))$ bits, bounding $I(X^{(\ell-1)}_A; X^{(\ell)}_B \mid X^{(\ell-1)}_B, \omega)$ by the same quantity.
5. **Hybrid interactive-prefix extension**: Plugging Theorem II's exact $(D-1)$-layer interactive simulation into `direct-product.md`'s interactive-prefix bound allows the **final layer $D$** to have arbitrarily high precision $p_D$ while preserving $(D-1)H m K^2 \binom{m+K-1}{K-1}\log(2N) + C_D = \Omega(N)$.

Verified end-to-end (including irrational real $S = \{0, 1, \pi/4, -\pi/4\}$ and 2-layer `FullHead` + nonlinear `act`) in `verify_c9.py` §3.

---

## 4. Other Investigated Paths, Partial Theorem III, and Adversarial Counterexamples

### 4.1 Unbounded Cancellation through Priority (Late Queries)
- **Zero-error Theorem III (Iterated-Deletion Peeling)**: In `late-queries.md`'s equality batch, replace $C$-bounded / nonnegative sums by **unbounded priority winner-takes-all**: each worker $w$ outputs $(p_w(z_w, q), \sigma_w(z_w, q)) \in \mathbb{R} \times \{-1, 0, +1\}$, and $q$ outputs the highest-priority non-abstaining vote (infinite $C$, arbitrary cell-dependent overrides). For **zero-error** solvers ($E = 0$ on a constant-success event), fix the most frequent $s$-bit message $m_0$ (mass $\ge \frac{1}{3}2^{-s}$ on $\{-1,1\}^{2n}$) and iteratively delete any pair $(w, v)$ whose remaining firing set has size $< |\mathcal{G}_0|/(2N2^b)$. At least $\frac{1}{2}|\mathcal{G}_0|$ inputs survive in $\mathcal{G}$. Each cell $(i,j) \in [n]^2$ has a top surviving pair $(w_1(i,j), v_1(i,j))$; by pigeonhole, some $(w^*, v^*)$ tops $m^* \ge n^2/(N 2^b)$ cells $E^*$, forcing $x_i y_j = \sigma_1(i,j)$ on all of $E^*$ throughout $\mathcal{G} \cap \mathcal{Z}_{w^*, v^*}$. Any bipartite graph on $n+n$ vertices with $m^*$ edges has $\mathbb{F}_2$-incidence rank $\ge 2\sqrt{m^*} - 1$ (since $(\sum x_r + 1)^2 \ge \sum(x_r+1)^2 \ge 4m^*$ for $x_r = a_r+b_r-1 \ge 1$; verified exhaustively for $n=2,3$ in `verify_c9.py` §4c). Hence $2\sqrt{m^*} - 1 \le s + b + \log_2(6N)$, giving
  $$2^{b/2}(s + b + \log N) = \Omega(\sqrt{N}) \implies b \ge \log_2 N - 2\log_2\log_2 N - O(1) \quad (s = O(\log N)).$$
- **Rejected extension to bounded-error random batch**: On a random batch of size $N/2$, a message may err on $E = \Theta((s+1)n)$ cells out of $n^2$ and still be missed with probability $\Omega(2^{-s})$. Since $E = \Theta((s+1)n) \ge n/2^b = \Theta(m^*)$, errors can concentrate on all $m^*$ top cells of $(w^*, v^*)$, blocking the single-worker peeling step.
- **Sign-rank of $\mathrm{INDEX}_n \otimes \mathrm{INDEX}_n$ (unbounded linear cancellation)**: For unbounded linear sums $\sum_w f_w(z_w, i, j) > 0$, the sign matrix $M_{(i,j),(x,y)} = x_i y_j$ has $M M^\top = 2^{2n} I_{n^2}$ (Forster bound $\operatorname{rk}_\pm \ge n$), and the dual condition (no nonzero $C \in U^\perp$ is sign-balanced, hence none is supported on a spanning tree of $K_{n,n}$) gives $\operatorname{rk}_\pm \ge 2n - 1$ (tight at $n=2$: $d=3$). Even if $\operatorname{rk}_\pm = \Omega(n^2)$, dimension $N \cdot 2^b \ge \Omega(n^2)$ only yields $b = \Omega(\log N)$, not $\Omega(\sqrt{N})$.

### 4.2 Adversarial Counterexample: $m = 1, H = 1, D = 2, p = \log_2 N + O(1)$ on Tagged $t$-NDISJ
Using the exponential ladder $A_1(z) \mapsto -B^{-(z+2)}$, $B_1(z) \mapsto +B^{z+2}$ ($B = 100$), zeros for padding, a **single $m = 1, H = 1$ exact-softmax head** detects $B_1(z)$ for all $z$ simultaneously (11x signal-to-noise gap) using only $\le 4P + 1 = O(N)$ distinct real logits ($p = \log_2 N + O(1)$ in `TraceWords.lean`), and a second $m = 1, H = 1$ layer resolves all public targets $Q(i)$ (`verify_c9.py` §4a). This shows why:
- Ruling out $m = 1$ at $p = \log_2 N + O(1)$ is **impossible** on tagged $t$-NDISJ with an arbitrary real alphabet $S$ (a uniform-grid assumption is required to cap dynamic range at $2^p$);
- Any unrestricted lower bound breaking $W = \omega(\log N)$ at $p = O(\log N)$ must use an untagged / multi-target instance rather than tagged $t$-NDISJ.

### 4.3 $s \times s$ Boolean Matrix Multiplication Barrier
Setting $s = \lfloor\sqrt{N/3}\rfloor$, $A_{a,b} = (1/7)K + a + sb$, $B_{b,c} = (3/10)K + s^2 c - sb$, $T_{a,c} = -4K - a - s^2 c$ embeds $s \times s$ BMM into exact $N$-row Match3 mod $N^4$ (`verify_c9.py` §4b). Every data row participates in $s = \Theta(\sqrt{N})$ targets and every target is an OR over $s$ pairs, defeating both 1-layer and naive 2-layer lookup; however, Strassen's recursive tensor decomposition executes in $O(\log N)$ layers with width $\widetilde{O}(s^{\omega-2}) = \widetilde{O}(N^{(\omega-2)/2})$, explaining why polynomial lower bounds $> N^{(\omega-2)/2}$ on BMM-embedded Match3 instances at $O(\log N)$ depth hit the matrix-multiplication exponent barrier.
