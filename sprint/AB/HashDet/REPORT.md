# Deterministic $N^{1+o(1)}$-Bit Hash Match3: Rigorous Limits and Positive Progress

**Verdict.** Within the position-free fixed-grid model ([PosFree.lean](../../../work/PosFree.lean), [FullHead.lean](../../../work/FullHead.lean)) with polynomial total stored alphabet ([TraceWords.lean](../../../work/TraceWords.lean)), we **do not** obtain a deterministic $N^{1+o(1)}$-bit construction with simultaneous width, head count, and depth $N^{o(1)}$ for arbitrary support sizes $d \le N$. Instead, we prove **four sharp obstructions** explaining why both non-adaptive hashing and the $N$-role parallel seed-search strategy hit fundamental barriers, alongside **two positive deterministic constructions** that strictly improve [hashes.md](../../DeepUpper/hashes.md) and completely solve every sub-component except the final $d^3$-vs-$d^2$ verification bottleneck:

| Result | Summary | Status |
|---|---|---|
| **Theorem 1** | Any fixed (non-adaptive) `hashes.md`-type family on $M = N^4$ needs $p \cdot s = \Omega(N^2)$ (for arbitrary maps $h_\nu, h'_\nu : [M] \to \mathbb{Z}_p$). Thus `hashes.md`'s deterministic $N^{2+o(1)}$ bit bound is tight up to $N^{o(1)}$. | Proved + Tested |
| **Theorem 2** | **Oracle-adaptive pool dichotomy:** Any global pool of $P_0$ tests supporting even per-receiver oracle-adaptive subset selection satisfies either $P_0 \ge (N-3)/(\eta R + 1)$ or $p > N^3/4$. Rules out all $N^{o(1)}$ global pools and forces $K = N^{1-o(1)}$ candidate seeds and $m = N^{1-o(1)}$ non-adaptive seed conjunctions. | Proved + Tested |
| **Theorem 3** | **Failure of all per-trial / support-only collision statistics:** For any linear seed $\omega = (\alpha_1, \dots, \alpha_R)$ with $p = N^{1+o(1)}, R = N^{o(1)}$, there exist Match3-free supports $U_{\text{false}}$ where every $h_\nu$ is 100% injective (bucket size $\le 1$) and Sidon with exact triple count $= 1$ per trial (combinatorially indistinguishable per trial from a true-triple support $U_{\text{true}}$), yet a false pair $(t, y)$ suffers $R$ false collisions. | Proved + Tested |
| **Theorem 4** | **Failure of global $L_1$ and per-sender marginal minimization:** Even with a seed-independent true-triple baseline (universal 3-coloring), minimizing total colliding triples or max per-sender marginal over $r \in [d]$ fails: a bad seed with $R$ false hits on one pair $(t^*, y^*)$ can have strictly smaller $L_1$ total and smaller max marginal than every good seed. | Proved + Tested |
| **Theorem 5** | **Deterministic $N^{1+o(1)}$-bit network via universal 3-coloring + one-sided error:** Expanding the scale ladder to $O(\log N)$ scales yields zero false negatives for every seed. Conjoining $m = O(N / (\ln N)^{1-3\varepsilon})$ fixed seeds gives a deterministic network (reuse and strict Match3, arbitrary multiplicities) with $\log_2 S = N^{1+o(1)}$, width $O(\log N)$, $H \cdot D = O(N / (\ln N)^{1-3\varepsilon})$, and polynomial `TraceWords.Fits` alphabet — matching Theorem 2 up to $N^{o(1)}$. For bounded support size $d \le N^{o(1)}$, all resources (width, heads, depth) are $N^{o(1)}$. | Proved + Tested |
| **Theorem 6** | **Deterministic $d$-role infrastructure & non-circular Bit-Split Certificate:** (a) 2-layer `FullHead.head` binary-trie rank extraction computes $(c_x, r_x, d)$ with $\log_2 S = O(N\log N)$ and polynomial stored alphabet; (b) $N$ fixed seeds suffice so $(1-o(1))d$ of $\omega_0, \dots, \omega_{d-1}$ are good on every support of size $d$; (c) a non-circular deterministic **Bit-Split Certificate** certifies seed soundness without knowing true triples (implementable for 1 fixed seed on distinct inputs in 1 layer via a circle-arc phase sweep); (d) receiver $r$ can check per-trial bucket collisions of $\omega_r$ in 1 layer via $\exp(-(\ln G)\alpha_r \cdot (-1)^{b_k(y)}v(y))$, isolating the exact 3-way barrier. | Proved + Tested |

All proofs are verified numerically and symbolically (including exact `FullHead.head` three-floor integer arithmetic) in [verify_hashdet.py](verify_hashdet.py) with logged output in [verify_hashdet.txt](verify_hashdet.txt).

---

## 1. Non-Adaptive Tightness (Theorem 1)

Recall the hash-test model of [hashes.md](../../DeepUpper/hashes.md) Section 1: a family $\mathcal{F} = \{(T_\nu, Y_\nu, Z_\nu, h_\nu, h'_\nu)\}_{\nu=1}^s$ consists of $s$ partitions $(T_\nu, Y_\nu, Z_\nu)$ of $[M]$ and arbitrary maps $h_\nu, h'_\nu : [M] \to \mathbb{Z}_p$. Define $K_\nu(t, y, z) = 1$ iff $t \in T_\nu$, exactly one of $\{y, z\}$ lies in $Y_\nu$ and the other in $Z_\nu$, and $h'_\nu(t) + h_\nu(y) + h_\nu(z) \equiv 0 \pmod p$; put $K = \sum_{\nu=1}^s K_\nu$.

**Theorem 1.** Let $N \ge 4$, $M = N^4$, and suppose $\mathcal{F}$ satisfies, for some $R > 0$, $c_1 > 0$, $\eta > 0$ with $c_1 R \ge 1$:
1. *(Completeness)* For every ordered triple of distinct $(t, y, z) \in [M]^3$ with $t + y + z \equiv 0 \pmod M$, $K(t, y, z) \ge c_1 R$.
2. *(Soundness)* For every support $U \subseteq [M]$ with $|U| \le N$ and every $t, y \in U$,
   $$\sum_{z \in U:\ t+y+z \not\equiv 0 \bmod M} K(t, y, z) \le \eta R.$$
Then
$$p \cdot s \ge \min\!\left(N^2,\; \frac{N^3}{16},\; \frac{c_1 N^3}{16 \eta},\; \frac{c_1^2 (N - 2)^2}{16 \eta^2}\right) = \Omega(N^2).$$

*Proof.* Split each test $\nu \in [s]$ into two directed tests $e \in \mathcal{D}$ ($|\mathcal{D}| = 2s$) with disjoint parts $(T_e, A_e, B_e)$ where $(A_e, B_e) \in \{(Y_\nu, Z_\nu), (Z_\nu, Y_\nu)\}$. Because $Y_\nu \cap Z_\nu = \emptyset$, $K = \sum_{e \in \mathcal{D}} K_e$.

For each $t \in [M]$, the choice of $y \in [M]$ uniquely determines $z \equiv -t-y \pmod M$; at most four values of $y$ violate pairwise distinctness ($y = t$, $y \equiv -2t$, or $2y \equiv -t$). Since $M \ge 256$, there are at least $M(M - 4) \ge \frac{1}{2} M^2$ ordered distinct true triples. By completeness,
$$\sum_{e \in \mathcal{D}} m_e \ge \frac{1}{2} c_1 R M^2,$$
where $m_e$ is the number of ordered distinct true triples hit by $e$. Since $m_e \le M^2$ for every $e$, we have $2s \ge \frac{1}{2} c_1 R$, i.e. $s \ge \frac{1}{4} c_1 R$.

For each $e \in \mathcal{D}$ and $r \in \mathbb{Z}_p$, set $a_r = |\{t \in T_e : h'_e(t) = r\}|$, $b_r = |\{y \in A_e : h_e(y) = r\}|$, and $c_r = |\{z \in B_e : h_e(z) = r\}|$. Let $N_e = \sum_{r_1, r_2 \in \mathbb{Z}_p} a_{r_1} b_{r_2} c_{-r_1-r_2}$ be the total number of colliding triples in $T_e \times A_e \times B_e$ (all automatically pairwise distinct by disjointness), and let $E_e(r_1, r_2)$ count the true ones with $(h'_e(t), h_e(y)) = (r_1, r_2)$. Any two coordinates of a true triple determine the third, so $E_e(r_1, r_2) \le \min(a_{r_1} b_{r_2}, a_{r_1} c_{-r_1-r_2}, b_{r_2} c_{-r_1-r_2}) \le (a_{r_1} b_{r_2} c_{-r_1-r_2})^{2/3}$. By Hölder's inequality with exponents $(3/2, 3)$ over the $p^2$ pairs $(r_1, r_2) \in \mathbb{Z}_p^2$:
$$m_e = \sum_{r_1, r_2} E_e(r_1, r_2) \le \left(\sum_{r_1, r_2} a_{r_1} b_{r_2} c_{-r_1-r_2}\right)^{2/3} (p^2)^{1/3} = N_e^{2/3} p^{2/3},$$
so $N_e \ge m_e^{3/2} / p$. Summing over $e \in \mathcal{D}$ via Jensen's inequality on $x \mapsto x^{3/2}$:
$$\sum_{e \in \mathcal{D}} N_e \ge \frac{1}{p (2s)^{1/2}} \left(\sum_{e \in \mathcal{D}} m_e\right)^{3/2} \ge \frac{c_1^{3/2} R^{3/2} M^3}{4 p s^{1/2}}.$$

*Case 0:* $2 s M^2 \ge \frac{1}{2} \cdot \frac{c_1^{3/2} R^{3/2} M^3}{4 p s^{1/2}}$, i.e., $p s^{3/2} \ge \frac{c_1^{3/2} R^{3/2} M}{16}$. If $s \ge N^2$ then $p s \ge N^2$; if $s < N^2$ then $s^{1/2} < N$ and (since $c_1 R \ge 1$) $p s \ge \frac{M}{16 N} = \frac{N^3}{16}$.

Otherwise, since $\sum_e m_e \le 2 s M^2$, the total number of false collisions satisfies
$$N_{\text{false}} := \sum_{e \in \mathcal{D}} (N_e - m_e) \ge \frac{c_1^{3/2} R^{3/2} M^3}{8 p s^{1/2}}.$$
For each $e, t, y$, let $C_{e, \text{false}}(t, y) := \{z \in B_e : K_e(t, y, z) = 1,\, t+y+z \not\equiv 0 \pmod M\}$ (disjoint from $\{t, y\}$), and let $L := \max_{e, t, y} |C_{e, \text{false}}(t, y)|$.

*Case 1 ($L \ge N - 2$):* Taking $U$ to be $\{t^*, y^*\}$ plus $N - 2$ elements of the maximizing set $C_{e, \text{false}}(t^*, y^*)$ gives $|U| = N$ and $\eta R \ge N - 2$, so $R \ge (N - 2) / \eta$. Independently, averaging $N_{\text{false}}$ over $(t, y) \in [M]^2$ gives a pair $(t', y')$ with $\sum_{z \in [M] \text{ false}} K(t', y', z) \ge N_{\text{false}} / M^2$. Forming $U'$ from $\{t', y'\}$ plus the $N - 2$ false elements $z \notin \{t', y', -t'-y' \bmod M\}$ with largest $K(t', y', z)$ captures at least a $(N-2)/M$ fraction:
$$\eta R \ge \frac{N - 2}{M} \cdot \frac{N_{\text{false}}}{M^2} \ge \frac{(N - 2) c_1^{3/2} R^{3/2}}{8 p s^{1/2}} \implies p s^{1/2} \ge \frac{c_1^{3/2} (N - 2) R^{1/2}}{8 \eta}.$$
Multiplying by $s^{1/2} \ge \frac{1}{2} c_1^{1/2} R^{1/2}$ and substituting $R \ge (N - 2) / \eta$ yields $p s \ge \frac{c_1^2 (N - 2)^2}{16 \eta^2}$.

*Case 2 ($L < N - 2$):* Taking $U = \{t^*, y^*\} \cup C_{e, \text{false}}(t^*, y^*)$ gives $|U| \le N$, so $\eta R \ge L$. Since $N_{\text{false}} \le 2 s M^2 L$, we obtain
$$\eta R \ge L \ge \frac{N_{\text{false}}}{2 s M^2} \ge \frac{c_1^{3/2} R^{3/2} M}{16 p s^{3/2}} \implies p s^{3/2} \ge \frac{c_1^{3/2} R^{1/2} M}{16 \eta}.$$
If $s \ge N^2$ then $p s \ge N^2$; otherwise $s^{1/2} < N$ and (using $c_1^{1/2} R^{1/2} \ge 1$) $p s \ge \frac{c_1 M}{16 \eta N} = \frac{c_1 N^3}{16 \eta}$. $\blacksquare$

---

## 2. Oracle-Adaptive Global Pool Dichotomy (Theorem 2)

A natural attempt to beat Theorem 1 is to bake a global pool $\mathcal{P}$ of $P_0 = N^{o(1)}$ hash tests into the sender keys $k_y$ (keeping $\log_2 S = N^{1+o(1)}$) and let each receiver adaptively select a good subset $S_{U, t} \subseteq [P_0]$. Theorem 2 rules this out even for an omniscient oracle, and simultaneously lower-bounds the required number of candidate seeds $K$ and non-adaptive seed conjunctions $m$.

**Theorem 2.** Let $N \ge 4$, $M = N^4$, and let $\mathcal{P} = \{(T_\nu, Y_\nu, Z_\nu, h_\nu, h'_\nu)\}_{\nu=1}^{P_0}$ be any pool of $P_0$ tests with arbitrary maps $h_\nu, h'_\nu : [M] \to \mathbb{Z}_p$. Suppose that for every support $U \subseteq [M]$ of size $|U| \le N$ and every $t \in U$, there exists an adaptive subset $S_{U, t} \subseteq [P_0]$ satisfying, for parameters $c_1 R \ge 1$ and $\eta > 0$:
1. $\sum_{\nu \in S_{U, t}} K_\nu(t, y, z) \ge c_1 R$ for every distinct true triple $(t, y, z) \in U^3$;
2. $\sum_{z \in U:\ t+y+z \not\equiv 0 \bmod M} \sum_{\nu \in S_{U, t}} K_\nu(t, y, z) \le \eta R$ for every $y \in U$.

Then **either**
$$P_0 \ge \frac{N - 3}{\eta R + 1} \qquad\text{or}\qquad p \ge \frac{c_1 R M}{4(N - 3)} > \frac{N^3}{4}.$$

*Proof.* Set $\tau := \lfloor (N - 3) / P_0 \rfloor$. If $\tau \le \eta R$, then $(N - 3) / P_0 < \eta R + 1$, giving the first alternative. Assume now that $\tau > \eta R$ (in particular $\tau \ge 1$ and $P_0 \tau \le N - 3$).

For any ordered distinct true triple $(t^*, y^*, z^*) \in [M]^3$, call $\nu \in [P_0]$ *heavy* at $(t^*, y^*)$ if $|C_{\nu, \text{false}}(t^*, y^*)| \ge \tau$, and *light* otherwise. Form the killer support $U(t^*, y^*, z^*)$ from $\{t^*, y^*, z^*\}$ plus $\tau$ elements from $C_{\nu, \text{false}}(t^*, y^*)$ for every heavy $\nu \in [P_0]$. Then $|U(t^*, y^*, z^*)| \le 3 + P_0 \tau \le N$. Every heavy $\nu$ contributes at least $\tau > \eta R$ false collisions to $(t^*, y^*)$ on $U(t^*, y^*, z^*)$, so by nonnegativity of $K_\mu$, no heavy $\nu$ can lie in $S_{U(t^*, y^*, z^*), t^*}$. Consequently, at least $c_1 R$ tests $\nu \in [P_0]$ hit $(t^*, y^*, z^*)$ and are light at $(t^*, y^*)$.

Split $\mathcal{P}$ into $2 P_0$ directed tests $e \in \mathcal{D}$ with disjoint parts $(T_e, A_e, B_e)$. For a fixed $e \in \mathcal{D}$ and any true triple $(t, y, z) \in T_e \times A_e \times B_e$ hitting $e$, disjointness of $Y_\nu, Z_\nu$ ensures the opposite direction has no false hits for $(t, y)$, while every $z' \in B_e \setminus \{z\}$ with $h_e(z') = h_e(z)$ is a false collision. Hence
$$|C_{\nu, \text{false}}(t, y)| = |C_{e, \text{false}}(t, y)| = c_{e, h_e(z)} - 1, \qquad c_{e, r} := |\{z' \in B_e : h_e(z') = r\}|.$$
Thus $e$ is light at $(t, y)$ iff $c_{e, h_e(z)} \le \tau$. The set $B_e^{\text{light}} := \{z \in B_e : c_{e, h_e(z)} \le \tau\}$ therefore has size at most $\sum_{r : c_{e, r} \le \tau} c_{e, r} \le p \tau$. Since each $(t, z) \in [M] \times B_e^{\text{light}}$ determines at most one true $y \equiv -t - z \pmod M$, the number $m_e^{\text{light}}$ of ordered distinct true triples covered by light pairs of $e$ satisfies $m_e^{\text{light}} \le M p \tau$. Summing over all $2 P_0$ directed tests:
$$\frac{1}{2} c_1 R M^2 \le \sum_{e \in \mathcal{D}} m_e^{\text{light}} \le 2 P_0 M p \tau \le 2 M p (N - 3),$$
which gives $p \ge \frac{c_1 R M}{4 (N - 3)} > \frac{N^3}{4}$. $\blacksquare$

**Corollaries at $p = N^{1+o(1)}$, $F, R = N^{o(1)}$:**
1. *No small global pool:* $P_0 = N^{o(1)}$ is impossible.
2. *Candidate seed count:* Any adaptive search over $K$ seeds of $F R$ tests each must use $K \ge \frac{N - 3}{F R (\eta R + 1)} = N^{1 - o(1)}$ seeds.
3. *Non-adaptive conjunction tightness:* Taking the AND of $m$ fixed one-sided-error seeds requires $m = N^{1 - o(1)}$ seeds.

---

## 3. Failure of Support-Only, Per-Trial, and $L_1$/Marginal Criteria (Theorems 3 & 4)

To test $K = N$ candidate seeds $\omega_0, \dots, \omega_{N-1}$ in parallel using the $d$ physical sender roles without circular target testing, one would hope to test each $\omega_r$ via a support-only collision statistic (e.g., no-oversize buckets $\max_\rho B_{\alpha_{r,\nu}}(\rho) \le D$), a per-trial additive statistic, or a global $L_1$ / per-sender marginal collision count. Theorems 3 and 4 prove all of these fail.

**Theorem 3 (Per-trial / support-only indistinguishability).** Let $\omega = \{\alpha_\nu\}_{\nu=1}^R \subset \mathbb{F}_p^{d_{\text{dig}}}$ be any fixed seed of pairwise linearly independent vectors with a carry target $\theta \in \Theta$, $h_\nu(x) = \alpha_\nu \cdot v(x) \bmod p$, and $M = N^4$, $p = N^{1+o(1)}$, $R = N^{o(1)}$ (sufficiently large $N$). Then there exist supports $U_{\text{false}}, U_{\text{true}} \subset [M]$ of size $d = R + 2$ (and Match3-free padded supports $U_{\text{false}}'$ of every size $d \in [R + 2, N]$ when $p \gg N R$) such that:
1. For every trial $\nu \in [R]$, $h_\nu$ is **100% injective** on both $U_{\text{false}}$ and $U_{\text{true}}$ (every bucket has size $\le 1$, zero pairwise collisions, minimum possible $L_k$ bucket norms for all $k$).
2. For $d = R + 2$, every image $h_\nu(U_{\text{false}})$ and $h_\nu(U_{\text{true}})$ in $\mathbb{F}_p$ is a **Sidon set** (minimum additive energy $E_+ = 2d^2 - d$) containing **exactly one** colliding triple with sum $\alpha_\nu \cdot \theta \pmod p$ (always involving the same pair $(t, y)$).
3. $U_{\text{true}}$ has a true Match3 triple $(t, y, z^*)$, whereas $U_{\text{false}}$ is **Match3-free** yet $(t, y)$ suffers **$R$ false collisions** (one distinct $z_\nu$ on each trial $\nu$).

*Proof sketch.* Fix $t, y \in [M]$ with $h_\nu(t) \ne h_\nu(y)$ for all $\nu$ and let $\rho_\nu := (\alpha_\nu \cdot \theta - h_\nu(t) - h_\nu(y)) \bmod p$. For each $\nu = 1, \dots, R$, the fiber $\{z \in [M] : h_\nu(z) = \rho_\nu\}$ has size $\Theta(M / p) = \Theta(N^{3 - o(1)})$. Because the $\alpha_\nu$ are pairwise linearly independent, each forbidden residue under any other $\mu \ne \nu$ removes at most $O(M / p^2)$ candidates from the fiber. Avoiding Match3 triples removes at most $d^2$ candidates, avoiding Sidon violations (including reserving $\rho_\mu$ for future $\mu > \nu$) forbids at most $O(d^3)$ residues per trial $\mu$, and avoiding unwanted triple sums forbids at most $O(d^2)$ residues per trial $\mu$. Since $R d^3 / p = N^{-1+o(1)} \ll 1$, greedy selection succeeds for all $z_1, \dots, z_R$ (and for padding up to any $d \le N$ preserving injectivity whenever $N R / p \ll 1$). The analogous greedy choice around one true triple $(t_{\text{tr}}, y_{\text{tr}}, z^*)$ gives $U_{\text{true}}$ with identical per-trial collision structure. $\blacksquare$

**Theorem 4 (Failure of global $L_1$ and per-sender marginal minimization).** Even with a fixed universal 3-coloring family (making the true-triple contribution $T_{\text{true}}(U)$ identical across all candidate seeds $\omega_r$), neither $\arg\min_r \text{Total}(\omega_r, U)$ nor $\arg\min_r \max_{y \in U} \text{Marg}(\omega_r, U, y)$ selects a sound seed.

*Proof.* On any Match3-free support $U$ of size $N$ with $p = N^{1+o(1)}$ and $R = N^{o(1)}$, a good random seed $\omega_{\text{good}}$ has expected total false collisions $\Theta(N^3 F R / p) = \Theta(N^{2 - o(1)} R)$ and expected per-sender marginal $\Theta(N^2 F R / p) = \Theta(N^{1 - o(1)} R)$, both $\gg R$. Fix a single false triple $(t^*, y^*, z^*) \in U^3$ with $\Delta = v(t^*) + v(y^*) + v(z^*) - \theta \ne 0$, and draw $\omega_{\text{bad}}$ by selecting the $R$ vectors $\alpha_\nu \in \Delta^\perp \subset \mathbb{F}_p^{d_{\text{dig}}}$ minimizing per-trial total/marginal collisions from a small sample in $\Delta^\perp$. Because $\Delta^\perp$ has codimension 1, the order statistics over $\Delta^\perp$ dip below the mean of unrestricted random seeds by $\Omega(\sqrt{N^3 F R / p}) \gg 6 R$ in total count and $\Omega(\sqrt{N^2 F R / p}) \gg 2 R$ in max marginal, while forcing $\Phi_{\omega_{\text{bad}}}(t^*, y^*) \ge R$. Thus both $L_1$ and max-marginal minimization strictly prefer $\omega_{\text{bad}}$ over $\omega_{\text{good}}$. $\blacksquare$

---

## 4. Positive Construction 1: Deterministic $N^{1+o(1)}$-Bit One-Sided-Error Trade-Off (Theorem 5)

We eliminate the random 3-colorings per seed and upgrade `hashes.md` to exact **one-sided error** across all seeds, yielding a deterministic $\log_2 S = N^{1+o(1)}$ network whose depth-head product matches Theorem 2 up to $N^{o(1)}$.

**Theorem 5.** For every $N \ge 3$, $M = N^4$, arbitrary multiplicities, either reuse or strict Match3, and any fixed $\varepsilon \in (0, 1/4)$, there is a deterministic position-free fixed-grid network ([FullHead.lean](../../../work/FullHead.lean)) satisfying [TraceWords.Fits](../../../work/TraceWords.lean) with a common polynomial stored alphabet $|S_{\text{alph}}| = \mathrm{poly}(N)$ and:
- precision $\log_2 S = N^{1 + o(1)}$,
- width $O(\log N)$ (or $O(H \log N)$ when running $H$ seeds in parallel per layer),
- head-depth product $H \cdot D = O\!\left(N / (\ln N)^{1 - 3\varepsilon}\right)$ (for instance $H = O(1)$, $D = O(N / (\ln N)^{1 - 3\varepsilon})$).

*Corollary (bounded support size).* On all inputs with at most $d_{\max}$ distinct labels (arbitrary multiplicities summing to $N$), the same construction uses $H \cdot D = O(d_{\max} / (\ln N)^{1 - 3\varepsilon})$. In particular, for $d_{\max} = N^{o(1)}$, **all** resources — precision $\log_2 S = N^{1+o(1)}$, width, heads, depth $N^{o(1)}$, and polynomial stored alphabet — are achieved simultaneously.

*Proof.*
1. **Universal 3-coloring family.** Draw $C_0 = \lceil 500 \ln M \rceil = O(\log N)$ independent uniform 3-partitions $(T_c, Y_c, Z_c)$ of $[M]$. Each ordered distinct triple $(t, y, z)$ hits a given partition with probability $2/27$; by the multiplicative Chernoff bound, the probability of fewer than $C_0 / 54$ hits is at most $\exp(-C_0 / 100) < M^{-5}$. Union bounding over $\le M^3$ triples fixes a single deterministic coloring family $\{ (T_c, Y_c, Z_c) \}_{c=1}^{C_0}$ valid for every triple simultaneously.
2. **Exact one-sided error via an $O(\log N)$ scale ladder.** Pair each trial vector $\alpha_{\theta, r}$ ($1 \le r \le R_1$) with all $C_0$ colorings (so $R = C_0 R_1$ and total test count per seed is $F R = N^{o(1)}$). For *any* seed $\omega$ (good or bad!) and *any* receiver $t \in U$ having a true distinct-symbol witness $(t, y^*, z^*) \in U^3$:
   - $K_\omega(t, y^*, z^*) \ge C_0 R_1 / 54 = R / 54$ deterministically, and $K_\omega(t, t, z) = 0$, so $d_t = 0$ and $\max_y d_y \ge B R / 108$, giving $A_t \ge N B R / 108$.
   - Universally, $K_\omega(t, y, z) \le F R$ and $c_z w(y, z) \le 2 B$, so $d_y \le 2 N B F R$ and $A_t \le 4 N^2 B F R$.

   Replace the 22 scales of `hashes.md` Section 4 by $L_{\text{sc}} + 1$ scales
   $$\lambda_i = \frac{3^i}{2^i \cdot 16 N^2 B F R} \qquad (0 \le i \le L_{\text{sc}}),$$
   choosing the least $L_{\text{sc}}$ with $\lambda_{L_{\text{sc}}} \ge \frac{200}{N^2 B R}$. Then $L_{\text{sc}} = \lceil \log_{3/2}(3200 F N) \rceil = O(\log N)$ and $2^{L_{\text{sc}}} = (N F)^{O(1)} = N^{O(1)}$. Choosing $G$ divisible by $2^{L_{\text{sc}}} \cdot 16 N^2 B F R$ keeps $\log_2 G = O(\log N)$ and $\log_2 S = O(p D_0 \log N) = N^{1 + o(1)}$.
   - On every positive receiver $t$ under *any* seed $\omega$: $\lambda_0 A_t \le 1/4$ and $\lambda_{L_{\text{sc}}} A_t > 1.85/N > 1.01/N$, so the first $i$ with $\lambda_i A_t \ge 1.01/N$ satisfies $1.005/N + \lambda_i A_t < 1$ (since $\lambda_i A_t \le \max(1/4, 1.515/N)$). For the sign $\sigma \in \{-1, +1\}$ making an extremizer negative, $Y < C$ unconditionally (**zero false negatives**).
   - On every negative receiver $t$ under a *good* seed $\omega$: $A_t \le 4 \eta N B R$, so $\lambda_{L_{\text{sc}}} A_t \le 1200 \eta / N < 1/(80N)$ (for $\eta = 10^{-5}$), keeping all residuals in $(0, 1)$ and $Y = C$ for all $i, \sigma$ (**zero false positives**).
3. **Failure probability optimization and conjunction.** Choose $\ln b = \lceil (\ln N)^\varepsilon \rceil$ (so $d_{\text{dig}} = O((\ln N)^{1-\varepsilon})$ and $F = 3^{d_{\text{dig}}} = N^{o(1)}$), $a = \lceil (\ln N)^{1 - 2\varepsilon} \rceil$ (so $D = b^a = 2^{O((\ln N)^{1-\varepsilon})} = N^{o(1)}$), $P = \lceil 100 \eta^{-1} N F \cdot 2^{\lceil (\ln N)^{1-\varepsilon} \rceil} \rceil$ (so $p \in [P, 2P]$ is $N^{1+o(1)}$), and $R_1 = \lceil C \eta^{-1} D (\ln N)^{2 - 3\varepsilon} \rceil = N^{o(1)}$. By `hashes.md` lines 64–75, each seed fails on a fixed support $U$ of size $\le N$ with probability
   $$\delta \le N^2 F R_1 \cdot (N/p)^a + N^2 \exp(-0.98 \eta R_1 / D) \le \exp\big(-\Omega((\ln N)^{2 - 3\varepsilon})\big).$$
   For $m = \lceil (N \ln(2M) + 2) / \ln(1/\delta) \rceil = O(N / (\ln N)^{1 - 3\varepsilon})$ independent seeds, the union bound over all $\sum_{d=1}^N \binom{M}{d} \le 2 M^N$ supports is $< 1$. Fix this deterministic list $\omega_1, \dots, \omega_m$.
4. **Network and `TraceWords.Fits` alphabet.** Layer 1 computes $(t, c_t, \beta_t)$ (the repeated-symbol flag of `hashes.md` Section 5). Subsequent layers evaluate $\omega_1, \dots, \omega_m$ ($H$ seeds per layer over $D = \lceil m / H \rceil$ layers, each seed using $O(\log N)$ scale coordinates in one rank-1 score head or spread across $O(\log N)$ layers for width $O(1)$), updating a single running AND bit $\gamma_t \in \{0, 1\}$ per row ($\gamma_t^{(0)} = 1$, $\gamma_t^{(\ell)} = \gamma_t^{(\ell-1)} \wedge \text{hit}(\omega_\ell, t)$) and copying $(t, c_t, \beta_t, \gamma_t)$ via the equality-copy head. The final output is $\beta_t \vee \gamma_t$. Each row state $(t, c_t, \beta_t, \gamma_t)$ takes at most $4 M N = 4 N^5$ values; each fixed layer has polynomially many projections, logits, and in-band outputs ($1 - N \le Y - C \le 1$), so the union over all $D \le N$ layers has $|S_{\text{alph}}| = \mathrm{poly}(N)$. $\blacksquare$

---

## 5. Positive Construction 2: Deterministic Role Infrastructure, Non-Circular Bit-Split Certificate, and the Exact 3-Way Barrier (Theorem 6)

To pinpoint exactly how far the $N$-role parallel seed-search idea goes, we establish four constructive components:

**Theorem 6.**
1. *(2-layer deterministic rank extraction)* In 2 position-free `FullHead.head` layers with $O(\log N)$ heads/width, $\log_2 S = O(N \log N)$, and polynomial `TraceWords.Fits` alphabet, every row $i$ with label $x = x_i \in U$ computes $(x, c_x, r_x, d)$ where $d = |U|$ and $r_x = \mathrm{rank}_U(x) \in \{0, \dots, d-1\}$.
2. *(Existential $d$-role seed pool)* There exists a fixed deterministic list of $N$ seeds $\omega_0, \dots, \omega_{N-1}$ (each with $p = N^{1+o(1)}$, $F, R = N^{o(1)}$, and every nonzero $\Delta = v(t)+v(y)+v(z)-\theta$ orthogonal to at most $19$ vectors per $\theta$) such that for every support $U \subseteq [M]$ of size $d \in [1, N]$, at least $(1 - o(1)) d$ of the first $d$ seeds $\omega_0, \dots, \omega_{d-1}$ are good for $U$.
3. *(Non-circular deterministic Bit-Split Certificate)* Set $\eta = \frac{1}{100 \log_2 M}$ and $R_1 \ge 2000 F$ (still $N^{o(1)}$). Using uncolored collision counts $\Psi_\omega(t, y) := \sum_{\theta, r} |\{z \in U \setminus \{t, y\} : \alpha_{\theta, r} \cdot (v(t)+v(y)+v(z)-\theta) \equiv 0 \pmod p\}|$ and bit-restricted counts $\Psi_\omega^{(k, b)}(t, y)$ ($k \in \{0, \dots, \log_2 M - 1\}$, $b \in \{0, 1\}$, filtering on bit $k$ of $z$), a seed $\omega$ satisfying for every $(t, y) \in U^2$ ($t \ne y$):
   $$\Psi_\omega(t, y) \le 2\eta R_1 \quad\text{OR}\quad \Big(\Psi_\omega(t, y) \in [0.9 R_1, (1+2\eta)R_1] \;\wedge\; \forall k,\, \min(\Psi_\omega^{(k,0)}, \Psi_\omega^{(k,1)}) \le 2\eta R_1\Big)$$
   is **100% sound** for Match3 on $U$ (zero circularity, zero knowledge of true triples). For distinct inputs ($c_y = 1$), certifying **one** fixed seed $\omega$ can be implemented in 1 `FullHead.head` layer with $\log_2 S = N^{1+o(1)}$, $O(\log^2 N)$ heads/width, and polynomial stored alphabet via a circle-arc phase sweep over $\lceil 1/\eta \rceil$ shifts $\phi_m = m / \lceil 1/\eta \rceil$.
4. *(1-layer $N$-role per-trial bucket checking)* Using rank-0 row $y_0$ as a score-0 dummy and score
   $$s_{r, \nu, k}(x, y) = \mathbf{1}[r_y \ne 0] \cdot \Big(-(\ln G)\big(A + (-1)^{b_k(y)}(Q_0 + \alpha_{r, \nu} \cdot v(y))\big)\Big)$$
   (rank $d_{\text{dig}} + 2 = N^{o(1)}$, $Q_0 = 3 d_{\text{dig}} b p$, $A = 5 Q_0$, $\log_2 S = N^{1+o(1)}$, polynomial stored alphabet), all $d$ receivers $r \in \{0, \dots, d-1\}$ can simultaneously test per-trial pairwise bucket collisions of their own seeds $\omega_r$ in 1 layer.

*Proof sketch.*
- *(1)* Layer 1 runs the self-equality head of `hashes.md` Section 5 with value $(N!-1)/S$ to recover exact $c_x = N! - Y$. Layer 2 runs binary-trie prefix heads for each bit $b \in \{0, \dots, \lceil \log_2 M \rceil - 1\}$ with rank-3 score $-C_{\text{sep}}\big((\text{pref}_b(x) - \text{pref}_b(y))^2 + (1 - x_b) + y_b\big)$ ($C_{\text{sep}} > \ln S$), isolating $A_b(x) = \{y \in U : \text{pref}_b(y) = \text{pref}_b(x),\, y_b = 0,\, x_b = 1\}$. One value coordinate $(N!-1)/S$ recovers $M_b = \sum_{y \in A_b} c_y$; a second coordinate $\lfloor S / c_y \rfloor / S$ returns $Y_{\text{cnt}} \in [|A_b| (S/M_b) - 2N, |A_b|(S/M_b)]$, recovering $|A_b|$ to nearest integer (and taking at most $2N(N+1)^2 = O(N^3)$ distinct stored values across all inputs!). Summing $|A_b(x)|$ over $b$ gives exact $r_x = |\{y \in U : y < x\}|$; an all-zero score head with the same value gives $d = |U|$.
- *(2)* With $\delta = \exp(-\Omega((\ln N)^{2-3\varepsilon}))$ from Theorem 5, the probability that $\ge k = \lceil d / (\ln N)^{1-4\varepsilon} \rceil$ of $\omega_0, \dots, \omega_{d-1}$ fail on a fixed support of size $d$ is at most $\binom{d}{k}\delta^k \ll M^{-d}$, and the probability that any $(t, y, z, \theta)$ with $\Delta \ne 0$ hits $\ge 20$ of $R_1$ independent vectors $\alpha_{r, \theta, \nu}$ is at most $N F M^3 \binom{R_1}{20} p^{-20} = N^{-7+o(1)} \ll 1$.
- *(3)* Suppose $(t, y)$ has no true partner in $U$ yet $\Psi_\omega(t, y) \ge 0.9 R_1$. Each false $z$ hits at most $19 F \le 0.01 R_1$ trials across all $\theta$. Let $z_{\text{maj}} \in [M]$ be the bitwise majority of the multiset of colliding $z$'s; its multiplicity is $\le 0.01 R_1$, and every other hit disagrees with $z_{\text{maj}}$ on at least one bit $k$, so $\sum_{k=0}^{\log_2 M - 1} \min(\Psi_\omega^{(k,0)}, \Psi_\omega^{(k,1)}) \ge 0.89 R_1$. Thus some bit $k$ has $\min > 0.89 R_1 / \log_2 M > 2\eta R_1$, rejecting $\omega$. For 1 fixed seed and $c_y = 1$, sweeping $\phi_m = m / \lceil 1/\eta \rceil$ in $f(\phi) = \sum_y \lfloor (d_y - \bar{d})/R_1 + \phi \rfloor$ puts all jumps inside one arc of length $\le 2\eta$ iff all $d_y / R_1 \bmod 1$ lie within $2\eta$ of $0 \pmod 1$.
- *(4)* In $\pi_y = u_y / (c_0 + F_1)$ for $y \in U' = U \setminus \{y_0\}$, the degree-2 term $-u_y F_1 / c_0^2$ has exponents $2A + ((-1)^{b_k(y)} + (-1)^{b_k(z)})Q_0 + \alpha_{r,\nu}\cdot((-1)^{b_k(y)}v(y) + (-1)^{b_k(z)}v(z))$. Opposite-bit pairs land in $[2A - d_{\text{dig}}bp, 2A + d_{\text{dig}}bp]$, cleanly separated from same-bit pairs at $2A \pm 2 Q_0 + \dots$, so multiplying by the global constant $J = \sum_{|wp| \le d_{\text{dig}}bp} G^{2A + wp}$ isolates exact opposite-bit bucket collisions mod $p$. $\blacksquare$

### The Exact 3-Way Barrier Against Deterministic $N^{1+o(1)}$-Bit Depth-$N^{o(1)}$ Seed Selection
Theorems 2, 3, 4, and 6 isolate precisely why the $N$-role parallel search cannot close the final gap from $H \cdot D = N^{1 - o(1)}$ to $N^{o(1)}$:
1. **Bilinear / Pool Barrier:** By Theorem 2, $K = N^{1-o(1)}$ seeds cannot share a global pool of $N^{o(1)}$ hashes in $k_y$. Conversely, evaluating receiver-specific $\alpha_{r,\nu} \cdot v(y)$ inside $\exp(\cdot)$ (Theorem 6.4) handles only *one* trial $\nu$ per head (combining $R$ trials before the floor requires either rank $\Omega(N)$ or product modulus $p^R \ge N^R$), and Theorem 3 proves all per-trial statistics are fooled.
2. **Product-Floor Slot Barrier ($d^3$ vs $d^2 \cdot N^{o(1)}$):** Soundness requires a nonlinear check (such as Theorem 6.3's Bit-Split Certificate) across all $d^3$ triples $(r, t, y) \in [d] \times U^2$, while $d$ distinct rows, $H = N^{o(1)}$ heads, and depth $D = N^{o(1)}$ perform only $d^2 \cdot H \cdot D = d^2 \cdot N^{o(1)}$ product-floor evaluations in total.
3. **Stored-Alphabet Capacity (`TraceWords.Fits`):** With $|S_{\text{alph}}| = \mathrm{poly}(N)$ and width $F = N^{o(1)}$, each row stores at most $F \log_2 |S_{\text{alph}}| = N^{o(1)}$ bits per layer, preventing any row from gathering the $\Theta(N \log N)$-bit support $U$ or accumulating $d$ pair-level checks across layers.
