# Independent Audit of `sprint/four_pass.py`

## 1. Verdict & Key Finding

The 4-layer deterministic $O(\sqrt{N}\log N)$ ordered-count construction in `sprint/four_pass.py` is **mathematically sound** under the checkpoint model (`work/PosFree.lean`, `work/TraceWords.lean`, `work/MeanOps.lean`) for both reuse and strict counts and both rounding rules (`FullHead` / `RealHead`), with **one real hidden-carry bug in the simulator** (easily fixed at $+7$ channels or $0$ channels) and **two benign simulator-only leaks** (unused by the actual local maps):

1. **Confirmed hidden carry (Pass 2, lines 44–48)**:
   `four_pass.py` line 47 computes `net.total(y[a], h, parent[i])` after Pass 2's attention, reading the 7 non-root prefix counts `parent[i]` saved from Pass 1 (`inputs`, line 31). However, Pass 2's `copy` head (line 48) only transmits `(x, mass, g)` — **not** `parent`.
   - **Fix A (pure `MeanOps`, $+7$ channels on `copy_2`)**: Copy `(x, mass, g, parent_6..parent_0)` (10 scalars; `parent_7 = n` is public). Preserves `MeanOps.sum_eq` + `MeanOps.copy_eq` with Layer 2 width $11B + 11$ (or $11B + 10$ without copy indicator), still dominated by Layer 3.
   - **Fix B ($0$ extra channels, local ratio recovery in `act_2`)**: Remarkably, `parent_0..parent_7` are **exact bottom-up functions of `(mass, y_0..y_7)` alone**: start with $S_0 = m\lfloor T/m\rfloor > n/2$; for $\ell=0,\dots,7$, recover $\text{parent}_\ell = \operatorname{round}(S_\ell / y_\ell[d_\ell])$ (error $< n/R \ll \tfrac{1}{2}$ for both `FullHead` and `RealHead`), then set $S_{\ell+1} = \sum_{h=0}^{B-1} \operatorname{total}(y_\ell, h, \text{parent}_\ell)$. Requires division inside `PosFree.act` rather than `MeanOps.sum_eq` alone.
2. **Benign simulator-only leaks (not real carries)**:
   - Pass 3 line 79 loops `for u in range(G)` using `G` (not in `copy_3`), but row $i$ only ever uses `routes[l][group[i]]` (lines 127, 130, 134), and `group[i]` *is* in `copy_3`.
   - Pass 3 line 95 (`assert items[-1][0] == top[u]`) uses `top` only for a debug assertion.
   - Pass 4 `copy_4` transmits `x[i]`, which is not even needed by `read` (`off[i]` and `routes[l][group[i]]` suffice).

---

## 2. Mathematical Verification of Every Mechanism

- **Preblocks & endpoints (Pass 2, line 41)**: Every value $v$ has physical run $[p_v, p_v + s_v)$ assigned to $u_v = \lfloor p_v / B \rfloor \in [B]$. Distinct values in $U_u$ have distinct $p_v \in [Bu, B(u+1))$, so $0 \le |U_u| \le B$. For $v < v^* = \max U_u$, $p_v + s_v \le p_{v^*} < \min(n, B(u+1))$; for $v^*$, either $v^*$ is global max ($p_{v^*} + s_{v^*} = n$) or the next value starts at $p_{\text{next}} \ge B(u+1)$. Hence $v^*$ is the **unique** value in $U_u$ satisfying `p + s >= min(n, B*(u+1))`.
- **Ceiling recovery with $T = n + 1$**:
  - Endpoint: $s_{v^*} \lfloor T v^* / s_{v^*} \rfloor = T v^* - (T v^* \bmod s_{v^*})$, remainder $\le s_{v^*} - 1 < T \implies \lceil \cdot / T \rceil = v^*$.
  - Diversity & distinct rank: $\sum_{v \in S} (T \bmod s_v) \le \sum_{v \in S} (s_v - 1) \le n - |S| < T \implies \lceil \cdot / T \rceil = |S|$.
  - **Pass 4 post-multiplication discounting** (`v * T // mass[i]`, line 114): Discounting *after* multiplying by count $v_r \le n^2$ keeps each worker's remainder $(v_r T) \bmod m_r \le m_r - 1$ independent of $v_r$! Summing over disjoint worker classes $r \in W_{l,u}$ gives total remainder $\le \sum (m_r - 1) \le n - |W_{l,u}| < T = n + 1$ (vs $T = N^3 + 1$ in Vol. II/IV), while keeping payload $\le n^2(n+1) < n^4 = M < R$ for $n \ge 2$.
- **Greedy merge & $G^2 \le d$**: Every nonempty preblock has $1 \le c_u \le B$, so any two consecutive preblocks have $c_u + c_{u+1} \le 2B$. Thus every merged group $0, \dots, G-2$ absorbs $\ge 2$ preblocks, giving $2G - 1 \le m \le B \implies G \le \lfloor(B+1)/2\rfloor$ (tight!). Adjacent merged groups satisfy $S_j + S_{j+1} \ge 2B + 1$:
  - $G = 1 \implies d \ge 1 = G^2$;
  - $G = 2k \ge 2 \implies d \ge k(2B+1) \ge \frac{G}{2}(4G-1) = 2G^2 - \frac{G}{2} > G^2$;
  - $G = 2k+1 \ge 3 \implies d \ge k(2B+1) + 1 \ge 2G^2 - \frac{5G-3}{2} > G^2$.
- **Diagonal assignment `req(r, f, w)`**: Every ordered block triple $(u_0, u_1, u_2)$ maps bijectively to $(f, r, t)$ with $t = \min(u_0, u_1, u_2)$, $f$ = first zero of $(u_0-t, u_1-t, u_2-t)$, and $r \in [G^2] \subseteq [d]$. Strict monotonicity $\max B_u < \min B_{u+1}$ implies the first $t^*$ with $\sum \text{top}[a_c + t^*] \ge wM$ is unique and catches every triple with $x_i + x_j + x_k = wM$ ($w \in \{0, 1, 2\}$) exactly once.
- **Strict counts (line 113)**: `(s - (a == b)) * max(0, t - (a == c) - (b == c))` verified across all 5 equality patterns of $(a, b, c)$, since distinct values live in disjoint blocks.
- **Nonempty queries & `MeanOps` / `TraceWords` compliance**: Every query key in all 4 layers hits a nonempty class (`0` is always a valid block since $G \ge 1$; empty Pass 4 routes fall back to `dest[i][l]`, which contains row $i$). Max key $< M = n^4 < R$; max payload $= (n+1)(M-1) < 4n(M+1) < 2^L = R$ (Pass 2 `raw`). All `MeanOps.error`/`sum_eq`/`copy_eq` hypotheses (`L >= 2`, `n <= 2^L`, `v <= 2^L`, `valid`) and `TraceWords.Fits` ($|S| \le 2R^{193}$, $p = O(L) = O(\log N)$) hold for both `FullHead` and `RealHead`.

---

## 3. Simultaneous `PosFree.Model` Architecture & Widths

In `work/PosFree.lean`, all 4 `Block`s share one feature space $F$ (width $m = |F|$) and head index $H$, with disjoint per-head output slices (`SparseLayer.route`) so `raw = ∑ h coord` never mixes channels. Let $B = \lceil \sqrt{n} \rceil$.

| Layer | Heads $H_k$ | Breakdown (per-head output channels) | Raw concat out (`fetch` / `MeanOps.copy`) | Input Q+K+V (shared / unshared) |
|---|---:|---|---:|---:|
| L1 | 9 | 8 radix ($B$) + 1 copy ($2$ / $1$) | $8B + 2$ / $8B + 1$ | $8B + 56$ / $8B + 56$ |
| L2 (Fix A) | 10 | 1 `raw` ($3B$) + 8 radix ($B$) + 1 copy ($11$ / $10$) | $11B + 11$ / $11B + 10$ | $11B + 71$ / $11B + 71$ |
| L2 (Fix B) | 10 | 1 `raw` ($3B$) + 8 radix ($B$) + 1 copy ($4$ / $3$) | $11B + 4$ / $11B + 3$ | $11B + 64$ / $11B + 64$ |
| L3 | **29** | 1 `rc` ($9B$) + 27 fetches ($4B$) + 1 copy ($77$ / $76$) | **$117B + 77$** / **$117B + 76$** | $13B + 173$ / $117B + 251$ |
| L4 | 10 | 9 lanes ($4B$) + 1 copy ($12$ / $10$) | $36B + 12$ / $36B + 10$ | $36B + 72$ / $36B + 72$ |

- **Uniform `PosFree.Model` totals**: $D = 4$, $H = 29$, $m = 117B + 77$ (sharing `pay`/`K(group)` across the 27 L3 fetch heads on input) or $m = 117B + 251$ (unshared `GatherMatrix`-style), word length $p \le 193L + 2 = O(\log N)$, total cost $W = m p H D = O(\sqrt{N}\log N)$. (Uniform `GatherMatrix.Feature H O` padding at $O = 9B$ gives $261B + 174$.)
- **Easy constant-factor trim**: $w = 0$ implies $x_i = x_j = x_k = 0$ (known locally from `mass[i]` after L1), and $G \le \lfloor(B+1)/2\rfloor$, reducing L3 to $H = 20$ heads and $\approx 75B + 52$ output channels.

---

## 4. Deterministic 3-Layer Feasibility & Prior Art

### Can this compress to deterministic 3 layers at $O(\sqrt{N}\operatorname{polylog} N)$ width?
**Not within the sorted-block or static-hashing paradigms** (unconditional general-network 3-layer lower bound remains open, as in `sprint/B8/REPORT.md`):
1. **Four-stage sequential dependency in sorted-block algorithms**:
   - **L1 $\not\to$ L2**: Before L1, rows have no positions or ranks, so no row knows whether it is a preblock boundary `top[u]`.
   - **L2 $\not\to$ L3**: Before L2 broadcasts `top[0..G-1]`, workers do not know which $O(G^2)$ of the $G^3 = \Theta(N^{3/2})$ block triples cross $x+y+z=wM$; any $O(N)$ fixed assignment misses adversarial monotone contours. (Notice: even on a *pre-sorted* array with positions—matching L1's output when all $x_i$ are distinct—sorted-block 3SUM still needs L2 endpoints $\to$ L3 fetch $\to$ L4 aggregate.)
   - **L3 $\not\to$ L4**: A target block $u_0$ receives contributions from up to $G = \Theta(\sqrt{N})$ crossing pairs spanning $\Theta(N)$ elements, exceeding one row's $O(\sqrt{N})$ read bandwidth; fetch (L3) and aggregation (L4) cannot merge.
2. **Static hashing cannot derandomize `two_pass.py` into 3 layers**: For any $K = O(\operatorname{polylog} N)$ fixed hashes $h_1, \dots, h_K : [N^4] \to [\sqrt{N}]$, each $h_t$ has a bucket of size $\ge N^{3.5}$; picking $N/K$ elements from each heavy bucket gives an adversarial input where *every* hash has load $\ge N/K \gg \sqrt{N}$.
3. **Larger width trade-off**: At width $O(N^{2/3}\log N)$ ($G' = N^{1/3}$ blocks), all $(G')^3 = N$ triples fit without `top` (giving 3 layers in the all-distinct case, though arbitrary multisets still need block merging if $d$ is small).

### Prior Art
- **Repo baseline**: Vol. II (`Match3-at-Large-Moduli.typ`) & Vol. IV (`Position-Free-Counting.typ`) give **5 layers**, 33 heads, $O(\sqrt{N}\log N)$ width, using $T = N^3 + 1$. `four_pass.py` genuinely improves this to **4 layers**, 29 heads, and $T = N + 1$ via `physical // B` preblocks + greedy merge in L2 and post-multiplication discounting in L4. `sprint/two_pass.py` achieves **2 layers** only for **randomized** (zero-false-commit) Boolean Match3.
- **External**: Sorted-block $O(G^2)$ diagonal crossing contours originate in Grønlund–Pettie (2014) / Chan (2018) and constant-round $O(\sqrt{N})$-memory MPC/MapReduce 3SUM (Fish–Kuhn–Ullman / Hajiaghayi et al., arXiv:1905.01748); transformer–MPC simulations and Match3 width/depth bounds appear in Sanford–Hsu–Telgarsky (2023, 2024).

---

## 5. Independent Verification Summary

Executed `python3 -B sprint/FourAudit/audit_four_pass.py` (`AUDIT_ALL_PASS`, 75.2s, 377 instances total, testing original `four_pass.py` plus both strict zero-carry compilers Fix A and Fix B under both `FullHead` and `RealHead` bounds):

- **Small $O(N^3)$ brute-force + direct quadratic scores + `wide=True` ($N = 2..7$)**: 198/198 PASS.
- **Adversarial suite ($N = 8..101$, boundary squares $k^2 \pm 1$, max payload $(n+1)(M-1)$, multi-block runs, remainder stress, greedy-merge pressure)**: 147/147 PASS (`max G / floor((B+1)/2) = 1.000`, confirming tightness).
- **Large-$N$ suite ($N \in \{255, 256, 257, 361, 512, 729, 1000, 1024\}$)**: 32/32 PASS. At $N = 1024$ ($B = 32, G = 16, L = 53$): `max_key = 1098437885952`, `max_pay = 1125898833100800 < R = 9007199254740992`; raw concatenated output channels (`MeanOps.copy` + Fix A) = L1: 257 (9h), L2: 362 (10h), L3: 3820 (29h), L4: 1162 (10h).
