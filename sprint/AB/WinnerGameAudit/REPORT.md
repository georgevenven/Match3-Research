# Adversarial Referee Report: `sprint/Columns/winner.md`

## 1. Executive Verdict

**Verdict: SOUND (core theorem and all proof steps hold), with 3 minor fixable hygiene slips, 1 polynomial sharpening ($N^{1/14}/(\log 2N)^{8/7} \to N^{1/12}/\log(2N)$ and $N^{1/28}/(\log 2N)^{8/7} \to N^{1/24}/\log(2N)$), and 1 new rigorous transfer theorem to `sketch.md` / literal `PosFree.outputGrid` up to $M = N^{1/18 - o(1)}$ mixed-sign priority levels.**

Every critical step of [sprint/Columns/winner.md](../../Columns/winner.md) survived adversarial checking and exact Python verification ([audit_winner.py](audit_winner.py), log in [tests.txt](tests.txt); 6/6 suites passing):
- **Omitted-slot loop (§2):** Exact. Signs ($+v_{z,r_z}$ on $-\to+$, $-v_{zw}$ on $+\to-$), count bounds ($|x_k| \le m$, all nonspecial allowed counts in $[1, 2m+1]$), constant pad count, protected winner multiplicity/availability invariance, strict priority chain, and finiteness all check out (`T1a`). Moreover, our explicit 2-worker counterexample (`T1b`) proves 1-worker compensators (size-2 hyperedges) cannot refute unrestricted priority winners—size-3 hyperedges are structurally necessary.
- **Marks, multiplicity forcing, and capacity (§3):** Exact. Subset-sum distinctness holds even for the empty subset, giving $2^{\#\mathrm{marks}(U)} \le (4nB+1)^{(d+1)|U|} \le 2^{b|U|}$. Including each worker's own multiplicity forces Alice's special symbols $A_{i,e}$ into $C_i$ (hence Bob's pool, untouched by Bob's moves) and Bob's special symbols $B_{j,f}$ either into $H$ (which automatically makes $j$ bad for Bob via $\ge g \ge L$ singleton target hyperedges $\{t\}$) or into $C'_j$ (disjoint from $C_i$, hence Alice's pool, untouched by Alice's moves).
- **Packing, correlation inequality `(4)`, cover intersection `(5)`, and mask quantifiers (§4):** Exact (`T2a`–`T2b`, `T5b`). Every cover $(C_i, D_i)$ depends strictly on $M_A$, $(C'_j, D'_j)$ strictly on $M_B$, and $H$ is deterministic before masks. All algebraic steps of `(4)` (including endpoints and tensorization over $k=3$ disjoint pairs) and `(5)` (concavity with $m^{1-\alpha} = O(1)$ and $\sum_z q_{jz} \le 2\lambda L$) verify cleanly.
- **Match3 encodings & index reuse (§5):** Exhaustively verified mod $N^4$ for both Convolution and Simultaneous Matrix Queries (`T3a`–`T3b`): distinctness, no wraparound, exact witness characterization, 3-distinct-symbol property (so index reuse makes no difference at $T_t$), and token count $\le N$ for all $N \ge 64$.
- **Match to [work/PosFree.lean](../../../work/PosFree.lean) and [sprint/Columns/sketch.md](../../Columns/sketch.md) (§1, §6):** Honest and accurate. `winner.md` neither overclaims arbitrary real `PosFree.outputGrid` without a margin/rational-grid hypothesis nor conflates an arbitrary Layer-2 softmax with a priority winner, and correctly notes that `FullHead.head` sender-by-sender floors escape the fixed-list hypothesis.

---

## 2. Exact Fixes for the 3 Minor Issues Found

1. **Fix 1 (§4 line 67 — Alice's 0-worker hyperedges for a self-worker):**
   - *Issue (`T1c`):* Line 67 forms Alice's hyperedges from "a target $t$ and **one or two** worker vertices", unlike Bob's line 76 ("**zero**, one or two workers outside $H$"). When §3 allows a single self-worker $w_{\text{self}}$ whose information is already in $t$ (line 41), $w_{\text{self}}$ is assigned to Alice, and the pair $\{w_{\text{self}}, w_{\text{self}}\}$ requires $\{t\}$ alone not to mark $i$. In §5 this is hidden because $m \ge 4n > 2L$ forces some ordinary $w \notin C_i$, so $\{t\}$ marking $i$ implies $\{t, w\}$ marks $i$. In the abstract §3–§4 setup without $m > 2L$ (e.g., $m = 0$), $\{t\}$ is missed.
   - *Exact fix:* Change line 67 from "one or two worker vertices" to "**zero**, one or two worker vertices". Survival probability under vertex sampling $L^{-1/3}$ remains $\ge L^{-1}$ (size-1 hyperedges survive with probability $L^{-1/3} \ge L^{-1}$), and $|C_i| \le 2L$, $|D_i| \le L$ are unchanged.

2. **Fix 2 (§6 lines 127–128 — nonnegative vs. signed weights in the margin rounding display):**
   - *Issue (`T4`):* Line 127 states "arbitrary real pair weights $w$ and values $v$" with $|w|, |wv|, |v| \le N^a$ and denominator $\ge N^{-a}$, then line 128 writes that the quotient changes by at most $2N^a(1+N^a)N^{-4a-3} < N^{-a}$. That intermediate formula uses $|U/D| \le N^a$, which requires $w \ge 0$. For signed weights ($w$ of both signs), $|U/D|$ can reach $(N-2)N^{2a}$, violating $2N^a(1+N^a)N^{-4a-3}$ by a factor of $2.45\times 10^5$ at $N=100, a=2$ (`T4`), although the final inequality $2N^a(1+N^{2a+1})N^{-4a-3} < N^{-a}$ still holds for all $N \ge 3$.
   - *Exact fix:* Either restrict line 127 to "**nonnegative** real pair weights $w$" (matching `PosFree.exactMean` where $w = e^{\text{score}} > 0$), or replace $2N^a(1+N^a)N^{-4a-3}$ in line 128 by $2N^a(1+N^{2a+1})N^{-4a-3}$.

3. **Fix 3 (§4 lines 55, 76, 103 — $C$-dependence and free $|H|$ tightening):**
   - *Issue:* Line 55 says constants in counting estimates can depend on $c$, while line 103's $O((b^7\ell^8/g)^\alpha)$ also hides $C^{7\alpha}$ (consistent with line 65's quantifier order: pick $C$ first, then $c_0$ small enough after $C$, but worth stating explicitly as $O_C(\cdot)$).
   - *Free 1-line improvement:* Line 76 uses $|H| \le 2nL/U_0$, but just as line 103 observes $\sum_z q_{jz} \le 2\lambda L$, we also have $\sum_z p_{iz} = \mathbb{E}_{P_*}[|C_i|] \le 2\lambda L$, giving $|H| \le 2\lambda n L / U_0$. Then Bob's heavy term $b(|H|/n)/\lambda \le 2bL/U_0$ cancels $\lambda$, allowing $U_0 = CbL$ instead of $CbL/\lambda$ and immediately sharpening `(3)` from $b^7 \ell^8 \le c_0 g$ to $b^7 \ell^7 \le c_0 g$ (saving $\ell^{1/7}$ in `(1)`).

---

## 3. Structural Necessity of Size-3 Hyperedges (`T1b`)

**Proposition (Single-Compensator Counterexample).** *In §2, requiring only 1-worker compensators $v_z \in \{-1,0,1\}^{A_P}$ (size-2 hyperedges $\{t, z\}$) does **not** rule out an exact priority winner.*

*Proof.* Place two workers $z_1, z_2$ in Alice's pool with one nonspecial coordinate $x_1 \in \mathbb{Z}$ and statistics $L_1 = \sigma_A + x_1$, $L_2 = \sigma_A - x_1$, and let the target read $\sigma_B \in \{0,1\}$. Each worker individually has a $\{-1,0,1\}$-compensator ($v_{z_1} = -1$, $v_{z_2} = +1$), while $\{z_1, z_2\}$ has no pair compensator. Letting each worker $z \in \{z_1, z_2\}$ submit `(priority = 2 L_z - 1, vote = 1[1 = sigma_B])` if $L_z \ge 1$ and `(priority = -2 L_z, vote = 1[0 = sigma_B])` if $L_z \le 0$ computes $\mathbf{1}[\sigma_A = \sigma_B]$ with **zero error** on all $(\sigma_A, \sigma_B, x_1) \in \{0,1\}^2 \times \mathbb{Z}$ (verified exhaustively on $x_1 \in [-200, 200]$ in `T1b`). $\square$

---

## 4. Sharpening the Bound: $N^{1/14}/(\log 2N)^{8/7} \to N^{1/12}/\log(2N)$ (and Matrix $N^{1/28} \to N^{1/24}$)

**Theorem A (Sharpened Exact Bound).** *Under the exact assumptions of `winner.md` §1, every solver satisfies:*
- **Convolution (single-target or all public targets):**
  $$b \;\ge\; \Omega\!\left(\frac{N^{1/12}}{\log(2N)}\right), \qquad\text{and with mask-size control}\quad b \;\ge\; \Omega\!\left(\frac{N^{1/12}}{(\log(2N))^{11/12}}\right)$$
  *(and $b \ge \Omega(N^{1/12}/(\log 2N)^{5/6})$ for single-target with missing senders suppressed, as in `PosFree.lean`).*
- **Simultaneous Matrix Queries (all public targets):**
  $$b \;\ge\; \Omega\!\left(\frac{N^{1/24}}{\log(2N)}\right), \qquad\text{and with mask-size control}\quad b \;\ge\; \Omega\!\left(\frac{N^{1/24}}{(\log(2N))^{23/24}}\right).$$

*Proof (`T3c`, `T5a`).* Set $x := b/\lambda$ with $\lambda = 1/(80\ln(2n))$ and choose a large constant $C$. Assume $b \le c'_0 \lambda n^{1/6}$ (for Convolution, $n = \lfloor\sqrt{N/64}\rfloor$). Set:
$$L := \lceil (C b / \lambda)^2 \rceil, \qquad U_0 := C b L, \qquad g_0 := \left\lfloor \frac{\lambda n}{2 C b} \right\rfloor, \qquad B_T := \left\lfloor \frac{n}{g_0} \right\rfloor, \qquad n' := B_T g_0 \in [n/2, n].$$
Restrict the Convolution incidence graph on $[0, n')^2$ to the residue-class subgraph
$$E_0 := \{(i, j) \in [0, n')^2 : i + j \equiv 0 \pmod{B_T}\}, \qquad \mathcal{T}_0 := \{t \in [0, 2n'-2] : t \equiv 0 \pmod{B_T}\}.$$
Every left and right vertex has exact degree $g_0$, $|\mathcal{T}_0| \le 2 g_0$, and for every $t \in \mathcal{T}_0$ its entire matching in $[0, n')^2$ lies inside $E_0$ (all $2n'-1$ public targets may still remain in the input as workers in $W$, $|W| \le 6n'+2$). Now pack hyperedges $\{t\} \cup S$ ($t \in \mathcal{T}_0$, $|S| \le 2$) on $G_0$, and in the deterministic bad-index proof **keep all targets in $\mathcal{T}_0$ with probability $1$** while sampling workers independently with probability $p_W = L^{-1/2}$:
1. Every disjoint hyperedge $e_r$ has $|e_r \cap W| \le 2$ and survives independently with probability $\ge p_W^2 = L^{-1}$, so each bad index is marked by $U = \mathcal{T}_0 \cup U_W$ with probability $\ge 1 - e^{-1}$.
2. Hence $|\mathrm{Bad}_A(M_A)| \le \frac{b}{1-e^{-1}}(|\mathcal{T}_0| + m L^{-1/2}) \le \frac{b}{1-e^{-1}}(2g_0 + 7n' L^{-1/2})$. Dividing by $\lambda n'$ and using $g_0 \le \lambda n'/(Cb)$ and $L^{-1/2} \le \lambda/(Cb)$ gives $\Pr(i \text{ bad}) \le \frac{9}{(1-e^{-1})C}$.
3. Using $|H| \le 2\lambda n' L / U_0 = 2\lambda n' / (Cb)$, Bob's sampling $U = \mathcal{T}_0 \cup H \cup U_W$ gives $\Pr(j \text{ bad}) \le \frac{11}{(1-e^{-1})C}$.
4. Target-cover collisions cost $\Pr(t \in D_i \cup D'_j) \le 2 L / g_0$.
5. Cover intersection `(5)` on $G_0$ (with $\sum_z q_{jz} \le 2\lambda L$) gives
   $$\Pr(C_i \cap C'_j \ne \varnothing) \;\le\; m^{1-\alpha}\left(\frac{2 L U_0}{\lambda g_0}\right)^\alpha \;=\; O_C\!\left(\left(\frac{b^6}{\lambda^6 n'}\right)^\alpha\right).$$
For $b \le c'_0 \lambda n^{1/6}$ (small $c'_0$ after $C$), all 5 failure probabilities sum to $< 1/2$ (explicitly verified with $C=100, c'_0 = 10^{-3}$ in `T5a`), proving $b = \Omega(n^{1/6}/\log(2n)) = \Omega(N^{1/12}/\log(2N))$.

*Matrix Queries ($u' = B_T g_0 \in [u/2, u]$, $n' = (u')^2$):* Restrict targets to $\mathcal{T}_0 = \{(a,b) \in [0, u')^2 : a+b \equiv 0 \pmod{B_T}\}$, which has exact degree $g_0$ on both sides and $|\mathcal{T}_0| = u' g_0$. Taking $g_0 = \lfloor \lambda u' / (2Cb) \rfloor$ gives $|\mathcal{T}_0|/n' = g_0/u' \le \lambda/(Cb)$ and collision bound $O_C((b^6/(\lambda^6 u'))^\alpha)$, yielding $b = \Omega(u^{1/6}/\log(2N)) = \Omega(N^{1/24}/\log(2N))$.

*Log polish via mask size:* Adding Markov's bound $\Pr(|M_A| > 10\lambda n') + \Pr(|M_B| > 10\lambda n') \le 2/9$ still leaves positive success probability (`T5a`). On such masks, Bob's pool $W_B = C_i$ only needs baseline $2L+1$ while Alice uses $<10\lambda n'$ nonspecial positions of baseline $m+1$, taking $O(\lambda n^2) \le N \implies n = \Theta(\sqrt{N\log N})$ (giving $(\log 2N)^{11/12}$ for Convolution and $(\log 2N)^{23/24}$ for Matrix). When only a single target is present and missing senders are suppressed (`PosFree.lean`), only $m_{\text{present}} \le 40\lambda n' + 2$ workers can ever win, using $O(\lambda^2 n^2) \le N \implies n = \Theta(\sqrt{N}\log N)$, giving $(\log 2N)^{5/6}$.

*(Optimality note: optimizing unbalanced side lengths $(n_A, n_B)$, bucket factor $B_T$, unequal target/worker sampling $(p_T, p_W)$, and worker grouping of size $k$ yields collision term $\frac{k x^6 n_B^2}{n_A^3}$ subject to $n_A(n_A+n_B)/k \le N$, whose maximum over $n_A \le n_B$ and $k \ge 1$ is uniquely $n_A = n_B = \Theta(\sqrt{N})$, $k = 1$, $B_T = \Theta(x)$.)* $\square$

---

## 5. Transfer to `sketch.md` and Literal `PosFree.outputGrid` (Without Margin or Grid Hypotheses)

### 5.1 Two Exact Obstructions to a Naive Transfer
1. **Product-law density barrier (`T6a`):** Running `sketch.md` on the unconditioned product mask law $P_* \times P_*$ and then conditioning on the coupled mask law of `winner.md` fails because the conditioned event (no other doubly-allowed pair on $t$'s matching of size $d_t$) has probability $(1 - \lambda^2)^{d_t - 1}$. Any packing bound proving $b$ requires $d_t \ge \Omega((b/\lambda)^3)$, forcing $(1-\lambda^2)^{d_t - 1} \le \exp(-\Omega(b^3/\lambda))$—super-polynomially small for polynomial $b$, defeating `sketch.md`'s polynomial $N^{-A}$ guarantee.
2. **Small-box boundary evasion (`T6b`):** If counts vary over a narrow range $[0, K-1]$ with $K \ll m/\log N$, a 2-level priority rule on $L_z = \sigma + s_z$ (every pair—even all $m$ workers—has compensator $(-1,\dots,-1)$) achieves exact failure probability $\frac{1}{2}(1 - 1/K)^m$ ($2^{-(m+1)}$ at $K=2$), showing large shift range $T = \Omega(m D)$ is necessary to prevent boundary leakage. (Conversely, for fixed $m=3$, our closed subgraph in $\{0,1\}^3$ forces error $\ge 1/16$ on every box $[0, K-1]^3$, `T6c`.)

### 5.2 New Rigorous Transfer Theorem (Polynomial Mixed-Sign Priority Levels for Literal `PosFree.outputGrid`)

We bypass **both** obstructions simultaneously by: (i) running `sketch.md` directly on the **coupled mask + independent even-count mixture** $\mu_{\text{coupled}}$ (preserving address-independence of worker lists!), and (ii) running a **shifted omitted-slot map** $\Psi$ with zero OOB error and in-degree $\le m$ on a uniform random shift box of width $T = \Theta(\lambda m n)$.

**Theorem B (Coupled-Sketch Finite-Tier Transfer for Literal `PosFree.outputGrid`).** *Consider deterministic exact two-layer Boolean Match3 mod $N^4$ (with repeated symbols, either reuse rule, single target or all public targets present simultaneously) where Layer 1 is literal `PosFree.exactMean` (arbitrary real weights $w = e^{\mathrm{score}} > 0$, arbitrary real values $v$, $H_1$ heads, $|F|$ coordinates, arbitrary local `act1`, followed by any monotone quantizer with at most $2^P$ attainable outputs per address—**no margin, rational-grid, or dynamic-range hypothesis**). Suppose Layer 2 is a single priority winner with at most $M$ strict priority-transition levels (e.g., $\le M$ distinct priority values with no opposite-sign ties on the same input—allowing **arbitrary mixed signs at every level across inputs and unbounded sign switches**—or $\le M$ distinct tie-broken `(priority, worker_rank)` ranks). Then:*
$$H_1 |F| \big(P + M \log(2N)\big) \;=\; \Omega\!\left(\frac{N^{1/18}}{(\log(2N))^{26/9}}\right)$$
*(and $\Omega(N^{1/36}/(\log 2N)^{53/18})$ for Simultaneous Matrix Queries). In particular, for $P = O(\log N)$, this rules out polylogarithmic width up to **polynomially many mixed-sign priority levels** $M = N^{1/18 - o(1)}$, exponentially surpassing `paired_cells.md` `(8)`'s $O(\log\log N)$ single-sign tier bound.*

*Proof (`T6d`–`T6e`).* Assume $H_1 |F| \le N$ and $M \le N^{1/18}$ (otherwise the bound is trivial). Take $n = \Theta(N^{1/3}(\log N)^{2/3})$ and $T$ even with $T = 64\lambda m n$ (so $m \le 6n+2$ and total data tokens on $|M_A|+|M_B| \le 8\lambda n$ allowed positions is $\le 16\lambda n T + 2n + 2 \le 7000\lambda^2 n^3 \le N$). Define the coupled count mixture $\mu_{\text{coupled}}$ on the bucketed subgraph $G_0$:
- Pick uniform $(i, j) \in E_0$ (target $t = i+j \in \mathcal{T}_0$) and draw coupled masks $(M_A, M_B)$;
- Set special signs $e, f \sim \mathrm{Unif}\{0,1\}$ (multiplicity $1$ at $A_{i,e}, B_{j,f}$, $0$ at $A_{i,1-e}, B_{j,1-f}$);
- At every nonspecial allowed position $k \in (M_A \setminus \{i\}) \cup (M_B \setminus \{j\})$, draw **both** symbol counts independently uniform from $\{1, \dots, T\}$ ($T$ even); disallowed symbols have count $0$.

1. **Address-independent coupled `sketch.md` (`T6e`):** Substitute $c(P) = N - c_{\text{targets}} - \sum_{s \in \mathcal{S}_{\text{data}}} c(s)$ so every exact-mean cut $U - \theta D \ge 0$ at receiver $(z, h, o)$ is an algebraic linear test $Z(w') = \sum_{s \in \mathcal{S}_{\text{data}}} c(s) w'(s) \ge -\mathrm{offset}(t)$ in the 2-dimensional span of numerator and denominator on the $4n$ data symbols. For any single direction $w'$ and target tolerance $\alpha$, greedily pick a maximal list $L_w \subseteq \mathcal{S}_{\text{data}}$ whose subset sums are separated by $> 2\rho_w$.
   - Fix **any** $(i, j) \in E_0$. The list $L_w$ hits $\ge |L_w|/2$ distinct positions; dropping $\{i, j\}$ and keeping at most one endpoint from each matched pair in $t$'s matching $M(t)$ leaves a subset $S \subseteq L_w$ of size $|S| \ge |L_w|/4 - 1$ whose position-allowance indicators are **mutually independent $\mathrm{Bern}(\lambda)$** conditional on $(i, j)$.
   - Expose $(i, j)$, all masks $(M_A, M_B)$, $(e, f)$, all counts outside $S$, and for each $s \in S$ its consecutive count pair $\lfloor (c(s)-1)/2 \rfloor$. Because $T$ is even, each allowed $s \in S$ retains an independent fair $\{0, w'(s)\}$ coin flip, so any closed interval $I$ of radius $\rho_w$ gets conditional mass $\le 2^{-|S \cap M|}$. Averaging over $M$ given $(i, j)$ and then over $(i, j)$ gives
     $$\alpha \;\le\; \Pr_{\mu_{\text{coupled}}}(Z(w') \in I^*) \;\le\; (1 - \lambda/2)^{|L_w|/4 - 1} \;\implies\; |L_w| \;\le\; 4 + \frac{8}{\lambda}\ln(1/\alpha).$$
   - Applying `sketch.md`'s 2D quotient-basis reconstruction (with max data count sum $4nT + 2$) and union-bounding over all $m$ workers, $|\mathcal{T}_0|$ targets, $H_1|F|$ reads, and $Q \le 2|\mathcal{T}_0| 2^P$ tests—plus adding the Chernoff overflow event $\{|M_A| > 4\lambda n \text{ or } |M_B| > 4\lambda n\}$ of probability $\le 2 e^{-1.2\lambda(n-1)} \ll \epsilon$ (since $M \le N^{1/18} \ll N^{1/3}/(\log N)^{4/3}$)—yields a single event $\mathcal{G}$ with $\Pr_{\mu_{\text{coupled}}}(\neg \mathcal{G}) \le \epsilon$, on which every input is a valid length-$N$ Match3 input and all Layer-1 states are exactly determined by $d = O\big(H_1 |F| \lambda^{-1} (P + \log(N/\epsilon))\big)$ **ternary** ($B=1$) address-independent linear sums per worker and per target $t \in \mathcal{T}_0$.

2. **Conditioning onto a good packing realization:** Set $\epsilon := (24 e m^M)^{-1}$, so $\ln(1/\epsilon) = O(M \log N)$ and $b = (d+1)\lceil \log_2(8N+8)\rceil = O\big(H_1 |F| \log^2 N \cdot (P + M \log N)\big)$. If $b \le c'_0 \lambda n^{1/6}$, Theorem A's packing event $\mathcal{E}_{\text{pack}}$ (including $|M_A|, |M_B| \le 4\lambda n$) has probability $\ge 1/2$ under $\mu_{\text{coupled}}$. By Markov, there exists a deterministic $(i^*, j^*, M_A^*, M_B^*) \in \mathcal{E}_{\text{pack}}$ with $\Pr(\neg \mathcal{G} \mid i^*, j^*, M_A^*, M_B^*) \le 2\epsilon$.

3. **Shifted omitted-slot map & finite-tier recurrence (`T6d`):** On $(i^*, j^*, M_A^*, M_B^*)$ ($D := |A_A| + |A_B| \le 8\lambda n$), define $\Omega := \{m+1, \dots, T-m\}^{2D} \times \Omega_A \times \Omega_B$, where $\Omega_P$ is the disjoint union of all minus-sign ($|W_P|^{|W_P|}$) and plus-sign ($|W_P| \cdot |W_P|^{|W_P|-1} = |W_P|^{|W_P|}$) omitted-slot bookkeeping states (or a single state if $W_P = \varnothing$). Map $\omega = (s, \gamma_A, \gamma_B)$ to counts $c_{k,1} = s_{k,1} + x_k(\gamma)$, $c_{k,0} = s_{k,0} - x_k(\gamma)$:
   - Every count stays in $[1, T]$ (**OOB $= 0$**) and $c_{k,1} + c_{k,0} = s_{k,1} + s_{k,0}$ keeps $c(P)$ invariant during moves.
   - Under $\omega \sim \mathrm{Unif}(\Omega)$, the density of $X(\omega)$ relative to $\mu_{\text{coupled}}(\cdot \mid i^*, j^*, M_A^*, M_B^*)$ is at most $2 \cdot \big(\frac{T}{T-2m}\big)^{2D} \le 2 e^{4mD/(T-2m)} \le 2e$, so $\eta := \Pr_\Omega(X(\omega) \notin \mathcal{G}) \le 4 e \epsilon$.
   - The omitted-slot transition $\Psi: \Omega \to \Omega$ (keeping $s$ fixed and moving the pool of the true winner $w^*(X(\omega))$) satisfies $|\Psi^{-1}(\omega')| \le |W_A| + |W_B| = m$ for every $\omega' \in \Omega$.
   - Whenever $\omega, \Psi(\omega) \in \mathcal{G}_\Omega$, the protected winner's ternary statistics, multiplicity, and target statistics are unchanged while the truth bit flips, so the winning priority level strictly increases among the $M$ levels $P_1 > \dots > P_M$. Setting $S_r := \Pr_\Omega(\omega \in \mathcal{G}_\Omega, \mathrm{lvl}(\omega) \ge P_r)$ ($S_0 = 0, S_M \ge 1 - \eta$) gives $S_r \le m S_{r-1} + m \eta$, hence
     $$1 - \eta \;\le\; S_M \;\le\; 2 m^M \eta \;\implies\; 1 \;\le\; 3 m^M \cdot 4 e \epsilon \;=\; \frac{1}{2},$$
     a contradiction. Therefore $b > c'_0 \lambda n^{1/6} = \Omega(N^{1/18}/(\log 2N)^{8/9})$, yielding the stated bound. $\square$

*(Open frontier: extending Theorem B from $M = N^{1/18 - o(1)}$ to fully unbounded $M$ under an exceptional-set sketch still runs into the $m^M \epsilon$ preimage blowup.)*

---

## 6. Artifacts Produced

- [REPORT.md](REPORT.md) — this referee report.
- [audit_winner.py](audit_winner.py) — stdlib-only exact verification, counterexample, and sharpening suite (`T1`–`T6`).
- [tests.txt](tests.txt) — captured output (6/6 suites passing).
