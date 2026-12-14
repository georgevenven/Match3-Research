# Independent Adversarial Audit of `sprint/Columns/pivots.md`

## Verdict

**No fatal mathematical errors found.** The main bound
\[
(1+K)^2 J^2 B = \Omega(N), \qquad
B = (1+R)(m_2+1)L + (K+1)\ell^2 \sum_h r_h(k_h+1),
\]
in [pivots.md](../../Columns/pivots.md) holds uniformly across all parameter regimes (including growing ranks, growing head counts, $r_h=0$ or $k_h=0$, exact ties, arbitrary learned embeddings, positions, arbitrary row maps, and full local first-layer records at the decoder), and every imported ingredient from [hybrid.md](../../Columns/hybrid.md), [actual.md](../../Columns/actual.md), [sparse_layers.md](../../sparse_layers.md), and [direct-product.md](../../direct-product.md) checks out.

This audit identifies:
1. **Five genuine mathematical strengthenings** (an exact factor-of-2 sharpening of Lemma (2) from $4ruk$ to $2ruk$; a per-head $u_h$ Cauchy–Schwarz sharpening $B_{\text{sharp}}$ that removes $k_h=0$ heads from the second term and eliminates heterogeneous cross-terms; relaxation from strictly positive to arbitrary real/masked weights with positive denominators; sharper $H_2=O(1)$ and $k=0$ corollaries; and a tape-global probabilistic relaxation).
2. **Six precision/hardening clarifications** that close potential adversarial misreadings (pairwise locality in both layers vs adaptive row-wise temperature, per-head vs post-sum quantization, explicit syntactic validity and ordered-pivot dependence of the Section 2 rule, explicit $M_a=\emptyset$ on input-dependent $O_{h,2}$ slots, $N\ge 16$ automatic cutoff, and a harmless `u` notation collision with `hybrid.md` §4).

---

## 1. Attack by Proof Component

### 1.1 Model, Scaling Invariance, Edge Regimes, and Corollaries (Section 1)

- **Positive row scaling invariance (line 22):** Multiplying row $i$ of head $h$ by $D_{ih}=\sum_{j=1}^N w_{ihj}>0$ multiplies any rank-$\le r_h$ fit by the invertible diagonal matrix $\operatorname{diag}(D_{ih})$, preserving both rank and the exact set of discrepant entries. Using **unnormalized** weights in Sections 2–4 is essential so that each column entry $A^h_{ij}=w_{ihj}$ depends only on receiver $i$'s record, sender $j$'s record, their addresses, and the public tape.
- **Subtle locality boundary:** A standard numerical softmax shift $s_{ihj}-\max_{j'} s_{ihj'}$ is a positive row scaling and preserves the hypothesis. By contrast, a row-dependent softmax *temperature* $T_i$ computed from all $N$ scores in row $i$ transforms $\exp(s_{ihj}/T_i)$ non-linearly and violates pairwise locality of unnormalized weights. Likewise, "Its score matrix is unrestricted" (line 7) for Layer 1 relies on `hybrid.md` $\to$ `actual.md` line 14 for pairwise dependence on $(x_r, r, x_j, j, \omega)$; both pairwise scores and pairwise values in Layer 1 are valid.
- **Full Boolean model & quantization boundary:** Arbitrary embeddings, positions, arbitrary row maps after Layer 1, full local Layer-1 record at the final decoder, and both Match3 index rules (strict and reuse) are all faithfully covered. Note that Layer 2 assumes **per-head** monotone quantization to $\le 2^{p_2}$ values before the decoder; summing heads *before* quantization produces degree-$H_2$ rational cuts rather than affine forms and is outside the literal affine-cut proof (though reachable via polynomial sign-pattern bounds).
- **Degenerate parameters ($r_h=0$, $k_h=0$, $R=0$, $K=0$, huge $H_2$, small $N$):**
  - Strictly positive weights with $r_h=0$ force $F^h=0$, hence $k_h\ge N-t$; if $t\le N/10$, $(1+K)^2 J^2 B \gg N$ immediately. Even if zero weights were allowed, every step of Sections 2–5 still holds at $R=0$ (0 unknowns, $1=(1+M)^0$ face pattern, $D=\emptyset$, $A=0$) and at $K=0$ (0 heavy slots, $S_a=A_a=\emptyset$, $|P_I|=1=2^0$).
  - Large $H_2$ introduces **no** hidden $+H_2$ bit overhead in (3) because per-head capacities $(\lfloor t k_h/u\rfloor, r_h)$ are fixed theorem parameters (heads with $r_h=0$ or $k_h=0$ contribute $0$ slots) and the face index is a single joint index across all heads.
  - Small $N<16$: since $H_i,m_i,p_i\ge 1$, $J\ge 4$ and $B\ge 4$, so $(1+K)^2 J^2 B\ge 16=\Omega(N)$ for all $N<16$; inside the contradiction branch $t=\lceil C_1 B\rceil \ge 4 C_1$ and $t\le N/10$ automatically force $N\gg 16$ (and $d\ge 256$ forces $n>10^8$).
- **Corollaries (lines 24–28):** For $p_i=O(\log N)$ and $W=H_1 m_1 p_1 + H_2 m_2 p_2$, we may assume $W\le N$ (else the bound is trivial), giving $L=O(\log N)$ and $J=\widetilde O(W)$. For $k_h\le k$, $r_h\le r$, $r\ge 1$: $1+K\le W(k+1)$, $B=\widetilde O(W^2 r(k+1)^2)$, so $(1+K)^2 J^2 B=\widetilde O(W^6 r(k+1)^4)$, yielding $W=\widetilde\Omega((N/(r(k+1)^4))^{1/6})$. For $H_2=O(1)$, $r(k+1)^2 W^3 + r(k+1)^4 W^2 = \widetilde\Omega(N)$, yielding $W=\widetilde\Omega((N/(r(k+1)^4))^{1/3})$ (and in fact the sharper $\min((N/(r(k+1)^2))^{1/3}, (N/(r(k+1)^4))^{1/2})$).

### 1.2 Deterministic Estimate for Any Subspace $V$ (Section 2)

- **Proof verification:** $U=V+\operatorname{colspan}(F)$ has $\dim(U)\le 2r$. Extracting $2u+1$ disjoint bases $B_1,\dots,B_{2u+1}$ of coordinate functionals $e_i|_U$ from remaining rows produces $|D|\le 2r(2u+1)$. If $w\in U$ has $w_{i^*}\ne 0$ for $i^*\notin D$, then $i^*$ remained available in every round $s$, so $e_{i^*}|_U\in \operatorname{span}\{e_i|_U : i\in B_s\}$ forces a nonzero coordinate of $w$ in every $B_s$ (hence $\ge 2u+1$ nonzeros in $D$; empty bases cannot occur when such a $w$ exists). Every bad column ($w=v_j-F_j$ nonzero outside $D$) has $\ge u+1$ true discrepancies in $D$, giving at most $|D|k/(u+1)\le 4rk$ bad columns and at most $4ruk$ flags outside $D$. Every other flag outside $D$ is a true discrepancy, giving (2) and at most $2r(2u+1)+4ru\le 10ur$ rows with $m_i>2k$ (and $\le 2r(2u+1)$ when $k=0$).
- **Why the $2k$ threshold is essential (not $k$):** Truncating at $k$ instead of $2k$ leaves $\sum_{i\notin D}(m_i-k)_+\le O(ruk)$ unable to divide by $k$, allowing $\Omega(ruk)$ rows outside $D$ to have $m_i=k+1>k$ and inflating $A$ and $B$ by an extra factor of $k$. Also, rows inside $D$ genuinely reach $m_i=\Theta(N)$ even at $r=1, k=0$ (verified in Test 1b).
- **Strengthening 1 (Exact factor-of-2 sharpening of Lemma (2)):**
  Let $f_{\text{in}}(j)$ and $f_{\text{out}}(j)$ be the flag counts of bad column $j$ inside and outside $D$. Since $f_{\text{in}}(j)+f_{\text{out}}(j)\le u$, the number of true discrepancies $d_j$ of column $j$ in $D$ satisfies
  \[
  d_j \ge (2u+1) - f_{\text{in}}(j) \ge u + 1 + f_{\text{out}}(j).
  \]
  Because $x\mapsto x/(u+1+x)$ increases on $[0,u]$, every bad column obeys $f_{\text{out}}(j)/d_j \le u/(2u+1)$. Summing over all bad columns gives
  \[
  \sum_{i\notin D}(m_i-k)_+ \le \frac{u}{2u+1} |D| k \le \frac{u}{2u+1}\cdot 2r(2u+1)k = 2ruk,
  \]
  and at most $2r(2u+1)+2ru = (6u+2)r \le 8ur$ rows satisfy $m_i>2k$. Test 1b constructs an explicit $(A,F,V)$ achieving excess $=2ruk$ to the exact integer ($20=2\cdot 1\cdot 2\cdot 5$).

### 1.3 Short Guess, Sparse-Vector Omission $O_{h,2}$, Ties, and Face Counting (Section 3)

- **Rank-dropping pivots:** Restricting the true fitted pivot basis $\{F^h_p\}$ from $[t]$ to $R_{h,1}=[t]\setminus O_{h,1}$ can strictly drop rank ($\dim V_h < \operatorname{rank}(F^h_{\text{nonheavy}})$). Because restriction is linear, $(F^h_j)_{R_{h,1}}\in V_h$ still holds for every nonheavy column $j$, and solving $P_{\bar S}c=(A_j)_{\bar S}$ with free variables set to zero handles dependent pivot columns cleanly (verified in Test 2).
- **Necessity and soundness of $O_{h,2}$:** On the correct guess, any chosen $v_j\in V_h$ satisfies $w=v_j-(F^h_j)_{R_{h,1}}\in V_h$ with $|\operatorname{supp}(w)|\le u+u=2u$, so $\operatorname{supp}(w)\subseteq O_{h,2}$. Because a basis of $\operatorname{span}\{w\in V_h:|\operatorname{supp}(w)|\le 2u\}$ can be chosen from those sparse vectors, $|O_{h,2}|\le 2ur_h$ and total ignored targets across all heads are $\le 3uR$. Test 2 demonstrates that **omitting $O_{h,2}$ is strictly necessary even under the honest minimum-weight lex rule `inc_lex`**: with 2-sparse vectors $e_0+e_1, e_0+e_2\in V_h$, `inc_lex` shifts discrepancies from rows $1,2$ onto row $0$, producing $3k_h > 2k_h$ flags on row $0$ on the **correct** guess!
- **Ties, singleton cells, defaults, and shifting face lists:**
  - Monotone quantizers with $\le 2^{p_2}$ reachable values extend to monotone partitions of $\mathbb R$ into $\le 2^{p_2}$ intervals (including singleton cells $\{\theta\}$) determined by $\le 2^{p_2}-1$ thresholds via ternary signs $\{-1,0,+1\}$.
  - For $M\le tH_2 + tH_2 m_2 2^{p_2}$ affine forms in $d\le R(m_2+1)$ unknowns, the realized ternary sign patterns number at most $(\sum_{i=0}^d\binom Mi)^2 \le (1+M)^{2d}$ for all $d\ge 0$ (including repeated/zero/constant/concurrent forms). Moreover, for $t\le N$ and $H_2,m_2,p_2\ge 1$, $1+tH_2+tH_2 m_2 2^{p_2}\le 2NH_2 m_2 2^{p_2}$, so $\log_2(1+M)\le L$ with constant $1$ (bit length $\lceil 2R(m_2+1)L\rceil \le 2(1+R)(m_2+1)L$).
  - On counterfactual supplied lists $(A_a)_a$, the affine system may become infeasible (no $c$ with all denominators $>0$) or shift its sorted face list so the same face index $\phi$ produces different signs. Fixed default $+1^t$ handles infeasible/out-of-range/invalid cases, and subset inversion (4) holds for arbitrary functions $f_I((A_a)_a)$ regardless of shifts (verified in Test 3).
  - *Hardening note:* Make explicit that syntactic validity forbids target indices or duplicates in heavy/pivot lists and keeps `pivots_h` disjoint from `heavy_h`, and that Section 2's deterministic rule is fixed as a function of the ordered pivot matrix $P$ (enumerating subsets by increasing size starting with $\emptyset$ is cleanest).

### 1.4 Signed Truncated Expansion $P_I$, Collapsing Bound (5), and $\gamma_2$ Bound (6) (Section 4)

- **Ignored rows & input-dependent $O_{h,2}$:** For any slot $a=(\tau,h,i)$ with $i$ ignored (in $O_{\tau,h,1}\cup O_{\tau,h,2}$, or ignored for any head on tape $\tau$), setting $M_a=\emptyset$ guarantees $|M_a|=0\le 2k_h$. Crucially, although $O_{\tau,h,2}$ depends on the **input**, it is determined solely by $V_{\tau,h}$, which depends only on the $t$ target records and $\le R$ pivot records — all already present in the common records of Fact 3! Therefore testing $[S_a\subseteq M_a]$ still uses only the common records plus $\bigcup_a S_a$. (Verified in `test_input_dependent_O2_expansion`.)
- **Fact 1 & Fact 2 (Equation (5)):** Splitting slots into $\mathcal G=\{a:|M_a|\le 2k_{h(a)}\}$ and $\mathcal B=\{a:|M_a|>2k_{h(a)}\}$, subset inversion collapses $\mathcal G$ identically to $(M_a)_{a\in\mathcal G}$ for any fixed $(A_a)_{a\in\mathcal B}$. Each bad slot $a\in\mathcal B$ contributes $\sum_{s=0}^{2k_h}\binom{|M_a|}{s}2^s \le (1+2N)^{2k_h}$ (which equals $1$ when $k_h=0$ even if $|M_a|>0$). With at most $10ur_h$ (sharpened: $8ur_h$) bad slots per $(\tau,h)$ and $\log_2(1+2N)<1.59\ell$, we get $|P_I|\le 2^{C b u \ell \sum_h r_h k_h}$ with explicit $C=32$ (sharpened: $C=26$).
- **Fact 3 (Equation (6)):** Expanding over all $S_a\subseteq\mathcal O$ with $|S_a|\le 2k_{h(a)}$ gives at most $\prod_{\tau,h,i}(1+2N)^{2k_h}=(1+2N)^{2bKt}$ terms, each bounded in $[-1,1]$ and determined by at most $a\le b(t+tK/u+R+2Kt)\le 3b(1+K)t$ tape-row first-layer records (using $u\ge 1$ and $R<4(1+R)\le B\le t$). Both Layer-1 models hold across $b$ distinct fixed tapes:
  - *Exact normalized means (Model A):* Disclosing $\le a$ input choice bits gives $\le 2^a$ rectangles; each coordinate interval (all 10 open/closed/half-open/singleton/unbounded/empty types, with exact ties) is a difference of $\le 2$ rank comparisons on ranks of length $\le tn+1\le N+2$, giving $\gamma_2\le 8N$ per interval and total $\gamma_2\le 2^a(2^{p_1}\cdot 8N)^{a H_1 m_1}\le 2^{4aJ}$.
  - *Internal floors (Model B):* 2-round deterministic partial-sum protocol uses $\le a + 2a H_1(m_1+1)(p_1+\ell+1)\le 5aJ$ bits $\implies \gamma_2\le 2^{5aJ}$.
  - Including the $(1+2N)^{2bKt}\le 2^{4bKt\ell}\le 2^{4bKtJ}$ expansion terms gives $\log_2\gamma_2(P_I)\le 19 b(1+K)t J$ (explicit $C'=19$).

### 1.5 The Square Trick, Quantifiers, and Exact Constants (Section 5)

- **Why squaring is necessary and why $P_I P_{I'}\ne P_{I\triangle I'}$:** Test 4 constructs explicit wrong-guess instances where $Q_z = -15 < 0$ (breaking any linear sum over guesses) and $P_{\{0\}}P_{\{1\}}=341\ne -19=P_{\{0,1\}}$, $P_I^2\gg 1=P_\emptyset$ (proving naive collapsing $Q_z^2\to Q_z$ is false).
- **Double-sum bound (8):** Writing $Q_z^2 = 2^{-2t}\sum_{I,I'} z_{I\triangle I'}\tau_{I\triangle I'} P_I P_{I'}$:
  - Pairs with $|I\triangle I'|<t/32$: non-asymptotic binomial entropy bound $\sum_{j=0}^{\lfloor \alpha t\rfloor}\binom tj\le 2^{H(\alpha)t}$ (exact for all $t\ge 1, \alpha\in(0,1/2]$) gives $\le 2^t\cdot 2^{H(1/32)t}$ pairs, each bounded by $2^{2A}$ via (5), contributing $\le 2^{2A-(1-H(1/32))t}$.
  - Pairs with $|I\triangle I'|\ge t/32$: submultiplicativity $\gamma_2(P_I P_{I'})\le \gamma_2(P_I)\gamma_2(P_{I'})\le 2^{dt/128}$ plus (7) (which holds for arbitrary real, non-Boolean $G$) yields $\le 2^{dt/128 - dt/64} = 2^{-dt/128}$.
- **Quantifier order & exact numerical constants (all verified in Test 5):**
  - Exact smallest odd $b$ giving per-target majority error $\le 0.01$ is **$b=47$** ($\Pr[\operatorname{Bin}(47,1/3)\ge 24]\approx 0.009003$; note $b=45$ gives $0.01082 > 0.01$).
  - Across $b$ tapes, at most $3buR\le t/64$ coordinates can change from the unmodified majority to the correct-guess candidate majority (even when ignored sets differ across tapes).
  - Unmodified majority disagrees with $\tau$ in expectation on $\le 0.02t$ coordinates. By Markov's inequality, $\Pr_{(x,y),\vec\omega}[\operatorname{dist}(g^{\text{corr}},\tau)\le t/8]\ge 1-0.02/(1/8-1/64) = 143/175 \approx 0.81714 > 0.8$.
  - Because $Q_{\vec D,z}^2\ge 0$ everywhere, on that event $\sum_{\vec D}\sum_{\operatorname{wt}(z)\le t/8} Q_{\vec D,z}^2\ge 1$ even though the hitting $(\vec D^*,z^*)$ depends on $(x,y)$ and $\vec\omega$.
  - Upper bound for each fixed $\vec\omega$ (and hence after averaging over $\vec\omega$ independent of $(x,y)$):
    \[
    2^{(H(1/32)+H(1/8)+1/16-1)t} + 2^{(H(1/8)+1/32-2)t}
    < 2^{-0.1933 t} + 2^{-1.4252 t} < 0.8,
    \]
    yielding contradiction. Explicit uniform constants $(b=47, C_0=256b=12032, C_1=64\cdot 32\cdot b(C_0+1))$ satisfy all three Section-5 inequalities across all edge regimes (Test 6).
  - Final deduction: either $t>N/10$ (so $B=\Omega(N)$), or $d<256$ (so $n=O(1)\implies (1+K)^2 J^2=\Omega(n)$), or $C'b(1+K)J>d/256=\Omega(\sqrt n)\implies (1+K)^2 J^2=\Omega(n)$. With $n=\Theta(N/t)$ and $t=O(B)$, all cases give $(1+K)^2 J^2 B=\Omega(N)$.

---

## 2. Audit of Every Import

| Import | Specific Ingredient Used | Audit Result | Notes / Subtle Points |
|---|---|---|---|
| `actual.md` §2 | Distinct-token quartic Match3 family ($M=N^4$, $t(2n+1)\le N$) | **Verified** | All $N$ tokens distinct mod $N^4$ for $N\ge 16$; $|s_1+s_2+s_3|\le 192N^2+3N<N^4$; strict and reuse index rules coincide. |
| `actual.md` §3 | Monotone quantizer extension & ternary face count $(1+M)^{2d}$ | **Verified** | Works for all $d\ge 0$ (including $d=0$), exact ties, singleton cells, repeated/zero/constant forms; $\log_2(1+M)\le L$ for $t\le N$. |
| `hybrid.md` §1 | Model conventions, positive integers $H_i,m_i,p_i\ge 1$ | **Verified** | Pairwise locality of Layer-1 scores/values and Layer-2 unnormalized weights inherited from `actual.md` line 14. |
| `hybrid.md` §3 + `sparse_layers.md` | First-layer $\gamma_2$ bound $\le 2^{C_1 a J}$ (Models A & B) | **Verified** | Extends verbatim to $a$ tape-row pairs across $b$ fixed tapes; explicit $C_1^{\text{hyb}}\le 5$; all 10 interval types + exact ties covered. |
| `hybrid.md` §4 + `sparse_layers.md` | Sherstov OR dual $\psi$, $\mu^{\otimes t}$, $\tau_i$, $d=\lfloor\sqrt{\lfloor n/4\rfloor}/20\rfloor$, Eq. (7) | **Verified** | Markov brothers gives $D\le 198/19950\approx 0.009925 < 0.04$ for **all** $m=\lfloor n/4\rfloor\ge 1$; Eq. (7) holds for arbitrary real non-Boolean $G$. Harmless notation collision: `hybrid.md` §4 calls $\lfloor n/4\rfloor$ by $u$, while `pivots.md` uses $u=\lceil C_0(1+K)\ell\rceil$. |
| `repetition.md` / `rigidity.md` | Cited only for comparison (Sections 1 & 6), not proof dependencies | **Checked** | Comparison claims in §§1, 6 are accurate. |

---

## 3. Genuine Strengthenings

1. **Factor-of-2 sharpening of Lemma (2):** $\sum_{i\notin D}(m_i-k)_+ \le 2ruk$ (tight to the exact integer!) and at most $(6u+2)r\le 8ur$ rows have $m_i>2k$ (Section 1.2 above).
2. **Per-head $u_h$ and Cauchy–Schwarz sharpening $B_{\text{sharp}}$:**
   - For any head $h$ with $k_h=0$, set $u_h=0$ (0 heavy columns, $O_{h,1}=O_{h,2}=\emptyset$, $v_j=A_j$ if $A_j\in V_h$ else $0$, always $0$ flags). This completely removes $k_h=0$ heads from the second term of $B$ (at $K=0$, $B$ drops from $(1+R)(m_2+1)L+\ell^2 R$ to $(1+R)(m_2+1)L$).
   - For heads with $r_h=0, k_h\ge 1$, set $u_h=\lceil 2C_0(1+K)\ell\rceil$ (0 pivot/discrepancy/flag-blowup cost).
   - For $\mathcal H_+=\{h:r_h\ge 1, k_h\ge 1\}$, set $S=\sum_{h\in\mathcal H_+}\sqrt{r_h k_h(k_h+1)}$ and $u_h=\lceil 2C_0\ell S\sqrt{k_h/(r_h(k_h+1))}\rceil$. This preserves all three Section-5 inequalities while replacing $B$ by
     \[
     B_{\text{sharp}} = (1+R)(m_2+1)L + \ell^2\left(\sum_{h:\,k_h\ge 1}\sqrt{r_h k_h(k_h+1)}\right)^2 + \ell\sum_{h:\,k_h\ge 1} r_h(k_h+1).
     \]
     By Cauchy–Schwarz, $S^2 \le K\sum_h r_h(k_h+1)$, with large strict gains on heterogeneous heads (e.g., an exact high-rank head plus a sparse-error low-rank head: $>10\times$ reduction in Test 6).
3. **Relaxation of strict positivity:** The proof works verbatim for **masked / nonnegative / arbitrary real** pairwise second-layer weights (e.g., causal or sliding-window attention) as long as actual denominators satisfy $D_{ih}>0$ (and likewise in Layer 1 Model A).
4. **Sharper corollaries:** For $H_2=O(1)$, $W=\widetilde\Omega(\min((N/(r(k+1)^2))^{1/3}, (N/(r(k+1)^4))^{1/2}))$; for $k=0$ with **unrestricted** $H_2$, $W=\widetilde\Omega((N/r)^{1/3})$.
5. **Tape-global probabilistic relaxation:** If the structural condition holds simultaneously on all inputs for a set of "good" tapes of probability $\ge 9/10$ (independent of the input), conditioning on good tapes keeps per-target error $\le 10/27<1/2$, so increasing the constant odd $b$ preserves (1). By contrast, a **per-input** structural failure probability $\delta$ does *not* pass through Equation (5) unless $\delta \ll (1+2N)^{-4bKt}$, because $|P_I|$ can blow up to $(1+2N)^{2bKt}$ on failing inputs.

---

## 4. Recommended Clarity Hardening Edits for `pivots.md`

1. State explicitly in Section 1 that Layer-1 scores/values and Layer-2 unnormalized weights are pairwise functions of the two rows' records and addresses (given the tape), clarifying why adaptive row-wise softmax temperature is excluded while score shifts are included.
2. Specify syntactic validity of descriptions (outside column indices, deduplicated/canonical lists, `pivots_h` disjoint from `heavy_h`) and note that Section 2's rule is fixed as a function of the ordered pivot matrix $P$ (enumerating subsets by increasing size starting with $\emptyset$).
3. State explicitly in Section 4 that $M_a=\emptyset$ for every row ignored in $O_{h,1}\cup O_{h,2}$ (and note that membership $[j\in M_a]$ remains testable from targets + pivots + sender $j$ because $O_{h,2}$ is determined by $V_h$).
4. Note explicitly that $R=0$ yields $1$ face (0 unknowns) and that $t\le N/10$ (with $t=\lceil C_1 B\rceil\ge 4C_1$) automatically ensures $N\ge 16$ for `actual.md` §2.
5. Note the exact Section-2 sharpening ($2ruk$ / $(6u+2)r$) and/or per-head $u_h$ strengthening ($B_{\text{sharp}}$).
6. Note that `pivots.md`'s $u$ is distinct from `hybrid.md` §4's $u=\lfloor n/4\rfloor$.

---

## 5. Adversarial Executable Tests

All tests live under `sprint/AB/PivotAudit/` and use exact rational arithmetic (`fractions.Fraction`):

- [test_pivots_adversarial.py](test_pivots_adversarial.py):
  - **Test 1:** 72 adversarial Section-2 Lemma trials ($r=0, k=0$, unrelated/planted/zero $V$, multiple tie-breakers); exact tightness construction achieving excess $=2ruk=20$; row in $D$ reaching $m_0=n_{\text{cols}}$.
  - **Test 2:** Rank-dropping pivots ($3\to 2$ after $O_{h,1}$); explicit failure of omitting $O_{h,2}$ under **both** adversarial `dec_lex` (13 flags) and honest `inc_lex` ($3k_h=6>2k_h=4$ flags on correct guess); exact recovery after $O_{h,2}$.
  - **Test 3:** Degenerate ternary face counts ($d=0,1,2$, zero/constant/repeated/concurrent forms, singleton cells) and shifting face lists with infeasible denominators inverting cleanly under (4).
  - **Test 4:** Multislot collapsing (including $k_h=0$ with nonempty $M_a$) and full expansion equivalence; explicit wrong-guess blowup ($\max|P_I|=31$), non-multiplicativity ($P_{\{0\}}P_{\{1\}}=341\ne -19=P_{\{0,1\}}$), strictly negative $Q_z=-15<0$, and exact $Q_z^2\ge 0$ double-sum identity.
  - **Test 5:** Imports & constants: 351 distinct-tag Match3 checks ($N=16..18$, strict & reuse); Layer-1 rank-bit $\gamma_2$ identity with ties; Equation (7) verified on a non-Boolean real matrix; Markov $D_{\max}=198/19950<0.04$; exact smallest odd $b=47$; Markov LB $=143/175>0.8$; square-trick exponents $(-0.1933, -1.4252)$ and non-asymptotic binomial entropy checks.
  - **Test 6:** Explicit uniform $(b,C_0,C_1)$ across 6 edge regimes ($R=0, K=0$, mixed, $H_2=100$); heterogeneous-head verification of $B_{\text{sharp}}/B_{\text{orig}}=0.0918$; Vandermonde logit-rank-1 full weight rank counterexample.
- [test_end_to_end_boolean.py](test_end_to_end_boolean.py):
  - Concrete two-layer Boolean network on all 64 distinct-token quartic inputs ($N=16, t=3, n=1$, $b=3$ tapes, $H_2=2$ heads with $(r_0,k_0)=(1,1)$ and $(r_1,k_1)=(1,0)$, exact ties, local Layer-1 record at decoder), executing Sections 2–5 end-to-end on both correct (64/64 exact, 4 brute-force Eq. (4) cross-checks) and adversarial wrong descriptions (17 bad-slot inputs, 100 $|P_I|>1$ blowups, 17 non-multiplicative inputs, 18 strictly negative $Q_z<0$ cases) plus input-dependent $O_{h,2}$ expansion check.
- Recorded run log: [tests.txt](tests.txt).
