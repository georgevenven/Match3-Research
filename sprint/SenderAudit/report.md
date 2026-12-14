# Independent Referee Audit: `sprint/sender_groups.md`

**Verdict: Sound (minor exposition nits only).** Read alongside [opposite.md](../opposite.md) and [curvature.md](../curvature.md), the proof of (1)–(2) and its stated consequences for [PosFree.lean](../../work/PosFree.lean) and [TraceWords.lean](../../work/TraceWords.lean) withstand adversarial stress-testing. Below are the step-by-step audit, minor nits, verification of the Lean consequences, a proved strengthening replacing $r^{2d}$ by $H^{2d}$ (improving $d \ge 4$ whenever $H \ll r$), and an analysis with concrete counterexamples for removing value spacing.

---

## 1. Line-by-Line Stress Test of `sender_groups.md`

### 1.1 Selecting reference groups before network tapes & subset retention (Sections 1–2)
- **Independence and averaging:** Let $\Omega_1=(G^{(1)}, R_1^{(1)},\dots,R_T^{(1)})$ and $\Omega_2=(G^{(2)}, R_1^{(2)},\dots,R_T^{(2)})$ be the independent i.i.d. draws on the two alphabets. For any fixed receiver $x\in\mathcal A_1$, tape $\omega$, and read $j$, $\Pr_{\Omega_2}[\text{exceptional}]\le p_* = O_d(\ell J^{-1/d}) + 2/(T+1) = O_d(1/(r\ell^8))$. Conditioning on $\Omega_1$ fixes both $G^{(1)}$ and the $\le (f+1)T$ public slots $P^{(1)}$, so $\mathbb E[A_1]\le O_d(\ell^{-8})$ and $\mathbb E[P_1/T]\le O_{d,f}(\ell^{-8})$. Symmetrically for $A_2, P_2/T$. Averaging fixes $(\Omega_1,\Omega_2)$ **before** the network tape, private strings, and counts.
- **Repeated group draws & $B_G \not\subseteq A, B$:** Even if $G^{(1)} = R_t^{(1)}$, only the $\le (f+1)T$ representatives $P^{(1)}$ are removed from the retained half of $G^{(1)}$, leaving $\ge k/2 - (f+1)T = \Omega(L/J)$ labels (since $JT \le JT^2 = o(N^4)$). Crucially, exceptionality in Section 3 is tested against the **full** original group $G$ and its full basis $B_G$, which are public; nonexceptionality for $G$ automatically implies dominance and $\Delta$-margin on any subset $B \subseteq G$ even when $B_G \not\subseteq B$.
- **Exchangeability with unequal $|B_G|$ and score ties:** Tagging each slot with its group index $t \in \{0,\dots,T\}$ and assigning i.i.d. continuous priorities makes the $T+1$ tuples $(G_t, \text{priorities}_t)$ exchangeable regardless of unequal lengths $|B_{G_t}|\in\{1,\dots,f+1\}$ or repeated draws $G_t = G_{t'}$. If $0 \notin \{t_0, t_1\}$, then for *every* fixed tie-breaking order on public slots: (i) if top-scoring public slots have mixed values, $s_0$ and $s_1$ both have top score $M_{\text{all}}$ and no $b \in B_{G_0}$ exceeds $M_{\text{all}}$; (ii) otherwise all top-scoring public slots share $v_{a^*}$, so $v_{s_0}=v_{a^*}$ and $s_h(x, s_1)\ge s_h(x, b^*)\ge s_h(x, b)$ for every $b \in B_{G_0}$ with $v_b \ne v_{s_0}$.

### 1.2 Correlated active senders, public receivers, and uncentered bases (Sections 2–3)
- **Correlated active senders:** Unlike [opposite.md](../opposite.md), no private slots are revealed. Every active private sender on Bob's side lies in $B \subseteq G^{(2)}$, so nonexceptionality holds uniformly across arbitrary correlated choices of $Y \in \{0,1\}^n$. The small-spread basis ($u(y)-u(t)$) and the uncentered Taylor basis ($u(y)^\alpha, u(y)^\alpha v_y$) depend only on the *set* of occupied private symbols (fixed for fixed $(X,Y)$), never on the random multiplicities $c_i \ge 0$ (since $1+c_i \ge 1$).
- **Public receivers:** Every public slot in $P^{(1)}$ is assigned to Alice (and $P^{(2)}$ to Bob), with duplicate symbols kept as distinct formal slots. Their expected exceptional reads are bounded by $P_1 + P_2 = O_{d,f}(T\ell^{-8})$. In Section 4, total candidate receivers are $4n + |P^{(1)}| + |P^{(2)}| \le 4n + 2(f+1)T = O(n)$ for large $N$ because $T = \lceil r\ell^8 \rceil$ and $n = \lceil c_0(C + r\ell^{c_1}) \rceil$ with $c_1 > 10$.
- **Adaptive naming of unresolved cuts:** Alice tests all $2n + |P^{(1)}|$ of her candidate receivers and names unresolved triples $(x, j, \theta)$ to Bob. Although the named list depends on $(X,Y)$, each repair comparison ranks $A(X)$ and $-B(Y)$ in the full public $2^n$ universe using fresh public coins independent of earlier messages, so conditional error per comparison stays $\le N^{-c}$.
- **Count-cube curvature independence:** An unresolved cut implies $|S(c)| \le 2 N^{-4a-14} R_\theta$, which deterministically implies $|f(c) - \theta| \le G N^{-2a-6}$ independent of how Bob's moments were rounded. Duplicate formal slots preserve $\sum u_i = 0$ (constant target fill) and the 5-direction planar-basis lemma of [curvature.md](../curvature.md), so the $N^{o(1)}/(b+1)$ count-cube bound applies unconditionally on fixed $(X,Y)$ and tape.

### 1.3 Arithmetic, edge cases, phase order, and growing head count $H$
- **Tag arithmetic:** With $L=\lfloor M/100\rfloor$, alphabets $4L+[0,L)$ and $12L+[0,L)$, target $-16L-t\bmod M$ ($0\le t < 2L$), all 6 triple-sum combinations involving the target have signed sums strictly inside $(-54L, 10L)\subset(-M,M)$, vanishing $\bmod M$ iff one symbol from each alphabet has offsets summing to $t$ (all 3 symbols automatically distinct, working for both index conventions for all $N \ge 4$).
- **Nonexceptional edge cases (Section 3, line 72):**
  - If $s_1$ exists but scores strictly below $G$, constancy of sign and the spanning property force $v_y = v_{s_0}$ for all $y \in G$; using $s_0$ alone gives $|e^{s_h(x,s_0)} P_l(s_h(x,y)-s_h(x,s_0))(v_y-\theta)| \le 2 R_\theta$ (or drop at cost $\le e^{-\Delta} R_\theta$).
  - If $s_0$ is $> \Delta$ above $G$ while $s_1$ dominates $G$ within $\Delta$, centering at $s_1$ still obeys the $8N^{2a}R_\theta$ bound whether $v_{s_0}=\theta$ or $v_{s_1}=\theta$.
  - If $R_\theta = 0$, then $s_1$ cannot exist (else $|v_{s_0}-v_{s_1}|>0$ gives $R_\theta>0$) and $v_y = v_{s_0} = \theta$ for all $y \in G$; Bob's contribution and error radius are identically $0$, so Alice's exact local sum settles the cut.
- **Parameter arithmetic & phase order:** $J = \lceil (r\ell^{10})^d\rceil$, $T = \lceil r\ell^8\rceil$, $n = \lceil c_0(C + r\ell^{c_1})\rceil$. Under (1), $J^2 n = O(r^{2d}(C+r)\ell^{20d+c_1}) = o(N^4)$, $JT^2 = O(r^{d+2}\ell^{10d+16}) \le O(r^{2d}(C+r)\ell^{10d+16}) = o(N^4)$ ($d+2 \le 2d+1$ for $d\ge 1$), $S = O(n) = o(N)$, expected exceptional cost $O_{a,d,f}((n+T)\ell^{-8}\cdot \ell^3) = O_{a,d,f}(n\ell^{-5}) = o(n)$, and expected repair cost $N^{o(1)}rnS/N = o(n)$. Constants choose non-circularly: $(a,d,f,\eta,c_{\text{disj}}) \to (\text{comparison } c, \text{Taylor/partition constants}) \to c_1 > \max(10, d+6) \to c_0 \to N$.
- **Growing head count $H \le r$:** Because $u(y)\in\mathbb R^d$ is shared across all heads, the small-spread basis of $u(y)-u(t)$ has size $\le d$ per side (cost $O(d\ell)$ total, or $O(Hd\ell)\le O(rd\ell)$ per head), small-spread HKLM point location uses $p = O_{a,d}(r\ell^d)$ statistics at cost $O_{a,d}(r\ell^{d+5})$, target reads cost $O_a(r\ell^3)$, and uncentered Taylor bases cost $O_{a,d}(r\ell^{d+1})$. Every cost depends on $H$ at most via $r$, with no hidden blow-up as $H$ grows.
- **Minor exposition nits (non-fatal):**
  1. Line 13–20: (1) implicitly requires $H \ge 1$ (hence $r \ge 1$); if $r=0$ were allowed, (1) would become $0 \le N^{1-\eta}$ trivially. (Stating $H \ge 1$ explicitly as in [opposite.md](../opposite.md) closes this.)
  2. Line 66: The $O_a(\ell^3)$ per-exceptional-read cost also depends on the fixed comparison-error exponent $c$ (harmless since $c=4$ is a universal constant).

---

## 2. Verification of Consequences for `work/PosFree.lean` and `work/TraceWords.lean`

All claims in line 28 of [sender_groups.md](../sender_groups.md) are accurate:
1. **Bilinear score and affine values (`PosFree.lean`):** In `PosFree.Model F H` with width $m = |F|$, `score A h (embed x) (embed y) = ∑ a, project (embed x) (A.Q h a) * project (embed y) (A.K h a) = q_h(x) · embed(y)` where $q_h(x)_c = \sum_a \mathrm{project}(\mathrm{embed}(x), Q_{h,a}) K_{h,a,c}$. Taking $u = z = \mathrm{embed}$ gives $d = f = m$, even when $Q, K, V$ depend on the network tape. The primitive `PosFree.outputGrid R` applies `Grid.q R` ($\epsilon = R^{-192}$, offset $0$) to the exact softmax mean, matching the first-layer read model.
2. **Last-layer cost and `PosFree.cost`:** Under `TraceWords.Fits S (outputGrid R) T N (N^4)` with $|S| \le 2^p$ ($p \ge 1$), `Grid.q R` is monotone right-continuous so each `q R (mean) >= s` ($s \in S$) is an exact threshold test on the softmax mean. Binary search over $S$ takes $\le p$ rank comparisons per coordinate, giving $C = O(1 + H m p \log^2(2N))$ (for $Hmp \le N$; otherwise the bound is already trivial). At $D=2$ with fixed $m$, $C+r = O(mpHD \log^2(2N))$, so (2) applies to `PosFree.cost T p = mpHD` up to $\log$ factors.
3. **Honest caveats confirmed:**
   - `TraceWords.Fits` constrains values only to a `Finset ℝ` of size $\le 2^p$; as our finite test exhibits, a 4-element set ($p=2$) can violate both the range bound $\le N^a R^{-192}$ and the spacing bound $\ge N^{-a} R^{-192}$.
   - `PosFree.fixed R` (`FullHead.head R`) floors each exponential, each normalized weight `e j / Z`, and each product; `sender_groups.md` accurately states it does not cover `fixed R`.

---

## 3. Improving the Exponent for $d \ge 4$: Upgrading $r^{2d}$ to $H^{2d}$

### Theorem (Head-Count Strengthening)
Under the exact hypotheses of [sender_groups.md](../sender_groups.md) with $H \ge 1$ first-layer heads and $r \ge H$ scalar reads, for every fixed $\eta > 0$ the inequalities
$$r(C+r) \le N^{1-\eta}, \qquad H^{2d}(C+r) \le N^{4-\eta} \tag{1'}$$
are incompatible for all sufficiently large $N$. In particular, for **every fixed $d \ge 1$** (including $d \ge 4$), whenever $H \le N^{7/(4d) - \text{const}}$ (e.g., $H = N^{o(1)}$ with arbitrarily many value reads $r$ per head), we recover the full square-root bound $C + r \ge N^{1/2 - o(1)}$.

### Proof Sketch (3 Changes to `sender_groups.md`)
1. **Per-head greedy $(f+1)$-basis:** Set $T = \lceil H\ell^8\rceil$ and $J = \lceil (H\ell^{10})^d\rceil$. For a fixed receiver $x$, tape, and **head** $h \in [H]$, sort the public sender slots by decreasing $s_h(x, \cdot)$ and greedily extract a basis $s_0, \dots, s_{m-1}$ ($m \le f+1$) of $(1, z(s)) \in \mathbb R^{f+1}$. Call $(x, h)$ exceptional if:
   - (E1) $s_h(x, s_i) - s_h(x, y)$ changes ternary sign at $0$ or $\Delta$ on $G$ for some $i < m$; or
   - (E2) some $b \in B_G$ satisfies $(1, z(b)) \notin \operatorname{span}\{(1, z(s)) : s \text{ public},\ s_h(x, s) \ge s_h(x, b)\}$.
   By the Partition Lemma on $\le 2(f+1)$ affine tests and exchangeability of the $T+1$ groups in the combined greedy basis (which selects $\le f+1$ group indices), $p_{\text{head}} = O_{d,f}(\ell J^{-1/d}) + \frac{f+1}{T+1} = O_{d,f}(1/(H\ell^8))$. Crucially, (E2) is tie-order independent, and nonexceptionality of $(x, h)$ simultaneously guarantees dominance of $s_0$ and of the first greedy basis element $s_k$ with $v_{s_k} \ne v_{s_0}$ for **every** affine value projection $v_y = c_0 + c\cdot z(y)$ of head $h$.
2. **$(f+1)$-dimensional HKLM resolution per exceptional head:** All $r_h$ reads of an exceptional head $(x, h)$ are linear forms on the single $(f+1)$-dimensional additive vector $V(x,h) = (\sum m_i e^{s_h(x,y_i)}, \sum m_i e^{s_h(x,y_i)} z_1(y_i), \dots, \sum m_i e^{s_h(x,y_i)} z_f(y_i))$. Applying HKLM Theorem 1.5 (amplified to error $N^{-3}$ by $O(\ell)$ repetitions) resolves all $r_h$ reads simultaneously in $O_{a,f}(\ell^4)$ bits per exceptional head, independent of $r_h$. Expected total exceptional cost across all $O_f(n+T)$ receivers is $O_{a,d,f}((n+T)\ell^{-8}\cdot \ell^4) = O_{a,d,f}(n\ell^{-4}) = o(n)$.
3. **One shared uncentered Taylor basis:** Bob sends a single maximum-volume basis of the $(f+1)\binom{d+l}{d}$ features $\{u(y)^\alpha, u(y)^\alpha z_k(y)\}_{|\alpha|\le l}$ for all heads and reads simultaneously, dropping large-spread nonexceptional communication from $O_{a,d}(r\ell^{d+1})$ to $O_{a,d,f}(\ell^{d+1})$ bits total. Then $J^2 n + JT^2 = o(N^4)$ follows from $H^{2d}(C+r) \le N^{4-\eta}$.

### Barrier when $H = \Theta(r)$ and $d \ge 4$
When $H = \Theta(r)$ (as in `PosFree.Model` with fixed $m = d$), beating $4/(2d+1)$ in this framework faces two tight barriers: (i) $J = \Omega(H^d)$ is geometrically optimal for affine partitions in $\mathbb R^d$ (Matoušek lower bound), and (ii) for a generic/random embedding $u:[M]\to\mathbb R^d$, any two localized groups $G^{(1)}, G^{(2)}$ of size $L/(2J)$ behave like independent random subsets, so $\max_t |\{(a,b)\in G^{(1)}\times G^{(2)} : a+b=t\}| = \Theta(L/J^2)$, forcing $J^2 n = o(N^4)$. Using $g$ groups per side increases the matching by $g^2$ but multiplies per-receiver exceptional probability by $g$, forcing $J \propto (gH)^d$ and losing $g^{2d-2}$ for $d \ge 2$.

---

## 4. Removing Minimum Value Spacing: Partial Positive Result and Counterexamples

1. **Positive mechanism (small internal private spread $\le \Delta$):** Using the already-exchanged $\le d$ basis of Bob's occupied differences $u(y)-u(b_0)$, Alice can publicly test whether $\max_{y,y' \in B_{\text{occ}}} |s_h(x, y) - s_h(x, y')| \le \Delta$. Whenever this holds, Alice centers $P_l$ at $s_* = s_h(x, b_0) + \Delta/2$ and sets $R^{\text{priv}}_\theta := \max_{j=1}^m W_{y_j}|v_{y_j}-\theta|$ over Bob's named Taylor basis columns $y_1,\dots,y_m \in B_{\text{occ}}$. Since every $y_j$ is an *actual occupied sender*, $R^{\text{priv}}_\theta / W_{\max} \le (N+1)G + |f-\theta|$ directly, and the degree-$0$ span property gives $\max_{y\in B_{\text{occ}}} W_y|v_y-\theta| \le t_0 e^\Delta R^{\text{priv}}_\theta$. Choosing $\xi = e^{-2\Delta} N^{-4a-20}$ works with **zero value spacing and zero public references**.
2. **Obstruction in the general arbitrary-spread case (two counterexamples):**
   - *Counterexample 1 (Reference-gap obstruction to unshifted Taylor):* Take $d=f=1$, $u(y)=1000y$, $z(y)=(-1)^y e^{-1000y}$ (value range $\le 2$, no minimum spacing), $q_h(x)=1$, $\theta=0$. Every public reference and private sender has $|W_y(v_y-\theta)| = 1 = R_\theta$, so private groups cannot be dropped, yet every public reference sits at score distance $\ge 1000 J/T \gg \Delta$ from $G_0$, preventing ordinary-score Taylor expansion. Unlike [opposite.md, Section 5](../opposite.md), shifting by $\log|v_y - v_{s_0}|$ fails here because partitioning senders makes $\log|v_y - v_{s_0}|$ non-affine in $(u(y), z(y))$ and dependent on both the receiver-chosen $s_0(x)$ and the tape-dependent projection $v$.
   - *Counterexample 2 (Basis-dominance obstruction):* Even using a maximum-volume basis $B_G$ of $(1, u(y), z(y))$ (which does give $|v_y - v_{s_0}| \le (f+1)\max_{b\in B_G}|v_b - v_{s_0}|$), 4-point rectangles $G_j = \{1000j, 1000j+500\}\times\{e^{-1000j-500}, e^{-1000j}\}$ allow the max-volume basis $\{A_j, B_j, D_j\}$ to have $M = e^s v \le 1$ while omitting $C_j$ with $M(C_j) = e^{500}$, with no affine test at $s_0, s_1, v_{s_0}, v_{s_1}$ cutting $G_j$ for any $j < j_{\max}$.

---

## 5. Finite Verification Suite

All 7 independent finite stress tests in [test_sender_audit.py](test_sender_audit.py) pass:
- Tag arithmetic ($4L, 12L, -16L-t\bmod N^4$, $N \in \{4,5,6,7\}$) and non-disjointness with duplicate public slots.
- Exchangeability under heavy ties, unequal $|B_G|$, reversed tie-breaking, tight distinct-score regime, and greedy $(f+1)$-basis (E2).
- Nonexceptional edge cases ($s_1$ below $G$, $v_{s_0}=\theta$, $v_{s_1}=\theta$), exact 80-digit ill-conditioned uncentered max-volume Taylor basis ($|\alpha_j|\le 1$, $|\beta_j|\le N$), and the private no-spacing bound ($10^{-50}$ value gaps).
- Curvature 5-direction lemma with duplicate formal slots and $w_{\min}=10^{-80}$, plus $4\times 4$ integer determinant rigidity.
- Simultaneous dominance of 50 affine reads per head by a single greedy $(f+1)$-basis.
- Numerical verification of both no-value-spacing counterexamples.
- Exact `PosFree.lean` bilinear score absorption and `TraceWords.lean` range/spacing non-implication.
