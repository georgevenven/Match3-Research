# Adversarial Review: Random-Input GT-Coupling & Simultaneous Alternate Inputs

Audited sources:
- Prompt claim & [`sprint/gt-product.md`](../gt-product.md)
- [`sprint/first-state.md`](../first-state.md), [`sprint/direct-product.md`](../direct-product.md), [`sprint/GTReview/REPORT.md`](../GTReview/REPORT.md)
- Verification & adversarial control suite: [`sprint/FreshReview/verify_fresh_review.py`](verify_fresh_review.py) (log: [`sprint/FreshReview/verify_output.txt`](verify_output.txt))

---

## 1. Overall Verdict

- **Core single-target coupling & position-free all-$N$-distinct corollary ($h \le cN$): SOUND**, and in fact **stronger than stated**:
  1. Conditionally on **any** disjoint control vector $(c,d) \in \{00,01,10\}^n$, the realized vector $X$ is **exact** $\mathrm{Unif}(\mathbb{Z}_{N^4}^N)$ (independent of $(c,d)$).
  2. For a fixed target $i$ and fixed $k$-set $S$, disclosing each $X_j$ ($j \in S$) costs **1 bit** (not $\log N$), and $\sum_{k \le cN}\binom{N}{k} \le 2^{H_2(c)N}$, so for $t=1$ the theorem holds for **$h = O(Hmp + 1)$** (no $\log N$ term needed in $h$).
  3. Because the median-split GT bound in `gt-product.md` (lines 34–44) bounds $\Delta(E)$ for an **arbitrary union of leaves** of a single depth-$kh$ GT tree without a $2^{kh}$ factor, labeling all leaves with $\mu_1(E_\ell)=0$ as accepting directly yields $\mu_0(E) \le 100^{kh} L_{n''}$.
  4. The alternate-input theorem itself is purely a property of the deterministic first-layer map (it needs neither Boolean outputs nor exactness nor position-freeness; those enter only in the corollary).
- **Generalizations & subtle points**: Five hidden flaws/overclaims require fixes or parameter tightening (§2), both open questions have sharp answers (§3), and a much simpler proof bypasses Klauck/Razborov completely for the position-free corollary (§4).

---

## 2. Hidden Flaws, Edge Cases & Exact Fixes

1. **Global uniqueness vs. target-only uniqueness (statement gap)**:
   - The position-free corollary ($s_1(i) = s_1(j) \implies \mathrm{out}(i) = \mathrm{out}(j)$) requires $X'$ to be **NO at $j$** as well as YES at $i$. Saying only "one hit triple at target $i$" is insufficient unless $X'$ has **no other hit triple anywhere**.
   - *Fix*: Because marking freezes every pair touching *any* unintended triple/equality among all choices in $T$ (not just triples containing $X_i$), when $X$ is globally NO and distinct, $X'$ actually has **one unique hit triple globally**, namely $\{i, u_r, v_r\}$ with $u_r, v_r \notin F$. State this explicitly.

2. **The $z = X_{i_\ell}$ marking catastrophe (fatal for $\binom{N}{t}$ union bounds)**:
   - If any single unused choice $z \neq X_{i_\ell}$ equals $X_{i_\ell}$ (prob $\Theta(N/N^4) = \Theta(1/N^3)$), then $\{A_{\ell,s,1}, B_{\ell,s,1}, z\}$ sums to $0$ for **all** $r$ pairs in block $\ell$. Naive marking marks all $r$ pairs at once. For $t=1$ this survives union bound over $N$ targets ($N \cdot O(1/N^3) = O(1/N^2)$), and even Markov on $\mathbb{E}[M_i] = O(1/N)$ gives $O(1/N)$ across all $i$. However, for arbitrary subsets $I \in \binom{[N]}{t}$ ($t \ge 4$), $\binom{N}{t} \cdot N^{-3} \gg 1$ blows up.
   - *Fix (Refined Marking)*: Condition on the single global event $\{X \text{ is NO and distinct}\}$ (prob $1 - O(1/N)$, outside any union bound over $I$). Step 1: mark only the **single pair** owning any choice $z \in \{X_{i_1},\dots,X_{i_t}, X_w\}$ (not the $r$ pairs of block $\ell$); freezing that pair to its actual value in $X$ guarantees $z$ never appears in $X'$. Step 2: among remaining pairs, no choice equals any $X_{i_\ell}$, so every remaining unintended triple/equality involves a fresh uniform variable in each pair it touches. Greedily extracting $m_2$ events $e_1,\dots,e_{m_2}$ with $p_1 < \dots < p_{m_2}$ in $B_\ell$ and $p_j \in e_j \setminus (e_1 \cup \dots \cup e_{j-1})$ (so $e_a$ never touches any $p_b$ for $b > a$) and exposing $p_1,\dots,p_{m_2}$ in forward order gives:
     $$\Pr[|M_I \cap B_\ell| \ge c_0 r] \le \left(\frac{O(1)}{c_0 N^2}\right)^{c_0 r/3} = 2^{-\Omega((N/t)\log N)}.$$

3. **"Arbitrary #hits" is false beyond $q \le c_0 N$**:
   - Klauck Lemma 5 requires $q \le \gamma n''/2 = c_0 N$ (for which $1 \le q \le c_0 N$ can even be union-bounded simultaneously).
   - *Adversarial counterexample*: For $q = m' - t + 1$ ($m' = n''/4$), the depth-$2t$ test $a_1=\dots=a_t=0 \wedge b_1=\dots=b_t=1$ forces $|a \cap b| \le m' - t < q$ (so $\mu_q = 0$) while maintaining $\mu_0 = \Omega(4^{-t})$ (`verify_fresh_review.py`, Test 4).

4. **Hidden $\log r$ loss in $t$-block `gt-product.md` bound (breaks $t = O(\sqrt{N})$ to $O(\sqrt{N/\log N})$)**:
   - Coordinatewise corruption along $w \le t$ active blocks gives $\Delta_p(R) := \mu_{\vec 0}(R) - (3/2)^w \mu_p(R) \le 2(3/2)^w 2^{-\gamma r''}$ ($r'' \approx N/(2t)$).
   - However, applying `gt-product.md`'s $(r''+1)^3$ (or sharp Stirling $(r'')^{1/4}$) small-rectangle factor independently to all $t$ blocks inflates $L_{t,r''}$ by $2^{\Omega(t \log r'')}$, forcing $t \log r'' \ll N/t$, i.e. $t = O(\sqrt{N/\log N})$.
   - *Fix restoring $t = O(\sqrt{N})$*: Let $T_{KG}$ be the normalized Kneser operator on $\binom{[4m]}{m}$ and $L_{BL}$ the Bernoulli–Laplace swap Laplacian. Both diagonalize in the Johnson eigenspaces $V_0 \oplus \dots \oplus V_m$ with $|\lambda_j(T_{KG})| \le 3^{-j}$ (Lovász 1979) and $\mu_j(L_{BL}) = \frac{j(4m+1-j)}{3m^2} \le \frac{5}{3m} j$. Choosing $s_1 = \frac{3\ln 3}{10} m$ gives $\|e^{2s_1 L_{BL}} T_{KG}\|_{2 \to 2} \le 1$, so by Lee–Yau (1998) / Gao–Quastel (2003) ($\rho_{LS}(L_{BL}) \ge c_{LY}/m$) and Gross's theorem:
     $$\langle u, T_{KG} v \rangle = \langle e^{-s_1 L_{BL}} u, (e^{2s_1 L_{BL}} T_{KG}) e^{-s_1 L_{BL}} v \rangle \le \|u\|_p \|v\|_p$$
     with an absolute constant $p = 1 + e^{-2\rho_{LS} s_1} < 2$ and **leading constant $1$** (independent of $m$). This tensorizes across $t$ blocks with factor $1^t = 1$, giving $L_{t,r''} = 2^{O(t) - c_1 \gamma r''}$ and full **$t = O(\sqrt{N})$**.

5. **$t$-block cost budget and forbidden-set shrinkage**:
   - The $t$-block error decays as $2^{-\Omega(N/t)}$, **not** $2^{-\Omega(N)}$. Thus:
     - Cost budget must shrink to **$kh \le c N/t$** (and $k \log(eN/k) \le c N/t$ for the union bound over $S$). *Adversarial control 4*: a single depth-$(r+1)$ state reading block 1 kills all patterns with $p_1 = 1$.
     - Forbidden set shrinks to $|F| \le c N / (t \log(et))$ (and $|F \cap B_\ell| \le c r$). *Adversarial control 5*: an arbitrary $F$ of size $N/t$ wipes out block 1 completely.

---

## 3. Open Questions

1. **Arbitrary subsets of $t = c\sqrt{N/\log N}$ targets**: **YES.**
   - Using Refined Marking (tail $2^{-\Omega((N/t)\log N)}$) + coordinatewise corruption (error $2^{O(kh + t\log r) - \Omega(N/t)}$, even without Lee–Yau!), union bounding over all $\binom{N}{t} \le 2^{t\log_2 N}$ target subsets, all $2^t$ patterns, all $k$-sets $S$ ($kh \le c N/t$, $h = O(Hmp + \log N)$), and all $|F| \le c N/(t\log N)$ succeeds with failure $2^{-\Omega(\sqrt{N\log N})}$ (plus the single $O(1/N)$ global NO/distinct failure).

2. **Randomized extension**: **Nuanced (NO for constant error $\varepsilon = 1/3$, YES for $\varepsilon = o(1/N^2)$ and per-pair)**:
   - *Structural layer-1 claim*: Holds unchanged for every fixed random tape $R$.
   - *Adversarial control 6 ($h_R$-min-2)*: A position-free randomized solver using 1 attention head ($s(x,y)=C\mathbf{1}[h_R(y)<h_R(x)]$, $h = O(\log N)$) merges the two smallest-$h_R$ tokens with **probability 1** on every input and tape $R$, yet errs with probability $\le 6t/N$ on every input with $\le t$ hit triples. Hence **no** $o(N)$-triple coupling can rule out prob-1 merging at constant $\varepsilon$.
   - *Adversarial control 7 ($H=0$ local random drop)*: Drop each residue into $\bot$ iid with prob $1/(10N)$; worst-case error $\le 1/10$ on **all** inputs (even $N$ YES rows), yet merges $\ge 2$ states on random NO inputs with constant prob $\approx 0.0047$ (or with prob $1/3$ collapse all states to $\bot$: error $1/3$, merge prob $1/3$).
   - *Positive randomized bounds*: Taking $\mathbb{E}_R$ of $\mu_0(E_{i,j}^{(R)}) \le \frac{3}{2}\mu_1(E_{i,j}^{(R)}) + 100^{2h} L_{n''}$ gives $\Pr_{X,R}[s_1^{(R)}(i)=s_1^{(R)}(j)] \le \frac{3}{2}\varepsilon + O(1/N^3) + 2^{-\Omega(N)}$ per fixed pair $(i,j)$ (tight up to $3/2$). Union-bounding over $\binom{N}{2}$ pairs proves all $N$ first states distinct w.h.p. whenever **$\varepsilon = o(1/N^2)$** (achievable by $O(\log N)$ amplification, still $h \le cN$). For $t$ blocks, $\mathbb{E}_R[\mu_{\vec 0}(E_{\text{bad}}^{(R)})] \le (3/2)^w \varepsilon + 2^{O(kh+t)-\Omega(N/t)}$ requires $\varepsilon \ll (2/3)^w$.

---

## 4. Simpler Alternative Argument (No Klauck, No Razborov, No Multinomial Conditioning)

If we relax "exact 1 hit triple" to "**at least 1 hit triple** (every triple in $X'$ contains $i$ and avoids $F$)"—which **already implies** the position-free all-$N$-distinct corollary for $h \le cN$—every bad leaf is completely disjoint ($E_\ell \subseteq \mathrm{DISJ}$). Directly on iid $\pi^{\otimes n'}$ ($00:\frac12, 01:\frac14, 10:\frac14$):
1. Injectivity of $(a,b) \mapsto a \cup b$ on any disjoint rectangle $A \times B$ gives in one line:
   $$\pi^{\otimes n'}(A \times B) = 2^{-n'}\sum_{(a,b)\in A\times B} 2^{-|a\cup b|} \le 2^{-n'}(3/2)^{n'} = (3/4)^{n'}.$$
2. Mix ($1/5, 4/5$) with the $L_{4/3} \to L_4$ bound $\pi^{\otimes n'}(A \times B) \le (ab)^{3/4}$ to get $(3/4)^{n'/5}(ab)^{3/5}$ (zero polynomial factors, zero count-conditioning, zero random subsets).
3. Run weighted median-split on $\mathrm{Bern}(1/4)^{\otimes n'}$, peeling off any single row of mass $\ge a/3$ (singleton $\cap E$ is a rectangle, costing $1/C + (2/3)^{3/5} < 1$; balanced split costs $2/C + (2/3)^{1/10} < 1$ for $C=60$).

Note: Control 3 (`verify_fresh_review.py`) shows that vanishing on $\mu_1$ does not imply vanishing on $\mu_2$, so **exact** hit counts genuinely require Razborov (1992) ($q=1$) or Klauck (2010) ($q \le c_0 N$).

---

## 5. Independent Literature

- **Razborov (1992)**, *On the distributional complexity of disjointness*, TCS 106(2):385–390 (Fact 6: $\mu_0 - \frac32\mu_1 \le 2^{-\gamma n}$, all that $q=1$ and coordinatewise corruption need).
- **Klauck (STOC 2010, `arXiv:0908.2940`)**, *A Strong Direct Product Theorem for Disjointness* (Lemma 5 for $q \le \gamma n/2$).
- **Chattopadhyay–Lovett–Vinyals (CCC 2019, LIPIcs 14)**, *Equality Alone Does Not Simulate Randomness* (median-split GT potential).
- **Lee–Yau (1998)**, *Ann. Probab.* 26(4):1855–1873 & **Gao–Quastel (2003)**, *Ann. Probab.* 31(4):2183–2211 (Bernoulli–Laplace $\rho_{LS} = \Omega(1/m)$); **Lovász (1979)** (Kneser eigenvalues).
- **Krajíček (1998)** & **Bonet–Pitassi–Raz (1997)** (real/GT communication model); **Sanford–Hsu–Telgarsky (NeurIPS 2023)** (3SUM/Match3 transformer communication lower bounds).
