# ProfileAudit: Referee Report on `sprint/signed_profiles.md`

Independent audit of [signed_profiles.md](../signed_profiles.md) against [fresh_states.md](../fresh_states.md), [zeros.md](../zeros.md), [FullHead.lean](../../work/FullHead.lean), and [RealHead.lean](../../work/RealHead.lean). Every check and construction is verified by [audit_profiles.py](audit_profiles.py) ([outputs.txt](outputs.txt)).

---

## 1. Referee Verdict

**The main theorem and all stated proofs in `signed_profiles.md` are mathematically sound.** Every technical link checks out:
- **Uniform embedding & marking:** For $b \sim \mathrm{Unif}(\{0,1\}^n)$ with $a = 1-b$, each control pair sees $(1,0)$ or $(0,1)$, yielding an exact iid uniform array on $\mathbb{Z}_{N^4}^N$ independent of $b$. Marking depends solely on the hidden options $(A^0, B^0, A^1)$ (handling $\gcd(3,N^4)\le 3$ and index reuse), leaving $m \ge \frac{31}{32}n - cN$ free pairs.
- **Rectangle count & $\pm 1$ isolation:** $\sum_{i=0}^k \binom{N}{i} 2^{hi} \le (1 + N 2^h)^k$ (exact since $\binom{N}{i} \le N^i \le \binom{k}{i} N^i$). Greedy coloring of fixed-weight slices at distance $\ge m/8$ uses $\le (m+1) 2^{H_2(1/8)m}$ classes ($1-H_2(1/8)\approx 0.456$). Maximal distinct-subset-sum retention isolates $v(b)=\sum_l \sigma_l v(b_l)$ with $\sigma_l\in\{-1,1\}$, $\sum \sigma_l = 1$, and $\ge m/16 \ge cN$ active pairs per alternative.
- **Consequences & dense decoders:** State preservation ($s_0 \le k$), adaptive decision trees, public randomness with no false negatives (finite-domain intersection of measure-1 tapes), adaptive Lagrange branching ($L = 1+\sum_i(s_i-1)$, impossible prefixes annihilated at first divergence), Frobenius mod-$z^{p_0^{a_i}}$ triangular basis ($(1+z)^{p_0^a}=1+z^{p_0^a}$ over $\mathbb{F}_{p_0}$, explicit inverse $c_{r,t}=(-1)^{t-r}\binom{t}{r}\bmod p_0$), and multi-layer composition $K=\prod_{a=2}^D L_a$ are all valid.
- **Scope caveats (not errors, but sharp limits):**
  1. In line 84, $b$ low bits per sum costs $P_i = 2^b$ (exponential in $b$, vacuous once $b=\log_2 N$); beyond polylog precision $p$, $(Hm)^D p = \Omega(N)$ yields $W = \Omega(N^{1/(D+1)})$, not $N^{1/D}$.
  2. For `FullHead.head`, the denominator $Z=\sum_j e_j$ has up to $N 2^p$ ticks, so the few-totals regime applies only under an external promise on the distinct denominator and coordinate totals.

---

## 2. Subsumption of Decoder Consequences & Sharp Improvements

### 2.1 Subsumption by Nondeterministic / Diagonal Slice Rank
**Observation.** *Every field-valued consequence of `signed_profiles.md`—all real-decoder consequences over $\mathbb{R}$ and all mod-$p_0^{a_i}$ consequences over $\mathbb{F}_{p_0}$—is strictly subsumed by the Mehlhorn–Schmidt (1982) / de Wolf (2003) nondeterministic rank method on Hamming-weight slices, with sharper constants.*

*Proof.* Fix any Hamming-weight slice $W_w = \{b \in \{0,1\}^m : |b|=w\}$. For distinct $b, b' \in W_w$, $|1-b| + |b'| = m$ and $b'\neq b$ force $(1-b)\cap b'\neq\emptyset$, so $(1-b, b')$ is a positive instance. Hence any matrix $M(a, b') \in \mathbb{K}$ (for any field $\mathbb{K}$) vanishing on positives restricts on $W_w$ to a **strictly diagonal** matrix $M^{(w)}_{b,b'} = M(1-b, b')$. Since $M(a,b')$ is a $\mathbb{K}$-linear combination of the $R$ rectangle indicators, $\mathrm{rank}_{\mathbb{K}}(M^{(w)}) \le R$, so at most $R$ inputs in $W_w$ can be rejected, and at most $(m+1)R$ in total. $\square$

This removes **both** the $2^{H_2(1/8)m}$ distance-coloring loss and the $4\log_2(2R)$ subset-sum factor (and holds even for a simultaneous $\mathbb{K}$-basis $B_w \subseteq W_w$ of size $\le R$). For $\mathbb{K}=\mathbb{R}$, choosing $B_w$ by **Auerbach's maximum-volume basis** gives $v(b)=\sum_{u\in B_w} c_u v(u)$ with $s \le R$ terms and **$|c_u| \le 1$** (by Cramer's rule). What remains genuinely non-subsumed in `signed_profiles.md` is: (i) one universal $\{-1,1\}$ combination working across **all abelian groups** simultaneously (eliminating lattice torsion), and (ii) forcing $\ge cN$ hits per alternative. Note that dropping $\ge cN$ hits to $\ge 1$ hit already removes $2^{H_2(1/8)m}$ from the $\pm 1$ theorem (just work on $W_w$), and using distance $\delta m$ gives exponent $(1-H_2(\delta))m \to m$.

### 2.2 Sharp Improvements
1. **Tight coin-weighing / entropy bound ($8\times$ sharper).** If $d$ vectors $v_1,\dots,v_d\in\{0,1\}^R$ have distinct subset sums, take $X\sim\mathrm{Unif}(\{0,1\}^d)$ and $Y=\sum_i X_i v_i$. Injectivity and Shannon subadditivity give
   $$d = H(X) = H(Y) \le \sum_{r=1}^R H(Y_r) \le R\, H(\mathrm{Bin}(d,1/2)) \le \frac{R}{2}\log_2\!\left(\frac{\pi e d}{2}\right),$$
   yielding $d \le (\frac{1}{2}+o(1)) R\log_2 R$ (tight by Lindström 1964 / Cantor–Mills 1966). Already at $R=3$, $d_{\max}(3)=4>R$ (witness $\{(1,0,0),(1,1,0),(1,0,1),(0,1,1)\}$), showing $\pm 1$ retention strictly exceeds rank $R$.
2. **Halving exact-mean arity ($1+r$ vs $1+2r$) & real algebraic varieties (beating `zeros.md`).**
   **Theorem 1.** *Let a last layer have $H_2$ exact normalized heads with arbitrary real (even transcendental) scores and values. If YES at receiver state $Z_j$ is membership in a union of $r$ algebraic varieties defined by polynomials of degree $\le \Delta$ in the head means (with arbitrary real coefficients depending on $Z_j$), then*
   $$(1 + r\Delta H_2)(h + \log_2(2N)) = \Omega(N),$$
   *and for a union of $r$ vector equalities across arbitrary coordinate count $d$ (each coordinate from one head), arity is $1+r$ instead of $1+2r$, giving $(1+r)(h+\log_2(2N))=\Omega(N)$.*

   *Proof.* Apply Consequence 1 ($s_0=1$) to preserve $Z_j(x)$ on all surviving alternatives $x^b$, fixing all defining equations at $Z_j(x)$. At $x$, since $x$ is rejected, for each $q\in[r]$ pick **one** violated defining polynomial $P_q$ with $P_q(y(x))\neq 0$. Clearing the $H_2$ head denominators (or one head denominator for a single coordinate equality) yields a polynomial $\tilde P_q$ of source-arity $\le \Delta H_2$ (resp. $1$). Then $F = \prod_{q=1}^r \tilde P_q$ has arity $r\Delta H_2$ on the remaining rows (total $1+r\Delta H_2$), vanishes on every surviving positive $x^b$, and is nonzero at $x$—contradicting (1). No squaring is needed, so the theorem works over $\mathbb{C}$ and finite fields as well, and removes `zeros.md`'s algebraic-score, grid-precision $u$, and $D_0=1+H_2 m_2$ dependencies. $\square$
3. **Sharpness of the single-prime $p_0$ restriction (impossibility for composite moduli in ALL abelian groups).**
   **Theorem 2.** *Let $M$ have at least two distinct prime factors (e.g. $M=6$), and let $G$ be any abelian group. Any arity-$k$ function $F(x)=\sum_{|S|\le k} f_S(x_S)\in G$ on $\{0,1\}^N$ with $F(0)\neq 0$ and $F(x)=0$ whenever $M\nmid |x|$ satisfies $k = \Omega_M(N)$ (for $M=6$, $k \ge \lfloor N/24 \rfloor$).*

   *Proof (for $M=6$; general $M$ uses two distinct primes $p_1,p_2\mid M$).* Projecting $G$ to a cyclic quotient separating $F(0)$ reduces to $G=\mathbb{Z}/p^e\mathbb{Z}$ (or $\mathbb{Q}$, where ordinary degree $\ge \frac{5}{6}N$). Dividing the multilinear coefficients of $F$ by $p^v = \min_S v_p(\mathrm{coeff}_S)$ yields a nonzero $\tilde F\in\mathbb{F}_p[x_1,\dots,x_N]$ of degree $\le k$ vanishing whenever $6\nmid |x|$. Fix $x^*$ with $\tilde F(x^*)\neq 0$; restricting to the zero coordinates of $x^*$ (if $|x^*|\le N/2$) or flipping $0\leftrightarrow 1$ on its ones (if $|x^*|>N/2$) gives $g\in\mathbb{F}_p[y_1,\dots,y_m]$ ($m\ge N/2$) of degree $\le k$ with $g(0)\neq 0$ and $g(y)=0$ whenever $6\nmid |y|$.
   - If $p\neq 2$: triple variables $h(z_1,\dots,z_r)=g(z_1,z_1,z_1,\dots)$ ($r=\lfloor m/3\rfloor$). Then $h(0)\neq 0$ and $h(z)=0$ for all odd $|z|$. In $u_i=1-2z_i\in\{-1,1\}$, $h(u)\prod_{i=1}^r u_i = h(u)$ pairs every monomial $S$ with $[r]\setminus S$, forcing $2\deg(h)\ge r$, so $k\ge \lfloor N/12\rfloor$.
   - If $p=2$: double variables $h(z_1,\dots,z_r)=g(z_1,z_1,\dots)$ ($r=\lfloor m/2\rfloor$), so $h(0)=1$ and $h(z)=0$ whenever $3\nmid |z|$. Over $\mathbb{F}_4=\mathbb{F}_2(\omega)$ ($\omega^3=1$), map $v_j\in\{1,\omega,\omega^2\}$ to $(z_{2j-1},z_{2j})\in\{(0,0),(1,0),(1,1)\}$ via degree-2 polynomials ($z_{2j-1}=v_j+v_j^2$, $z_{2j}=1+\omega v_j+\omega^2 v_j^2$) on $t=\lfloor r/2\rfloor$ pairs. Then $\tilde h(v)=h(\phi(v))$ has $\deg(\tilde h)\le 2k$, $\tilde h(1,\dots,1)=1$, and $\tilde h(v)\prod_{j=1}^t v_j = \tilde h(v)$. Every monomial $(e_1,\dots,e_t)$ appears with its 3 cyclic shifts mod 3, whose degree sum is $3t$, forcing $2k \ge \deg(\tilde h)\ge t = \lfloor r/2\rfloor \ge \lfloor N/8\rfloor-1$. $\square$

   For $k=2$, $(1-t^2)^2(1-t^3)=1-2t^2-t^3+t^4+2t^5-t^7$ explicitly gives $\binom{0}{d}=2\binom{2}{d}+\binom{3}{d}-\binom{4}{d}-2\binom{5}{d}+\binom{7}{d}$ ($d\le 2$) supported on $6\nmid w$. Exact computations confirm $\min\deg_{\mathbb{F}_2}$ for $\mathrm{MOD}_3$ is $\lceil 2r/3\rceil$ ($r=4..8$). Likewise, mixing real and mod-$p_0$ layers breaks composition.
4. **$\ge k+1$ distinct hit-count necessity.** Taking $Z_i=a_i b_i$ ($h=2$), $\binom{|a\cap b|}{d}$ has arity $d\le k$. If alternatives take $\le k$ distinct positive hit counts $v_1,\dots,v_r$, $P(h)=\prod_{u=1}^r(h-v_u)$ vanishes on all alternatives and is nonzero at $h=0$. Hence `signed_profiles.md` cannot fix a single hit count (unlike `fresh_states.md` with $q=1$).

---

## 3. Lifting to First Layers with GT Comparisons: Sharp Dichotomy

### 3.1 Falsification on the Complementary Cube ($a=1-b$) via GT Equality Fooling Curves & Raw Linear Restrictions
**Theorem 3 (Falsification).** *On `signed_profiles.md`'s complementary cube $a=1-b$, the signed profile representation fails completely for GT-comparison first layers even at $h=1$, $k=1$ (two rows), with raw linear functions, arbitrary real coefficients $\sigma_l\in\mathbb{R}$, and no distance restriction—and is realized literally by `RealHead`.*

*Proof.* Set $f(a)=\sum_{i=1}^m 2^i a_i$ and $g(b')=\sum_{i=1}^m 2^i(1-b'_i)$. Let row 1 output $Z_1(a,b')=\mathbf{1}[f(a)\ge g(b')]$ and row 2 output $Z_2(a,b')=\mathbf{1}[f(a)\le g(b')]$. Then $Z_1(a,b')+Z_2(a,b')-1=\mathbf{1}[f(a)=g(b')]$. At $a=1-b$, this equals $1$ at $b'=b$ and $0$ for every $b'\neq b$, so $\sum_l \sigma_l=1$ and $\sum_l\sigma_l Z_j(1-b,b_l)=Z_j(1-b,b)$ ($j=1,2$) imply $1=0$ in $\mathbb{R}$. Inside `RealHead`, take $e^{s_{p_i}}=e^{s_{q_i}}=2^i$, $v_{p_i}=a_i-\frac{1}{2}$, $v_{q_i}=b'_i-\frac{1}{2}$; the exact mean $y=\frac{\sum 2^i(a_i+b'_i-1)}{Z}$ satisfies $y=0\iff b'=1-a$, so two 1-bit monotone floor heads (`q R y >= 0`, `q R (-y) >= 0`) realize $Z_1,Z_2$. $\square$

- **Why randomized GT-to-bit simulation fails:** Simulating $h_{\mathrm{GT}}$ comparisons with error $\delta$ costs $h_{\mathrm{bit}}=O(h_{\mathrm{GT}}(\log m+\log(1/\delta)))$ bits (`direct-product.md`), creating $\sim \delta 2^m$ false-equality collisions on $a=1-b$. Avoiding simulation errors across $s\approx 2^{O(k h_{\mathrm{bit}})}$ alternatives requires $\log(1/\delta)>\log_2 s = \Omega(k h_{\mathrm{GT}}\log(1/\delta))$, an unbreakable circularity whenever $k h_{\mathrm{GT}}\ge 1$.
- **Raw linear weight bit-length threshold:** If raw linear GT comparisons use integer weights of bit-length $B$ (in $[-2^B,2^B]$), Alice's sum takes $\le 2m 2^B+1$ values, so it is a deterministic bit protocol with $h_{\mathrm{bit}}=B+\lceil\log_2(2m+1)\rceil$. Thus `signed_profiles.md` lifts automatically whenever $k(h_{\mathrm{GT}}(B+\log(2N))+\log(2N))\le cN$; exponential dynamic range $B=\Omega(N/(k h_{\mathrm{GT}}))$ is necessary to break it.

### 3.2 Positive Lifting Theorem on the Disjoint Law $U^{\otimes m}$
Replace $a=1-b$ by $(a,b)\sim U^{\otimes m}$ (each pair uniform in $\{00,01,10\}$). On the Match3 embedding, $U^{\otimes m}$ **still induces the exact iid uniform law** on $\mathbb{Z}_{N^4}^N$, and every completion $(a,b')$ with $a\cap b'\neq\emptyset$ is a distinct positive instance after marking.

- **GT equality curves collapse on $U^{\otimes m}$:** Since $\mathrm{EQ}(a,b)=\mathbf{1}[f(a)=g(b)]$ has $\gamma_2(\mathrm{EQ})=1$ (unit vectors $e_{f(a)}, e_{g(b)}$), `zeros.md` eq. (3) immediately gives $U^{\otimes m}(\{f(a)=g(b)\}) \le (\sqrt{3}/2)^m$ whenever $\{f(a)=g(b)\}\subseteq \mathrm{DISJ}_m$. Similarly, the longest lex-interval inside $D(a)$ covers exactly $m 2^{m-1}$ disjoint pairs (density $\sim \frac{m}{2}(2/3)^m$).

**Theorem 4 (Lifting Signed Profiles to GT Comparisons on $U^{\otimes m}$).** *Let $v_{a,\lambda}(b')\in\{0,1\}$ ($\lambda=1,\dots,R$, including constant $1$) be $R$ binary features of a GT-comparison first layer with $G=\max_\lambda \gamma_2(v_\lambda)$ (for arity-$k$, $h_{\mathrm{GT}}$-comparison rows, $\log_2 G=O(k h_{\mathrm{GT}}\log(2m))$). Fix $0 < c < \log_2(2/\sqrt{3})\approx 0.2075$. Over $(a,b)\sim U^{\otimes m}$:*
1. *(Real signed profile, $|c_l|\le 1$, $s\le R$):* *If $R\log_2 R + 2\log_2 G \le c m$, then with probability $1-2^{-\Omega(m)}$, $v_a(b)\in \mathrm{span}_{\mathbb{R}}\{v_a(b'):a\cap b'\neq\emptyset\}$ (with $s\le R$ and $|c_l|\le 1$ by Auerbach).*
2. *(Integer / universal abelian-group profile, $\sigma_l\in\mathbb{Z}$):* *If $R(\log_2 R + \log_2 G) \le c m$, then with probability $1-2^{-\Omega(m)}$, $v_a(b)\in \mathrm{span}_{\mathbb{Z}}\{v_a(b'):a\cap b'\neq\emptyset\}$.*
3. *(Bounded-coefficient linear reads):* *For any linear test $F(a,b')=\sum_{\lambda=1}^R w_\lambda(a) v_{a,\lambda}(b')$ vanishing on $a\cap b'\neq\emptyset$ with $\sum_\lambda |w_\lambda(a)|\le B$, $\log_2(B R G)\le c m$ already forces $\Pr_{U^{\otimes m}}[|F|\ge 1]=2^{-\Omega(m)}$ (allowing $R=2^{o(m)}$, all $N$ rows).*

*Proof.* (1) For each $a$, take a basis of $W(a)=\mathrm{span}_{\mathbb{R}}\{v_a(b'):a\cap b'\neq\emptyset\}$ from $\{0,1\}^R$ and extend with standard basis vectors; if $v_a(b)\notin W(a)$, the cofactor vector $w(a)\in\mathbb{Z}^R$ has $|w_\lambda(a)|\le R^{R/2}$ (Hadamard), $\langle w(a),v_a(b')\rangle=0$ on $a\cap b'\neq\emptyset$, and $|\langle w(a),v_a(b)\rangle|\ge 1$. Set $F(a,b')=\langle w(a),v_a(b')\rangle^2$. Then $F$ is supported on $\mathrm{DISJ}_m$, $F\ge 1$ on $\{v_a(b)\notin W(a)\}$, and $\gamma_2(F)\le R^2\cdot R^R\cdot G^2$. Applying `zeros.md` eq. (3) yields $\Pr[v_a(b)\notin W(a)]\le (\sqrt{3}/2)^m R^{R+2} G^2 = 2^{-\Omega(m)}$.
(2) If $v_a(b)\in W(a)\setminus\Lambda(a)$ where $\Lambda(a)=\mathrm{span}_{\mathbb{Z}}\{v_a(b'):a\cap b'\neq\emptyset\}$, Smith Normal Form yields $w(a)\in\mathbb{Z}^R$ and modulus $2\le D(a)\le R^{R/2}$ (Hadamard) with $\langle w(a),v_a(b')\rangle\equiv 0\pmod{D(a)}$ on $a\cap b'\neq\emptyset$ and $\not\equiv 0$ at $b$. Set
$$F(a,b') = \left|1 - \exp\!\left(\frac{2\pi i}{D(a)}\langle w(a),v_a(b')\rangle\right)\right|^2 = 2 - 2\Re\prod_{\lambda=1}^R \Bigl(1 + \bigl(e^{2\pi i w_\lambda(a)/D(a)}-1\bigr)v_{a,\lambda}(b')\Bigr).$$
Since $\gamma_2^{\mathbb{R}}(\Re M)\le \gamma_2^{\mathbb{C}}(M)$ and each factor has $\gamma_2^{\mathbb{C}}\le 1+2G\le 3G$, submultiplicativity gives $\gamma_2^{\mathbb{R}}(F)\le 2+2(3G)^R$. Whenever $v_a(b)\notin\Lambda(a)$, $F(a,b)=4\sin^2(\pi\langle w,v\rangle/D)\ge 4/D^2\ge 4R^{-R}$. By `zeros.md` eq. (3), $\Pr[v_a(b)\notin\Lambda(a)]\le \frac{R^R}{4}(\sqrt{3}/2)^m(2+2(3G)^R)=2^{-\Omega(m)}$.
(3) Immediate from $\gamma_2(F)\le B G$ and `zeros.md` eq. (3). $\square$

**Open frontier:** Between $R=O(m/\log m)$ (Hadamard wall in Theorem 4) and $R=2^{o(m)}$ (`signed_profiles.md` for bit protocols), it remains open whether $L=O(m)$ GT comparisons on $U^{\otimes m}$ can admit an exponentially-canceling $\mathrm{DISJ}_m$-supported linear combination $c_0(a)+\sum_{j=1}^L c_j(a)\mathbf{1}[f_j(a)\ge g_j(b)]$.

---

## 4. Integer Rank, Discrepancy, Nonlinear Reads & Adversarial Tests

| Regime (in one class of $v(b)\in\{0,1\}^R$) | Retained $d$ | Terms $s$ | Coeffs | Groups covered |
|---|---|---|---|---|
| $\mathbb{R}$-basis (Auerbach max-volume) | $\le R$ | $\le R$ | $c_u\in[-1,1]$ | $\mathbb{R}$ only (fails $\mathbb{Z}$ torsion) |
| $\mathbb{F}_{p_0}$-basis | $\le R$ | $\le R$ | $\mathbb{F}_{p_0}$ | $\mathbb{F}_{p_0}$-vector spaces |
| $\mathbb{Z}$-lattice saturation (Hadamard) | $\le R+\frac{1}{2}R\log_2 R$ | $\le d$ | $\mathbb{Z}$ (large) | All abelian groups |
| Distinct subset sums (`signed_profiles.md` + entropy) | $\le (\frac{1}{2}+o(1))R\log_2 R$ | $\le d$ | $\{-1,+1\}$ | All abelian groups, $\ell_1\le d$ |

- **Integer-rank torsion:** In $\{0,1\}^4$, $B=\{[1,0,0,0],[1,1,1,0],[1,0,1,1],[1,1,0,1]\}$ has $\det(B)=2$, and $v=[1,1,1,1] = \frac{1}{2}(-b_1+b_2+b_3+b_4)\in\mathrm{span}_{\mathbb{R}}(B)\setminus\mathrm{span}_{\mathbb{Z}}(B)$, showing real-basis retention does not imply abelian-group universality.
- **Discrepancy vs exact rank:** $\mathrm{GT}_m$ has sign-rank $2$, $\gamma_2(\mathrm{GT}_m)=\Theta(m)$ (exact nuclear-norm lower bound $\|T_{2^m}\|_*/2^m\sim \frac{\ln 2}{\pi}m$, tight by Kwapień–Pełczyński 1970 / Mathias 1993 / Matoušek–Nikolov–Talwar 2020), and $\mathrm{disc}(\mathrm{GT}_m)=\Omega(1/m)$ (Linial–Shraibman 2009), yet **full exact rank $2^m$** over every field. Bit protocols have low exact rank ($\le 2^h$); GT protocols have low $\gamma_2$/discrepancy but full rank—precisely explaining why $a=1-b$ breaks GT while $U^{\otimes m}$ (governed by $\gamma_2$) partially lifts it.
- **Nonlinear reads & adversarial tests (all verified in `audit_profiles.py`):**
  1. *2-outcome rounded sum / ReLU:* With $Z_i=a_i b_i$ ($h=2$) and $S=\sum_{i=1}^m Z_i$, both $\mathrm{ReLU}(1-S)$ and $\lfloor S/(m/16)\rfloor$ separate $S=0$ from all alternatives ($S\ge m/16$) with 1 sum and 2 rounded outcomes, confirming rounded-outcome count cannot replace exact total count $s_i$.
  2. *One-sided false-negative error:* $t$ random parities of $Z_i=a_i b_i$ ($h=2$, $L_2=1+t$) give $0\%$ FP and $2^{-t}$ FN on the fixed cube, proving the no-false-negative hypothesis is essential.
  3. *Nonnegative signs ($\sigma_b\ge 0$):* Fails at $k=2$ even on the identity layer $Z_j(x)=x_j$ (sum of pair-hit indicators is $0$ on $x$ and $\ge cN$ on every $x^b$).

---

## 5. Primary Literature Audit

- **Coin-weighing / distinct subset sums:** Erdős & Rényi (1963), Lindström (1964, 1965), and Cantor & Mills (1966) establish the exact $(\frac{1}{2}+o(1))R\log_2 R$ threshold for binary matrices with distinct subset sums; Beck (1981) / Spencer (1985) / Lovász–Spencer–Vesztergombi (1986) use subset-sum pigeonhole for $\{-1,0,1\}$ kernel vectors in discrepancy.
- **Communication rank & nondeterministic rank:** Mehlhorn & Schmidt (1982) and de Wolf (2003, *SIAM J. Comput.*) establish the exact diagonal/nondeterministic rank method that subsumes all field-valued decoder consequences of `signed_profiles.md`.
- **$\gamma_2$, triangular GT matrices, and discrepancy:** Kwapień & Pełczyński (1970), Mathias (1993), Linial–Mendelson–Schechtman–Shraibman (2007), Linial & Shraibman (2009), Chattopadhyay–Lovett–Vinyals (2019), and Matoušek–Nikolov–Talwar (2020) establish $\gamma_2(\mathrm{GT}_m)=\Theta(m)$ and $\gamma_2 \leftrightarrow \mathrm{herdisc}$ duality.
- **Prime-power vs composite modular polynomials:** Razborov (1987) and Smolensky (1987) underlie the Frobenius/Lucas $\mathbb{F}_{p_0}$ degree bounds; Barrington–Beigel–Rudich (1994) and Tardos–Barrington (1998) characterize composite $\mathrm{MOD}_6$ polynomial complexity.
- **Transformer Match3 bounds:** Sanford, Hsu, & Telgarsky (NeurIPS 2023; 2024) introduce the Match3 communication-complexity framework for transformers.
