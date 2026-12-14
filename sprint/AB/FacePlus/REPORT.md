# FacePlus: refereeing `Geometry/face.md`, and weights beyond rank r

Files in this folder:

- `REPORT.md` (this file).
- [`verify_faceplus.py`](verify_faceplus.py): pure Python with exact arithmetic over Q and F_p.
- [`verify_faceplus.txt`](verify_faceplus.txt): the log. **158/158 checks pass** in 55 s.

Rerun with `python3 verify_faceplus.py`.

**Notation.**

- $R_n(x,y)=1[x\cap y=\emptyset]$ on $\{0,1\}^n$. DISJ denotes its support.
- `Factors(M,a,b)` is the definition in `Incidence.lean`.
- We study $M=R_n\odot Z$, where $Z\neq0$ on DISJ.
- The *completion rank* of $Z$ is the least rank of a matrix that agrees with $Z$ on DISJ. This is the quantity face.md calls $r$.
- An *equality matrix* is $B(x,y)=1[f(x)=g(y)\neq\bot]$, with any number of labels. It always has `Factors(1,1)`, whatever its rank.
- $\gamma_0=(\sqrt5-2)\log_2 3/2\approx 0.18708$. With this constant, `Main.disjointness_bound` reads: `Factors`$(R_n,a,b)\Rightarrow\log_2(ab)\ge\gamma_0\lfloor n/2\rfloor-1$.
- Every bound below uses only the spectral input already used by face.md (3), that is, `disjointness_bound` / `exponential_penalty`.

## 1. Results at a glance

| | Weight $Z$ on DISJ (arbitrary magnitudes) | Consequence of `Factors`$(R_n\odot Z,a,b)$ |
|---|---|---|
| face.md | completion rank $r$ | $2^{\lfloor n/384\rfloor}\le 2rab$. **Refereed: correct.** |
| Prop. R | completion needed only on short columns and on a row subfamily | the same reduction, with row factor $(ra+1)\sum_{i\le d}\binom mi$; sharper count in characteristic 0 |
| **Thm 1** | rows split into $T$ classes, completion rank $\le r$ on each class | $2^{\lfloor n'_T/384\rfloor}\le 2rab$, with $n'_T\approx nH^{-1}(1-\tfrac{\log_2T}{n})$ |
| Cor 1.2 | rank $r_0$ plus blocky terms with total row-label entropy $\sum_\ell\log_2K_\ell\le(1-\varepsilon)n$ | $\log_2(2(r_0+1)ab)\ge c_\varepsilon n$ |
| **Thm 2** | any function of the row and of the activity pattern of $L$ equality matrices of **arbitrary rank**, with any signs and any field | $\log_2(ab)+2\log_2\lvert P\rvert\ge\gamma_0\lfloor n/2\rfloor-1$, where $\lvert P\rvert\le 2^L$, and $\lvert P\rvert\le\binom{L}{\le k}$ if the overlap is at most $k$ |
| Cor 2.4 | $W\odot F(x,\sigma)$ with $\operatorname{rank}W\le r$ | $2^{\lfloor n/384\rfloor}\le 2r\lvert P\rvert^2ab$ |
| **Thm 3** | $\sum_\ell W_\ell\odot P_\ell$, with $P_\ell$ product terms of global rank up to $2^n$ and $\operatorname{rank}W_\ell\le r_\ell$ | completion rank $\le(n+1)\sum_\ell r_\ell$, hence $2^{\lfloor n/384\rfloor}\le2(n+1)(\sum_\ell r_\ell)ab$ |
| Prop. 4 | `Factors`$(Z,r,r)$, even with $Z\ge0$ entrywise | such a theorem would give exponential ETHR∘ETHR lower bounds for NDISJ, which is open |

The full extension "rank $r$ → `Factors`$(r,r)$ divisor" is therefore barrier-blocked as stated (Prop. 4). The cone version, a nonnegative combination of $L=2^{o(n)}$ 0/1 equality matrices, escapes that reduction. It is covered here in four regimes:

- $L=O(n)$;
- bounded overlap;
- small total row-label entropy;
- product structure.

It stays open for multi-scale comparison families (§7).

---

## 2. Referee report on `Geometry/face.md` (version of 09:11, "Removing low-rank weights")

**Verdict: correct.** I checked §§1–4 line by line. I also replayed the exact construction in exact arithmetic (Part A of the script):

- 128 instances;
- 7 fields: Q, F2, F3, F5, F7, F101 and F10007;
- three shapes of input factorization:
  - row-identity, $a=1$;
  - column-identity, $b=1$;
  - a Möbius/Kronecker one, $[y\subseteq X]=\sum_{I}[I\subseteq X^c](-1)^{|I|}[I\subseteq y]$;
- weights that are positive, generic, and "hidden-term". A hidden-term weight has a rank-$r$ completion that differs from its support values.

Each run checks the following:

- the kernel $c$, and the cancellation for every $|T|<m-d$;
- $H_y(S)=c_Sv_y(u_S)\ne0$;
- $H_y(A)=0$ for $|A|<m-d$;
- $|A_y|\ge m-d$;
- eq. (4) for every $z\subseteq S$ and every column assigned to $A$;
- at most $r$ rows per group, reproducing the group sum on the assigned columns;
- the final product equals $[y\cap S\subseteq z]$ exactly;
- row degree $\le ra\sum_{i\le d}\binom mi$ (attained with equality in 15 of the 48 row-identity runs) and column degree $\le b$.

**Negative controls (all behave as expected):**

- Using $A=S$ instead of a minimal $A$ breaks eq. (4). So the minimality in §1 is really used.
- When the count fails, a generic weight has a trivial kernel.
- On a matrix that agrees with the completion only on short columns, plain face.md fails, as expected. Prop. R handles that matrix.

**Point-by-point notes.**

1. **(1) and the kernel.** These are $r\sum_{i<m-d}\binom ni$ scalar equations in $\binom nm$ unknowns. The text's "fewer equations than unknowns" is right.
   - **Free sharpening.** Write $E_T=\sum_{X\supseteq T}c_Xu_X$. Then $\sum_{i\notin T}E_{T\cup i}=(m-|T|)\,E_T$. So when $\operatorname{char}\mathbb F=0$ or $\operatorname{char}\mathbb F>m$, the equations with $|T|=m-d-1$ imply all the others. Condition (1) can then be replaced by $r\binom n{m-d-1}<\binom nm$.
   - The check `A2 sharper count` exhibits a case where (1) fails and the construction still succeeds.
   - In the regime $3m\le n$ the gain is below a factor 2, so §4 is unaffected. In characteristic $p\le m$, keep (1).
2. **§1, $H_y(S)\neq0$.** This needs $W(S,y)\ne0$ for $y\subseteq S$, which is nonvanishing on disjoint pairs after complementing. The minimal $A$ has $|A|\ge m-d$, because $H_y(A)=v_y(E_A)=0$ for small $A$. Here $v_y(u_X)=M(X,y)$ for $y\subseteq A\subseteq X$, so $H_y$ is an honest row combination of $M$. `Face.select` takes a minimum-cardinality $A$, which is in particular inclusion-minimal.
3. **Eq. (4).** Correct, including in characteristic 2. "When $y\not\subseteq z$ every term is zero" holds because $y\subseteq A$ gives $y\not\subseteq z\cap A=X\cap A$, hence $y\not\subseteq X$.
4. **§3.** For $y\subseteq A$, the support factor $[y\subseteq X]=[y\subseteq z\cap A]$ is constant on the group. A basis of at most $r$ of the group's own vectors therefore reproduces the group sum on all assigned columns. The `byColumn` copies are indexed by $S\setminus A$ with $|S\setminus A|\le d$; there are $\sum_{i\le d}\binom mi$ of them. (2) follows.
5. **§4.** Verified by hand and exactly for $D=1..24$ at both $n=384D$ and $n=384D+383$:
   - $r\le 2^D$ may be assumed, and (1) holds strictly (the geometric tail is $<2\times$ its last term);
   - $128^{127D}Q\le129^{128D}\le2^{898D}$;
   - $Q\le2^{9D}$;
   - $5(\sqrt5-2)=1.18\ge1$;
   - $2^{100D}\le3^{64D}$, since $64\log_23=101.4$.
   $D=0$ is trivial.
6. **§5 (attention).** I did not re-derive $B=2N(2(n+1)|U|)^h$ from `Normalized.lean`/`Records.lean`. Its shape matches `Main.reads_bound`, and `quartic_explicit` states exactly the boxed bound. The closing caveat paragraph is accurate and important: it mentions thresholds, decoders, and high-rank local denominator sums.
7. **Minor.**
   - The link "[the build notes](../../Geometry/README.md)" pointed to a missing file during this review. The integrated edition now includes it.
   - Statement (2) could say explicitly that the produced $R_m$ lives on the face $S$, as in `Face.peel` / `fromSet`.
   - Both are cosmetic.
8. **Lean (not rebuilt; "no heavy builds").**
   - `Face.lean`, `FaceSum.lean`, `FaceMix.lean`, `Tails.lean`, `Bound.lean`, `Explicit.lean` and `Normalized.lean` contain no `sorry`, `admit` or `axiom`. Each has an `.olean` newer than its source.
   - `Face.peel` assumes the completion and nonvanishing only on slice inclusion pairs, exactly as the text says.
   - `Main.weighted_disjointness` discharges `PlaneExists` via `matrix_spectral_plane`.
9. The earlier multilinear-difference proof (`face_polynomial.md`, with the extra $2^i$ in term $i$) was also checked and is correct. The new grouping argument is a clean improvement on it.

### Prop. R (what the proof actually uses)

Let:

- $\mathcal S\subseteq\binom{[n]}m$ be any row family (complemented coordinates);
- $0\le d<m$;
- $\partial\mathcal S=\{T:|T|<m-d,\ T\subseteq X\text{ for some }X\in\mathcal S\}$.

Suppose:

- $M(X,y)=0$ unless $y\subseteq X$;
- for $X\in\mathcal S$ and $y\subseteq X$ with $|y|<m-d$ (the **short** columns), $M(X,y)=v_y(u_X)\ne0$ with $u_X\in\mathbb F^r$;
- $r|\partial\mathcal S|<|\mathcal S|$.

Then `Factors`$(M|_{\mathcal S\times\text{short}},a,b)$ implies `Factors`$(R_m,(ra+1)\sum_{i\le d}\binom mi,\max(b,1))$. Long columns may carry arbitrary values, including zeros.

*Proof.*

1. Take $c$ supported on $\mathcal S$, and define $H_y(A)=\sum_{X\supseteq A}c_XM(X,y)$ directly from $M$.
2. For $|A|<m-d$, every column $y\subseteq A$ is short, so the cancellation applies. The minimal $A_y$, eq. (4) and the grouping then go through verbatim for short $y$. Eq. (4) uses only $M=0$ off inclusion pairs; the grouping uses the completion only on short assigned columns.
3. A long column $t=y\cap S$ (with $|t|\ge m-d$) gets its own label in one extra copy: $U(z,t)=[t\subseteq z]$ and $V(y,t)=1$.
4. Row $z$ meets at most $\#\{t\subseteq z:|t|\ge m-d\}\le\sum_{i\le d}\binom mi$ of these labels.

If the completion holds on all inclusion pairs, drop the "+1" (this is face.md restricted to $\mathcal S$). ∎

The checks `A2 short-column mode` (Q, F3, F10007) and `A2 row subfamily` pass.

---

## 3. Theorem 1: dense row classes (shattering + face)

**Theorem 1.** Let $\mathcal A\subseteq\{0,1\}^n$ with $|\mathcal A|>\sum_{i<n'}\binom ni$. Suppose there are $u:\mathcal A\to\mathbb F^r$ and functionals $v_y$ with $Z(x,y)=v_y(u_x)$ whenever $x\in\mathcal A$ and $x\cap y=\emptyset$. Then `Factors`$(R_n\odot Z,a,b)$ yields `Factors`$(R_{n'}\odot W',a,b)$ for some $W'$ of rank $\le r$ that is nonzero on DISJ$_{n'}$. Hence:

- `Face.remove` applies with $n'$ in place of $n$;
- $2^{\lfloor n'/384\rfloor}\le 2rab$.

*Proof.*

1. By Sauer–Shelah, $\mathcal A$ shatters some $S$ with $|S|=n'$. (Equivalently, Pajor: $|{\rm Sh}(\mathcal A)|\ge|\mathcal A|$, which is Lemma 2.1 below; subsets of shattered sets are shattered.)
2. For $x'\subseteq S$, pick $\rho(x')\in\mathcal A$ with $\rho(x')\cap S=x'$. For $y'\subseteq S$, put $\kappa(y')=y'$, with zeros off $S$.
3. Then $\rho(x')\cap\kappa(y')=x'\cap y'$. So the submatrix $M(\rho(\cdot),\kappa(\cdot))$ equals $R_{n'}\odot W'$, where $W'(x',y')=v_{\kappa(y')}(u_{\rho(x')})$ has rank $\le r$ and is nonzero on disjoint pairs.
4. `Factors` passes to submatrices (`relabel`). Apply face.md. ∎

**Cor. 1.1 (class-wise rank).** Suppose the rows are coloured with $T$ colours and $Z$ has completion rank $\le r$ on each colour class. Then

$$2^{\lfloor n'_T/384\rfloor}\le 2rab,\qquad n'_T=\max\Big\{n':T\sum_{i<n'}\binom ni<2^n\Big\}.$$

By $\sum_{i\le k}\binom ni\le2^{nH(k/n)}$, $n'_T$ is at least the largest $k\le n/2$ with $H(k/n)<1-\log_2T/n$.

- Examples at $n=3840$: $\log_2T=n/4$ gives $n'_T=0.215n$; $\log_2T=n/2$ gives $n'_T=0.111n$ (Part E).
- So for $T\le2^{(1-\varepsilon)n}$ we get $\log_2(2rab)\ge c_\varepsilon n$.
- This contains A3 Thm 2(b) (rank 1 per class), although A3 has a better constant there. It also removes the non-annihilation hypothesis of A3 Thm 2(c), now class by class.

**Cor. 1.2 (low rank + pigeonholed blocky terms).** Suppose that on DISJ

$$Z=W_0+F\big((f_\ell(x))_{\ell\in C},\ \sigma_C(x,y)\big),\qquad \sigma_\ell(x,y)=1[f_\ell(x)=g_\ell(y)\ne\bot],$$

where:

- $W_0$ has completion rank $r_0$;
- $f_\ell$ takes $K_\ell$ values;
- $F$ is arbitrary. This covers label-dependent weights $\sum_\ell w_\ell(f_\ell(x))\sigma_\ell$.

On each class of $x\mapsto(f_\ell(x))_{\ell\in C}$, the second term is a function of $y$ alone. So Cor. 1.1 applies with $T=\prod_{\ell\in C}K_\ell$ and $r=r_0+1$.

The charge is $\sum_{\ell\in C}\log_2K_\ell$ bits of density, instead of the $\sum K_\ell$ units of rank that face.md would charge. Two terms with $2^{n/4}$ labels each, plus a rank-$2^{o(n)}$ part, are fine. face.md alone gives nothing here.

Checks (Part B):

- a random 6-colouring of $\{0,1\}^{10}$ with rank 2 per class (global rank 12 on a 40×40 sample);
- the largest class (193 rows) shatters 6 coordinates, against 4 guaranteed;
- the sub-instance has rank 2 and is a copy of $R_6$;
- the face construction then returns $R_3$ exactly.

---

## 4. Theorem 2: pattern inversion (few or bounded-overlap blocky terms, any rank)

**Lemma 2.1 (shattered monomials span).** Let $P\subseteq\{0,1\}^L$. Over any field (indeed any commutative ring), every function $P\to\mathbb F$ is a linear combination of the monomials $p\mapsto p^A=\prod_{\ell\in A}p_\ell$ with $A$ shattered by $P$. Hence some $|P|$ of these monomials form a basis of $\mathbb F^P$. In particular $|{\rm Sh}(P)|\ge|P|$ (Pajor).

*Proof.* Induct on $L$; $L=0$ is trivial.

1. Split on the last coordinate: $P_t=\{p':(p',t)\in P\}$, $Q=P_0\cup P_1$, $R=P_0\cap P_1$.
2. Given $g$, use induction on $R$ to get $\beta$ in span$\{p'^A:A\in{\rm Sh}(R)\}$ with $\beta=g(\cdot,1)-g(\cdot,0)$ on $R$.
3. Define $\alpha$ on $Q$ by $\alpha=g(\cdot,0)$ on $P_0$ and $\alpha=g(\cdot,1)-\beta$ on $P_1\setminus P_0$. Use induction on $Q$ to get $\alpha$ in span$\{p'^A:A\in{\rm Sh}(Q)\}$.
4. Then $g(p',t)=\alpha(p')+t\beta(p')$ on $P$; check the three cases.
5. A set shattered by the projection $Q$ is shattered by $P$. If $A$ is shattered by $R$, then $A\cup\{L\}$ is shattered by $P$, because both extensions of each $p'\in R$ lie in $P$. ∎

**Theorem 2.** Let $B_\ell(x,y)=1[f_\ell(x)=g_\ell(y)\ne\bot]$ for $\ell\le L$ be arbitrary equality matrices, with arbitrarily many labels. Let $\sigma(x,y)\in\{0,1\}^L$ be the activity vector and $P=\{\sigma(x,y):x\cap y=\emptyset\}$. Suppose $Z\ne0$ on DISJ and $Z(x,y)=F(x,\sigma(x,y))$ there, for an arbitrary function $F$ over any field. Then

$$\texttt{Factors}(R_n\odot Z,a,b)\ \Longrightarrow\ \texttt{Factors}(R_n,|P|a,|P|b),\qquad \log_2(ab)+2\log_2|P|\ \ge\ \gamma_0\lfloor n/2\rfloor-1 .$$

In odd characteristic, $(2^n)^{\sqrt5-2}\le4(|P|^2ab)^2$.

*Proof.*

1. Fix a basis $\mathcal B\subseteq{\rm Sh}(P)$ with $|\mathcal B|=|P|$ (Lemma 2.1). Let $P_x$ be the patterns realized in row $x$.
2. For each row $x$, let $G_x(p)=1/F(x,p)$ for $p\in P_x$ and $G_x(p)=0$ on $P\setminus P_x$. Write $G_x=\sum_{A\in\mathcal B}c_A(x)p^A$ on $P$.
3. Put $\Phi(x,y)=\sum_{A\in\mathcal B}c_A(x)\prod_{\ell\in A}B_\ell(x,y)$. Each product is the equality matrix of tuple labels, so `Factors(1,1)`. A row scaling keeps it so, and the sum gives `Factors`$(|P|,|P|)$.
4. On DISJ, $\Phi=G_x(\sigma)=1/Z$. So $(R_n\odot Z)\odot\Phi=R_n$.
5. Taking the Hadamard product of factorizations gives the degrees. Finish with `disjointness_bound`. ∎

**Corollaries** (arbitrary magnitudes and signs; label-dependent weights allowed because $F$ may depend on $x$; the roles of $x$ and $y$ may be swapped):

- **2.2 (few terms).** $|P|\le2^L$ gives $\log_2(ab)+2L\ge\gamma_0\lfloor n/2\rfloor-1$. For example, $L\le0.04n$ terms of any rank give $\log_2(ab)\ge0.0135n-O(1)$. A3 Thm 3 handles a different object: $F$ itself support-only, with $K=\Omega(n/\log n)$.
- **2.3 (bounded overlap or VC dimension).** If every disjoint pair activates at most $k$ terms, or ${\rm VC}(P)\le k$, then $|P|\le\binom{L}{\le k}\le(eL/k)^k$. This gives $\log_2(ab)+2k\log_2(eL/k)\ge\gamma_0\lfloor n/2\rfloor-1$. So $L=2^{o(n)}$ terms with $k=O(1)$, or with $k\log L=o(n)$, give $\log_2(ab)=\Omega(n)$. Example: $\sum_\ell w_\ell\,1[|x|=\ell]\,1[h(x)=h'_\ell(y)]$ has $|P|\le L+1$.
- **2.4 (multiplier composition).** If $Z=W\odot Y$ on DISJ, with $W$ of completion rank $r$ and $Y=F(x,\sigma)$, both nonzero, then $M\odot\Phi_Y=R_n\odot W$ has `Factors`$(|P|a,|P|b)$. face.md then gives $2^{\lfloor n/384\rfloor}\le2r|P|^2ab$.
- **2.5 (side remark).** If $\theta-\sum_{i\le s}c_iE_i$ vanishes exactly on NDISJ, then $(s+1)|P|\ge2^{(\gamma_0\lfloor n/2\rfloor-1)/2}$, where $P$ is the set of DISJ patterns of the bottom gates. A small ETHR∘ETHR circuit for NDISJ must therefore realize exponentially many bottom patterns on DISJ. This is consistent with Prop. 4 and does not contradict it.
- **2.6 (comparison patterns).** The same proof works if each $B_\ell$ is any 0/1 matrix with `Factors`$(\beta,\beta)$. Since monomials in Sh$(P)$ have degree $\le{\rm VC}(P)$, the output is `Factors`$(R_n,|P|\beta^{{\rm VC}}a,|P|\beta^{{\rm VC}}b)$. This covers few rounded comparisons (each a GT matrix).

Checks (Parts C and C2):

- the lemma on 300 random set systems over Q, F2 and F3;
- the full pipeline over Q (positive) and F10007 (signed), with random partial equality matrices and with the overlap-1 family;
- $(R\odot Z)\odot\Phi=R_5$ exactly, with $|P|$ below Sauer–Shelah;
- Cor. 2.4 end to end: $R\odot(W\odot F(\sigma))\cdot\Phi=R\odot W$, then face.md gives $R_3$ (Q and F10007).

---

## 5. Theorem 3: product terms are thin on DISJ

**Lemma 3.1.** Let $P(x,y)=\prod_{i=1}^n\beta_i(x_i,y_i)$ with arbitrary $\beta_i:\{0,1\}^2\to\mathbb F$. Define the dangerous coordinates $D=\{i:\beta_i(0,0)=0\neq\beta_i(1,0)\beta_i(0,1)\}$. Then $P$ agrees on DISJ with

$$\alpha(x)\beta(y)\,\gamma(x_D)\sum_{j=0}^{|D|}1[|x_D|=j]\,1[|y_D|=|D|-j],$$

which has rank $\le|D|+1$.

*Proof.*

1. For $i\notin D$, the partial $2\times2$ table (entry $(1,1)$ free) has a rank-$\le1$ completion. If $\beta_i(0,0)\neq0$, set $\beta_i(1,1)=\beta_i(1,0)\beta_i(0,1)/\beta_i(0,0)$. Otherwise one of $\beta_i(1,0),\beta_i(0,1)$ vanishes; set $\beta_i(1,1)=0$.
2. The Kronecker product of these completions is $\alpha(x)\beta(y)$.
3. For $i\in D$, on DISJ $\beta_i(x_i,y_i)\ne0$ iff exactly one of $x_i,y_i$ is 1. So on DISJ, $\prod_{i\in D}\beta_i=1[y_D=D\setminus x_D]\cdot\gamma(x_D)$, where $\gamma(x_D)=\prod_{i\in D}\beta_i(1,0)^{x_i}\beta_i(0,1)^{1-x_i}$.
4. For a disjoint pair, $y_D=D\setminus x_D$ iff $|x_D|+|y_D|=|D|$. ∎

**Tightness.** Take $\prod_i(x_i+y_i)$, which is $1[y=\bar x]$ on DISJ. Its global rank is $2^n$, since each factor $\left(\begin{smallmatrix}0&1\\1&2\end{smallmatrix}\right)$ is invertible. Yet every completion has rank exactly $n+1$:

- Use the chain $x_j=\{1..j\}$, $y_j=\bar x_j$. The entry at $(x_i,y_j)$ is specified iff $i\le j$, and its value is $[i=j]$. This gives a unit-triangular $(n+1)\times(n+1)$ submatrix.
- Lemma 3.1 gives the matching upper bound $n+1$.

**Theorem 3.** Suppose that on DISJ, $Z=\sum_{\ell}W_\ell\odot P_\ell$, where $W_\ell$ has completion rank $\le r_\ell$ and $P_\ell$ is a product term. Then $Z$ has completion rank $\le\sum_\ell r_\ell(|D_\ell|+1)\le(n+1)\sum_\ell r_\ell$. If $Z\neq0$ on DISJ, then

$$2^{\lfloor n/384\rfloor}\le 2(n+1)\Big(\sum_\ell r_\ell\Big)ab .$$

With $r_\ell=1$ this reads $\log_2(2Lab)\ge\lfloor n/384\rfloor-\log_2(n+1)$, for $L$ product terms with any field, any signs and any magnitudes. This includes a low-rank part plus product terms: a *sum* regime.

**Examples of large-rank product terms covered:**

- XOR matrices $1[x_S\oplus y_S=c]$: global rank $2^{|S|}$, completion rank $\le|S|+1$;
- coordinatewise blocky matrices $\prod_i1[f_i(x_i)=g_i(y_i)]$;
- subcube rectangles;
- $\prod_i(x_i+y_i)$.

(An earlier draft of this note killed dangerous terms by a random face restriction. Lemma 3.1 makes that unnecessary and improves the constants.)

Checks (Part D):

- 80 random terms: agreement on DISJ and rank $\le|D|+1$;
- the chain pattern for $n\le7$;
- face.md run on 1 + 3 product terms with $|D|=(0,10,4,2)$ at $n=10$: Kronecker bound 1045, completion rank 20; returns $R_5$ exactly.

---

## 6. Prop. 4: what a full `Factors`$(r,r)$ extension would imply, and the cone case

**(a) Signed divisors.** Let $F=\theta-\sum_{i\le s}c_iE_i$ (equality matrices $E_i$) vanish exactly on NDISJ, i.e. an ETHR∘ETHR circuit of size $s$ for NDISJ. Then $Z:=F$ has the following properties:

- `Factors`$(Z,s+1,s+1)$;
- $Z\ne0$ on DISJ;
- $R_n\odot Z=F$ has `Factors`$(s+1,s+1)$.

Suppose some theorem said: "`Factors`$(Z,r,r)$, $Z\neq0$ on DISJ and `Factors`$(R_n\odot Z,a,b)$ imply $\log_2(2rab)\ge\varphi(n)$." Then $(s+1)^3\ge2^{\varphi(n)-1}$. That is an exponential ETHR∘ETHR (weak equality rank) lower bound for NDISJ, which is open ([SpectralSupport/REPORT.md](../../SpectralSupport/REPORT.md), Thm 5.2).

**(b) Entrywise positivity is not enough.** $Z:=F\odot F>0$ on DISJ, with `Factors`$((s+1)^2,(s+1)^2)$ and $R_n\odot Z=Z$. The same conclusion follows over $\mathbb R$.

**(c) The cone escapes this reduction.** Let $Z=\sum_\ell w_\ell B_\ell$ with $w_\ell>0$ and 0/1 equality matrices $B_\ell$. If $R_n\odot Z=Z$, then every $B_\ell$ lies inside DISJ.

An equality matrix inside DISJ has at most $2^{1.5n}$ ones. Its blocks $A_\kappa\times B_\kappa$ satisfy $|A_\kappa||B_\kappa|\le2^n$, so

$$\sum_\kappa|A_\kappa||B_\kappa|\le2^{n/2}\sum_\kappa\sqrt{|A_\kappa||B_\kappa|}\le2^{n/2}\Big(\sum|A_\kappa|\sum|B_\kappa|\Big)^{1/2}\le2^{1.5n}.$$

So $L\ge(3/2^{1.5})^n\approx1.06^n$. With $L=2^{o(n)}$, necessarily $R_n\odot Z\neq Z$, and the barrier reduction does not apply. Brute force confirms the maxima 2 and 6 for $n=1,2$, against the bounds 2.83 and 8. This is not evidence for the cone statement, only that it is not already barrier-blocked.

**(d) Why the cone is the right target.** A monotone comparison of a row value with a column value is a disjoint sum of at most $n+2$ 0/1 equality matrices, by splitting on the first differing bit of the ranks. The ratio reads of `Attention.lean` split additively into such a comparison, since $C+D>0$. Consequently:

- a band is a product of two comparisons;
- a record cell is a product of bands.

Hence the normalizer $Z=\sum_jT_j(\mathrm{st}_0,\mathrm{st}_j)$, with $T_j>0$, is a nonnegative combination of $L\le N(|U|(n+2)^2)^{2h}$ 0/1 equality matrices. This is a sketch; constants are not optimized. A cone theorem with $\log_2(2Lab)\ge n^{\Omega(1)}$ would therefore remove the rank hypothesis of face.md §5 for exact quotients.

---

## 7. Where the cone case stands

| Structure of $Z=\sum_{\ell\le L}w_\ell B_\ell$, $w_\ell\ge0$ arbitrary | Status |
|---|---|
| completion rank $2^{o(n)}$ (e.g. few labels per term) | face.md |
| few terms: $L\le0.04n$, any rank | Thm 2 |
| overlap $k$ with $k\log L=o(n)$, any rank | Cor. 2.3 |
| row-label entropy $\sum_{\ell\in C}\log K_\ell\le(1-\varepsilon)n$ for the large terms, rank $2^{o(n)}$ for the rest | Cor. 1.2 |
| coordinatewise (product) terms, $L\le2^{\varepsilon n}$ | Thm 3 |
| products of the above with a rank-$r$ weight | Cor. 2.4 |
| **multi-scale comparison and hash families: $2^{\Omega(n)}$ labels per term, unbounded overlap, non-coordinatewise labels (e.g. $1[\lfloor\langle a,x\rangle/2^t\rfloor=\lfloor(\theta-\langle b,y\rangle)/2^t\rfloor]$ over all $t$)** | **open** |

The open family defeats each tool:

- face/rank: the completion rank is large;
- pattern inversion: the overlap is large;
- class pigeonholing: the label entropy is about $n$ per term;
- products: the labels mix coordinates.

A3's Adversary 4 shows that heavy/light label splitting fails for multi-scale spectra. When such a family is built from coordinatewise equalities, Theorem 3 still applies: the completion rank is at most $n+1$ per product term. What is genuinely open is non-coordinatewise labels. A natural next step is a two-sided version of Theorem 1 that pigeonholes column classes inside the shattered face, combined with Lemma 2.1 applied to the comparison bits that remain undetermined after the restriction.

---

## 8. Check inventory (`verify_faceplus.txt`, 158/158)

| Part | What is checked | Count |
|---|---|---|
| A | face.md §§1–3 verbatim: 6 parameter sets × 7 fields × families × 2–3 factorization shapes; degrees against (2) | 128 |
| A2 | Prop. R (short columns, row subfamily); sharper count; controls: minimal $A$ needed, count failure, plain face.md on a long-column matrix | 11 |
| B | Theorem 1: shattering ≥ Sauer–Shelah, sub-instance is $R_{n'}$, rank drop, face on the sub-instance | 4 |
| C, C2 | Lemma 2.1; Theorem 2 pipeline (Q, F10007; random and overlap-1); Cor. 2.4 end to end | 8 |
| D | Lemma 3.1; tightness for $\prod(x_i+y_i)$; face.md on sums of product terms | 3 |
| E | face.md §4 constants for $D\le24$; $5(\sqrt5-2)\ge1$; $n'_T$ table; equality matrices inside DISJ | 4 |

No web access, no other agents, and no builds were used. Lean files were read only.
