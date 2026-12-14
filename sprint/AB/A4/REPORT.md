# A4 — Private block bits and the face broadcast: a joint-cost lower bound for coarse-key second layers, with the barriers that stop it

> **Reading note.** For the per-input extension see [A12](../A12/report.md) and the corrected [actual-column argument](../../Columns/actual.md). [Correction register](../../../docs/corrections.md)

**Track A.** Two-layer `PosFree.outputGrid` ([work/PosFree.lean](../../../work/PosFree.lean)). Exactly $N$ rows, no positions, modulus $M=N^4$, index reuse. The embedding, local maps `act` and `read`, and all scores are arbitrary. The cost is $W=mpHD$ with $D=2$.

## 0. Verdict

* **No unconditional power lower bound is obtained.** The unrestricted two-layer question remains open. Section 9 names the two missing ingredients. Propositions 2–4 show why each natural shortcut fails.
* **New partial theorem (Theorem 1).** Restrict only the second layer, as follows. At the target rows, every second-layer head's exponentiated score kernel has *linear rank* at most $r$. Examples: each head's keys take at most $r$ distinct values, the queries at the targets take at most $r$ values, or the score is a receiver term plus a sender term ($r=1$, which includes uniform global pooling). Then
$$
 W^9\,r^4\,\log(2N)\ \ge\ c\,N,\qquad\text{so } W\ \ge\ N^{1/9-o(1)}\ \text{ whenever } r=N^{o(1)} .
$$
  The first layer is completely unrestricted: dense, arbitrary embedding, arbitrary score spread, exact softmax and output rounding, with no stability or margin hypothesis. In **both** layers, exact real comparisons (ties at grid points) and the scalar softmax normalizer are handled exactly, not approximated.
* **Mechanism (the requested "joint cost through an output vector that is unpredictable after the first layer").** There are $T$ independent blocks, and each carries a private fair bit (a planted pair or not) at a public target row.
  * Lemma 1 (exact *face broadcast*): at the targets, a rank-$\le r$ second layer is a **local decoder of each target's own first-layer state plus one shared message** of $B=O(rHm\cdot Hmp)$ bits. The message is the face of a global vector $\Lambda$ in a hyperplane arrangement.
  * Lemma 3 (an XOR bound imported from [planted_xor.md](../../planted_xor.md) (12)): any *fixed* local decoder gets the whole $T$-bit vector right with probability at most $2(9/16)^T$.
  * Hence $B\ge 0.83T-2$. Balancing $T$ against the first-layer cost gives the exponent $1/9$.
* **Counterexamples and barriers (all verified).**
  * **Prop. 2.** The rank hypothesis cannot be dropped on this law. A two-layer network with $O(1)$ heads and width, whose target-read head has $3T+1$ keys, solves all-row Match3 on it exactly.
  * **Prop. 3.** Genuine softmax semantics without a rank limit give nothing in cell models. Positive receiver weights, receiver-independent values, the scalar normalizer and exact output rounding together compute every convolution count exactly with $O(\log n)$-bit cells. Any cell-model proof must therefore use the rank of the second-layer scores.
  * **Prop. 4.** Under a 3-party query-cell abstraction, the targets' first-layer states *jointly* can determine the whole output vector: answers of $O(\log N)$ bits at $n$ distinct query points recover each party's set. So "unpredictable after the first layer" cannot mean high conditional entropy. It has to be measured against *local* decoders with a *bounded* shared message, which is exactly what Lemma 1 provides.

## 1. Model and conventions

`PosFree.outputGrid` is used exactly as in the Lean file:

* `embed` $:\mathbb Z_M\to\mathbb R^m$.
* A head $h$ scores rows $u,v$ by the bilinear form `score` $=\sum_a\langle u,Q_ha\rangle\langle v,K_ha\rangle$. Its value coordinates are linear forms $v_{h,o}$.
* Each head coordinate is the **exact** softmax mean, followed by the monotone grid quantizer `Grid.q`.
* `raw` $=\sum_h$ coord. There is **no residual**, and `step` $=$ `act(raw)`.
* `read` is applied to the final row state.

**Precision.** $p$ is the word precision in `TraceWords`: on the inputs considered, each quantized head coordinate takes at most $2^p$ values. So for a reachable mean $u$, the quantized value $q(u)$ is determined by the ternary signs of $u-\theta$ over at most $2^p$ public cut points $\theta$. The ternary sign records the equality case.

**State count.** Because there is no residual, a row's first-layer state $Z=\mathrm{act}_1(\mathrm{raw})$ is a function of its $Hm$ quantized values. It therefore ranges over at most $2^{pHm}$ states.

**Correctness.** We require joint correctness at the designated target rows with probability $\ge2/3$ on each input, over any public coins. Deterministic exact models qualify. Remark 5.3 covers per-target error $\le1/20$.

**Definition (target-linear rank).** Let $\mathcal S$ be the set of reachable first-layer states and $\mathcal S_T\subseteq\mathcal S$ those occurring at target rows. Second-layer head $h$ has *target-linear rank* $r_h$ if the matrix $[\exp \mathrm{score}_h(z,z')]_{z\in\mathcal S_T,\ z'\in\mathcal S}$ has real rank $r_h$. Put $r=\max_h r_h$. Then $r_h\le$ the number of distinct keys $K_hz'$, and $r_h\le$ the number of distinct queries at targets. A score of the form $\alpha(z)+\beta(z')$ gives $r_h=1$.

## 2. Lemma 1 (face broadcast — exact, with ties and the normalizer)

**Lemma 1.** Write $e^{\mathrm{score}_h(z,z')}=\sum_{l=1}^{r_h}\varphi_{h,l}(z)\psi_{h,l}(z')$ on $\mathcal S_T\times\mathcal S$. For an input with first-layer states $Z_1,\dots,Z_N$, put
$$
\Lambda_h=\Big(\textstyle N_{l,o}=\sum_j\psi_{h,l}(Z_j)v_{h,o}(Z_j),\ \ D_l=\sum_j\psi_{h,l}(Z_j)\Big)_{l\le r_h,\ o\le m}\in\mathbb R^{r_h(m+1)}.
$$
Let $\Pi$ be the tuple over heads of the ternary sign vectors of $\Lambda_h$ against the linear forms
$$
\ell_{z,o,\theta}(\Lambda_h)=\sum_l\varphi_{h,l}(z)\,(N_{l,o}-\theta D_l),\qquad z\in\mathcal S_T,\ o\le m,\ \theta\text{ a cut}.
$$
Then every target's final output equals $G(Z_c,\Pi)$ for a fixed function $G$. Moreover $\Pi$ takes at most $2^{B}$ values, where
$$
 B\ \le\ \sum_h 2r_h(m+1)\log_2\!\big(|\mathcal S_T|\,m\,2^p+1\big)\ \le\ 2Hr(m+1)\,(pHm+p+\log_2 m+1).
$$

*Proof.* At a target with state $z$, the head-$(h,o)$ mean is
$$
\frac{\sum_j e^{\mathrm{score}_h(z,Z_j)}v_{h,o}(Z_j)}{\sum_j e^{\mathrm{score}_h(z,Z_j)}}=\frac{\sum_l\varphi_{h,l}(z)N_{l,o}}{\sum_l\varphi_{h,l}(z)D_l},
$$
and the denominator is a sum of exponentials, hence positive. So $\mathrm{mean}\gtrless\theta$ exactly when $\ell_{z,o,\theta}(\Lambda_h)\gtrless0$, including equality. These ternary signs fix every quantized coordinate, hence `raw`, $\mathrm{act}_2$ and `read`. The normalizer enters only through this positive denominator, so it is never estimated.

For the count, a nonempty set of points with a given sign vector is relatively open and convex. It is a cell, within the flat $F$ cut out by its zero forms, of the induced arrangement of at most $L$ hyperplanes. Two facts finish the bound:

* A flat of codimension $k$ is an intersection of $k$ of the hyperplanes, so there are at most $\binom Lk$ of them.
* $L$ hyperplanes cut a $j$-dimensional space into at most $\sum_{i\le j}\binom Li$ cells.

Hence the number of faces is at most $\big(\sum_{i\le d}\binom Li\big)^2\le(L+1)^{2d}$, with $d=r_h(m+1)$ and $L_h\le|\mathcal S_T|m2^p$. Finally use $|\mathcal S_T|\le2^{pHm}$. $\square$

*Checks.* T2 decodes 3492 rounded means exactly from (receiver coefficients, signs), ties included, using exact `Fraction`s. T3 checks the face bound against the face numbers of generic arrangements.

## 3. Lemma 2 (block law and tags)

Fix $T\ge1$ and $n\ge1$ with $T(2n+1)\le N$. Put $M=N^4$, $R=\lfloor M/(400T^2)\rfloor$, $Q=2R+1$, $S_1=10T^2+1$, $S_2=S_1+10T^2$, $\sigma_t=S_1+t$ and $\tau_t=S_2+(T+1)t$ for $t<T$. Rows take the signed values below, read modulo $M$:

| Row | Value |
|---|---|
| Alice $(t,u)$ | $Q\sigma_t+u$ |
| Bob $(t,w)$ | $Q\tau_t+R-w$ |
| target $c_t$ | $-(Q(\sigma_t+\tau_t)+R)$ |
| pad (fills to exactly $N$ rows) | $0$ |

Here $u,w\in[0,R)$.

**Lemma 2.** The zero-sum multisets with reuse are exactly two kinds:

* $\{0,0,0\}$;
* $\{\mathrm{Alice}(t,u),\mathrm{Bob}(t,w),c_t\}$ with $u=w$.

In particular $c_t$ is positive iff block $t$ contains a pair $u_i=w_j$.

*Proof.* Every value has magnitude at most $V\le Q(S_1+S_2+(T-1)(T+2))+R$, and $3V\le320RT^2<M$. So a triple vanishes mod $M$ iff its integer sum is $0$. Alice and Bob values are positive and targets are negative. Go by the number of targets in the triple:

* **No target.** The sum is zero only for $\{0,0,0\}$.
* **At least two targets.** The sum is at most $-Q(2S_1+S_2-T^2)-R<0$.
* **Exactly one target $c_s$.** The sum is $Q\cdot D+\mathrm{off}$ with $|\mathrm{off}|\le R<Q$, so it vanishes iff $D=0$ and $\mathrm{off}=0$. By pairing:

| Pairing | $D$ | Can $D$ be $0$? |
|---|---|---|
| pad, pad | (sum is $c_s\ne0$) | — |
| pad, Alice | $\sigma_t-\sigma_s-\tau_s\le T-S_2$ | no ($<0$) |
| pad, Bob | $\tau_t-\sigma_s-\tau_s\le T^2-S_1$ | no ($<0$) |
| Alice, Alice | $S_1-S_2+t+t'-s(T+2)$ | no ($<0$) |
| Bob, Bob | $S_2-S_1+(t+t')(T+1)-s(T+2)$ | no ($>0$) |
| Alice, Bob | $(t-s)+(T+1)(t'-s)$ | only if $t=t'=s$, and then $\mathrm{off}=u-w$ |

In the Alice–Bob case, $|t-s|<T+1$ forces $t=s$ and then $t'=s$. $\square$

T1 exhaustively classifies every zero-sum multiset over the full alphabet for five pairs $(T,R)$. It also checks $3V<N^4$ at the stated $R$.

**Law $\mathcal B_T$.** Blocks are independent. Let $y_t\sim$ Bernoulli$(1/2)$ be independent fair bits:

* If $y_t=0$, block $t$ follows $P$: its $2n$ symbols $u,w$ are i.i.d. uniform on $[0,R)$.
* If $y_t=1$, it follows $Q$: one uniform position on each side gets a common uniform value. This is exactly the pair of laws in [planted_xor.md](../../planted_xor.md).

An accidental equality changes the answer at $c_t$ from $y_t$ with probability at most $n^2/R$ per block. So the total accidental rate is $\varepsilon_{\rm acc}\le Tn^2/R\le 200T/N^2$.

## 4. Lemma 3 (first-layer XOR bound at the public targets)

**Lemma 3.** For $S\subseteq[T]$ with $|S|=k\ge1$ and any $f_t:\mathcal S\to[-1,1]$, the first-layer states $Z_{c_t}$ at the targets satisfy
$$
\Big|\,\mathbb E_{\mathcal B_T}\Big[\prod_{t\in S}f_t(Z_{c_t})(-1)^{y_t}\Big]\Big|\ \le\ \Big(\frac{C_0k^3\,Hmp\log(2N)}{n}\Big)^k+8^{-k}
$$
for an absolute constant $C_0$.

*Proof.*

1. **Reduce to a signed measure.** Since $\mathbb E_{y}[(-1)^y\mu_y]=(P-Q)/2$, the expectation equals $2^{-k}\,\mathbb E\int F\,d(P-Q)^{\otimes S}$, with $F=\prod f_t$ and the blocks in $S^c$ drawn from $(P+Q)/2$. Fix the $S^c$ blocks. Together with the targets and pads they become public rows.
2. **Simulate the first layer with comparisons.** A target value is public. For each head and coordinate, quantization is a binary search with $p$ comparisons of the form
$$
\textstyle\sum_{\rm Alice}e^{s}(v-\theta)+\sum_{\rm pub}e^{s}(v-\theta)\ \ge\ -\sum_{\rm Bob}e^{s}(v-\theta),
$$
   a comparison of a real held by Alice with a real held by Bob, equality included. So $F$ is fixed by $L=kHmp$ adaptive two-party real comparisons.
3. **Combine the comparisons.** By planted_xor's "Combining many comparisons into one reliable transcript", a public-coin protocol of worst-case cost $O(L\log 2N+\log(2/\delta))$ computes all of them, with full-transcript failure at most $\delta$ on every input. Take $\delta=16^{-k}/2$. Then $h\le C_1kHmp\log(2N)$.
4. **Apply (12).** For each fixing of the coins, the simulated $\tilde F$ is a $[-1,1]$-valued function of an $h$-bit transcript on $k$ groups of $n$ symbols over alphabet $R$. Bound (12) of planted_xor gives
$$
\Big|\int\tilde F\,d(Q-P)^{\otimes k}\Big|\le\big(Ck^2(h+k\ln(2Rn))/n\big)^k .
$$
5. **Pay for simulation failures.** Since $|(P-Q)^{\otimes k}|\le(P+Q)^{\otimes k}$, a measure of mass $2^k$, failures cost at most $2^{k+1}\delta$.
6. **Collect terms.** Divide by $2^k$ and use $\ln(2Rn)\le5\ln(2N)$. $\square$

*Status of the import.* (12) is proved in [planted_xor.md](../../planted_xor.md). [XorReferee/REPORT.md](../../XorReferee/REPORT.md) audits it as sound and even claims a sharper power of $k$. The present argument uses (12) as stated.

## 5. Theorem 1

**Theorem 1.** Take a two-layer `PosFree.outputGrid` model with any $H,m,p$, arbitrary embedding, arbitrary first layer and arbitrary $\mathrm{act}_1,\mathrm{act}_2,$ `read`. Suppose it is jointly correct at all targets with probability $\ge2/3$ on every input of the Lemma 2 alphabets, and that its second-layer heads have target-linear rank at most $r$. With $w=Hmp$,
$$
w^9\,r^4\log(2N)\ \ge\ c\,N\qquad\text{equivalently}\qquad W=2Hmp\ \ge\ c'\Big(\frac{N}{r^4\log 2N}\Big)^{1/9}.
$$

*Proof.*

1. **Choose the law.** Take $T=\lfloor(N/(32C_0w\log 2N))^{1/4}\rfloor$. If $T<1$ then $w\ge cN/\log N$ and we are done; we may also assume $N\ge6T$. Use $\mathcal B_T$ with $n=\lfloor(N/T-1)/2\rfloor\ge N/(4T)$. Then $\Pr[\text{all targets correct}]\ge2/3-\varepsilon_{\rm acc}\ge1/2$ and outputs equal $y$.
2. **Fix the message.** By Lemma 1, the outputs at the targets are $G(Z_{c_t},\Pi)$, and $\Pi$ has at most $2^B$ values. So some fixed $\pi$ satisfies $\Pr[\forall t:\ G_\pi(Z_{c_t})=y_t]\ge2^{-B-1}$.
3. **Fourier expansion.** Write $U_t=G_\pi(Z_{c_t})$. Then
$$
\Pr[U=y]=2^{-T}\sum_{S}\mathbb E\Big[\prod_{t\in S}(-1)^{U_t+y_t}\Big].
$$
4. **Apply Lemma 3 to every $S$.** Since $k\le T$, Lemma 3 gives
$$
\Pr[U=y]\ \le\ 2^{-T}\big[(1+\rho)^T+(9/8)^T\big],\qquad \rho=C_0T^3w\log(2N)/n\le 4C_0T^4w\log(2N)/N\le\tfrac18 .
$$
   The right side is at most $2(9/16)^T$.
5. **Compare.** So $B\ge T\log_2(16/9)-2\ge0.83T-2$. Lemma 1 gives $B\le2Hr(m+1)(2w+\log_2 2m)\le12rw^2$, using $Hm\le w$ and $\log_2(2m)\le m\le w$.
6. **Conclude.** Hence $14rw^2\ge0.83\,(N/(32C_0w\log 2N))^{1/4}-1$, which rearranges to the claim. $\square$

**Corollaries.**

* **(a) Few key classes.** If every second-layer head has $N^{o(1)}$ distinct keys on reachable states, or $N^{o(1)}$ distinct queries at targets, then $W\ge N^{1/9-o(1)}$.
* **(b) Global pooling.** Uniform second-layer attention, or any score of the form $\alpha(z)+\beta(z')$, has $r=1$ and gives $W\ge\widetilde\Omega(N^{1/9})$.
* **(c) Trade-off.** Every two-layer solver with $W=N^{o(1)}$ needs second-layer target-linear rank $r\ge N^{1/4-o(1)}$. Prop. 2 shows that rank $O(T)$ already suffices on $\mathcal B_T$: its target-read head has $3T+1$ keys and target-linear rank $\le T$. This is consistent with (c) at $T\approx N^{1/4}$.

**Remarks.**

* **5.1 — What is unrestricted.** The proof needs no first-layer stability, margin, few-levels or rank condition. In layer 1, exact ties are handled by the equality-preserving comparison combiner; in layer 2, by ternary faces. The normalizer is a positive denominator and is never estimated.
* **5.2 — Relation to other repository results, as read here.** These comparisons rest on reading the cited notes, not on a formal check.
  * [score_levels.md](../../score_levels.md) needs few score levels in **every** layer.
  * [checkerboard.md](../../checkerboard.md) (8) allows one unrestricted layer, but its suffix must have sparse or *stable* expansions. Here the second layer is dense and tie-sensitive.
  * [paired_cells.md](../../paired_cells.md) and [SpreadTargets](../../SpreadTargets/REPORT.md) bound dense second layers through cancellation budgets $C,C_2$. Theorem 1 allows unbounded cancellation but restricts key structure. The hypotheses are complementary.
* **5.3 — Per-target error.** Suppose each target is marginally correct with probability $\ge 1-1/20$. By Markov, with probability $\ge1/2-\varepsilon_{\rm acc}$ at most $T/10$ targets err. A union over those error patterns costs $2^{H_2(0.1)T}$ with $H_2(0.1)=0.469<0.83$, giving the same exponent (checked in T4).
* **5.4 — Own symbol.** Letting `read` also see the row's own symbol multiplies $|\mathcal S_T|$ by $T$. This only adds $\log_2T$ inside $B$.

## 6. Proposition 2 — the rank hypothesis is necessary on this law

**Prop. 2.** On the Lemma 2 alphabet with $N=T(2n+1)$, there is a two-layer network that outputs all-row Match3 exactly. Exact softmax with output rounding is used throughout. It has three first-layer heads of bilinear rank $\le8$, two second-layer heads, width $O(1)$ and $p=O(\log N)$. Its target-read head has at most $3T+1$ distinct keys.

**First layer** ($L=\Theta(\log N)$):

* **Head 1** (only at Alice receivers $x$, writing $\gamma(x)=c_{t(x)}$). Bob rows get score $-L(s_x+s_y+\gamma)^2$; the own target gets $-L/2$; other targets get $\le-3L/2$; Alice rows get $-2L$. The value is $\mathbb 1[\text{Bob}]$, so the mean is $\approx1$ iff a partner $w=u$ exists.
* **Head 2** is the mirror image for Bob receivers.
* **Head 3** copies role and block through the rank-3 score $-L(s_x-s_y)^2$. Duplicate rows have identical features, so the copy is exact.

**Second layer:**

* **Head 4** (targets only). Block-$t$ Alice rows with flag 1 get score $L$; the own target gets $L/2$; unflagged block-$t$ Alice rows get $0$; everything else gets $\le-2L$. The value is $\mathrm{isA}\cdot f_1$.
* **Head 5** (Alice and Bob receivers) copies the flags by attending to identical states.

T5 runs this network on 10 random block inputs (228 rows), including accidental equalities in small alphabets. Softmax is computed in 80-digit `Decimal` with output grid $2^{-20}$. Every output equals brute-force Match3 mod $N^4$, and the 0/1 decisions sit at distance $\approx1/2$ from the cut. Head 4 shows $\le3T+1$ distinct keys.

*Consequence.* Theorem 1's restriction is exactly what this law tests. **Content-addressed** second-layer keys defeat it. An unconditional bound needs a law on which content addressing does not help, i.e. private target values (§9).

## 7. Proposition 3 — genuine softmax semantics alone do not help in cell models

The setting is the cell model of [paired_cells.md](../../paired_cells.md): public targets $t\in[0,2n-2]$ and workers $z\in\mathbb Z_{2n}$ with simultaneous cells $A_z(X),B_z(Y)$.

**Construction.**

* Take a prime $P\equiv1\pmod{2n}$ with $P>n$, and $g$ of order $2n$.
* The cells are $A_z=\hat X_P(z)$ and $B_z=\hat Y_P(z)$, each $\lceil\log_2P\rceil$ bits.
* One softmax head per target uses positive integer weights $w(t,z)=(g^{-tz}\bmod P)\in[1,P-1]$, i.e. score $\ln w$.
* The value is receiver-independent: $v_z=(A_zB_z\bmod P)/P$.

**Why it computes the count exactly.**

* The normalizer $D_t=\sum_zw(t,z)$ does not depend on the input.
* $N_t=\sum_zw(t,z)(A_zB_z\bmod P)\equiv 2n\sum_{i+j=t}X_iY_j\pmod P$.
* With grid $S>2PD_t$, rounding $PD_t\,q_S(\text{mean})$ to the nearest integer returns $N_t$ exactly, hence the exact count.

T6 checks this exactly with `Fraction`s for $n\in\{4,8,16,32\}$ over 25 inputs each and all targets. Cells take $\le16$ bits and grids $\le23$ bits. The score matrix $\ln w(t,z)$ has rank $2n-2$, which is full on its nonzero rows (row $t=0$ is identically zero).

*Consequence.* Positivity, receiver-independent values, the scalar normalizer and exact rounding together do **not** protect a cell-model bound. Unlike [B16](../../B16/REPORT.md) Thm 1.3, no receiver-dependent value is used. Any cell-model proof must use the **rank of the second-layer scores**, which is the resource Theorem 1 uses.

## 8. Proposition 4 — "unpredictable after layer 1" cannot mean conditional entropy

Consider the 3-party query-cell abstraction: a row's state is the $b$-bit answers of each party at the row's own symbol. Let Bob answer $\beta(B,x)=\prod_{b\in B}(x-b)\bmod P$, with $b=\lceil\log_2P\rceil=O(\log N)$ bits.

**Prop. 4.** The answers at any $n$ distinct target symbols determine $B$ (by monic interpolation). The same holds for Alice. So the targets' joint states determine the output vector, $H(Y\mid Z_C)=0$. Yet each single target state is a simultaneous-message answer and has only small advantage for its own bit.

T7 recovers $B$ exactly in 20 trials. Realizability of these answers by an actual softmax head is **not** claimed: this is a barrier at the abstraction level.

*Consequence.* A lower bound must use that each output is computed **locally**, from the row's own state plus a limited shared object. Lemma 1 supplies exactly this when the rank is low.

## 9. Remaining gap (precise)

An unconditional power bound along this route needs **both** of the following. Neither exists, and the first is false in the naive form.

1. **A replacement for Lemma 1 for content-addressed kernels.** With keys that encode symbols (for example rank-3 Gaussian scores), the kernel restricted to the target receivers can have rank up to the number of distinct target states. Head 5 of Prop. 2 is already full-rank on all-row receivers. So no shared-message bound holds in general. What would be needed is a statement that content-addressed reads retrieve only what some *single* source row holds. That is precisely the open "dense second layer with unbounded cancellation" problem of [paired_cells.md](../../paired_cells.md) and [SpreadTargets](../../SpreadTargets/REPORT.md).
2. **A private-target XOR bound.** Prop. 2 shows that public block targets let content addressing succeed. A hard law needs private target values, i.e. many private sparse output locations. The first-layer state at a private target is then a 3-party (number-in-hand) computation. The needed statement is a $k$-group XOR bound for planted *triples* with private targets over a large alphabet: a 3-party analogue of (12) with $\|\Pi_*(Q-P)^{\otimes k}\|_1\le(\mathrm{poly}(k)\,h/n)^k$. Neither (12) nor the simultaneous-cell compressions (which need menus over the receiver's symbol) give it.

**Approximate low rank does not rescue Lemma 1.** Bounded keys in low dimension give small $\varepsilon$-rank, but a face can change under any $\varepsilon$-perturbation when some target mean lies within $\varepsilon$ of a cut. No margin assumption is available, so exact comparisons block this route too.

## 10. Files and verification

* [REPORT.md](REPORT.md) — this report.
* [verify_a4.py](verify_a4.py) — stdlib only, deterministic seeds, about 5 s. Run it with `python3 -B sprint/AB/A4/verify_a4.py`. It covers:
  * T1: Lemma 2, exhaustive.
  * T2: Lemma 1, exact decoding.
  * T3: the face bound.
  * T4: the Fourier identity, the closing inequality, and Remark 5.3.
  * T5: Prop. 2, the full two-layer network.
  * T6: Prop. 3, exact NTT and score rank.
  * T7: Prop. 4, Reed–Solomon recovery.
* [tests.txt](tests.txt) — transcript. All 7 groups pass.

**What is proved and what is imported.**

* Lemmas 1–2, Theorem 1's assembly, and Props. 2–4 are proved here.
* Lemma 3 imports planted_xor (12) and its comparison combiner, both audited in [XorReferee](../../XorReferee/REPORT.md).
* The finite checks exercise the constructions and identities. They do not certify the asymptotic constants $C_0$ and $c$.
* No other repository file was modified.
