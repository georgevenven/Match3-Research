# Sprint AB/B6 (Track B): the B3 detector is sum-coupled — parity-cube fooling, a keyed-head 3SUM transfer, and an automaton-width solver

**Verdict.** Track B's main aim is **not achieved**. I found no position-free solver with $W=o(N^{1/2-\epsilon})$ that works on every input. The note instead does four things:

1. **Audits the B3 trilinear mod-6 detector.** The identity is correct. It is a function of the pair sum, though, so it cannot be aggregated: it is invalid as a solver route.
2. **Proves a fooling-pair obstruction** for every residue-statistic route. This includes all of the detector's own low-order statistics.
3. **Proves a transfer principle.** A keyed sub-$\sqrt N$ solver with quadratic local maps would improve the best 3SUM algorithm known to me.
4. **Proves a new restricted upper bound.** It is exact and deterministic, with $W=O(R\log^3N)$ on inputs whose minimal digit automaton has width $R$. A matching barrier shows $R\ge (N-1)/n$ on Sidon inputs.

All checks: `python3 -B sprint/AB/B6/verify_b6.py` → **31/31 PASS in ≈5 s**. The transcript is in [`tests.txt`](tests.txt).

| Result | Statement (short) | Check |
|---|---|---|
| **Thm A** (audit of [B3](../B3/REPORT.md) Thm 1) | Detector exact. Value depends on $(a,b)$ only through $a+b$. B3 Thm 1A.2 is plain membership, decided by three hard-keyed heads at $W=O(\log^2N)$. $T<\sqrt N$ only beyond $N\approx2^{178}$–$2^{1770}$. B3's asymptotic exponents are understated | Suite A, 9 checks |
| **Thm B** (parity-cube fooling) | $X^\pm$ agree modulo **every block-missing modulus**, yet row $t$ flips. Fools every order-$<L$ BBR count, mod-$m_S$ convolution and residue-reading head. On B3's own basis $L>D$ at every tabulated $\log_2N\ge24$ | Suite B, 6 checks |
| **Thm C** (keyed 3SUM transfer) | 3SUM $\le$ all-target Match3 via a tagged reduction ($N=3n$, $M=N^4$). Hard-keyed and uniform heads are RAM-simulable in $O(Nm)$. So a keyed solver at $N^{1/2-\epsilon}$ with quadratic local maps gives 3SUM in $\widetilde O(n^{2-2\epsilon})$, beating AVW's $n^{1.9992}$ iff $\epsilon>0.0004$ | Suite C, 5 checks |
| **Thm D** (automaton contraction) | Deterministic, exact. $H=1$, $D=2n+1$, $m\le n+8+(n+2)R$, $p\le5\log_2N+4$, scores $\le0$, no extra rows. Gives $W=O(R\log^3N)$ for automaton width $\le R$ (binary or CRT digits). FullHead for every grid $S\ge N$; RealHead too | Suite D1–D3, 8 checks |
| **Prop E** (Sidon width barrier) | Sidon $\Rightarrow\sum_rR_r\ge N-1$ in every additive digit system, so $R\ge(N-1)/n$. Near-Sidon version $\sum_rR_r\ge N-1-nE'/2$ | Suite D4, 3 checks |

---

## 1. Setting

Rows hold $x_i\in[0,M)$, $M=N^4$. The output is $b_i=\mathbf 1[\exists j,k:\ x_i+x_j+x_k\equiv0\pmod M]$, with index reuse allowed. Since $0\le x<M$, $b_i=1$ iff $\tilde s_w(i):=wM-x_i\in X+X$ for some $w\in\{0,1,2\}$ with $0\le\tilde s_w\le2M-2$.

The model is that of [`work/PosFree.lean`](../../../work/PosFree.lean) and [`work/TraceWords.lean`](../../../work/TraceWords.lean):

- exactly $N$ position-free rows;
- per block, heads are summed and then an arbitrary local `act` runs;
- cost $W=mpHD$.

The two primitives are those of [`sprint/overview.md`](../../overview.md), with $q(u)=\lfloor Su\rfloor/S$:

- `outputGrid` (RealHead): $q\big(\sum_je^{t_j}v_j/\sum_je^{t_j}\big)$;
- `fixed` (FullHead): $\sum_jq\big(q(E_j/\sum_iE_i)v_j\big)$ with $E_j=q(e^{t_j})$, and total division ($Z=0\Rightarrow0$).

A **hard-keyed head** has score $0$ when the query key equals the row key and $\le-(\ln S+1)$ otherwise. This is the radix-split/Hamming parabola of [B3](../B3/REPORT.md) Thm 5. In FullHead such a head has $E_j\in\{1,0\}$ exactly.

## 2. Theorem A — audit of B3 Theorem 1 (the CRT–BBR trilinear detector)

**Setup.** Let $p_1<\dots<p_k$ be primes with $Q=\prod p_r>2M$. Let $m\in\{6,30\}$ have prime factors $q$, with CRT idempotents $e_q$. Choose exponents $a_q$ with $\prod q^{a_q}>k$, and set $D=\max_q(q^{a_q}-1)$ and
$$P(W)=\sum_q e_q\Big(1-\tbinom{W+q^{a_q}-1}{q^{a_q}-1}\Big).$$

**Theorem A.**

- **(A1) Exactness.** For $0\le W\le k$: $P(W)\equiv0\pmod m$ iff $W=0$, and $P\bmod q=\mathbf 1[q^{a_q}\nmid W]$. Let $g(Z)=P(k-Z)$ and $c_j=\Delta^jg(0)$. Then $c_j=0$ for $j>D$, and for every integer $d$
 $$\Psi(d):=\sum_{|S|\le D}c_{|S|}\,\mathbf 1[m_S\mid d]\equiv P\big(\#\{r:p_r\nmid d\}\big)\pmod m,\qquad m_S=\textstyle\prod_{r\in S}p_r .$$
 Hence $\Psi(d)\equiv0$ iff $Q\mid d$; for $|d|\le2M-2$ this means iff $d=0$.
- **(A2) Sum-coupling.** B3's trilinear form equals $\Psi(a+b-s)$ in both of its bases:
 - the character basis, of dimension $T_{2\rm way}=\sum_{|S|\le D}m_S$, i.e. $\langle u(s),\alpha(a)\odot\beta(b)\rangle$ with $\alpha(a)_{S,j}=\omega_S^{ja}$, $\beta(b)_{S,j}=\omega_S^{jb}$, $u(s)_{S,j}=c_{|S|}\omega_S^{-js}/m_S$;
 - the indicator basis, of dimension $T_{3\rm way}=\sum m_S^2$.

 So it depends on $(a,b)$ **only through $a+b$**. Every server matrix built from it, $F_C[a,b]=\sum_{s\in C}f(\Psi(a+b-s))$, is a function of $a+b$ (Hankel-type).
- **(A3) Thm 1A.2 is membership.** B3 Thm 1A.2 ("pair-held PIR") decides $\mathbf 1[wM-q_i\in C]$ for a query $q_i$ that **already sits in row $i$**. Three hard-keyed FullHead heads (one per $w$) decide this at $W=O(\log^2N)$: an empty key class gives $Z=0$ and output $0$. The machinery adds nothing there. It never addresses getting a pair sum $x_j+x_k$ to the row that needs it, which is where the $\sqrt N$ cost lies.
- **(A4) Exact sizes.** Use the first-$k$-primes basis and the exact optimal $a_q$; the exponent is $\log_NT$.

| $\log_2N$ | $k$ | $p_k$ | $D_{m=6}$ | $T_2$ ($m{=}6$) | $T_3$ ($m{=}6$) | $D_{m=30}$ | $T_2$ ($m{=}30$) | $T_3$ ($m{=}30$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 17 | 59 | 7 | 2.883 | 5.080 | 4 | 1.859 | 3.145 |
| 64 | 45 | 197 | 8 | 1.236 | 2.105 | 4 | 0.672 | 1.110 |
| 256 | 132 | 743 | 15 | 0.741 | 1.261 | 8 | 0.421 | 0.699 |
| 1024 | 419 | 2897 | 26 | 0.397 | 0.673 | 15 | 0.240 | 0.399 |
| 4096 | 1387 | 11497 | 63 | 0.280 | 0.477 | 24 | 0.114 | 0.190 |
| 16384 | 4734 | 45677 | 80 | 0.106 | 0.178 | 26 | 0.037 | 0.060 |

$T<\sqrt N$ first happens at:

| Variant | $\log_2N$ |
|---|---:|
| $T_{2\rm way}$, $m=30$ | ≈ 178 |
| $T_{3\rm way}$, $m=30$ | ≈ 385 |
| $T_{2\rm way}$, $m=6$ | ≈ 774 |
| $T_{3\rm way}$, $m=6$ | ≈ 1770 |

A full integer scan confirms that no variant is below $\sqrt N$ for any $\log_2N\le170$.

At $\log_2N=16384$ the exact exponents are 0.1057, 0.1783 and 0.0604. These exceed the bounds asserted in B3 Suite 1C ($<0.10$, $<0.16$, $<0.05$; see `verify_b3.py` lines 482–504). B3 estimated $k\approx p/\ln p$ and $D=\lceil\sqrt k\rceil$, $\lceil k^{1/3}\rceil$, and kept only the leading term. The qualitative $N^{o(1)}$ claim stands, but only asymptotically.

**Proof.**

- **(A1).** By Lucas, $\binom{n}{q^a-1}\bmod q=\prod_{i<a}\binom{n_i}{q-1}=\mathbf 1[\text{the low }a\text{ base-}q\text{ digits of }n\text{ are all }q-1]$. With $n=W+q^a-1$ this is $\mathbf 1[q^a\mid W]$. Combine the primes by CRT in $\mathbb Z_m$; $W=0$ is the only $W\in[0,k]$ divisible by every $q^{a_q}$, since $\prod q^{a_q}>k$.

  On $\{0,1\}^k$ a symmetric function of $Z=\sum z_r$ satisfies $g(Z)=\sum_j\Delta^jg(0)\binom Zj$. Here $\binom Zj=e_j(z)=\sum_{|S|=j}\prod_{r\in S}z_r$, and with $z_r=\mathbf 1[p_r\mid d]$ each product equals $\mathbf 1[m_S\mid d]$ by CRT. Since $g$ is an integer polynomial of degree $D$, all differences of order $>D$ vanish.
- **(A2).** $\frac1m\sum_{j<m}\omega^{j(a+b-s)}=\mathbf 1[m\mid a+b-s]=\sum_{u,v}\mathbf 1[a\equiv u]\mathbf 1[b\equiv v]\mathbf 1[s\equiv u+v]$.
- **(A3).** Matching rows have $E_j=q(e^0)=1$ and mismatches have $E_j=q(e^{t})=0$ because $e^t<1/(eS)$. So $Z$ is the class size and the output is positive iff the class is non-empty.
- **(A4).** Exact big-integer elementary symmetric sums. ∎

**Checks.**

- BBR for $m\in\{6,30\}$, $k\in\{5,\dots,60\}$, including vanishing of the Newton coefficients above $D$.
- B3's toy basis $\{2,3,5,7,11\}$, $M=625$, $D=2$: $\Psi(d)=0$ iff $d=0$, exhaustively over $|d|\le2M-2$. $T_{2\rm way}=317$, matching B3, and $T_{3\rm way}=12959$.
- Explicit $T_{3\rm way}$ coordinates and the complex character form agree with $\Psi(a+b-s)$ on 60 random and planted triples.
- Sum-coupling.
- Membership by keyed heads at $N=40$.

**Consequence.** The detector is a low-rank mod-6 representation of the pair-sum indicator $\mathbf 1[a+b=\tilde s]$. Deciding row $i$ is still $\mathrm{OR}_{j,k}[\Psi(x_j+x_k-\tilde s_i)\equiv0]$, which is the original question $\tilde s_i\in X+X$. The aggregation the representation supports — linear over pairs, as in MVF/DG PIR — computes
$$\sum_{j,k}\Psi(x_j+x_k-\tilde s)=\sum_{|S|\le D}c_{|S|}\,C_S(\tilde s),\qquad C_S(s)=\#\{(j,k):x_j+x_k\equiv s\ (\mathrm{mod}\ m_S)\}.$$
Theorem B shows that no function of these counts decides Match3. Its nonzero values $\{1,3,4\}$ can also cancel in such sums.

## 3. Theorem B — parity-cube fooling pairs (verified obstruction)

Let $J_1,\dots,J_L\subseteq[k]$ be disjoint nonempty blocks, $m_J=\prod_{r\in J}p_r$, $\delta_i=Q/m_{J_i}$ and $\Delta=\sum_i\delta_i$. A divisor $m\mid Q$ is **block-missing** if $\gcd(m,m_{J_i})=1$ for some $i$; let $\mathcal F$ be the set of these. Write $R_m(X)$ for the multiset of residues $x\bmod m$.

**Theorem B.** Assume $Q>2M$ and $2\Delta<M$. Fix:

- $c_0\in(M/4,M/3)$ and $t=M-2c_0$;
- $c(\varepsilon)=c_0+\sum_i\varepsilon_i\delta_i$ for $\varepsilon\in\{0,1\}^L$;
- any padding multiset $U\subset[0,c_0-\Delta)\setminus\{4c_0-M\}$.

Let $X^\pm=\{t\}\uplus\{c(\varepsilon):(-1)^{|\varepsilon|}=\pm1\}\uplus U$.

1. $R_m(X^+)=R_m(X^-)$ for every $m\in\mathcal F$.
2. Row $t$ is **YES** in $X^+$ and **NO** in $X^-$.
3. Hence no function $\Phi\big(t,(R_m(X))_{m\in\mathcal F}\big)$ decides Match3 at row $t$. This covers:
   - (a) every count $C_S(\tilde s)$, and every combination of such counts, with $S$ missing a block. In particular this includes **all order-$\le D$ statistics of the B3 detector when $D<L$**, and its aggregate $\sum_{j,k}\Psi(x_j+x_k-\tilde s)$;
   - (b) every mod-$m$ convolution, DFT or field-character statistic with $m\in\mathcal F$;
   - (c) every single-layer position-free protocol (any heads, arbitrary queries and `act`) whose head $h$ reads keys and values of row $j$ only through $x_j\bmod m_h$, with $m_h\in\mathcal F$;
   - (d) every protocol of any depth in which, for one fixed $m\in\mathcal F$, each row's state before the final `act` depends on its own value only through $x_j\bmod m$.

**Proof.**

(1) Suppose $m\in\mathcal F$ misses block $J_i$. Then $m$ is squarefree with all of its primes outside $J_i$, while $\delta_i$ contains every prime outside $J_i$; so $m\mid\delta_i$. The involution $\varepsilon\mapsto\varepsilon\oplus e_i$ swaps parities and fixes $c(\varepsilon)\bmod m$.

(2) In $X^+$, $t+c_0+c_0=M$, since $\varepsilon=0$ has even weight. In $X^-$, write odd-weight offsets as $o\in[\min\delta,\Delta]$:

| Combination | Range | Reason |
|---|---|---|
| $t+c(\varepsilon)+c(\varepsilon')$ | $M+o+o'\in(M,M+2\Delta]\subset(M,2M)$ | $2\Delta<M$ |
| $2t+c(\varepsilon)$ | $2M-3c_0+o\in(M,2M)$ | $c_0<M/3$ and $\Delta<M/2<3c_0$ |
| $3t$ | $\in(M,1.5M)$ | $c_0\in(M/4,M/3)$ |
| $t+u+u'$ | $\in(0,M-2\Delta)$ | $u,u'<c_0-\Delta$ |
| $t+u+c$ | $\in(M-c_0,M)$ | $u+o<c_0$ |
| $2t+u$ | $<2M$, and $=M$ only if $u=4c_0-M$ | that $u$ is excluded |

None of these is $\equiv0\pmod M$.

(3) For (c), row $t$ outputs $\mathrm{act}\big(t,(\mathrm{head}_h(t,R_{m_h}(X)))_h\big)$. For (d), induct over layers: all global information is a function of $R_m(X)$. ∎

**Checks (Suite B).**

- Basis $\{41,43,47,53,59\}$, $N=106$, $M=N^4$, $Q/2M=1.026$, $L=5$ singleton blocks, random distinct padding. Residue multisets agree modulo all 31 proper divisors of $Q$ and differ modulo $Q$.
- Brute-force Match3 gives row $t$ = YES/NO.
- The detector has order $D=2$. Every count with $|S|\le4$ agrees. The B3 aggregate is $16059=16059$ ($w=1$) and $15432=15432$ ($w=2$). Only the mod-$Q$ count differs: $1$ vs $0$.

**B3's own basis** (first $k$ primes, $Q>2M$; greedy blocks with a common product threshold):

| $\log_2N$ | 16 | 24 | 32 | 48 | 64 | 128 | 256 | 512 | 1024 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $D_{m=6}$ | 7 | 7 | 8 | 8 | 8 | 15 | 15 | 26 | 26 |
| $L$ | 6 | 8 | 10 | 15 | 16 | 34 | 63 | 104 | 197 |
| $\log_N$ (smallest separating modulus) | 1.60 | 1.76 | 1.75 | 1.86 | 1.62 | 1.90 | 1.96 | 1.86 | 1.93 |

So the fooling applies to B3's detector from $\log_2N=24$ on, but not at $\log_2N=16$, where $L=6\le D=7$. A separating statistic must use a modulus that contains a prime from every block, i.e. $\ge N^{1.6}$. Residue classes are then essentially singletons, and aggregating there is the original problem.

Asymptotically, $Q/2M<p_k$ and pairing the primes above $2k\sqrt{\ln k}$ gives $L\ge(\tfrac12-o(1))k$. Meanwhile $D=\Theta(k^{1/r})$ for an $r$-prime output modulus, and separating moduli are $\ge N^{2-o(1)}$. The tabulated greedy values are much better than this pairing bound. For tight bases ($Q/2M\to1$, primes $>4k$), singleton blocks give $L=k$: the only separating modulus is $Q>2N^4$.

**Scope.** Corollary D3 below solves these same pairs at $W=O(\log^3N)$. Theorem B is therefore an obstruction for *residue aggregation*, not a lower bound for the model. It is new relative to B3 Thm 1B (pigeonhole, $\mathbb F_4$ rank, Razborov–Smolensky) in two ways: it is information-theoretic, and it applies to arbitrary decoders of the statistics.

## 4. Theorem C — transfer from keyed solvers to 3SUM

**Keyed heads.** A FullHead head is keyed if either:

- it is **uniform** ($t_{ij}$ independent of $j$), or
- it is **hard-keyed**: key maps $\kappa_Q,\kappa_K$, computable in $O(m)$ word operations, give $t_{ij}=0$ if $\kappa_Q(h_i)=\kappa_K(h_j)$ and $t_{ij}\le-(\ln S+1)$ otherwise.

A RealHead head is **two-tier keyed** if $t_{ij}=\theta_0+\theta_1\mathbf 1[\kappa_Q(h_i)=\kappa_K(h_j)]+b(h_j)$. A **keyed protocol** uses only keyed heads.

**Lemma C1 (simulation).** A keyed head over $N$ rows of width $m$ can be evaluated exactly:

- FullHead: in $O(N(m+|\kappa|))$ word operations on the $S$-grid;
- RealHead two-tier: in $O(Nm)$ real-RAM operations.

*Proof.* Group the rows by $\kappa_K$.

- **FullHead, hard-keyed.** $E_j\in\{1,0\}$, so $Z_i=|K_i|$ and $\mathrm{out}_i=\sum_{j\in K_i}q\big(q(1/|K_i|)v_j\big)$. This is the same for every query with that key, and costs $O(|K|m)$ per class. An empty class gives $Z=0\Rightarrow0$.
- **RealHead, two-tier.** $\mathrm{out}_i=q\big((e^{\theta_1}A_K+e^{\theta_0}(A-A_K))/(e^{\theta_1}B_K+e^{\theta_0}(B-B_K))\big)$, using per-class and global sums of $e^{b_j}v_j$ and $e^{b_j}$. ∎

**Lemma C2 (tagged reduction).** Take 3-partite 3SUM $A,B,C\subset[-U,U]$ with $|A|=|B|=|C|=n$ and $U=n^3$. Set $N=3n$, $M=N^4\ (>72U+9)$, and
$$a'=8(a+U)+1,\qquad b'=8(b+U)+2,\qquad c'=M-16U-3+8c.$$
In all-target reuse Match3 on $A'\cup B'\cup C'$, row $a'$ (resp. $b'$, $c'$) is YES iff $a$ (resp. $b$, $c$) lies in a zero-sum triple.

*Proof.* $a'+b'+c'=M+8(a+b+c)\in(0,2M)$. For the other type combinations:

| Type | Sum | Why it is $\not\equiv0\pmod M$ |
|---|---|---|
| AAC | $M+16a+8c-1$ | lies in $(0,2M)$, and $\ne M$ (parity mod 8) |
| BBC | $M+16b+8c+1$ | lies in $(0,2M)$, and $\ne M$ (parity mod 8) |
| AAA, AAB, ABB, BBB | $\in(0,48U+7)$ | $<M$ |
| ACC, BCC | $\in(M,2M)$ | strictly between multiples |
| CCC | $\in(2M,3M)$ | strictly between multiples |

∎

**Theorem C.** Suppose a keyed protocol (FullHead, or two-tier RealHead on a real RAM) solves all-target reuse Match3 on all size-$N$ inputs, with $W=mpHD$, and its local maps run in time $O((mH)^\gamma p^{O(1)})$ for some $\gamma\ge1$. Then 3SUM on $n$ integers in $[-n^3,n^3]$ runs in time $O(n\,W^\gamma p^{O(1)})$.

In particular, $W\le N^{1/2-\epsilon}$ and $\gamma=2$ give $\widetilde O(n^{2-2\epsilon})$. The historical comparison here was against the deterministic $O(n^{1.9992})$ exponent, giving the threshold $\epsilon>0.0004$. For the [more recent short-integer listing comparison](../LiuProjection/README.md), accepting Liu's two lemmas at the stated rates changes the threshold to $\epsilon>(2-1.83399743)/2=0.083001285$. With linear local maps ($\gamma=1$), even $\epsilon=0$ would give $\widetilde O(n^{1.5})$.

*Proof.* Lemma C2, then layer-by-layer simulation with Lemma C1, costs $D(N\,T_{\rm loc}+HNm)\le N\,W^\gamma$, since $D(mH)^\gamma\le(DmH)^\gamma\le W^\gamma$. ∎

**Remarks.**

- **Not a lower bound.** AVW refutes the 3SUM hypothesis; this is a conditional transfer only.
- **Which solvers are keyed.** B3 Thm 5's trie passes, the Thm D protocol below, and membership-type heads are keyed. B3 Thm 5's workers check all pairs of two $\sqrt N$-blocks inside `act` ($T_{\rm loc}=\Theta(m^2)$), consistent with the $n^2$ the transfer gives. Any keyed $\sqrt N$ solver with linear local work would put 3SUM in $n^{1.5+o(1)}$.
- **Not covered:**
  - dense or soft scores whose RAM simulation needs $\Theta(N^2)$ or AVW-type thin products, e.g. inner-product scores or [B4](../B4/REPORT.md)-style dense-score heads;
  - multi-tier FullHead heads with non-vanishing secondary tiers, such as B3 S2.3's self-group anchor at $-\beta/4$, where per-query rounding breaks the class tables;
  - local maps slower than $(mH)^\gamma$.

  A sub-$\sqrt N$ solver must use one of these, or it improves 3SUM.
- **Checks (Suite C).**
  - The reduction holds on 400 random and planted instances (224 YES), with exact row answers.
  - Literal $O(N^2)$ Decimal FullHead evaluation equals the class table bit for bit ($N=48$, $S=2^{16}$, $\beta=13$).
  - Negative control: $\beta=4<\ln S$ changes all 48 rows.
  - The uniform head and the RealHead two-tier head with key bias match their class tables.

## 5. Theorem D — automaton-width contraction (new restricted upper bound)

**Digit systems and width.**

- *Binary:* the MSB-first code of length $n=\lceil\log_2M\rceil$.
- *CRT:* the concatenation of the $\lceil\log_2p_r\rceil$-bit expansions of $x\bmod p_r$, with $Q>2M$.

For a prefix $\pi$ of a code word, its residual is $L_\pi=\{\sigma:\pi\sigma\in\mathrm{code}(X)\}$. The states at level $r$ are the distinct nonempty $L_\pi$ with $|\pi|=r$; together they form the minimal layered DFA, i.e. the quasi-reduced OBDD of $\mathbf 1_X$. Let $R_r(X)$ be the number of states at level $r$ and $R(X)=\max_rR_r(X)$.

**Theorem D.** For all $N$ and $R$ there is a **deterministic, exact** position-free protocol with these parameters:

| Parameter | Value |
|---|---|
| Heads per block $H$ | $1$ |
| Depth $D$ | $2n+1$ |
| Width $m$ | $\le n+8+(n+2)R$ |
| Precision $p$ | $\le5\log_2N+4$ (FullHead with $S\in[N,2N)$; any $S\ge N$ works with $p=O(\log S)$) |
| Scores | $-\beta\cdot\mathrm{Ham}\le0$ with $\beta=\lceil\ln S\rceil+1$ |
| Rows | exactly $N$, no positions, no extra rows |

On **every** input with $R(X)\le R$ it outputs all-target reuse Match3 at every row. Hence
$$W\le\big(n+8+(n+2)R\big)\,(5\log_2N+4)\,(2n+1)=O(R\log^3N)\qquad(\text{leading term}\approx160\,R\log_2^3N).$$
The same holds for CRT digits, with $n$ replaced by $\sum_r\lceil\log_2p_r\rceil$, and in RealHead with $S\ge8N(R+1)$, $\beta\ge\ln(8N^2(R+1)^2)+1$ and rounding decodes.

**Protocol.** An initial block's `act` writes the code bits and sets $\nu_n:=1$. Then, for $r=n-1,\dots,0$, two blocks run:

- **Layer A — hard-keyed class average on the $r$-bit prefix.**
  - Score: $-\beta\,\mathrm{Ham}(\mathrm{pref}_r x_i,\mathrm{pref}_r x_j)$. It is bilinear: $q=(2\beta b,-\beta,-\beta\textstyle\sum b)$ and $k=(b',\textstyle\sum b',1)$.
  - Value: $(\mathbf 1[b{=}0],\mathbf 1[b{=}0]\nu,\mathbf 1[b{=}1],\mathbf 1[b{=}1]\nu)$, where $b$ is bit $r+1$ and $\nu$ is the level-$(r+1)$ name.
  - FullHead returns exactly $\frac{\lfloor S/|K|\rfloor}{S}(c_0,c_0\nu_0,c_1,c_1\nu_1)$. Each row reads off its two children's names $(\nu_0,\nu_1)$ as ratios, with $0$ for an empty child.
- **Layer B — uniform head.**
  - It broadcasts $(\tau^e\bmod P)_{e<2R}$, where $\tau=1+\nu_0+(R_{r+1}+1)\nu_1$ and $P$ is a prime $>\max(N,(R+1)^2)$.
  - The output $\frac{\lfloor S/N\rfloor}{S}\sum_jv_j$ gives exact integer power sums $\sigma_e\equiv\sum_\tau w_\tau\tau^e\pmod P$, with $1\le w_\tau\le N$.
  - Berlekamp–Massey on $2R$ terms returns $\prod(1-\tau x)$. The roots are found by searching $[1,(R_{r+1}+1)^2]$; this is local work.
  - Every row now holds the level-$r$ state set. It names states by lexicographic rank, sets $\nu_r$ to the rank of its own $\tau$, and stores the level-$r$ table.

**Final `act`.** With the whole DFA in hand, for each $w$ with $\tilde s=wM-x_i\in[0,2M-2]$, run the carry DP MSB→LSB on triples (state$_y$, state$_z$, required carry). The carry update is $c'=s_i+2c-y_i-z_i\in\{0,1\}$, and acceptance needs $c=0$ at the end. In CRT the DP runs digit-wise mod $p_r$ with no carry. Output the OR.

**Proof.**

1. **Canonical names.** $L_\pi=0L_{\pi0}\cup1L_{\pi1}$, so by induction the pair of children's names is canonical for $L_\pi$.
2. **Exact head outputs.** FullHead outputs are exact for integer values, because $q(w\,v)=w\,v$ on the grid when $w=\lfloor S/K\rfloor/S$. This needs only $S\ge N$.
3. **Exact decoding.** By Massey (1969), $\sum_{i\le K}w_i\tau_i^e$ with distinct nonzero $\tau_i$ and nonzero $w_i$ (here $P>N$ and $P>\max\tau$) has linear complexity exactly $K\le R$, and BM recovers its unique minimal polynomial from $2K$ terms.
4. **Sum check.** The DP invariant: the low parts must satisfy $y'+z'=s'+c\,2^{i}$. Residual languages capture every completion.
5. **Width count.** $m$ = $n$ bits $+\ \nu$ + 4 values + $2R$ power sums + $\sum_{r<n}R_r\le nR$ table entries + 3 scratch coordinates.
6. **Precision.** $p$ must hold $S$, $P$, $\beta n$ and $x<2^n$. ∎

**Corollaries.**

- **(D1) Digit products.** For $X=\{\sum_ia_i2^{\beta i}:a_i\in A_i\}$, $R\le\max|A_i|$. Adding or removing one element changes each $R_r$ by $\le1$. With $c$ digit sets of size $a$, $N=a^c$, so $R\le N^{1/c}+t$ for $t$ extra elements and $W=O(N^{1/c}\log^3N)$. These spread sets are near-Sidon in energy: $E(X)\approx\prod_iE(A_i)\le2^cN^2$. Measured with a planted triple:

  | $(a,c)$ | (4,3) | (6,3) | (8,3) | (3,5) | (4,4) |
  |---|---:|---:|---:|---:|---:|
  | $R$ | 7 | 8 | 11 | 5 | 7 |
  | $E/N^2$ | 5.06 | 6.05 | — | 12.60 | 9.21 |

- **(D2) Intervals.** A union of $K$ intervals has $R\le2K+1$, plus extra elements.
- **(D3) Separation from Theorem B.** In CRT digits ordered by blocks, the state is (parity so far) × (partial digit of one of two block values). Hence $R\le5$ plus the padding width. Measured: CRT width 5 and binary width 17, with the $X^\pm$ pair solved exactly at $W=347{,}334$. So residue aggregation provably fails on these instances, while a keyed attention protocol solves them at $W=O(\log^3N)$.
- **Random sets.** $R\approx N$ (measured 63/64 and 128/128), as expected.

**Checks (Suite D).**

- The product DP equals brute force on every row of 9 families: digit products, random sets, intervals, and duplicate-heavy inputs.
- A head-level simulation under exact FullHead semantics reconstructs the true minimal DFA at every level and answers every row.
- Exactness holds for $S\in\{N,10^9{+}7,2^{64},7^{60}\}$.
- The RealHead variant decodes the same DFA.
- One protocol layer was evaluated literally with Decimal over all $N^2$ scores.
- Negative control: a budget of $R-1$ is flagged by the decoder.

**Constants.** $W<\sqrt N$ needs roughly:

| Width | $\log_2N$ |
|---|---:|
| $R=N^{1/3}$ | ≳ 179 |
| $R=N^{1/4}$ | ≳ 111 |
| $R=N^{1/8}$ | ≳ 69 |

The result is asymptotic, like Theorem A's sizes, but the overhead is polylogarithmic rather than $e^{\Theta(\sqrt{\log N\log\log N})}$. At practical sizes the measured $W$ is $2.8$–$6.3\times10^5$.

## 6. Proposition E — the Sidon width barrier

A digit system is **additive** if, for every cut $r$, $\iota(x)=A_r(\text{prefix})+B_r(\text{suffix})$ in an abelian group $G$, where $\iota:\mathbb Z\to G$ is a homomorphism injective on $(-2M,2M)$. Binary codes in any bit order ($G=\mathbb Z$) and CRT codes with $Q>2M$ ($G=\mathbb Z_Q$) are additive.

**Proposition E.**

1. If $X$ is Sidon with $N$ elements, then in every additive digit system $\sum_{r<n}R_r(X)\ge N-1$, so $R(X)\ge(N-1)/n$.
2. If $X$ has $E'$ ordered nontrivial additive quadruples, then $\sum_rR_r\ge N-1-nE'/2$.
3. Adding or removing one element changes each $R_r$ by at most $1$. On single-triple Sidon inputs (a Sidon base plus a planted triple), $R\ge(N-4)/n-3$, so Theorem D costs $\Omega(N\log^2N)$ there.

**Proof.**

1. **Thin rectangles.** Suppose a state at level $r$ had prefixes $\pi\ne\pi'$ and suffixes $s\ne s'$. Then $x=\pi s$, $y=\pi's'$, $x'=\pi s'$, $y'=\pi's$ all lie in $X$, and $\iota(x)+\iota(y)=\iota(x')+\iota(y')$. So $x+y=x'+y'$ with $\{x,y\}\ne\{x',y'\}$, contradicting Sidon.

   **Branching.** A trie node at depth $r$ with two children has $|L_\pi|\ge2$, so its state owns only $\pi$. Hence $R_r$ is at least the number of branching nodes at depth $r$. A binary trie with $N$ leaves has $N-1$ branching nodes.
2. A shared state with $a\ge2$ prefixes and $b\ge2$ suffixes yields $a(a-1)b(b-1)\ge2a$ distinct nontrivial quadruples. These are disjoint across the states of one level, so at most $E'/2$ branching nodes per level are shared.
3. Only the residual of $\mathrm{pref}_r(w)$ changes. ∎

**Checks.**

| Set | $N$ | $R$ |
|---|---|---|
| Random Sidon | 32 – 256 | ≈ $N$ (e.g. 255 at $N=256$) |
| Erdős–Turán $\{2pk+(k^2\bmod p)\}$ | 37 – 257 | ≈ $0.76N$ |
| Random Sidon, CRT digits | 42 | 41 |

The thin-rectangle property and $\sum_rR_r\ge N-1$ were checked on all of them. The near-Sidon bound was checked with $E'=8$ and $E'=16$ ($\sum R_r=5321\ge168$ and $5347\ge37$). Control: the low-width digit products have fat rectangles.

**Consequence.** Automaton contraction — the "nonseparable contraction" direction — cannot help in the single-triple Sidon regime used by B3 Thm 3 and earlier lower bounds, in any additive digit system.

More generally, in Theorem D every row learns $X$. Suppose a row's final state determines $X$ on a family $\mathcal F$ of inputs that agree at that row. The head sums it receives carry $Dmp\le W$ bits, so $W\ge\log_2|\mathcal F|$. That is $\Omega(N\log N)$ on Sidon-type families. A sub-$\sqrt N$ all-input solver must therefore keep each row ignorant of most of $X$.

## 7. Status of the suggested directions

- **Hybrid integer + field aggregation.** Both integer counts $C_S$ and $\mathbb F_4$/DG characters are functions of residue multisets mod $m_S$. Below order $L$ Theorem B fools them. At order $\ge L$ the moduli are $\ge N^{1.6}$ on B3's basis ($\ge N^{2-o(1)}$ asymptotically, $=Q$ on tight bases), and the residue classes are mostly singletons.
- **Nonseparable iteration/contraction.** Theorem D is the positive form of this direction. Proposition E bounds it on Sidon inputs in every additive digit system.
- **Matching support / adaptive hashing.** Theorem B(d) covers single-modulus adaptivity across layers. Switching moduli across layers escapes Theorem B, but I found no construction that exploits it below $\sqrt N$, and none is claimed.
- **Dense-score heads.** These are outside Theorem C; this case is open.

## 8. Open problems

1. **Non-keyed heads.** Can heads whose RAM simulation needs dense or thin matrix products (AVW-type) give a sub-$\sqrt N$ Match3 solver? Theorem C says nothing about them.
2. **Real TT-rank vs OBDD width.** Does the real tensor-train rank of Sidon indicators also grow like $N/\log N$, or can real-valued contraction beat Proposition E?
3. **Promise certification.** Can a protocol cheaply certify $R(X)\le R$, so that several digit systems (binary, CRT, other radices) can be OR-combined into one solver for the union of classes?
4. **Multi-modulus residue protocols.** Extend Theorem B to adaptive protocols that change moduli across layers.

## 9. Files

- [`verify_b6.py`](verify_b6.py) — suites A–D. Pure Python standard library, ≈5 s, 31 checks.
- [`tests.txt`](tests.txt) — the transcript: `SUMMARY: 31/31 checks passed`.

**Inputs read (not modified):**

- [`sprint/AB/B3/REPORT.md`](../B3/REPORT.md): Thm 1A/1B, Thm 3, Thm 5.
- `sprint/AB/B3/verify_b3.py`: Suite 1C, lines 482–504.
- [`sprint/A17/REPORT.md`](../../A17/REPORT.md) and [`sprint/A24/REPORT.md`](../../A24/REPORT.md).
- `work/PosFree.lean`, `work/TraceWords.lean`, `output/{FullHead,RealHead,Grid}.lean`.
- `sprint/overview.md` and `tmp/geometry/avw.txt`.
