# Sprint AB/B2 (Track B): Code-Addressed Multi-Probe Heads, a Depth-1 Solver for Public-Support Inputs (Sparse Sidon with Isolated Hits Included), and Why Composed Incomplete Filters Stay at $\sqrt N$

## 1. Verdict

- **Worst case: not achieved.** I found no unconditional $O(\log N)$-layer construction with $W = mpHD < N^{1/2-\delta}$ that works on every input. The idea from the brief, composing incomplete 3SUM-indexing filters through multicast depth, does not beat $\sqrt N$ on sparse Sidon inputs (§5). The obstruction is carrying candidate identities between filters, and the small checks below measure it.
- **Strongest real progress (proved, and checked on small cases).** It is a new attention primitive plus one application, both for inputs promised to lie in a public universe:
  - **Theorem B2.1 (code-addressed multi-probe head).** Fix a public family of probe sets, each of at most $\rho$ addresses. One softmax head in one layer lets every row decode exactly which of its $\rho$ addresses occur in the input. The width is $O(\rho\log N)$; act decodes by least squares against a public Gram matrix.
    - For comparison, $\rho$ single-address heads cost $mH \ge 2\rho^2$ at depth 1, and $W \ge 2\rho^2 p/D$ when spread over $D$ layers.
  - **Theorem B2.2 (public-support Match3).** For any fixed public universe $U \subseteq \mathbb Z_M$, a depth-1, 2-head model solves all-output Match3 with reuse on every input $X \in U^N$, at $W = O((r_U^*+1)\log^2 N)$.
    - Here $r_U^* = \max_{a\in U}\#\{y\in U: -a-y\in U\} \le R_U$, the maximal representation number.
    - It is deterministic and zero-error, with arbitrary duplicates. It works under both `fixed R` (`FullHead`) and `outputGrid R` (`RealHead`).
  - **Corollary B2.3.** Fix any $\delta>0$ and a random public universe $U$ of size $N^{2.25-\delta/2}$. Then $W = O(N^{1/2-\delta}\log^2 N)$ on all of $U^N$. That set contains the sparse-Sidon-with-planted-isolated-hits inputs supported in $U$. A public Sidon universe gives $W = O(\log^2 N)$.
- **Randomness and distinctness.** The model is deterministic: the codes are a fixed nonuniform lookup. Randomness appears only in the existence proof, and the codes used in the checks are certified exactly. Inputs need not be distinct.
- **Honest scope.** This is a promise class, and the model depends on $U$.
  - The $W$ exponent for this class is plausibly also reachable through [`A16`](../../A16/REPORT.md) Thm 1A's sort-based cell-probe compiler with a sorted dictionary, at depth $\Theta(\log^3 N)$. I did not check that route.
  - What B2 adds: depth 1, no ranks, sorting or dedup; the multi-probe head itself; and the observation that sparse Sidon with isolated hits is easy whenever its support lies in a public universe of small representation number. A grep of the sprint reports found no earlier "public universe or support" result. [`A20`](../../A20/REPORT.md) Thm 3A is a different promise: neighbourhoods of a reference set.

| Item | Statement | Status |
|---|---|---|
| Thm B2.1 | one head reads presence of $\rho$ public-family addresses, width $O(\rho\log N)$, $p=O(\log N)$, both primitives | proved (§3); code conditions certified exactly on every $(a,x)\in U\times U$ (S2) |
| Thm B2.2 | public-support Match3, $D=1$, $H=2$, $W=O((r_U^*+1)\log^2N)$, deterministic, zero error, duplicates allowed | proved (§4); 97 inputs × 4 settings exact (S3) |
| Cor B2.3 | random $U$, $\lvert U\rvert=N^{2.25-\delta/2}$: $W=O(N^{1/2-\delta}\log^2N)$; Sidon $U$: $O(\log^2N)$ | proved (Chernoff); concentration measured (S1) |
| §5 | multicast composition of incomplete filters: count-level saturates, identity-level needs $\approx 1.5N/m_f$ identities per target, refinement peaks at $\approx 0.79N$ candidates | specific to this construction family; measured (S5) |
| worst case $W<N^{1/2-\delta}$ | — | **open** |

## 2. Model and notation

- **Model.** [`work/PosFree.lean`](../../../work/PosFree.lean): rows carry no positions, and `step P A X i = A.act (raw P A X i)` with `raw = Σ_h coord`.
  - Scores are bilinear: `Σ_a project u (Q h a) * project v (K h a)`.
  - There is no residual connection, so a row's own data returns only through attention (a copy head).
  - Cost: `cost = card F * p * card H * blocks.length` $= mpHD$.
  - Precision follows [`TraceWords.lean`](../../../work/TraceWords.lean): every coordinate, projection, logit and head output lies on the grid $Q(t)=\lfloor t2^g\rfloor/2^g$ ([`Grid.lean`](../../../work/Grid.lean)), held in $p$ bits.
- **Primitives.**
  - [`FullHead`](../../../work/FullHead.lean): $E_j=Q(e^{t_j})$, $Z=\sum_j E_j$, and output $\sum_j Q(Q(E_j/Z)\,v_j)$.
  - [`RealHead`](../../../work/RealHead.lean): output $Q(\sum_j e^{t_j}v_j/\sum_j e^{t_j})$.
- **Problem** ([`overview.md`](../../overview.md)). Row $i$ outputs $[\exists j,k:\ x_i+x_j+x_k\equiv 0 \pmod M]$, with $M=N^4$ and index reuse allowed.
- **Universe notation.** For $U\subseteq\mathbb Z_M$:
  - the representation count is $r_U(s)=\#\{(y,z)\in U^2: y+z\equiv s\}$, and $R_U=\max_s r_U(s)\ge |U|^2/M$;
  - the candidate set of $a$ is $L(a)=\{y\in U: -a-y\in U\}$, so $|L(a)|=r_U(-a)$;
  - $r_U^*=\max_{a\in U}|L(a)|$ and $P_a = L(a)\cup\{a\}$.
- **Key fact.** For $X\in U^N$, row $a$ answers YES iff some $y\in L(a)$ has both $y$ and $-a-y$ in $\operatorname{supp}X$. Both lie in $P_a$. So each target needs only the presence bits of at most $r_U^*+1$ public addresses.

## 3. Theorem B2.1: the code-addressed multi-probe head

**Setup.**
- Fix a public universe $V\subseteq\mathbb Z_M$ and public sets $P_v\subseteq V$ with $v\in P_v$ and $|P_v|\le\rho$.
- Fix codes $k:V\to\{\pm1\}^m$. Write $K_P$ for the matrix with columns $k_y$, $y\in P$, and $G_P=K_P^\top K_P$ for its Gram matrix.
- The calibrated direction is $w_P=K_PG_P^{-1}\mathbf 1$, so that $\langle w_P,k_y\rangle=1$ for every $y\in P$.
- The row with value $v$ stores $q_v=\sum_{y\in P_v}\beta_{v,y}k_y$, where $\beta_v=\mathrm{grid}(\lambda G_{P_v}^{-1}\mathbf 1)$.

**Block** ($D=1$, $H=2$, $\mathrm{card}\,F = 2m+2$, coordinates $x,\mathbb 1,k_0..k_{m-1},q_0..q_{m-1}$):
- `embed v`: sets $x=v$, $\mathbb 1=1$, $k_t=k_v[t]$ and $q_t=q_v[t]$.
- **Head 1 (probe).** Logit $t_{ij}=\sum_t q_{x_i}[t]\,k_{x_j}[t]-\lambda$; the $-\lambda$ is the bilinear pair $(\mathbb 1,\mathbb 1)$. Value: $k_{x_j}$, written into coordinates $k_t$.
- **Head 2 (copy).** Logit $\lambda_2(\langle k_{x_i},k_{x_j}\rangle-m)$. Value: $x_j$, written into coordinate $x$.
- **`act`.**
  - Set $\hat a=\mathrm{round}(\mathrm{raw}_x)$ and $\hat u = G_{P_{\hat a}}^{-1}K_{P_{\hat a}}^\top\,\mathrm{raw}_k$.
  - Declare $y$ present iff $\hat u_y\ge\theta_{\hat a,y}=e^{t_y}/\bigl(2N(e^{T_{\rm hi}}+e^{T_{\rm off}})\bigr)$. All of these are public numbers.
  - Then apply any Boolean function of $(\hat a,\text{presence})$.

**Code conditions.** All three are checkable exactly:
- (A) $G_{P_v}\succeq\frac m2 I$ for all $v$;
- (B) $\langle w_{P_v},k_x\rangle\le\rho_{\rm off}<1$ for all $v$ and all $x\in V\setminus P_v$ (the proof uses $\rho_{\rm off}=\frac12$);
- (C) $\Delta:=\max_{x\ne y}|\langle k_x,k_y\rangle|\le m/2$.

**Parameters.**
- $\lambda=\Gamma_1/(1-\rho_{\rm off})$ with $\Gamma_1=\ln(32N^2)$.
- $\lambda_2=\Gamma_2/(m-\Delta)$ with $\Gamma_2=\ln(8NM)$.
- Grid $\varepsilon=2^{-g}\le\min\bigl(\tfrac1{100N^2},\tfrac1{8NM}\bigr)$.

**Theorem B2.1.**
1. Under (A)–(C), take any $X\in V^N$ (arbitrary multiplicities) and any row $i$ with $x_i=v$. Then `act` recovers $v$ and the exact set $P_v\cap\operatorname{supp}X$, under both `FullHead` and `RealHead`.
2. Independent uniform codes satisfy (A)–(C) with positive probability once $m\ge\max\{16\rho\ln(4|V|^2),\ C_0(\rho+\ln|V|),\ 8\ln(8|V|^2)\}$, where $C_0$ is absolute.
3. Hence, for $|V|\le\mathrm{poly}(N)$: $m=O(\rho\log N)$, $p=O(\log N)$, and the block costs $W=(2m+2)\cdot p\cdot 2\cdot 1=O(\rho\log^2N)$.

*Proof sketch.*
1. **Existence.**
   - (A) follows from the smallest-singular-value bound for an $m\times\rho$ Rademacher matrix (Vershynin, *HDP* Thm 4.6.1), with a union bound over the $|V|$ sets.
   - (B): condition on the codes of $P$ satisfying (A). Then $w_P$ is fixed, with $\|w_P\|^2=\mathbf 1^\top G_P^{-1}\mathbf 1\le 2\rho/m$. For $x\notin P$, $k_x$ is independent of $w_P$, so Hoeffding gives $\Pr[\langle w_P,k_x\rangle>\frac12]\le e^{-m/(16\rho)}$. Take a union bound over the $|V|^2$ pairs.
   - (C): Hoeffding plus a union bound.
2. **Selection.**
   - Head-1 logits are $0$ up to grid rounding of $\beta$ on $P_v$ (measured deviation $\le 8\cdot10^{-7}$), and at most $-\Gamma_1$ off $P_v$.
   - So the off-set mass is $\pi_{\rm out}\le Ne^{-\Gamma_1}=1/(32N)$.
   - Every present $y\in P_v$ carries weight $u_y=c_ye^{t_y}/Z\ge 1/(N+1/(32N))$. The row's own value $v\in P_v$ is always present, which makes the head empty-safe.
3. **Decoding.**
   - The head output is $o=K_Pu+\ell+\eta$, with leakage $\|\ell\|_2\le\pi_{\rm out}\sqrt m$ and rounding $\|\eta\|_2\le N\varepsilon\sqrt m$. Under `FullHead`, the rounding instead perturbs $u$ by at most $N\varepsilon$.
   - Hence $\|\hat u-u\|_\infty\le\|\ell+\eta\|_2/\sigma_{\min}(K_P)\le\sqrt2(\pi_{\rm out}+N\varepsilon)<0.06/N$.
   - Present weights are $\ge 0.94/N$ after that error, while $\theta\approx 1/(2N)$, and absent $u_y=0$. So presence is decoded exactly.
4. **Copy.** The row's own value has logit $0$ and every other value has logit $\le-\Gamma_2$. So $|\hat a-v|\le Ne^{-\Gamma_2}M+N\varepsilon M\le\frac14$.
5. **Precision.**
   - With the $-\lambda$ and $-\lambda_2m$ shifts, all logits lie in $[-2\lambda_2m,\,10^{-6}]$. Exponentials are $\le 1+o(1)$, $Z\le N$, values are $\le M$, and stored query entries are $\le\sum|\beta|$.
   - So everything fits $p=g+\lceil\log_2M\rceil+1=O(\log N)$ bits; with $M=N^4$ and the minimal grid this is $p\approx 9\log_2N+5$. $\square$

**Remarks.**
- **Fan-out and repeated addressing are free.** Any number of rows may probe the same address; attention has no congestion. One head reads $\rho$ addresses. This is the "use nonuniform `act` and fan-out better than block triples" ingredient: `act` performs least squares on a public Gram matrix, and nothing is sorted or routed.
- **A public family is essential.** For input-dependent $\rho$-sets, the union bound in (B) runs over $|V|^{\rho+1}$ pairs. That gives $m=O(\rho^2\log N)$, no better than $\rho$ separate heads.
- **Versus single-address heads.** $\rho$ heads using the equality and own trick (the [`two_pass.py`](../../two_pass.py) §2.5 style) need $H\cdot m\ge2\rho\cdot\rho$ at depth 1, and $W\ge 2\rho^2p/D$ over $D$ layers. Quadratic cost caps $R_U$ at $N^{1/4}$ for $O(\log N)$ depth; B2.1 removes that cap.
- **Measured constant.** Empirically (S4), $m^*\approx 6$–$9\cdot\rho\ln(|V||\mathcal P|)$.
- **Extension (not verified).** A second value channel carrying $\mathrm{content}_j\cdot k_{x_j}$ would let the same head read per-address contents, as $\hat u'_y/\hat u_y$.

## 4. Theorem B2.2 (depth-1 public-support solver) and Corollary B2.3

**Theorem B2.2.**
- **Construction.** Fix $U\subseteq\mathbb Z_M$ with $|U|\le\mathrm{poly}(N)$. Apply B2.1 with $V=U$, $P_a=L(a)\cup\{a\}$ and $\rho=r_U^*+1$. Let `act` output 1 iff some $y\in L(a)$ has both $y$ and $-a-y$ present.
- **Guarantee.** For every $X\in U^N$ (any multiplicities), all $N$ output bits are exact under `FullHead` and `RealHead`.
- **Cost.** $D=1$, $H=2$, $\mathrm{card}\,F=O((r_U^*+1)\log N)$ and $p=O(\log N)$, so $W=O((r_U^*+1)\log^2N)\le O((R_U+1)\log^2N)$.
- **Properties.** Deterministic, zero error, no distinctness assumption. It is a promise problem: outputs on inputs with values outside $U$ are unspecified.

*Proof.* Row $a$ is YES iff some $y\in L(a)$ has $y$ and $-a-y$ both in $\operatorname{supp}X$, and both values lie in $P_a$. B2.1 decodes $P_a\cap\operatorname{supp}X$ exactly. Index reuse is automatic: $y=a$, $y=-a-y$ and $j=k$ all fall out of the same test. $\square$

**Corollary B2.3.**
1. **Random universes.** Fix $\delta\in(0,\frac12]$ and let $U$ be uniform of size $N^{2.25-\delta/2}$.
   - The mean representation is $|U|^2/M=N^{1/2-\delta}$. The unordered pairs $\{y,s-y\}$ are independent, so Chernoff gives $R_U\le N^{1/2-\delta}+O(\sqrt{N^{1/2-\delta}\log N}+\log N)$ w.h.p.
   - Fixing such a $U$, the B2.2 model has $W=O(N^{1/2-\delta}\log^2N)$ on every $X\in U^N$.
   - This covers at least $(|U|/N)^N=N^{(1.25-\delta/2)N}$ input sets. [`A20`](../../A20/REPORT.md) Thm 3A covers $2^{O(s\log N)}$ inputs around one reference set.
2. **Sparse Sidon with isolated hits is inside.**
   - $U$ contains about $|U|^3/M=N^{2.75-1.5\delta}$ ordered additive triples. S1 measured 2037 against a prediction of 2048, and 14127 against 13769.
   - A random $N$-subset of $U$ is Sidon with constant probability (S1: 49–58 of 60).
   - Planting triples taken from $U$ into such a subset therefore yields sparse Sidon inputs with isolated hits, and all of them are solved.
3. **Public Sidon universes.** $R_U\le2$ and $|U|$ can reach about $\sqrt M=N^2$, which gives $W=O(\log^2N)$. S3 checks a greedy Sidon universe with $m=256$.
4. **Limits: where hardness must live.**
   - $R_U\ge|U|^2/M$ forces $|U|\le N^2\sqrt{R_U}$. So $R_U\le N^{1/2-\delta}$ allows only $|U|\le N^{2.25-\delta/2}$, and a single such $U$ holds at most a $(|U|/M)^N$ fraction of all inputs.
   - Contrapositive (a statement about families, not a lower bound): if some input family needs $W\ge N^{1/2-o(1)}$ from every construction, then no universe containing all of its supports has $R_U\le N^{1/2-\delta}$. The open worst case lives in *spread* supports.

**Relation to prior constructions.**
- `two_pass`, `four_pass` and `B16` reach $\sqrt N\,\mathrm{polylog}$ without using $U$.
- [`B22`](../../B22/REPORT.md) Thm 2B covers the opposite regime: small sumset, additively structured inputs. B2.2 covers additively unstructured inputs in a sparse public universe.
- [`A16`](../../A16/REPORT.md) Thm 1A deduplicates, ranks, then runs Batcher merge-split plus segmented multicast. Fed a sorted dictionary of the $d$ distinct values ($S=d$, $T=O(r_U^*\log N)$ probes, $R_{\rm adapt}=O(\log N)$), it should give the same exponent at depth $\Theta(\log^3N)$. Not checked.

## 5. The requested attempt: multicast composition of incomplete 3SUM-indexing filters

**Setup.**
- A filter for modulus $K$ tests whether $h_K(s)\in h_K(X)+h_K(X)$.
- It is wrap-aware: residues $(wM-x_i)\bmod K$ for $w\in\{0,1,2\}$.
- It is complete (no false negatives) but incomplete (false positives).
- In the sum-per-target paradigm, a filter at width $m_f$ has $K\approx m_fN$ ([`A15`](../../A15/REPORT.md) Thm 1B: $m\cdot\mathbb E[\mathrm{FP}]=N$).
- Composition through depth can be done at the bit level, or by carrying pair identities.

**Findings.** These are specific to this construction family. The numbers come from S5: $N=64$, $M=2^{24}$, a Sidon base plus 2 planted hits, giving 6 YES rows and 58 NO rows.

1. **Count-level AND saturates.**
   - Filters at $K\approx 2N, 4N, 8N$ (4 primes each): one filter passes 100% of NO rows. The AND of four passes 100%, 100% and 98.3%.
   - Each NO target sees about $1.5N^2/K=1.5N/m_f$ false candidate pairs: measured 50.0, 23.5 and 11.6, against predicted 49.1, 24.3 and 12.3.
   - So every cheap filter, and every AND of cheap filters, passes essentially everything.
2. **Identity-level AND is the CRT joint filter.**
   - It gave 0 false passes, since $\prod K>3M$.
   - But running it means each target carries its $\approx1.5N/m_f$ candidate identities from filter to filter. That needs width $\ge1.5N/m_f$, which balances against $m_f$ at $\approx\sqrt N$. This is [`A22`](../../A22/REPORT.md)'s list-recovery crossing law again.
   - Even granting linear-cost identity carrying the balance stays at $\sqrt N$. B2.1 provides linear cost only for *public* families, and these lists depend on the input.
3. **Multicast depth as refinement.** Carry bucket-pair candidates and refine the resolution $K\to2K$.
   - On a random Sidon-like set with $N=256$ and $M=2^{32}$, the median candidate list $|C_K(s)|$ at $k=0,2,4,6,7,8,9,10,12,16,20$ is $2,8,32,124,\mathbf{203},195,156,102,30,2,0$. The peak is $0.79N$ at $K=2^7$.
   - Skipping resolutions only moves the cost into reading bucket contents, about $N$ values.
   - Spreading the lists over worker rows is local witnessing, which runs into the $\sqrt N$ tuple wall.
4. **What does work.** If the first filter is *public* (independent of $X$) and leaves each target a short list from a public family, B2.1 carries those identities in one layer. That is exactly B2.2. Composition of incomplete filters pays off in the public-support regime, and not on sparse Sidon inputs with spread support.

## 6. Verification ([`verify_b2.py`](verify_b2.py), transcript [`tests.txt`](tests.txt))

`python3 verify_b2.py` uses only the standard library and runs in about 90 s. **All checks pass.**

- **S1 (random universes, $N=16,32$).**
  - $R_U$ concentrates: $R_U/\text{mean}$ falls from 5.50 to 1.38 at $N=16$ (mean 4 to 256), and from 4.95 to 1.67 at $N=32$ (mean 5.65 to 137).
  - Exact counts come from one big-integer squaring (Kronecker substitution).
  - Triple counts and Sidon fractions are as quoted in §4.
- **S2 (exact code certificates on all of $U\times U$).** Three facts are certified exactly:
  - the realized head-1 gap is $\ge\Gamma_1$, in integer arithmetic (8.486 against 8.436, and 9.062 against 9.011);
  - $G_{P_a}-\frac m2I\succ0$ for every $a$, by $LDL^\top$ over the rationals;
  - the copy gap is $\ge\Gamma_2$.

  Instances:

  | $N$ | $\lvert U\rvert$ | $R_U$ | $r_U^*$ | $m$ | $\rho_{\rm off}$ |
  |---|---|---|---|---|---|
  | 12 | 240 | 18 | 10 | 1024 | 0.340 |
  | 16 | 512 | 22 | 18 | 1536 | 0.345 |
  | 16 (greedy Sidon) | 104 | 2 | 2 | 256 | 0.360 |

- **S3 (exact end-to-end simulation of the $D=1$, $H=2$ model).**
  - `FullHead` uses exact grid arithmetic.
  - `RealHead` computes exponentials to 320 bits and certifies every floor with an interval bound. Structural cases (equal group means) are evaluated exactly. Lindemann–Weierstrass rules out every other exact grid hit.
  - Each primitive runs at $g=48$ and at the minimal $g=\lceil\log_2 8NM\rceil\in\{21,23\}$.
  - **97 inputs (1372 rows, 356 YES rows) × 4 settings = 388 runs, all exact against brute force.** There were 0 presence errors and 0 rounding ties.
  - Decode margins: present candidates have $\hat u/\theta\ge2.40$ and absent ones $|\hat u|/\theta\le5.8\cdot10^{-4}$. The copy error is $\le0.018$.
  - Input families:
    - random multisets;
    - heavy duplicates with a planted triple;
    - a Sidon base with 1 or 2 planted isolated hits;
    - an adversarial row holding half of every candidate pair (YES and NO variants);
    - index-reuse witnesses ($3a\equiv0$, $a+2y\equiv0$).
- **S4 (scaling).**
  - With $|V|=300$ and $|\mathcal P|=100$, $m^*(\rho)=192, 384, 768, 1024, 2048$ for $\rho=2,4,8,16,32$. Then $m^*/(\rho\ln(|V||\mathcal P|))=9.3, 9.3, 9.3, 6.2, 6.2$, which is linear in $\rho$.
  - Per-address heads need $mH\ge 2\rho^2$, from 8 up to 2048 over the same range. The crossover is near $\rho\approx3\ln(|V||\mathcal P|)\approx30$.
- **S5 (filters).** The numbers are those in §5.

At these toy sizes $W$ is far above $\sqrt N$ (151,700, 245,920 and 41,120 at the minimal grid). The gain is asymptotic; see caveat 2.

## 7. Caveats

1. **Promise and nonuniformity.** There is one model per universe $U$, and inputs outside $U$ are unsupported. **Nothing here touches the worst case.**
2. **Constants.**
   - The proof needs $m\approx16\rho\ln(4|U|^2)\approx72\rho\ln N$ for $|U|\approx N^{2.25}$. Empirically about $30\rho\ln N$ suffices.
   - With $p\approx9\log_2N+5$, $W\approx4mp$ beats $\sqrt N$ on $U^N$ only once $N^{\delta}\gtrsim10^3\ln N\log_2N$, for example $N\gtrsim2^{55}$ at $\delta=0.4$.
   - Copying the value in $O(1)$ base-$N$ digits would cut $p$ to about $3\log_2N$ (not verified).
3. **Codes.** Existence is by the probabilistic method; in practice it is Las Vegas: sample, then certify exactly as S2 does. I did not find an explicit algebraic code of length $O(\rho\log N)$. CRT or one-hot codes give $O(\rho^2\log^2N)$.
4. **Semantics.** Strict (distinct-index) semantics is not covered: the head reveals presence, not absolute multiplicities.
5. **Unverified items.** The content-reading extension (§3) and the A16-route comparison (§4) were not verified. There is no Lean formalization; all checks are small-case simulations.

## 8. Links

- This folder: [`verify_b2.py`](verify_b2.py), [`tests.txt`](tests.txt).
- Model: [`PosFree.lean`](../../../work/PosFree.lean), [`TraceWords.lean`](../../../work/TraceWords.lean), [`FullHead.lean`](../../../work/FullHead.lean), [`RealHead.lean`](../../../work/RealHead.lean), [`Grid.lean`](../../../work/Grid.lean), [`overview.md`](../../overview.md).
- Prior work cited:
  - [`two_pass.py`](../../two_pass.py) (§2.5 requested+own heads);
  - [`A15`](../../A15/REPORT.md) (Thm 1B FP conservation);
  - [`A16`](../../A16/REPORT.md) (Thm 1A batch cell-probe compiler);
  - [`A20`](../../A20/REPORT.md) (Thm 3A reference-set neighbourhoods);
  - [`A22`](../../A22/REPORT.md) (list-recovery crossing, Bloom saturation);
  - [`A24`](../../A24/REPORT.md);
  - [`B22`](../../B22/REPORT.md) (Thm 2B small sumset).
- Siblings: [`../B1/REPORT.md`](../B1/REPORT.md), [`../B4/REPORT.md`](../B4/REPORT.md).
