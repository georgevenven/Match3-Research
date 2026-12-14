# Referee Report: Parabola/Sidon Cell-Sampling Lower Bound

**Verdict.** The proposed asymptotic theorem
\[
S\Bigl(b+\frac{\log N}{r}\Bigr)=\Omega\!\bigl(r\,N^{1+1/r}\bigr)
\qquad (1\le r\le c\log N,\; S\ge N,\; s=o(N))
\]
and its corollary $r=\Omega(\log N)$ at $S=O(N),\,b=O(\log N)$ are **mathematically sound** once the error semantics and finite-$N$ hypotheses below are stated precisely. No known theorem contradicts or fully preempts it: it strictly sharpens Chung–Larsen (SODA 2023, Theorem 2) at linear space from $\Omega(\log N/\log\log N)$ to $\Omega(\log N)$ and upgrades $N^{1+c/r}$ to $rN^{1+1/r}$ for $M=\Omega(N^2)$, while not reaching Chung–Larsen Theorem 3 for sub-quadratic groups $M=O(N^{1+\delta})$ ($\delta<1$).

All claims, edge cases, counterexamples, and cyclic-group adaptations are independently verified in [verify_parabola.py](verify_parabola.py) (output logged in [verify_parabola.txt](verify_parabola.txt)).

---

## 1. Substantive Objections & Real Gaps

1. **Error semantics (critical if unstated).** On the hard distribution, $|X+V|\le \lfloor n/4\rfloor n\le |G|/4$, so the $0$-probe constant-`0` algorithm achieves *distributional* error $\le 1/4<1/3$ (and weight $-1/2$). The weight bound $\mathbb{E}[W]\ge (2/3)(3/4)-5(1/3)(1/4)=1/12$ **strictly requires worst-case (per-input) marginal error $\le 1/3$** (or separate $\le 1/3$ bounds on positive and negative queries).
2. **Gap in the 3SUM-Indexing corollary.** The Match3 instance uses unequal sets ($|X|=\lfloor n/4\rfloor$ vs. $|B|=4n$, a $16{:}1$ ratio) from $\mathbb{F}_n^2$ embedded into $\mathbb{Z}_{N^4}$ with $(1,3,-4)K$ tags. Standard 3SUM-Indexing requires **equal-cardinality** sets $|A|=|B|=n'$ in a small cyclic group $\mathbb{Z}_M$ ($M=O((n')^2)$) with $s=0$. Section 3 supplies exact adaptations fixing this.
3. **Markov-before-Hoeffding order and $e^{196}$ distinctness loss.** Because error $\le 1/3$ is guaranteed only on *distinct* query batches, Markov's inequality ($\Pr_{\text{dist}}[Z\ge 1/24]\ge 1/23$) must be applied first; i.i.d. Hoeffding + distinctness conditioning applies only to upper-bound the bad event $\{Z\ge 1/24 \wedge \neg E_{\text{good}}\}$. Moreover, under Bertrand's postulate $N/24 < n \le N/12$, $Q\approx 19.75n$ gives $1/\Pr[D]\approx e^{196.3}$ (requiring $Q\gtrsim 8.5\times 10^6$). Replacing i.i.d. Hoeffding + conditioning with a Doob martingale on the uniform without-replacement $Q$-tuple eliminates the $e^{196}$ factor completely (Section 2).
4. **Omitted finite-$N$ conditions, $k\le S$ cap, and $S\ge N$ necessity.**
   - Step 14 writes $k=r+\lceil S(48t/n)^{1/r}\rceil$ without $\min\{S,\cdot\}$; $k\le S$ holds only for $r\le (\log_2 n)/80$, which forces $n\ge 2^{80}$ for $r\ge 1$.
   - Step 9's bad-step count $\lfloor n/4\rfloor - 2n/9 \ge n/40$ **fails for $n<270$** (largest failing prime: $n=263$).
   - Fitting $Q=N-4n-\lfloor n/4\rfloor$ distinct queries in $\mathbb{F}_n^2$ fails for $n\le 19$ when $N=24n$.
   - Padding to *exactly* $r$ distinct cells is mandatory: omitting padding lets negative-weight queries probe fewer cells and flip $\mathbb{E}[W(C)]$ negative (explicit counterexample in [verify_parabola.py](verify_parabola.py)). Invalid message paths must be capped/defaulted to total $\le r$-probe decoders.
   - $S\ge N$ (or $S\ge r N^{1/r}$) is necessary: $S=r$, $b=\Theta(\frac{N\log N}{r})$ solves the task in $r$ probes with $S(b+\frac{\log N}{r})=\Theta(N\log N)\ll r N^{1+1/r}$.

---

## 2. Concise Verification of the Proof Chain

- **Arithmetic encoding.** For $x,u\in[0,n-1]^2$ and $w=v-(\delta_1 n,\delta_2 n)\in[-n,n-1]^2$, $\phi(a,b)=a+3nb$ has $|\Delta_1|=|x_1+w_1-u_1|\le 2n-1<3n$, so $\phi(x)+\phi(w)=\phi(u)\iff x+v\equiv u\pmod n$ (base $2n-1$ fails by carry collision). All $4n$ elements of $B$ are distinct since $[0,n-1]\cap[-n,-1]=\emptyset$. Among all $10$ multisets of three tags from $\{1,3,-4\}$ (with repetition), only $\{1,3,-4\}$ sums to $0$; all others satisfy $|t_1+t_2+t_3|\ge 2$. Low parts satisfy $|\phi|\le 3n^2+n$, so $2K=60n^2 > 9n^2+3n$ rules out every spurious triple (including index reuse), and $12K+9n^2+3n = 369n^2+3n < (12n)^4\le M$ rules out mod-$M$ wrap-around.
- **Sidon variance bound.** For odd prime $n$ and $V=\{(i,i^2)\}\subset\mathbb{F}_n^2$, any $u\ne u'$ has $|(u-V)\cap(u'-V)|\le 1$ (since $i-j=\Delta_1$ and $(i-j)(i+j)=\Delta_2$ has $0$ solutions if $\Delta_1=0$ and $1$ if $\Delta_1\ne 0$). Hence $\mathrm{Cov}(\mathbf{1}[x\in u-V],\mathbf{1}[x\in u'-V])\le \frac{1}{n^2}-\frac{1}{n^2}=0$, giving $\mathbb{E}[Y]=|R|/n$ and $\mathrm{Var}(Y)\le |R|/n$ for every $R\subseteq\mathbb{F}_n^2$ (fails for composite $n$).
- **Bad-step Chebyshev tail.** For fixed $U$ with $|U|=m\ge nt$ and $L=\lfloor n/4\rfloor$ i.i.d. draws $x_j\in\mathbb{F}_n^2$, having $|U\cap(X+V)|\le m/6$ forces $|R_{j-1}|\ge 5m/6$ at every step and at most $2n/9$ steps with gain $\ge 3m/(4n)$, hence $B\ge \lfloor n/4\rfloor - 2n/9\ge n/40$ bad steps (for $n\ge 270$). On each bad step, $\frac{r'/n}{(r'/n-3m/(4n))^2}$ is maximized at $r'=5m/6$, giving conditional probability $\le 120/t\le 144/t$. Chain rule over $\binom{L}{\lceil n/40\rceil}\le 2^{n/4}$ bad-step subsets plus distinctness conditioning ($\Pr[X\text{ distinct}]\ge 1-\binom{L}{2}/n^2\ge 31/32$) gives
  \[
  \Pr_X\bigl[|U\cap(X+V)|\le |U|/6\bigr]\le \frac{32}{31}\,2^{n/4}\Bigl(\frac{144}{t}\Bigr)^{\lceil n/40\rceil}.
  \]
- **Marginal error $\le 1/3$ to fixed high-weight slot/message.** For every fixed $(X,\mathbf{u})$ and slot $i$, $\mathbb{E}_\omega[W_i]\ge 2/3$ on negatives and $\ge -5/3$ on positives, so $\mathbb{E}_{X,\mathbf{u},\omega}[Z]\ge 1/12$ where $Z=\frac{1}{Q}\sum_{i=1}^Q W_i\le 1$. By Markov on $1-Z$, $\Pr_{X,\mathbf{u},\omega}[Z\ge 1/24]\ge 1/23$. Let $E_{\text{good}}(X,\omega)$ be $\{\exists i,m:\mu_{i,m}\ge 1/48\}$. When $\neg E_{\text{good}}(X,\omega)$ holds, for each $m\in\{0,1\}^s$:
  - *Original route:* i.i.d. Hoeffding + distinctness conditioning gives $\le \frac{2^s}{\Pr[D]}e^{-Q/41472}$.
  - *Martingale fix (no $e^{196}$ loss):* revealing the uniform distinct $Q$-tuple $(u_1,\dots,u_Q)$ one coordinate at a time and coupling a swap at step $t$ changes at most one future coordinate in $[Q]$ with probability $\frac{Q-t}{H-t}$, so the Doob martingale has bounded differences $\le 6 + \frac{6Q}{H-Q}\le 7$ (for $n\ge 40$). Azuma–Hoeffding + union bound gives $\le 2^s e^{-Q/56448}$.
  Hence for $s=o(N)$, $\Pr_{X,\omega}[E_{\text{good}}(X,\omega)]\ge 1/23-o(1)\ge 1/24$.
- **Padded replay and final algebra.** Skipping repeated reads and deterministically padding to $r$ distinct cells makes every query resolve with exact probability $\binom{k}{r}/\binom{S}{r}\ge ((k-r)/S)^r\ge 48t/n$ for $k=r+\lceil S(48t/n)^{1/r}\rceil\le S$. Thus some $k$-subtable has $W(C)=a-5b_{\text{fn}}\ge nt$, certifying a data-independent set $U$ of size $|U|\ge nt$ with $b_{\text{fn}}<|U|/6$. Setting $t=2^{40r}$ with $1\le r\le (\log_2 n)/80$:
  - Tail exponent: $\frac{n}{4}+\frac{n}{40}\log_2(144)-rn\le -0.57rn$.
  - Union bound over $Q\cdot 2^s\binom{S}{k}2^{kb}$ transcripts forces $k(b+\log_2(eS/k))\ge 0.5rn$ for $s=o(N)$.
  - Since $k\ge S\cdot 2^{40}(48/n)^{1/r}$, $\log_2(eS/k)<(\log_2 n)/r<(\log_2 N)/r$, and for $S\ge N\ge 12n$ we have $r+1\ll S(48t/n)^{1/r}$, so $k\le 96\cdot 2^{40} S/n^{1/r}$.
  - With $N/24<n\le N/12$, $n^{1+1/r}\ge N^{1+1/r}/576$, yielding $S(b+\frac{\log_2 N}{r})\ge \alpha r N^{1+1/r}$ with absolute $\alpha=\frac{0.5}{96\cdot 2^{40}\cdot 576}$ independent of $r$.
  - Inverting with $x=(\log_2 N)/r$ gives $r=\Omega\!\bigl(\frac{\log N}{\log(\frac{S(b+1)}{N\log N}+2)}\bigr)$, hence $r=\Omega(\log N)$ for $S=O(N),\,b=O(\log N)$.

---

## 3. Adaptation to Small Cyclic Groups & Equal-Cardinality 3SUM-Indexing

By Plancherel on any finite abelian group $G$ of size $m$, for $x\sim\mathrm{Unif}(G)$ and $Y=|R\cap(x+B)|$,
\[
\mathrm{Var}_x(Y)=\frac{1}{m^2}\sum_{\chi\ne 1}|\widehat{\mathbf{1}_R}(\chi)|^2|\widehat{\mathbf{1}_B}(\chi)|^2
\le \frac{\max_{\chi\ne 1}|\widehat{\mathbf{1}_B}(\chi)|^2}{m}\,|R|.
\]
Naive adaptations fail: shrinking a Singer set to $|B|\le\sqrt{m}/2$ breaks pairwise negative covariance ($\frac{1}{m}>\frac{|B|^2}{m^2}$), and a CRT parabola $\{(i\bmod p_1,i^2\bmod p_2)\}\subset\mathbb{Z}_{p_1 p_2}$ has difference multiplicity $2$.

- **Adaptation A ($\mathbb{Z}_{2(q^2+q+1)}$, $|A|=|B|=q+1$, zero loss).** Take a Singer difference set $V\subset\mathbb{Z}_{m_0}$ ($m_0=q^2+q+1$, $|V|=q+1$, $|\widehat{\mathbf{1}_V}(\chi)|^2=q$ for all $\chi\ne 1$, so $\mathrm{Var}(Y)\le\frac{q}{m_0}|R|<\mathbb{E}[Y]$). Embed $B=2V\subset 2\mathbb{Z}_{m_0}\subset\mathbb{Z}_{2m_0}$ and $A=2X\cup A_{\text{dummy}}$ where $X\subset\mathbb{Z}_{m_0}$ is a uniform $\lfloor q/4\rfloor$-subset and $A_{\text{dummy}}\subset 2\mathbb{Z}_{m_0}+1$ is fixed of size $(q+1)-\lfloor q/4\rfloor$. For queries $u\sim\mathrm{Unif}(2\mathbb{Z}_{m_0})$, odd dummies never participate, $|A|=|B|=n'=q+1$ are distinct, $M=2m_0=(2+o(1))(n')^2$, and $s=0$ needs no Hoeffding step. (Bose–Chowla in $\mathbb{Z}_{q^2-1}$ works identically with $M=2(q^2-1)$.)
- **Adaptation B (Any cyclic group $\mathbb{Z}_M$ with $M\ge (n')^2+3n'$, $|A|=|B|=n'$).** Choose prime power $q\in(n'/4-1,n'/2-1]$ so $2(q+1)\le n'$ and $m_0=q^2+q+1\le (n')^2/4$. Set $B_{\text{real}}=V_0\cup(V_0-m_0)\subset[-m_0,m_0-1]$, $A_{\text{real}}=X\subset[0,m_0-1]$ of size $\lfloor q/4\rfloor$, $A_{\text{dummy}}\subset[2m_0,2m_0+n'-1]$, and $B_{\text{dummy}}\subset[2m_0+n',2m_0+2n'-1]$. For $u\in[0,m_0-1]$, $a+b\equiv u\pmod M\iff a\in X,\; a+v\equiv u\pmod{m_0}$ with zero wrap-around whenever $M\ge 4m_0+2n'-1$ (guaranteed by $M\ge (n')^2+3n'$).
- **Barrier for sub-quadratic groups ($M=O(n^{1+\delta}),\,\delta<1$).** This method cannot reproduce Chung–Larsen Theorem 3: preserving $\ge 3/4$ negative queries forces $|A_{\text{real}}|\cdot|B_{\text{real}}|=O(M)$, so either $|A_{\text{real}}|=O(n^\delta)$ (entropy $o(n)$) or $|A_{\text{real}}|,|B_{\text{real}}|=O(\sqrt{M})=O(n^{(1+\delta)/2})\ll n$, giving only $r=O(1)$ at $S=O(n)$.

---

## 4. Potential Sharpenings & Spectral Tightness

- **Constants at $\delta=1/3$.** Optimizing $(\alpha,w_{\text{fn}},\gamma)$ (with exact binary entropy $\binom{L}{b_0}$ and $120\to\frac{1-\beta}{(1-\beta-\gamma)^2}$) cuts $t=2^{40r}$ to $t=2^{18.25r}$ (at $\alpha=0.22,w_{\text{fn}}=6.95,\gamma=0.786$, rate $n/16.6$), or cleanly $\alpha=1/5,w_{\text{fn}}=7,\gamma=4/5\implies t\approx 2^{23r}$ (rate $n/23$, $\mathbb{E}[W]=1/15$), improving the hidden constant by $>2^{17}$ and roughly doubling $r_{\max}$.
- **Zero-error ($\delta=0$).** Taking $\alpha=1/2,\beta=0$ needs no bad-step union bound: every draw must hit $0$ points of $U$ (prob $\le \frac{1}{t+1}$), giving $\Pr\le O(1)t^{-\lfloor n/2\rfloor}$, $t=4^r$, and $r\le (\log_2 n)/2-O(1)$.
- **Single-step $O(1/t)$ tail is tight.** For $U=\mathbb{F}_n^2\setminus(\mathbb{F}_n\times Q)$ ($t=(n-1)/2$), every $x\in\mathbb{F}_n\times\{0\}$ hits $0$ points of $U$, so $\Pr_x[G=0]=\frac{1}{n}=\frac{1}{2t+1}$.

---

## 5. Prior-Art Comparison

| Source | Model / Group | Lower Bound | Relation to Proposed Bound |
|---|---|---|---|
| **PTW10** (FOCS 2010) | Static cell sampling via robust graph expansion (NNS/partial match) | $(St/n)^t > \Phi$ | Conceptual ancestor; parabola/Singer graph is a $\lambda_2=\sqrt{n}$ expander, but PTW10 was not applied to 3SUM-Indexing or batched omniscient messages. |
| **Larsen** (FOCS 2012) | Static polynomial evaluation ($\Omega(\log n)$-bit outputs) | $\Omega\!\bigl(\frac{\log |\mathbb{F}|}{\log(Sw/(n\log|\mathbb{F}|))}\bigr)$ | Same $\Omega(\log N)$ linear-space scaling, but for multi-bit outputs; proposed bound reaches this denominator for a **Boolean decision** problem. |
| **Golovnev et al.** (STOC 2020) | **Non-adaptive** 3SUM-Indexing, $|G|=O(n^2)$ | $\Omega\!\bigl(\frac{\log n}{\log(Sw/n)}\bigr)$ | Non-adaptive only; remarked naive input-recovery cell sampling fails for 3SUM-Indexing. Negative-certificate sampling bypasses input recovery. |
| **Chung & Larsen** (SODA 2023, **Thm 2**) | **Adaptive** 3SUM-Indexing, $\mathbb{Z}_m$ ($m=O(n^2)$) & $\mathbb{F}_2^{2\lg n+O(1)}$, $w=\Omega(\lg n)$ | $\Omega\!\bigl(\frac{\lg n}{\lg(Sw/n)}\bigr)$ | Via Pătraşcu's Butterfly Reachability (handles randomized error via LSD). Gives only $\Omega(\frac{\lg n}{\lg\lg n})$ at $S=O(n),w=O(\lg n)$ and $Sw=\Omega(n^{1+c/r})$ with unspecified $c$. **Strictly sharpened** by proposed bound at $M=\Omega(n^2)$. |
| **Chung & Larsen** (SODA 2023, **Thm 3**) | **Adaptive** 3SUM-Indexing, $m=O(n^{1+\delta})$ ($\delta>0$) | $\Omega\!\bigl(\frac{\lg n}{\lg(Sw/n)}\bigr)$ | **Not implied** by proposed method, which inherently requires $|G|=\Omega(n^2)$. |
| **Chung & Larsen** (SODA 2023, **Thm 4–5**) | **Non-adaptive** ($|G|=\omega(n^2)$; $T=2,w=1$) | $\Omega(\min\{\frac{\lg|G|}{\lg(Sw/n)},\frac{n}{w}\})$; $S=\Omega(|G|)$ | Non-adaptive only; stronger in those restricted regimes (no contradiction). |
