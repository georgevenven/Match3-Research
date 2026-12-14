# Referee Audit of `planted_xor.md`, `sparse_layers.md` Uses, and `planted_xor.py`

**Verdict:** The proof of (1)–(15) in [planted_xor.md](../planted_xor.md) and its integration with [sparse_layers.md](../sparse_layers.md) is **sound**—no fatal mathematical gaps were found. Three non-fatal polish items and test-coverage gaps are noted below, followed by prior-art verification and **strictly sharper $k$-bounds**: $k^4\to k^3$ in (12), $k^{10}\to k^6$ in (14), and $K^{12}\log^{12}\to K^8\log^7$ ($K^7\log^7$ on grid) in (15). All checks are verified in [verify_planted_xor.py](verify_planted_xor.py) ([tests.txt](tests.txt)).

---

## 1. Line-by-Line Adversarial Audit

1. **Setup, Match3 embedding, and (1)–(2) (L5–27):**
   - Exact likelihood ratio per group is $\frac{dQ}{dP}(x,y)=\frac{M}{n^2}\sum_{r,r'}\mathbf{1}[x_r=y_{r'}]$, giving exact alternating mass $(Q-P)^{\otimes k}$ and parity correlation $\le 2^{-k}\|\Pi_*(Q-P)^{\otimes k}\|_1$.
   - Match3 embedding ($M=N^4$, $3a\not\equiv 0\bmod M$, $n=\lfloor(N-1)/(2k)\rfloor$): under $P$, accidental target hits (including index reuse, $2x\equiv -a\bmod M$ giving $\le 2/M$) have probability $\le(\binom{N-1}{2}+3(N-1))/N^4<7/81$ for all $N\ge 3$; under any $Q_I$ ($I\neq\varnothing$), a distinct-index hit holds with probability $1$.
   - *Minor wording note:* L15 states error $1/4$ and L19 immediately tightens it to $2^{-k-2}$ for direct use of (1); mathematically consistent.

2. **Symmetrization & moment bounds (3)–(6) and section closure (L28–67):**
   - **(3)** holds for all real $p\ge 2$ (not just integers): Jensen over independent empirical copy $P'_i$, Rademacher swap, triangle inequality over $2^s$ terms, iterated scalar Khintchine ($\|\sum \varepsilon_r a_r\|_p \le \sqrt{p-1}\|a\|_2$ for $p\ge 2$) + Minkowski in $L^{p/2}$ ($p/2\ge 1$) yields explicit $C_0=2$.
   - **(4)–(5):** Conditional expectation $\prod_{i\in I}P_i G_I = \mathbb{E}[\prod_{i=1}^s P_i F^2 \mid X_I]$ plus conditional Jensen in $L^{p/2}$ and $\|\cdot\|_{p/2}\le\|\cdot\|_p$ rigorously gives $\|(\prod_{i\in I}P_i G_I)^{1/2}\|_{L^p}\le \sqrt{R}$.
   - **(6):** $\|L\|_{p/(p-1)}\le \|L\|_\infty^{1/p}(\mathbb{E}L)^{(p-1)/p}\le e(\mathbb{E}L)^{(p-1)/p}$. Integrating unused groups preserves mass and supremum.
   - **Conditioning on symbols (L66):** Conditioning the *original uniform measure* on $\{X_{j,R_j}=x_j\}_{j\in J}$ keeps free groups independent uniform, preserves $\sup L_{J,x_J}\le e^p$, gives mass $a_J(x_J)$ and projections $a_{J\cup I}(x_J,x_I)$, and never divides by $a_J$ (valid even when $a_J=0$).

3. **Clipping (7) and dominance descent (8) (L68–102):**
   - $\psi(t)=\min(t^2,|t|)=t\operatorname{clip}_{[-1,1]}(t)$ and $F^2\le\mathbf{1}_{G_S(B)}\psi(\beta_S^a)$ hold everywhere; if $\mathbb{E}L>B$ then $\varnothing\subsetneq S$ forces $G_S(B)=\varnothing$.
   - Slice inequality $\min(1,|\sum_{i=1}^r z_i|)^2\le r\sum_{i=1}^r\psi(z_i)$ is sharp (case split on $\max_i|z_i|\ge 1$ vs $<1$), giving $r^2=4^j$ for $r=2^j$.
   - Dominance $E_a(U)$ with $b=4\cdot 2^k$ (or $b=4k$ in L162) gives $a_U\ge b^{|U|}\ge 1$ and $\beta_U^a\ge a_U/2$ (since $(1+1/(4k))^k-1\le e^{1/4}-1<1/2$). In L101, $E_a(R)$ and $a_R\ge 1$ hold deterministically for any tie-breaking; enlarging $\Omega_R(x_V)$ to $G_{U\setminus V}(b^k)$ is valid because $\psi\ge 0$.

4. **Two-party combination (9)–(11) and rare leaves (L104–137):**
   - Fixing public and private coins only increases $\|\Pi_*(Q-P)^{\otimes k}\|_1$ by convexity; positive-probability transcripts are rectangles $A\times B$ with $L_A,L_B\le 1/\Pr[T]$. Zero-probability leaves under $P^{\otimes k}$ are empty, hence zero under all $Q_I$.
   - Identity (9) is exact (disjoint $I',J'\subseteq S\setminus K$ sum to $(1-1-1)^{|S\setminus K|}=(-1)^{|S|-|K|}$), and $\mathbb{E}_T g_S=0$.
   - Omitted leaves ($\Pr[T]<e^{-p}$, at most $2^h$ leaves, $|g_S|\le (M+1)^k\le(2M)^k$): contribution $\le 2^h e^{-p}(2M)^k = e^{-2}(2M)^{-k-2}n^{-2k-2}\le n^{-k}$.
   - Preferring $S$ in ties makes $\{U=V=S\}=\{E_a(S)\cap E_c(S)\}$ exact, with $\beta_S^a\beta_S^c\ge a_S c_S/4>0$; zero-mean cancellation bounds both $Z_{S,S}$ and $\mathbb{E}|g_S|$ simultaneously.

5. **Explicit $k$-tracking (12)–(13) (L154–203):**
   - $2p\le n$ ensures both $p$ and $2p$ lie in $[2,n]$; otherwise $d>1/2$ makes (12) trivial since total mass is $\le 2^k$.
   - **Constants in (7):** $A=(100C_0)^2$ satisfies $e^2 C_0^{2s}+eC_0^s(2C_0+\sqrt A)^s\le A^s$ for all $s\ge 1$ (including $j=s$ and $R=0$).
   - **Constants in (13):** When $a_W<e^{-p}$, $\int a_U\mathbf{1}_{E_a(U)}dx_{U\setminus W}\le a_W<e^{-p}\le n^{-k}\le d^j$, dominated by the $R=\varnothing$ term $b^w(C_1kbd)^j$. When $a_W\ge e^{-p}$, relaxing to $W\subseteq Q\subseteq U$ guarantees $a_R\ge a_W\ge e^{-p}$, so dividing $L_{R,x_R}$ by $b^t a_R$ keeps supremum $\le e^{2p}$, mass $\le 1$, proper projections $\le 1$, and $\tilde{\beta}_{U\setminus R}\ge a_U/(2b^t a_R)\ge 1/2$. Summing $\binom{j}{t}(C_2/(C_1k))^t\le e^{C_2/C_1}-1<1$ for $C_1\ge 2C_2$ closes (13).
   - **Constants in (11) & closing:** $a_U b^{|I|+z-u}\ge b^{|I|+z}\ge 1$ preserves supremum $\le e^p$; all projections (including full) are $\le 1$; $|\tilde{\gamma}_I|\le 2^z$ (actually $\le (1+1/b)^z<2$). Checking $z=s-|U\cup V|\le 2s-u-v$ holds since $2s-u-v-z=s-|U\cap V|\ge 0$. Both unequal ($L=C_3kb$) and equal cases close cleanly, and $n^{-k}\le L^{2s}d^s/16$ for all $s\ge 1$.

6. **Interpolation (14), `sparse_layers.md`, and real-word simulation (15) (L138–153, L204–228):**
   - **Interpolation (14):** $n\ge 3N/(8r)$ for $N\ge 8r$; $\binom{r}{s}^{1/s} C s^4/n = O(r^2 s^3/N) = O(r^5/N)$ matches (213). Markov's inequality on $[0,r]$ with $r=1000k^2$ gives $P_*'\le 4/999<0.005$, contradicting $p(1)-p(0)\ge 1/5$. For $N<8r$, $k^{12}\log(2N)=\Omega(N)$.
   - **`sparse_layers.md` expansion:** Multi-layer Möbius expansion telescopes to $\le(1+2N)^{K-1}$ terms in $[-1,1]$ depending on $\le K$ fixed first-layer rows per branch, so $B\le 2(1+2N)^{K-1}$ and $k=O(K\log(2N))$.
   - **Repeated-input cap caveat (L227) is load-bearing:** If $|A|=m>B_a$ on a repeated input (prob $\Theta(N^2/M)=\Theta(1/N^2)$), the Möbius sum can blow up to $\binom{m-1}{B_a}$ (and globally up to $B\gg N^2$). Thus requiring the sparse cap on *all* experimental inputs (including coincidences), as L227 explicitly states, is genuinely necessary.
   - **Real-word simulation (L144, L222):**
     - Ranks of $A-\tau a$ and $\tau b-B$ take $\lceil\log_2(2M^N)\rceil=O(N\log(2N))$ bits (first-layer inputs only).
     - Naive prefix-fingerprint binary search uses $O(\log(2N)(\log(2N)+\log B+\log K))$ bits per comparison for error $1/(1000BK\cdot 2Hmp_{\rm word})$ when $Hmp_{\rm word}\le N$, adding $\le\sum 2B_j/(1000B)\le 1/500$ expectation error.
     - In (15), the second term $k^{12}\log(2N)=O(K^{12}\log^{13}(2N))$ is absorbed by $K^{12}H(m+1)(p_{\rm word}+\log(2N))\log^{12}(2N)$ since $H,m\ge 1$.
     - *Minor citation note (L144):* L144 cites `one_hit.md` (which gives a 3-party LP/shift simulation) for the two-party output-rounded simulation, whereas `direct-product.md` (L36–38) directly gives the cleaner two-party rank + noisy binary search protocol.

---

## 2. Falsification Attempts & Gaps in `planted_xor.py`

- **Non-product falsification:** For the 1-bit non-product event $E=\{\text{shared symbol in every group}\}$ ($n=1,m=5,k=2$), $\|\Pi_*(Q-P)^{\otimes k}\|_1 = 32/25>1$ while both marginals are uniform (so (9)'s product integral gives $0\neq 16/25$). Rectangle structure is strictly load-bearing.
- **Adaptive / coupled protocols:** Tested 2-bit parity-of-group-majorities ($h=2$ independent of $k$, contrast $\Theta(n^{-k})$) and adaptive group-switching protocols; exact `Fraction` $L^1$ norms satisfy (1), (9), and (12) with zero-mean balance.
- **Gaps in `planted_xor.py`:** `planted_xor.py` only tests (9), section expansions, $b=4\cdot 2^k$ descent, and Match3 embeddings; it does **not** test (3), (7), $b=4k$, relaxed dominance $E_{a,W}(U)$, the $a_W<e^{-p}$ branch, (11)/(13) invariants, (14)'s Markov threshold, `sparse_layers.md`'s Möbius expansion, or noisy binary search. All are now tested in [verify_planted_xor.py](verify_planted_xor.py).

---

## 3. Independent Prior Art Verification

- **Sparse set disjointness:** Håstad–Wigderson (2007) and Sağlam–Tardos (FOCS 2013) give $\Theta(n)$ randomized communication in $O(\log^* n)$ rounds (independent of universe size $M$ via public hashing) for 1-group planted intersection. This is consistent with (1)/(12) and shows the $\ln M$ term in $p$ is a benign artifact of the $(2M)^k$ omitted-leaf bound (invisible at $M=N^4$).
- **Direct product & high-error XOR:** Klauck (FOCS 2010) proves a strong direct product for $\mathrm{DISJ}_n^k$ (simultaneous success $\le 2^{-\Omega(k)}$ for $h\ll kn$), not a smooth $(h/n)^k$ signed-measure $L^1$ bound. Shaltiel (2003) and Viola–Wigderson (2008) cover discrepancy-hard functions (giving only $\sqrt{n}$ for disjointness); Yu (FOCS 2022) proves a strong XOR lemma only for bounded rounds; Sherstov (2008–2014) pattern-matrix / generalized-discrepancy bounds give $\Omega(k\sqrt{n})$ for $\mathrm{DISJ}_n^{\oplus k}$ (matching $\mathrm{PP}^{\mathrm{cc}}(\mathrm{DISJ}_n)=\Theta(\sqrt{n})$, which is precisely where (14) breaks down at $k\sim\sqrt{N}$, $B\sim 2^{\sqrt{N}}$).
- **Analytic method:** For $M=2$, $Q-P$ is rank-1 and (1) reduces to squared hypercontractive level-$k$ rectangle bounds (cf. Tal 2017 / Chattopadhyay–Hatami–Lovett–Tal 2018), which fail for $M\gg n$ due to $\log M$ log-Sobolev blowup and $M^{|I|}$ posterior spikes. Combining Rademacher empirical-process moment bounds (3)–(5) with dominance-truncated $\psi(\beta_S^a)$ and zero-mean cancellation to tame $M^{|I|}$ spikes in unbounded-round protocols is genuinely distinct from prior art.

---

## 4. Sharper Dependence on $k$ and Stronger Consequences

### A. Improving (12) from $k^4$ to $k^3$
1. **Weighted (7):** For $1\le s\le k$, $2\le q\le n$, $d'=q/n$, assume $\|L\|_\infty\le e^q b^{-s}$ and define $H_S(b)=\{x_S: a_I(x_I)\le b^{|I|-s}\ \forall I\subsetneq S\}$. Then $\mathbb{E}L\le b^{-s}$ gives $\|L\|_{q/(q-1)}\le (e^q b^{-s})^{1/q}(b^{-s})^{(q-1)/q}=e b^{-s}$ *exactly*. For each slice fixing $J\subsetneq S$ ($|J|=j$), the rescaled sections $\hat{L}_I=b^{j-|I|}L_{I,x_I}$ preserve $\|\hat{L}_I\|_\infty\le e^q b^{-(s-j)}$ and $H_{S\setminus J}(b)$. Using $\min(1,|\sum w_I y_I|)^2\le 2W\sum w_I\psi(y_I)$ ($w_I=b^{|I|-j}$, $W=(1+1/b)^j\le e^{1/4}$), the same $T,R$ induction yields
   $$\int_{H_S(b)} \psi(\beta_S^a) \le A^s b^{-s} d'^s.$$
2. **Eliminating $b^j$ from (13) and $b^z$ from (11):**
   - In (13), $\tilde{L}=L_{R,x_R}/(b^t a_R)$ already satisfies $\|\tilde{L}\|_\infty\le e^{2p}b^{-t}$ and $H_{U\setminus R}(b)$; Weighted (7) cancels $b^t$, sharpening (13) to $(C_1 k d)^j \sum_{R\subseteq W} b^{w-|R|} a_R\mathbf{1}_{E_a(R)}$.
   - In (11), $\tilde{L}_I=L_{I,x_I}/(a_U b^{|I|+z-u})$ satisfies $\|\tilde{L}_I\|_\infty\le e^p b^{-z}$, $H_{S\setminus J}(b)$, and $|\tilde{\gamma}_I|\le(1+1/b)^z<2$, sharpening (11) to $2e^{1/2}(Ad)^z b^{2s-u-v-z}a_U c_V$.
3. **Asymmetric induction:** Maintain $\mathbb{E}[\mathbf{1}_{\rm good}Z_{U,V}]\le M^{|U\cup V|}\rho^{|U\triangle V|}d^{|U\cup V|}$ with $\rho=c/(kb)$ and $M=C_3 k^2 b = 4C_3 k^3$. Unequal sets check $(C_1 k/(M\rho))^j(1+b\rho)^w\le 1$; equal sets check $2e^{1/2}[(1+2b\rho+Ab/M)^s-1]\le 1/16$. This yields
   $$\|\Pi_*(Q-P)^{\otimes k}\|_1 \le \left(C k^3\,\frac{h+k\ln(2Mn)}{n}\right)^k. \tag{12'}$$
   *(Note: for $M=2$, the sharp truth is $(C(h+k)/(kn))^k$, so the remaining $k^3$ is still a proof artifact.)*

### B. Improving (14) from $k^{10}$ to $k^6$ via $\Delta^k q(j)$
Let $q(j)=\binom{r}{j}^{-1}\sum_{|A|=j}L(A)$ with $r=1000k^2$, $k=\lceil\log_2 B\rceil+6$. Rather than summing multilinear coefficients up to degree $s=r$ (which incurred $r^5=k^{10}$), evaluate the $k$-th forward difference directly:
$$\Delta^k q(j) = \mathbb{E}_{A,S}\!\left[\sum_{T\subseteq S}(-1)^{k-|T|}L(A\cup T)\right] \qquad (0\le j\le r-k),$$
averaged over disjoint $|A|=j$, $|S|=k$. Making the lists in $A$ (drawn from $Q^{\otimes j}$) and $[r]\setminus(A\cup S)$ (from $P^{\otimes(r-j-k)}$) public coins applies (12') *only at degree $k$*, giving $|\Delta^k q(j)|\le \eta := B(Ck^3(h+k\ln(2Mn))/n)^k$. By the exact discrete Taylor remainder for $p(j)=\sum_{m=0}^{k-1}\binom{j}{m}\Delta^m q(0)$,
$$|q(j)-p(j)| = \left|\sum_{i=0}^{j-k}\binom{j-1-i}{k-1}\Delta^k q(i)\right| \le \binom{r}{k}\eta \le \left(\frac{er}{k}\right)^k\eta \le B\left(C'k^6\frac{h+k\ln(2N)}{N}\right)^k.$$
Since $p(0)=q(0)$, $p(1)=q(1)$, Markov's inequality on $[0,r]$ yields
$$k^6\bigl(h+k\log(2N)\bigr)=\Omega(N). \tag{14'}$$

### C. Sharper (15) and Stronger Consequences
- **Noisy binary search + (14'):** Replacing naive binary search in L222 by `direct-product.md`'s noisy binary search ($O(\log(2N)+\log B+\log K)=O(K\log(2N))$ bits/comparison) cuts $h$ to $O(K^2 Hmp_{\rm word}\log(2N)+K\log(2N))$, yielding:
  - **Internal grid:** $K^7 H(m+1)(p_{\rm word}+\log(2N))\log^7(2N)=\Omega(N)$.
  - **Exact normalized + monotone rounding:** $K^8 H(m+1)(p_{\rm word}+\log(2N))\log^7(2N)=\Omega(N)$.
- **Wider polynomial-$K$ advantage:** Beats `sparse_layers.md`'s $KJ=\Omega(\sqrt N)$ for all $K\ll N^{1/12}$ (grid) / $N^{1/14}$ (exact), up from $N^{1/22}$.
- **Bounded-range softmax / ratio readouts:** A ratio $F=A/D$ of sparse sums with $D\in[1,L]$ and $|A|\le D$ is approximated within $1/100$ by $A\cdot P(D)$ via Chebyshev approximation of $1/x$ on $[1,L]$ of degree $d=O(\sqrt{L}\log(2L))$, budget $B'\le(CLB)^{d+1}$, and branch cost $(d+1)h$. Plugging into (14') forces $d^7(\log(LB))^6(h+\log(LB)\log(2N))=\Omega(N)$, extending nearly linear $\widetilde\Omega(N)$ lower bounds to softmax ratios with polylogarithmic dynamic range $L=\mathrm{polylog}(N)$.
