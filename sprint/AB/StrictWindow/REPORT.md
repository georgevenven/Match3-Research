# Referee Audit of `windows.md` and Strict-Index Match3 in One Rank-One Head

## Executive Summary

1. **Referee verdict on [`windows.md`](../../DeepUpper/windows.md) / [`windows.py`](../../DeepUpper/windows.py):** **Mathematically sound; no counterexamples found.** Every critical detail — centered counting identity, depth separation, rank-one score factorization, all three floors of [`FullHead.head`](../../../work/FullHead.lean), no-residual decoding in [`PosFree.Model`](../../../work/PosFree.lean), Taylor/rounding error bounds, scale-ladder coverage, and `TraceWords` stored-alphabet bounds — holds for all $N\ge 3, M\ge 2$. One benign code-vs-text discrepancy is noted: `windows.py` line 60 computes the least $L$ with $2^{96L} > G^{60M}$ rather than $\ge G^{60M}$, overshooting $L$ by $1$ whenever $G^{60M}$ is an exact power of $2^{96}$ (first at $(N,M)=(4,2)$, where $L_{\text{md}}=35, L_{\text{py}}=36$; literal testing confirms $L=35$ passes).
2. **Nonnegativity of strict-count $d_y$ via receiver-equality windows (Proved + Barrier):**
   - Naive strict count $d_y^{(1)} = c_{-t-y} - [t+2y\equiv 0] - [2t+y\equiv 0]$ can be negative ($d_t^{(1)}=-1$ when $3t\equiv 0, c_t=1$).
   - Adding the linear tagged receiver-equality window $+[3t\equiv 0][y=t]$ yields $d_y^{(2)} = d_y^{(1)} + [3t\equiv 0][y=t] \ge 0$ on **all** senders for **all** multisets.
   - **Falsification of single-vector zero-vs-varying detection:** Nonnegativity alone does not suffice. $d_y^{(2)}$ varies on the NO-instance $(1,3,4)\bmod 5$ ($t=1$) and is constant ($b_y^{(2)}\equiv 0$) on the YES-instance $(0,0,1,4)\bmod 5$ ($t=0$). Moreover, zeroing $d_t$ directly via the bilinear term $-[y=t]c_{-2t}$ in a degree-2 exponent-matching window of $u_y F_1$ with $O(1)$ monomials is **impossible at $O(M\log N)$ precision**: it forces a uniquely represented matching of size $\Omega(M)$ in an integer sumset $[0,2K]$, hence $K=\omega(M)$ by the Ruzsa–Szemerédi $(6,3)$-theorem.
3. **Genuine Positive Breakthrough (Theorem S1):** Bypassing the Ruzsa–Szemerédi barrier, **one** position-free `FullHead` block with **one head**, a **rank-one nonpositive logit matrix**, **constant width $14$** (uniform for all $N\ge 3$), **no residual**, stored alphabet $O(M^2+N^2)$ in $S^{-1}\mathbb Z\cap[-1,1]$, and internal precision $\log_2 S = O(M\log N)$ ($\approx 332 M\log_2 G$) computes **strict-index Match3 for all multisets** in $\mathbb Z_M^N$ ($N\ge 3, M\ge 2$). Instead of cancelling $c_{-2t}[y=t]$ inside $d_y$, linear tagged receiver-equality windows extract exact integer counts $c_t, [3t\equiv 0], c_{-2t}, m_1, m_2$, deciding witness Types A–C directly and fixing the exact baseline $k_0 = D^{(1)}|_{W_D=0}$, while 4 coordinates on $J_{\text{strict}}$ (one threshold probe + three mod-$N$ shifts) separate $W_D=0$ from $W_D>0$ with zero gap and margin $\ge 1/(2N^2)$.

---

## Part 1: Line-by-Line Referee Report on `windows.md` and `windows.py`

All checks below are independently verified in [`referee_windows.py`](referee_windows.py) with output log [`referee_windows.txt`](referee_windows.txt).

### 1.1 Model Conformance (`PosFree.lean`, `FullHead.lean`, `TraceWords.lean`)

- **Primitive & 3 floors (`FullHead.head`):** With $R=2^L$ and $S = R^{192} = 2^{192L} = T^2$, `Grid.q R x = ⌊x·S⌋ / S` (`Grid.lean:16`). For score $s_{ty} = -[q_t]_T[k_y]_T$ and value $v_y = B_y/S$:
  1. First floor: $e_y = q_R(e^{s_{ty}}) = E_y/S$ where $E_y = \lfloor S e^{-[q_t]_T[k_y]_T}\rfloor$.
  2. Second floor: $q_R(e_y / \sum_z c_z e_z) = \lfloor S E_y / \sum_z c_z E_z\rfloor / S = A_y / S$.
  3. Third floor: $q_R((A_y/S)(B_y/S)) = \lfloor A_y B_y / S \rfloor / S$.
  Summing over $j\in\operatorname{Fin} N$ gives $Y/S = \frac{1}{S}\sum_y c_y\lfloor A_y B_y/S\rfloor$. In `windows.py:93`, `(a[y]*B_y) >> self.bits` uses Python arithmetic right shift, which equals mathematical floor division by $2^{\text{bits}}$ for both positive and negative products, matching `Int.floor` in Lean.
- **Rank-one nonpositive logit matrix:** Embedding $X(y) = ([q_y]_T, [k_y]_T, [3y\equiv 0], 1, 0, \dots, 0)$ with width $4$ ($N\ge 11$) or $8$ ($3\le N\le 10$). Setting $Q(h,0)=(-1,0,\dots,0)$, $K(h,0)=(0,1,0,\dots,0)$, and $Q(h,a)=K(h,a)=0$ for $a\ne 0$ gives $\text{score} = (-[q_t]_T)[k_y]_T \in S^{-1}\mathbb Z\cap[-1,0]$. Rank is $1$; all $Q/K$ entries lie in $\{-1,0,1\}$.
- **No residual:** `PosFree.step` applies `A.act` solely to `raw P A X i` (no skip connection from $X_i$). `windows.md` removes B5's local check $3t\equiv 0$ by adding $+4N^2[3y\equiv 0]$ to coordinate 0's value ticks and recovering $g=\sum_y c_y[3y\equiv 0]$ via nearest-integer rounding of $(Y-C)/(4N)$. `decode(y_ticks)` reads only `y_ticks` and fixed constants.
- **Stored alphabet & magnitudes (`TraceWords.Fits`):** Embeddings ($\le 2M+2$), matrix entries ($\le 10$), projections ($\le 2M+10$), scores ($\le M^2$), and head outputs ($\le (N+1)^2 + 7(N+1)$) total $O(M^2+N^2)$. Since $|B_y| \le 5NG^{56M} < 22NG^{56M} \ll G^{120M} \le S$, every stored scalar is in $S^{-1}\mathbb Z\cap[-1,1]$.

### 1.2 Section-by-Section Proof Verification

- **Section 1 (Centered identity, eq. (1)):**
  - *No witness $\Rightarrow b_y=0$:* If no $y,z\in U$ have $t+y+z\equiv 0$, then $c_{-t-y}=0$ and (since $t\in U$) $[2t+y\equiv 0]=0$ for all $y\in U$, so $d_y=0$ and $b_y=0$.
  - *Witness + $|U|\ge 2 \Rightarrow d_y$ varies:* If $s=-2t\in U$, $d_s = c_t + N > N$ while $d_y = c_{-t-y} \le N$ for $y\in U\setminus\{s\}$. If $s\notin U$, then $3t\not\equiv 0$ (else $s=t\in U$), so $d_t = c_s + 0 = 0$, whereas any witness $(y,z)$ gives $d_y \ge c_z \ge 1$.
  - *Bounds $N\le A\le 4N^2$:* Since $\sum c_y b_y = 0$ and $d_{\max}-d_{\min}\ge 1$, $2A \ge b_{\max}-b_{\min} = 2N(d_{\max}-d_{\min}) \ge 2N \Rightarrow A\ge N$. Since $|U|\ge 2$, $c_t\le N-1$, so $0\le d_y\le 2N-1$, giving $|b_y| = 2N|D/N - d_y| \le 2N(2N-1) < 4N^2$.
  - *Singleton shortcut $g=N$:* Safe for all supports ($g=N \Rightarrow 3t\equiv 0$ since $t\in U$), complete on $|U|=1$.
- **Section 2 ($L$ bound & divisibility):**
  - **Minor code-vs-text discrepancy (benign):** `windows.md:22` specifies *"the least $L$ with $T = 2^{96L} \ge G^{60M}$"*, i.e., $L_{\text{md}} = \lceil \log_2(G^{60M})/96\rceil = ((G^{60M}-1).\text{bit\_length}()+95)//96$. `windows.py:60` writes `((G**(60*m)).bit_length()+95)//96`, which gives the least $L$ with strict inequality $2^{96L} > G^{60M}$. Whenever $G^{60M}$ is an exact power of $2^{96}$ (31 pairs in $N\le 32, M\le 16$, first at $(N,M)=(4,2)$ where $G=2^{28}$ and $G^{120}=2^{3360}=2^{96\cdot 35}$), `windows.py` chooses $L_{\text{py}}=36$ instead of $L_{\text{md}}=35$. This only increases precision and is harmless; `referee_windows.py` confirms literal `FullHead` passes on all 8 marked multisets of $(4,2)$ at exact $L=35$.
  - Divisibility: $G=2^{16}N^6$ satisfies $128N^2 \mid G$, ensuring $C\in\mathbb Z$ and $I_y\in\mathbb Z$ (denominators of $\sigma c J P_y/N^2$ divide $64\cdot 2\cdot N^2 = 128N^2$).
- **Section 3 (Formal expansion, depth separation, and error bounds):**
  - Exact Taylor polynomial $P_y$ of $2N^3\pi_y$ matches; $\|u_y\|_1=4 \Rightarrow \|P_y\|_1 \le (2+8+8+16+32+32+16)N^2 = 114N^2$ is exact; $\sum_y c_y P_y = 2N^3$ coefficientwise.
  - Cauchy tail bound: On $|z|=1/(2U_0)$, $|f(z)| \le 2N^2 e^{1/2}/(2-e^{1/2}) < 9.39N^2 < 10N^2$ with zero-free denominator, giving tail $\le 8\cdot 9.39 N^2 U_0^3/(1-2U_0) < 76 N^2 U_0^3 < 100 N^2 U_0^3$ (and on $|z|=1/(4U_0)$, $< 230N^2 U_0^3 < 300N^2 U_0^3$). Both constants are rigorous.
  - Depth separation: Linear depth ranges $[25M+3,28M]$, $[33M+4,37M]$, $[36M+2,38M]$, $[44M+3,47M]$; quadratic $(1,1)$ sits in $[50M+6,56M]$ while every other pair has depth $\ge 58M+7 > 56M$; cubic $\ge 75M+9 > 56M$. Zero collisions for all $M\ge 2$ (at $M=2$, the $w=2$ windows simply have no solutions and evaluate to $0$, which is exact).
  - Error budget in eq. (2): Negative powers $\le \frac{9}{8}\cdot 7.5\cdot 114/G = 961.875/G < 1200/G$; tail $\le \frac{9}{8}\cdot 7.5\cdot 300 G^{56M}U_0^3 < 3000 G^{56M}U_0^3$; extra ticks $\le (1+4N^2)\cdot 4U_0/N$; probability rounding $|A_y/S - \pi_y| \le \frac{12}{NT}+\frac{6}{NS}+\frac{1}{S} < \frac{20}{T}$, multiplied by $|B_y| < 22NG^{56M}$. Total $|\eta_y| \le 0.02/N^6 \ll 1/(200N)$ for $N\ge 3$. Measured worst-case $|\eta_y|\cdot 200N$ in `referee_windows.py` is $1.7\times 10^{-5}$ at $(3,3)$ and $3.9\times 10^{-8}$ at $(11,2)$.
- **Section 4 (Floor crossing & scale coverage):**
  - Since $\sum_y c_y r_y = 1 + \sum_y c_y \eta_y \in (0.995, 1.005)$, $\Delta = \sum_y c_y\lfloor r_y\rfloor \in [1-N, 1] \subseteq [-N, 1]$, so $(4Ng+\Delta+2N)//(4N) = g$ with margin $>N$ on both sides.
  - For $N\ge 11$, $\mathcal C=\{8,72\}/64$: largest scale satisfies $1.125/N > 1.01/N$; first scale gives $cA/N^2 \le 1/2 \le 5/8$; second scale gives $1.005/N + cA/N^2 < 10.095/N < 1$ for $N\ge 11$. For $3\le N\le 10$, $\mathcal C=\{10,18,34,65\}/64$: max ratio is $65/34$, giving $1.005/N + cA/N^2 < (1.005+1.01\cdot 65/34)/N < 2.936/N < 1$ for $N\ge 3$.
- **`windows.py` `exp_ticks`:** Induction shows fixed-point term truncation error satisfies $0\le e_k < 2$ for $x = a/S < 1/2$, so stopping at $\hat T_k \le 1$ yields total error $< 2k+3 < 2k+4$. Rigorous.

---

## Part 2: Strict-Index Match3 for All Multisets

In **strict-index Match3**, row $i$ (with $x_i = t$) must output $1$ iff there exist pairwise distinct indices $i,j,k\in\operatorname{Fin} N$ such that $x_i+x_j+x_k\equiv 0\pmod M$.

### 2.1 Can Tagged Receiver-Equality Windows Make Centered $d_y$ Nonnegative and Sufficient?

Consider the natural per-sender strict partner count:
$$d_y^{(1)} \;=\; c_{-t-y} - [t+2y\equiv 0] - [2t+y\equiv 0].$$
For every $y\in U\setminus\{t\}$, $d_y^{(1)} \ge 0$ always, and $d_y^{(1)} > 0$ iff $y$ participates (as $x_j=y$ with $j\ne i$) in a strict witness. At $y=t$:
- if $3t\equiv 0$, $d_t^{(1)} = c_t - 2$, which is **$-1 < 0$** when $c_t=1$ (e.g., $(0,1,1)\bmod 3$ at $t=0$);
- if $3t\not\equiv 0$, $d_t^{(1)} = c_{-2t} \ge 0$.

**Proposition 1 (Nonnegativity via a linear receiver-equality window).**
*Adding the linear tagged receiver-equality term $+[3t\equiv 0][y=t]$ (obtainable in $u_y=q_t k_y$ from $[3t\equiv 0]G^{t-A M}\cdot G^{-y-B M}$) produces*
$$d_y^{(2)} \;=\; c_{-t-y} - [t+2y\equiv 0] - [2t+y\equiv 0] + [3t\equiv 0][y=t],$$
*which satisfies $d_y^{(2)} \ge 0$ for every multiset and every sender $y\in U$.*

*Proof.* For $y\ne t$, $d_y^{(2)}=d_y^{(1)}\ge 0$. For $y=t$: if $3t\equiv 0$ then $d_t^{(2)} = c_t - 1 \ge 0$ (since $t\in U\Rightarrow c_t\ge 1$); if $3t\not\equiv 0$ then $d_t^{(2)} = c_{-2t} \ge 0$. $\square$

**Proposition 2 (Falsification of single-vector zero-vs-varying detection on $d_y^{(2)}$).**
*Nonnegativity of $d_y^{(2)}$ does NOT make its centered vector $b_y^{(2)} = 2D^{(2)} - 2N d_y^{(2)}$ a valid zero-vs-varying witness test:*
1. **False positive (varies on a NO-instance):** For $M=5, N=3$, input $(1,3,4)$ at $t=1$: no strict witness exists ($1+3+4\equiv 3\not\equiv 0$), yet $d_1^{(2)}=c_3=1$ while $d_3^{(2)}=d_4^{(2)}=0$, so $b^{(2)}\not\equiv 0$.
2. **Constancy blind spot (constant on a YES-instance):** For $M=5, N=4$, input $(0,0,1,4)$ at $t=0$: $(0,1,4)$ is a strict witness, yet $d_0^{(2)}=c_0-1=1$ and $d_1^{(2)}=d_4^{(2)}=1$, so $b_y^{(2)} \equiv 0$.

**Proposition 3 (Ruzsa–Szemerédi barrier against zeroing $d_t$ via $c_{-2t}[y=t]$ at $O(M\log N)$ precision).**
*To obtain the ideal nonnegative strict count $d_y^{\mathrm{strict0}} = [y\ne t]\,d_y^{(1)} = d_y^{(1)} - c_{-2t}[y=t] + 2[3t\equiv 0][y=t]$ directly in $P_y$, one must extract the bilinear term $[y=t]c_{-2t} = \sum_z c_z[y=t][2t+z\equiv 0]$. Suppose an $O(1)$-monomial rank-one product $u_y=q_t k_y$ with integer depths in $[0,K]$ extracts $[y=t]c_{-2t}$ via positive exponent-matching in $u_y F_1$, i.e. using $r=O(1)$ pairs $(a_\ell,b_\ell,c_\ell,d_\ell)$ such that for every $t\in\mathbb Z_M$, some $\ell$ satisfies*
$$k_{b_\ell}(y) + k_{d_\ell}(z) = f_\ell(t) \;\iff\; (y,z) = (t,\, (-2t)\bmod M).$$
*Then $K = \omega(M)$ (superlinear in $M$), so $\log_2 S = \omega(M\log N)$.*

*Proof.* Restrict to a subset $T_0\subseteq\mathbb Z_M$ of size $\ge \lfloor M/2\rfloor$ on which $t\mapsto (-2t)\bmod M$ is injective (all of $\mathbb Z_M$ for odd $M$; $\{0,\dots,M/2-1\}$ for even $M$). By pigeonhole, one pair $\ell$ covers a subset $T_1\subseteq T_0$ of size $m_1 \ge |T_0|/r = \Omega(M)$. On $T_1$, uniqueness forces $k_{b_\ell}$, $k_{d_\ell}\circ(-2\cdot)$, and $f_\ell$ to be injective: let $A = k_{b_\ell}(T_1)\subseteq[0,K]$, $B = k_{d_\ell}(-2T_1)\subseteq[0,K]$, $S_1 = f_\ell(T_1)\subseteq[0,2K]$, each of size $m_1$, such that every $s\in S_1$ has a unique representation $s = a+b$ with $(a,b)\in A\times B$. Form the 3-partite graph $H$ on $V_1=[0,2K], V_2=[0,3K], V_3=[0,4K]$ ($|V(H)|=9K+3$) consisting of the $(2K+1)m_1$ triangles $(x, x+k_{b_\ell}(t), x+f_\ell(t))$ for $x\in[0,2K], t\in T_1$. Any triangle $(x,y,z)$ in $H$ satisfies $(y-x)\in A, (z-y)\in B, (z-x)\in S_1$, hence by unique representation comes from a unique $(x,t)$. Moreover, each edge in $H$ uniquely determines $(x,t)$, so every edge of $H$ lies in a unique triangle. By the Ruzsa–Szemerédi $(6,3)$-theorem, a graph on $9K+3$ vertices whose edges partition into edge-disjoint triangles with no extra triangles has $o(K^2)$ triangles. Thus $(2K+1)m_1 = o(K^2) \Rightarrow M = o(K) \Rightarrow K = \omega(M)$. $\square$

---

### 2.2 Main Theorem: Strict-Index Match3 in One Rank-One Head, Width 14, $O(M\log N)$ Precision

We bypass Proposition 3 completely by separating the four strict witness types:
- **Type A:** $3t\equiv 0$ and $c_t \ge 3$.
- **Type B:** $3t\not\equiv 0$, $c_t \ge 2$, and $c_{-2t} \ge 1$.
- **Type C:** $\exists y^*\ne t$ with $t+2y^*\equiv 0$ and $c_{y^*}\ge 2$.
- **Type D:** $\exists y,z\in U\setminus\{t\}$ with $y\ne z$ and $t+y+z\equiv 0$.

**Theorem S1.** *For every $N\ge 3$ and $M\ge 2$, one position-free block in [`PosFree.fixed`](../../../work/PosFree.lean) with **one head**, a **rank-one nonpositive logit matrix**, **width $14$** (uniform for all $N\ge 3$), and **no residual** computes strict-index Match3 for every multiset in $\mathbb Z_M^N$. All stored scalars lie in $S^{-1}\mathbb Z\cap[-1,1]$, the `TraceWords` alphabet size is $O(M^2+N^2)$, and the internal precision is $\log_2 S = 192L = O(M\log N)$.*

#### Construction

Let $G = 2^{16}N^6$ (so $8N^4\mid G$), choose the least $L$ with $T = 2^{96L} \ge G^{166M}$, and put $S = T^2 = 2^{192L}$, $R=2^L$. Define
$$q_t = G^{t-40M} + G^{2t-64M} + \sum_{w=0}^2 [3t=wM]\,G^{t-(78+6w)M}, \qquad k_y = G^{2y-40M} + G^{y-48M} + G^{-y-58M}.$$
Embed $y\in\{0,\dots,M-1\}$ as $([q_y]_T, [k_y]_T, [3y\equiv 0], 1, 0,\dots,0)\in\mathbb R^{14}$. Use one rank-one head with $Q(0)=(-1,0,\dots,0)$ and $K(0)=(0,1,0,\dots,0)$, giving exact grid score $-[q_t]_T[k_y]_T \in S^{-1}\mathbb Z\cap[-1,0]$.

Define six multipliers using the 13 probed depths:
$$\begin{aligned}
J_{\text{eq}} &= G^{98M}, & J_{3t} &= G^{136M}+G^{142M}+G^{148M}, \\
J_{\text{dbl}} &= G^{110M}+G^{111M}+G^{112M}, & J_{\text{fix},1} &= G^{79M}-G^{142M}, \qquad J_{\text{fix},2} = G^{78M}-G^{148M}, \\
J_{\text{strict}} &= \sum_{w=0}^2\!\left(\frac{N-2}{2N}G^{(80-w)M} - \frac{1}{N}G^{(112-w)M} + G^{(160-2w)M}\right).
\end{aligned}$$

The 14 output coordinates have value ticks $B_y^{(o)} = C_o + s_o + 4N^2 e_o [3y\equiv 0]$ (with $e_o=1$ only on `eq_p`):

| Coordinates (count) | Multiplier $J$ | $C_o$ | Shift $s_o$ | Extracts |
|---|---|---|---:|---|
| `eq_p`, `eq_m` (2) | $J_{\text{eq}}$ | $\pm\frac{2N-1}{2}J_{\text{eq}}$ | $1$ | exact $c_t\in\{1,\dots,N\}$ (plus $g=\sum c_y[3y\equiv 0]$ in `eq_p`) |
| `eq3_p`, `eq3_m` (2) | $J_{3t}$ | $\pm\frac{2N-1}{2}J_{3t}$ | $1$ | $[3t\equiv 0]$ whenever $c_t\le N-1$ |
| `dbl_p`, `dbl_m` (2) | $J_{\text{dbl}}$ | $\pm\frac{2N-1}{2}J_{\text{dbl}}$ | $1$ | exact $c_{-2t}\in\{0,\dots,N-1\}$ when $3t\not\equiv 0$ |
| `fix1_p`, `fix1_m` (2) | $J_{\text{fix},1}$ | $\pm\frac{2N-1}{2}J_{\text{fix},1}$ | $1$ | exact $m_1 = c_{(M-t)/2}[y_1^*\ne t]\in\{0,\dots,N-1\}$ |
| `fix2_p`, `fix2_m` (2) | $J_{\text{fix},2}$ | $\pm\frac{2N-1}{2}J_{\text{fix},2}$ | $1$ | exact $m_2 = c_{(2M-t)/2}[y_2^*\ne t]\in\{0,\dots,N-1\}$ |
| `strict_thresh` (1) | $J_{\text{strict}}$ | $-\frac{2N+1}{2}J_{\text{strict}}$ | $1$ | $W_D \ge N$ (and $k_0+W_D\ge N$ for $k_0\ge 0$) |
| `strict_mod_1..3` (3) | $J_{\text{strict}}$ | $N^2 J_{\text{strict}}$ | $1,2,3$ | $W_D \not\equiv 0 \pmod N$ |

Note $w=0$ never contributes to Type C because $t+2y=0$ with $t,y\ge 0$ forces $y=t=0$. Separating `fix1` and `fix2` is essential: when $M$ is even, both wraps can have distinct solutions $y_1^*\ne y_2^*$ with $c_{y_1^*}=c_{y_2^*}=1$, e.g. $(2,1,3)\bmod 4$ at $t=2$ has no strict witness yet $m_1+m_2=2$.

#### Decoder (no residual; accesses only `y_ticks`)

Subtract $C_o$ to get $\Delta_o = Y_o - C_o$; unfold $g = (\Delta_{\text{eq\_p}} + 2N)//(4N)$ and replace $\Delta_{\text{eq\_p}} \leftarrow \Delta_{\text{eq\_p}} - 4Ng$. For any indicator pair $(\Delta_+,\Delta_-)$ with count $m$:
- `read_ct`: returns $-\Delta_+$ if $\Delta_+<0$, else $N-1$ if $\Delta_-=-1$, else $N$.
- `read_lt_n`: returns $-\Delta_+$ if $\Delta_+<0$, else $N-1$ if $\Delta_-=-1$, else $0$.

Then:
1. $c_t = \text{read\_ct}(\Delta_{\text{eq\_p}}, \Delta_{\text{eq\_m}})$; $\text{is3t} = [g=N]$ if $c_t=N$ else $[\Delta_{\text{eq3\_p}}\ne 0 \lor \Delta_{\text{eq3\_m}}\ne 0]$.
2. Output $1$ if $\text{is3t} \land c_t\ge 3$ (Type A).
3. $c_{\text{dbl}} = 0$ if $\text{is3t}$ else $\text{read\_lt\_n}(\Delta_{\text{dbl\_p}}, \Delta_{\text{dbl\_m}})$; output $1$ if $(\neg\text{is3t}) \land c_t\ge 2 \land c_{\text{dbl}}\ge 1$ (Type B).
4. $m_w = \text{read\_lt\_n}(\Delta_{\text{fix}w\text{\_p}}, \Delta_{\text{fix}w\text{\_m}})$ for $w\in\{1,2\}$; output $1$ if $m_1\ge 2 \lor m_2\ge 2$ (Type C).
5. Put $k_0 = (-1\text{ if }c_t=1\text{ else }0)$ if $\text{is3t}$ else $c_{\text{dbl}}$. Output $1$ iff $\Delta_{\text{strict\_thresh}} < 0$, or for some $s\in\{1,2,3\}$ with $(k_0+s)\not\equiv 0\pmod N$, $\Delta_{\text{strict\_mod\_}s} \ne s - ((k_0+s)\bmod N)$ (Type D).

#### Proof of Theorem S1

1. **Zero depth collisions.** For $t,y\in\{0,\dots,M-1\}$, the 15 linear depth intervals of $q_t k_y$ are:
   - $Q_1+K_1 \in [77M+3, 80M]$ (hits only `fix_w` $\subseteq\{78,79,80\}M$),
   - $Q_1+K_3 \in [97M+1, 99M-1]$ (hits only `eq` $= 98M$),
   - $Q_2+K_2 \in [109M+3, 112M]$ (hits only `dbl_w` $\subseteq\{110,111,112\}M$),
   - $Q_{3,w}+K_3 \in [(135+6w)M+1, (137+6w)M-1]$ (hits only `eq3_w` $=(136+6w)M$),
   - the remaining 9 cross-intervals ($[86M+2,88M]$, $[100M+4,104M]$, $[120M+2,123M-1]$, $[115M+3,118M]$, $[124M+2,126M]$, $[121M+3,124M]$, $[130M+2,132M]$, $[127M+3,130M]$, $[136M+2,138M]$) are strictly disjoint from all 13 probed depths for every $M\ge 2$.
   - Quadratic: $2(Q_1+K_1)\in[154M+6,160M]$ lies strictly above $148M$ and hits only `pair_w` $\subseteq\{156,158,160\}M$. Every other quadratic pair has depth $\ge (77M+3)+(86M+2) = 163M+5 > 160M$.
   - Cubic: minimum depth is $3(77M+3)=231M+9 > 160M$.

2. **Exact coefficient extraction & error bounds.** Since $3t=wM$ holds for at most one $w$, $u_y$ has at most $3\times 3 = 9$ nonzero monomials, so $\|P_y\|_1 \le (2+18+18+81+162+162+81)N^2 = 524N^2$. At the $G^0$ term:
   - Each indicator multiplier $J\in\{J_{\text{eq}}, J_{3t}, J_{\text{dbl}}, J_{\text{fix},1}, J_{\text{fix},2}\}$ extracts $a(y) = 2N(m - N h_y)$ for its indicator $h_y\in\{0,1\}$ and count $m=\sum_y c_y h_y$.
   - For $J_{\text{strict}}$, combining rows $(80-w)M$, $(112-w)M$, and $(160-2w)M$ with weights $\frac{N-2}{2N}, -\frac{1}{N}, 1$ gives
     $$\frac{N-2}{2N}(-2N^2 f_y+2NF) - \frac{1}{N}(-2N^2 g_y+2NG') + (N^2 f_y - 2N d'_y + 2P - NF) = 2(P-F-G') - 2N(d'_y-f_y-g_y),$$
     whose sum over $w\in\{0,1,2\}$ is $b_y^{(1)} = 2(D^{(1)} - N d_y^{(1)})$.
   - Divisibility: $8N^4\mid G$ ensures every $C_o\in\mathbb Z$ and every strictly positive $G$-power part $I_y^{(o)}\in\mathbb Z$ with $\sum_y c_y I_y^{(o)} = C_o$.
   - Residuals: For every coordinate $o$, $A_y B_y^{(o)}/S = I_y^{(o)} + 4N e_o[3y\equiv 0] + r_y^{(o)}$ with $|\eta_y^{(o)}|$ bounded by negative powers ($\le 2000/G < 0.031/N^6$ on count/threshold coords; $\le 1310N/G < 0.02/N^5$ on `strict_mod`), Taylor tail ($U_0\le 9G^{-77M}\Rightarrow \le 2\times 10^5 N G^{-71M}$), extra ticks ($\le 180NG^{-77M}$), and probability rounding ($|B_y|\le 6N^2 G^{160M}$, $T\ge G^{166M}\Rightarrow \le 120N^2 G^{-6M}$). Hence $|\eta_y| < \frac{1}{4N^2}$ on all count/threshold coordinates and $|\eta_y| < \frac{1}{4N}$ on `strict_mod` for all $N\ge 3, M\ge 2$.

3. **Exact two-coordinate indicator count recovery.** For $h_y\in\{0,1\}$ with count $m\in\{0,\dots,N\}$ and $r_y^{(\pm)} = \frac{1}{N} \pm \frac{2N-1}{2N}(\frac{m}{N}-h_y) + \eta_y$:
   - On $\sigma=+1$: for $h_y=0$ and $m\le N-1$, $r_y^{(+)}-\eta_y \in [\frac{1}{N}, 1-\frac{N-1}{2N^2}]$, so $\lfloor r_y^{(+)}\rfloor=0$. For $h_y=1$, $r_y^{(+)}-\eta_y = \frac{2N-(2N-1)(N-m)}{2N^2}$, which lies in $[-1+\frac{5N-1}{2N^2}, -\frac{N-1}{N^2}]$ for $1\le m\le N-2$ (floor $-1$), equals $+\frac{1}{2N^2}$ at $m=N-1$ (floor $0$), and equals $\frac{1}{N}$ at $m=N$ (floor $0$). Thus $\Delta_+ = -m$ for $1\le m\le N-2$ and $\Delta_+ = 0$ for $m\in\{0,N-1,N\}$.
   - On $\sigma=-1$: at $m=0$ or $m=N$, $\Delta_- = 0$. At $m=N-1$, $r_y^{(-)}-\eta_y = -1+\frac{5N-1}{2N^2}\in(-1,0)$ for the unique sender with $h_y=0$ (for all $N\ge 3$, since $-2N^2+5N-1\le -4$), and $\frac{4N-1}{2N^2}\in(0,1)$ for $h_y=1$, so $\Delta_- = -1$.
   - All active margins are $\ge \frac{1}{2N^2} > 2|\eta_y|$. Since $c_t\ge 1$ always, and $c_t[3t\equiv 0]$ (when $c_t<N$), $c_{-2t}$ (when $3t\not\equiv 0$), and $m_1, m_2$ all lie in $\{0,\dots,N-1\}$, all five counts are recovered uniquely. Unfolding $g$ in `eq_p` works identically to `windows.md` since $\Delta_{\text{eq\_p}}\in[1-N,1]$.

4. **Exact Type D separation.** Suppose Types A, B, C all fail. Then:
   - Every $y\notin\{t,-2t\}$ with $t+2y\equiv 0$ has $c_y=1\Rightarrow d_y^{(1)}=0$; if $3t\not\equiv 0$ and $c_{-2t}\ge 1$, then $c_t=1\Rightarrow d_{-2t}^{(1)}=0$.
   - Hence $D^{(1)} = k_0 + W_D$, where $k_0\in\{-1,0,\dots,N-1\}$ is known exactly and $W_D = \sum_{y\notin\{t,-2t\}} c_y d_y^{(1)} \ge 0$ is $0$ iff no Type D witness exists (and $W_D\ge 2$ otherwise).
   - **When $W_D=0$:**
     - On `strict_thresh` ($r_y = \frac{1}{N} - \frac{2N+1}{2N^3}(D^{(1)}-N d_y^{(1)})+\eta_y$):
       - If $k_0=0$: $d_y^{(1)}\equiv 0\Rightarrow r_y-\eta_y=\frac{1}{N}\in(0,1)$.
       - If $k_0\in\{1,\dots,N-1\}$: $r_y-\eta_y \in [\frac{N+1}{2N^3}, \frac{1}{N}]$ for $y\ne t$ and $r_t-\eta_y \in [\frac{1}{N}, 1-\frac{N^2-1}{2N^3}]$.
       - If $k_0=-1$ ($3t\equiv 0, c_t=1$): $r_y-\eta_y = \frac{1}{N}+\frac{2N+1}{2N^3}\in(0,1)$ for $y\ne t$ and $r_t-\eta_y = \frac{N+1}{2N^3}\in(0,1)$.
       In all cases every floor is $0$, so $\Delta_{\text{strict\_thresh}}=0$ (margin $\ge \frac{N+1}{2N^3} > \frac{1}{2N^2}$).
     - On `strict_mod_s`: for every $s\in\{1,2,3\}$ with $(k_0+s)\not\equiv 0\pmod N$, $\frac{s+k_0}{N}-d_y^{(1)}$ is at distance $\ge 1/N$ from $\mathbb Z$, so $\Delta_{\text{strict\_mod\_}s} = N\lfloor(s+k_0)/N\rfloor - k_0 = s - ((k_0+s)\bmod N)$.
   - **When $W_D > 0$:**
     - *Case 1:* $W_D \ge N$ (or $k_0\ge 0$ and $D^{(1)}=k_0+W_D\ge N$). Every $y\in U$ has $d_y^{(1)}\le N-2$ (any Type D pair occupies at least 2 tokens distinct from $t$). If $k_0\ge 0$, there exists $y_0\in U$ with $d_{y_0}^{(1)}=0$ ($y_0=-2t$ if $k_0\ge 1$; $y_0=t$ if $k_0=0$), giving $r_{y_0}-\eta_{y_0} \le \frac{1}{N}-\frac{2N+1}{2N^2} = -\frac{1}{2N^2} < 0$, while for all $y\in U$, $r_y-\eta_y \le 1 - \frac{3N+3}{2N^2} < 1$. If $k_0=-1$ and $W_D\ge N$ ($D^{(1)}\ge N-1$), $r_t-\eta_t \le -\frac{2N^2-1}{2N^3} < 0$ while for all $y\ne t$, $r_y-\eta_y < 1 - \frac{3}{2N} < 1$. Thus $\Delta_{\text{strict\_thresh}} \le -1 < 0$.
     - *Case 2:* $2\le W_D \le N-1$. Then $D^{(1)}\not\equiv k_0\pmod N$. Since $N\ge 3$, at least two shifts $s_1,s_2\in\{1,2,3\}$ satisfy $k_0+s\not\equiv 0\pmod N$; at most one of $\{s_1,s_2\}$ can satisfy $D^{(1)}+s\equiv 0\pmod N$. The other shift $s^*$ has distance $\ge 1/N$ from $\mathbb Z$ and outputs $s^* - ((D^{(1)}+s^*)\bmod N) \ne s^* - ((k_0+s^*)\bmod N)$.

5. **Resources:** Width $14$, $1$ head, rank $1$, $1$ block, no residual, alphabet $O(M^2+N^2)$ in $S^{-1}\mathbb Z\cap[-1,1]$, internal precision $\log_2 S = 192L = 332M\log_2(2^{16}N^6)+O(1) = O(M\log N)$. $\square$

### 2.3 Comparison Table

| Construction | Task | Heads | QK Rank | Width | Residual | Alphabet | Internal $\log_2 S$ |
|---|---|---:|---:|---:|:---:|---|---|
| `precision.md` (CRT) | Any symmetric | 2 | 1 | 5 | No | $O(M^2+N^2)$ | $2^{\Theta(N\log N)}$ |
| `AB/B5` | Reuse Match3 | 2 | 2 | $\le 12N+5$ | Yes ($3t\equiv 0$) | $O(M^2+N^2)$ | $O(M\log N)$ |
| `DeepUpper/windows.md` | Reuse Match3 | 1 | 1 | $4$ ($N\ge 11$), $8$ | No | $O(M^2+N^2)$ | $O(M\log N)$ ($\sim 120M\log G$) |
| **Theorem S1 (this work)** | **Strict Match3 (all multisets)** | **1** | **1** | **14 (all $N\ge 3$)** | **No** | **$O(M^2+N^2)$** | **$O(M\log N)$ ($\sim 332M\log G$)** |

---

## Part 3: Exact Finite Python Verification

All tests use pure Python big-integer arithmetic and exact alternating-series enclosures for `exp_ticks` (no floating-point dependence):

- **Referee suite** ([`referee_windows.py`](referee_windows.py), log [`referee_windows.txt`](referee_windows.txt)):
  - Identified all 31 exact-power $L$ discrepancies in $N\le 32, M\le 16$ (first at $(4,2)$: $L_{\text{md}}=35, L_{\text{py}}=36$) and verified literal `FullHead` passes at exact $L=35$.
  - Verified zero linear/quadratic/cubic collisions for $M=2\dots 60$, explicit rank-1 `PosFree.Block` & `TraceWords` bounds, and max $|\eta_y|\cdot 200N \le 1.7\times 10^{-5}$.
- **Strict-index suite** ([`verify_strict.py`](verify_strict.py), log [`verify_strict.txt`](verify_strict.txt)):
  - Verified all four obstruction counterexamples ($d_1<0$, $d_2$ false positive, $d_2$ constancy blind spot, merged `fix1+fix2` failure).
  - Verified zero collisions across all 15 linear intervals, all quadratic pairs, and cubic terms for $M=2\dots 60$, plus 2,520 sparse polynomial extractions across $M\in\{2,\dots,15\}$.
  - Exhaustive exact-rational symbolic verification across **188,528** marked multisets (covering $N\in[3,25], M\in[3,8]$): **0 failures**, exact observed $\min(\text{margin}\cdot 2N^2) = 1$.
  - Exhaustive literal tick-exact `FullHead` simulation across all marked histograms for $(N,M)\in\{(3,2),(3,3),(3,4),(3,5),(4,2),(4,3),(4,4),(5,2),(5,3),(6,2),(11,2)\}$ (**346** marked multisets, **0 failures**).
  - Adversarial literal simulation for $(3,81)$ (686,016 bits), $(4,16)$, $(5,10)$, $(6,11)$, and $(11,7)$ covering all Type A/B/C boundaries, $d_2$-blind instances, $k_0=-1$, $W_D\ge N$, and $W_D\equiv 0\pmod N$ (**44** adversarial inputs, **0 failures**), plus explicit `PosFree`/`TraceWords` alphabet checks.
