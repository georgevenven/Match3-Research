# Sprint AB/B5: Track B attempt and a polynomial-scale replacement for the CRT theorem

> **Reading note.** For the residual-free construction and the corrected head arithmetic, see [B10](../B10/REPORT.md) and the [window note](../../DeepUpper/windows.md). [Correction register](../../../docs/corrections.md)

**Target.** [`sprint/DeepUpper/precision.md`](../../DeepUpper/precision.md) shows that one position-free block can realize every symmetric Boolean map once the internal tick count \(S=R^{192}\) is left free. Its internal bit length \(\log_2 S\) is \(2^{\Theta(N\log N)}\) at \(M=N^4\) (see also [A5](../A5/REPORT.md)). Track B asks for something different: \(W=mpHD\le N^{1/2-\delta}\), with \(p=O(\log N)\) charged on the entire grid, \(D=O(\log N)\), all-target reuse Match3, arbitrary inputs and the model in [`work/PosFree.lean`](../../../work/PosFree.lean).

**Verdict.**

1. **Track B is not achieved.** I found no construction with genuine \(p=O(\log N)\) and \(W=N^{1/2-\delta}\), even for Sidon inputs with a single triple. Section 4 explains why the suggested mechanisms stall. The explanation is a mechanism-level analysis, not a lower bound.
2. **Fallback result (Theorem B5.1).** A Match3-specific construction replaces the histogram-by-histogram CRT encoding. It uses one block, **two heads**, query–key rank two, value width \(6(Q-1)\le 12N\) with \(Q\) the least prime above \(N\), and a stored alphabet of \(O(M^2+N^2)\) values. Every stored number has magnitude at most one. The internal scale needed is only
\[
  \log_2 S \;=\; O(M\log N)\qquad(=O(N^4\log N)\text{ at }M=N^4),
\]
an exponential improvement on the CRT theorem's \(2^{\Theta(N\log N)}\) bits. It works for every \(N\ge3\) and every modulus \(M\ge2\).
3. **Mechanism.** The second-order term of the softmax normalizer computes all \(N^2\) pair interactions of a receiver implicitly, at fixed base-\(G\) "windows". The per-sender floors of `FullHead` then read the sign pattern of the window coefficients. A short average over \(\mathbb Z_Q\) makes that reading exact. This is the "modular lookup with an instance-specific denominator", made scalable in the bit-length sense. Section 4.2 explains why it cannot be scaled *down* to \(p=O(\log N)\). The window needs \(\Theta(\text{span}\cdot\log N)\) bits, where the span is the positional range of the pair sums.

All claims about the construction are checked by literal tick-exact simulation of `FullHead.head` in [`verify_b5.py`](verify_b5.py) (transcript in [`tests.txt`](tests.txt)). It uses only the Python standard library and big integers.

---

## 1. Explicit model assumptions

* **Primitive.** `PosFree.fixed R` = [`FullHead.head`](../../../work/FullHead.lean) with \(S=R^{192}=2^\sigma\):
  \(E_j=\lfloor S e^{s_j}\rfloor\) ticks, \(Z=\sum_j E_j\), \(A_j=\lfloor S E_j/Z\rfloor\), returned ticks \(Y=\sum_j\lfloor A_jB_j/S\rfloor\) for value ticks \(B_j\). All \(N\) rows, including the receiver, are senders. Heads write disjoint output coordinates, so the sums across heads equal single-head outputs. The local map `act` is arbitrary and token-local.
* **Stored alphabet** as in [`TraceWords.Fits`](../../../work/TraceWords.lean): embeddings, matrix entries, projections, logits, returned coordinates and their sums.
* **Track B accounting (Sections 4–5).** \(p:=\sigma=\log_2S=O(\log N)\). Every stored and internal number lies in \(S^{-1}\mathbb Z\cap[-2^{O(\log N)},2^{O(\log N)}]\). This includes ticks, logits, \(E_j\), \(Z\), \(A_j\) and products. The cost is \(W=m\sigma HD\).
* **Theorem B5.1 accounting.** As in precision.md, \(\sigma\) is free and **reported**. Stored values are on \(S^{-1}\mathbb Z\) with magnitude \(\le1\). Theorem B5.1 is *not* a Track B result. Its genuine bit cost is \(m\sigma H=O(N^5\log N)\).
* **Task.** Reuse Match3: row \(i\) outputs \([\exists j,k:\ x_i+x_j+x_k\equiv0 \bmod M]\), with indices ordered and reusable. The inputs \(x\in\mathbb Z_M^N\) are arbitrary, including duplicates.

---

## 2. Theorem B5.1 (Match3 in one block at polynomial internal scale)

**Theorem B5.1.** Let \(N\ge3\) and \(M\ge2\). Let \(Q\) be the least prime \(>N\), so \(Q<2N\). Put \(A=6N^2\) and choose \(G\) to be a multiple of \(Q\) with \(G\ge 64ANQ\). Put \(L_0=9M+4\), \(L_2=5M+3\), and let \(T=2^\tau\) satisfy \(T\ge 2^{40}\cdot 80N^4Q\,G^{2L_0}\). Put \(S=T^2\), rounded up so that \(192\mid\sigma\). There is one position-free block with the following properties. It has two heads and a row width of \(6(Q-1)+5\). The output of each row is reuse Match3 for every input in \(\mathbb Z_M^N\). All stored numbers lie in \(S^{-1}\mathbb Z\) with magnitude \(\le1\), and there are \(O(M^2+N^2)\) of them. Finally, \(\sigma=\log_2S=4L_0\log_2G+O(\log N)=O(M\log N)\).

### 2.1 Construction

The receiver has symbol \(t\), the histogram is \(c\) with \(\sum c_y=N\) and \(c_t\ge1\), and \(U=\operatorname{supp}c\). Write \(\langle\cdot\rangle_T\) for rounding down to \(T^{-1}\mathbb Z\).

* **Head P** (pairs and doubled senders). Its logit is \(s_{ty}=\langle G^{t+2M-L_0}\rangle_T\langle G^{2y-2M}\rangle_T-1\). The query is \((\langle G^{t+2M-L_0}\rangle_T,1)\) and the key is \((\langle G^{2y-2M}\rangle_T,-1)\). Exactly, this is \(\alpha_t\beta_y-1\) with \(\alpha_t=G^{t-L_0}\) and \(\beta_y=G^{2y}\).
* **Head B** (doubled receiver). Its logit is \(s''_{ty}=\langle G^{2t+M-L_2}\rangle_T\langle G^{y-M}\rangle_T-1\), which is exactly \(G^{2t+y-L_2}-1\).
* **Windows** \(\omega\) and their depths \(D_\omega\), for \(w\in\{1,2\}\):

  | window | head | detects | \(D_\omega\) |
  |---|---|---|---|
  | `pair_w` | P | \(t+y+z=wM\), \(y\neq z\) | \(2L_0-2wM\) |
  | `fix_w` | P | \(t+2y=wM\) | \(L_0-wM\) |
  | `dbl_w` | B | \(2t+y=wM\) | \(L_2-wM\) |

* **Values.** For each window and each \(j\in\{1,\dots,Q-1\}\) there is one value coordinate. It reads the constant coordinate with ticks \(B_{\omega,j}=C_{\omega,j}+1\), where \(C_{\omega,j}=2N^3jG^{D_\omega}/Q\in\mathbb Z\). In total there are \(6(Q-1)\) coordinates.
* **Local map.** Output \(1\) iff either \(3t\equiv0\pmod M\), or for some window \(\sum_{j=1}^{Q-1}(Y_{\omega,j}-C_{\omega,j})\neq0\).

### 2.2 Proof

**Lemma 1 (formal expansion).** For the exact weights \(\pi_y=e^{\alpha\beta_y}/\sum_zc_ze^{\alpha\beta_z}\),
\[
2N^3\pi_y=\underbrace{2N^2}_{n=0}+\alpha\underbrace{(2N^2\beta_y-2NF_1)}_{n=1}
+\alpha^2\underbrace{(N^2\beta_y^2-2N\beta_yF_1+2F_1^2-NF_2)}_{n=2}+O(\alpha^3),
\qquad F_k=\textstyle\sum_zc_z\beta_z^k .
\]
The coefficients of orders \(0,1,2\) are integer polynomials. Since \(\sum_yc_y\pi_y\equiv1\), every order \(n\ge1\) satisfies \(\sum_yc_yP_n(y)=0\) identically.

Substitute \(\alpha=G^{t-L_0}\) and \(\beta_y=G^{2y}\). Order \(n\) only produces exponents \(n(t-L_0)+2(y_1+\dots+y_n)\). These lie in \([-L_0,3M-L_0)\) for \(n=1\), in \([-2L_0,6M-2L_0)\) for \(n=2\), and below \(9M-3L_0<2M-2L_0-2\) for \(n\ge3\). Since \(L_0=9M+4\), the three ranges are disjoint. The identity \(\sum_yc_y(\text{coefficient})=0\) therefore holds separately at each exponent \(e\ne0\).

The coefficients at the window exponents are as follows. They are checked symbolically against simulation in check [P].

* `pair_w`, at \(G^{2wM-2L_0}\):
  \[
  a(y)=N^2[2y+t=wM]-2N\,c_{wM-t-y}+2P_w-NF^{\rm fix}_w,
  \]
  with \(P_w=\sum_zc_zc_{wM-t-z}\) and \(F^{\rm fix}_w=\sum_{2z+t=wM}c_z\).
* `fix_w`, at \(G^{wM-L_0}\): \(a(y)=2N^2[t+2y=wM]-2NF^{\rm fix}_w\).
* `dbl_w` (head B, with \(\alpha''_t=G^{2t-L_2}\) and \(\beta''_y=G^y\)): \(a(y)=2N^2[y=s_w]-2Nc_{s_w}\), where \(s_w=wM-2t\).

  For head B the order-1 and order-2 exponent ranges may overlap when \(M\ge9\). The proof does not need them to be disjoint. It needs three facts:
  1. every order-2 exponent \(4t+y+z-2L_2\le 6M-6-2L_2\) lies below the lowest window \(M-L_2\), since \(L_2=5M+3>5M-6\);
  2. every order-\(\ge3\) exponent lies below \(9M-3L_2<M-L_2\);
  3. the exponentwise identity holds for the total coefficient, which is the sum over orders.

The coefficient at every exponent of orders 1 and 2 has absolute value at most \(A=6N^2\).

**Lemma 2 (reading a window).** Let \(X_y=B_{\omega,j}\widehat\pi_{ty}\) be the real number whose floor `FullHead` takes, \(\lfloor A_{ty}B/S\rfloor\). Then
\[
X_y=I_y+\frac{a(y)j}{Q}+\frac1N+\eta_y,\qquad I_y\in\mathbb Z,\quad \sum_yc_yI_y=C_{\omega,j},\quad |\eta_y|<\frac1{2NQ}.
\]
*Proof.* \(C\pi_y=\sum_e(\text{coef}_e)G^{e+D}j/Q\). Exponents \(e>-D\) give integers because \(Q\mid G\). The exponent \(e=-D\) gives \(a(y)j/Q\). Exponents \(e<-D\) give at most \(2A/G+(\text{order}\ge3)\le 1/(32NQ)\). The added tick contributes \(\pi_y=1/N+O(G^{3M-L_0})\). The rounding contributes at most \(B(10/T+3/S)<1/(8NQ)\): the logits are rounded to \(T^{-1}\mathbb Z\) with error at most \(3/T\), and there are three floors on \(S^{-1}\mathbb Z\). For \(\sum c_yI_y\), only \(e=0\) survives the exponentwise identity, giving \(G^D(j/Q)\cdot2N^3=C\). \(\square\)

**Lemma 3 (cut distance).** \(NQ\,(a j/Q+1/N)=Naj+Q\not\equiv0\pmod N\). So \(aj/Q+1/N\) is at distance at least \(1/(NQ)\) from \(\mathbb Z\), and
\[
Y_{\omega,j}=\sum_yc_y\lfloor X_y\rfloor=C_{\omega,j}+\Phi_j,\qquad
\Phi_j=\sum_yc_y\Big\lfloor\frac{a(y)j}{Q}+\frac1N\Big\rfloor=1-\sum_yc_y\Big\{\frac{a(y)j}{Q}+\frac1N\Big\}\in[1-N,1].
\]
Hence every returned coordinate takes at most \(N+1\) values (stored alphabet).

**Lemma 4 (average over \(\mathbb Z_Q\)).** \(\sum_{j=1}^{Q-1}\Phi_j=-n_\omega\big(\tfrac{Q-1}2-\lfloor Q/N\rfloor\big)\), where \(n_\omega=\sum_{y:\,Q\nmid a(y)}c_y\). The bracket is \(\ge N/2-1>0\) for \(N\ge3\).

*Proof.* For \(Q\nmid a\), \(\sum_{j=0}^{Q-1}\lfloor aj/Q+1/N\rfloor=(a-1)\frac{Q-1}2+\lfloor Q/N\rfloor\), because \(aj\bmod Q\) permutes \(\mathbb Z_Q\). For \(Q\mid a\) the sum is \(a\frac{Q-1}2\). Sum these with weights \(c_y\) and use \(\sum c_ya(y)=0\). \(\square\)

So window \(\omega\) **fires** iff some present \(a(y)\not\equiv0\pmod Q\).

**Lemma 5 (combinatorics).**
1. If no pair of \(U\) (repeats allowed) sums to \(wM-t\), then all three coefficient vectors for \(w\) vanish.
2. **`fix_w`.** Let \(y^*=(wM-t)/2\). Suppose \(y^*\in U\) and \(t\ne y^*\). Then \(a(t)=-2Nc_{y^*}\not\equiv0\pmod Q\), because \(Q>N\ge c_{y^*}\) and \(Q\) is odd.
3. **`dbl_w`.** The same holds with \(s_w=wM-2t\) in place of \(y^*\), when \(s_w\in U\) and \(s_w\neq t\).
4. **`pair_w`.** Suppose \(y^*\notin U\), \(s_w\notin U\), and \(U\) contains \(y\ne z\) with \(y+z=wM-t\). Then the receiver is unpaired: its partner is \(s_w\). So \(a(t)=2P_w\) with \(P_w\ge2\), while paired \(y\) have \(a(y)=2P_w-2Nc_{wM-t-y}\). If \(Q\mid 2P_w\), the paired coefficients are \(\equiv-2Nc\not\equiv0\). Otherwise \(a(t)\not\equiv0\). Either way the window fires.

**Proof of Theorem B5.1.**

*Soundness.* A firing window has \(a\not\equiv0\). By Lemma 5(1), this gives a genuine pair, fixed point or doubled receiver, hence a witness. The test \(3t\equiv0\) is the witness \((i,i,i)\).

*Completeness.* Let \(t+y+z=wM\). If \(w=0\), then \(t=0\), which is caught locally.
* If \(y=z\), then `fix_w` fires, unless \(t=y^*\). That case means \(3t=wM\), caught locally.
* If \(t\in\{y,z\}\), then `dbl_w` fires (same exception).
* Otherwise, if neither `fix_w` nor `dbl_w` fires, Lemma 5(4) applies.

*Bookkeeping.*
* **Magnitudes.** The features are \(<1\) and the logits lie in \([-1,0)\). Also \(E\le S\), the values satisfy \(B\le S\), and the outputs are \(\le B\).
* **Alphabet.** There are at most \(4M+2\) features, \(\le2M^2\) logits, \(6(Q-1)\) value entries and \(\le6(Q-1)(N+1)\) outputs.
* **Width.** \(6(Q-1)\) value coordinates, four feature coordinates and a constant. \(\square\)

### 2.3 Why each ingredient is needed (ablations, all observed in `tests.txt`)

* **Without head B.** The input \(\{t^{N/2},s^{N/2}\}\) with \(s=wM-2t\) has `pair_w` coefficients \(2c_s(c_t-c_s)=0\). The pair window is blind. Observed: up to 115 of 5199 nontrivial yes-receivers missed. Misses occur only for even \(N\), as predicted.
* **Without the `fix_w` windows.** The input with \(c_{y^*}=N/2\) and all other values unpaired gives `pair_w`\(\equiv0\), since \(N^2-2N\cdot\tfrac N2+2\tfrac{N^2}4-N\tfrac N2=0\). Observed: up to 211 of 5199 missed.
* **Pair windows alone.** Up to 326 of 5199 missed. With \(N=5\), 2 of 2261 and 6 of 6942 are missed.
* **Decoding with \(j=1\) only.** Up- and down-wraps of different senders cancel. Between 0% and 86% of nontrivial yes-receivers are missed; the worst case is 25 of 29 at \(N=4\), \(M=256\).
* **Removing the \(+1\) tick** (\(B=C\)). A zero coefficient then sits exactly on a cut, and its floor depends on the sign of the rounding noise. Observed: 13% to 71% wrong bits among non-local receivers, for example 7314 of 12545 at \(N=4\), \(M=16\). This is why the baseline \(1/N\) is built into \(B\).
* **Exact mean (`outputGrid`).** A constant value returns \(B/S\) on every input, so nothing survives. The construction, like precision.md, uses the internal floors essentially.

### 2.4 Scale comparison

| Construction | heads | width | stored alphabet | internal \(\log_2S\) at \(M=N^4\) | applies to |
|---|---|---|---|---|---|
| precision.md (CRT) | 2 | 5 | \(O(M^2+N^2)\) | \(2^{\Theta(N\log N)}\) | every symmetric Boolean map |
| **B5.1** | **2** | \(\le12N+5\) | \(O(M^2+N^2)\) | \(\Theta(N^4\log N)\), at most about \(36M\log_2(768N^4)\) | reuse Match3, every \(M\) |

Measured parameters (the `sigma` column of `tests.txt`):

| \(N\) | \(M=N^4\) | \(\sigma=\log_2S\) |
|---|---|---|
| 3 | 81 | 46,080 bits |
| 4 | 256 | 156,288 bits |
| 10 | \(10^4\) | about \(8.3\cdot10^6\) bits |

The CRT theorem cannot be brought down this way for arbitrary tables. Its weights must encode a table of \(\approx N^{3N}\) bits using \(O(M)\) stored reals, so \(\sigma\ge N^{3N}/O(M)\). The improvement relies on Match3 having a short arithmetic description.

---

## 3. Checks (adversarially chosen)

[`verify_b5.py`](verify_b5.py) simulates `FullHead.head` tick by tick. The exponentials are evaluated by fixed-point Taylor series with 128 guard bits. Every \(\lfloor Se^s\rfloor\) is certified to be at least \(2^{-100}\) tick from a cut, and the run aborts otherwise.

* **[T] Correctness.** The decoded bit is compared with brute-force reuse Match3 for every receiver:
  * on exhaustive multisets for \((N,M)\in\{(3,7),(3,8),(3,9),(3,12),(4,8),(4,10),(4,13),(5,9),(6,7),(4,16),(5,11)\}\);
  * at \(M=N^4\), on \(N=3\) and \(N=4\) with random inputs, random Sidon sets, Sidon sets with one planted triple, and the adversarial families below.
* **Adversarial families**, for every \(t\) and \(w\in\{1,2\}\):
  * the blind spots of each window: case A (\(c_{y^*}=N/2\)) and case B (\(\{t,s_w\}\) balanced);
  * several symmetric pairs with equal multiplicities;
  * near misses \(t+y+z=wM\pm1\);
  * all-equal histograms, heavy duplicates, the wrap \(w=2\), \(t\in\{0,M-1\}\) and \(3t\equiv0\).
* **[P] Exact prediction.** \(Y_{\omega,j}-C_{\omega,j}=\Phi_j\) holds for every coordinate, which checks Lemmas 1–3 directly and not only the final bit.
* **[G] Margin.** The measured \(\max|\eta|NQ\) is at most \(3.2\cdot10^{-3}\), well below 1. This was measured wherever enabled: \(NM\le40\), and both \(M=N^4\) suites.
* **[A] Alphabet.** Each output coordinate takes at most \(N-1\) observed values. Stored-value counts at \(N=3\), \(M=81\): 13,122 logits (\(=2M^2\)), 24 value entries, at most 96 head outputs and at most 326 features.

Results (from `tests.txt`, 20.5 minutes of CPU): **0 wrong bits and 0 prediction failures in every suite.**

| Suite | receivers checked | \(\sigma\) |
|---|---|---|
| exhaustive, 11 \((N,M)\) pairs | about 44,000 | 4,416–10,176 bits |
| \(N=3\), \(M=81\) | 1,372 | 46,080 bits |
| \(N=4\), \(M=256\) | 113 | 156,288 bits |

---

## 4. Track B: what was tried and where it stalls

### 4.1 Additive form of every `fixed` head (exact; precise statement)

For receiver \(i\), \(Y_i=\sum_j\lfloor A_{ij}B_j/S\rfloor\) with \(A_{ij}=\lfloor SE_{ij}/Z_i\rfloor\) and \(Z_i=\sum_jE_{ij}\). Given the single integer \(Z_i\), the output is a **sum over senders** of the integers \(\phi(Z_i,E_{ij},B_j)\). At \(\sigma=O(\log N)\), \(Z_i\) and each term are \(O(\log N)\)-bit integers. "Modular lookup" at small scale is therefore exactly this: \(\sum_j(A_{ij}B_j\bmod S)\), or residues of \(B_j\) modulo an instance-specific denominator. For example, a uniform head over a selected set of size \(n\) reveals \(\sum_j(B_j\bmod n)\)-type sums.

This enriches the *kernel* that a head evaluates. It does not change the fact that a coordinate carries \(O(\log N)\) bits that are additive across senders. The coordinate budget \(W\) is untouched. Values are sender-side: the receiver only changes weights, never which function of \(x_j\) is summed. "Adaptive products" such as \(R(t)=\prod_{j,k}(t-x_j-x_k)\), via \(\sum_j\operatorname{dlog}(a-x_j)\), therefore need a receiver-dependent *value* and are unavailable in one head.

### 4.2 The B5.1 window mechanism does not scale down (mechanism-level)

The B5.1 window reads pair sums at base-\(G\) exponents. It needs \(S\ge G^{2\cdot\text{span}}\), where the span is the positional range of \(t+y+z\) (\(\approx 3M\) here) and \(\log G=\Theta(\log N)\) is forced by \(G\ge64ANQ\). At \(\sigma=O(\log N)\) the span is \(O(1)\).

Shrinking the span requires an *additive*, false-positive-free compression of the pair sums of one receiver. Reduction modulo \(q\) is additive. But on random inputs every modulus \(q\ll N^2\) has about \(N^2/q\) false pair sums per receiver. A modulus avoids all \(N^2\) differences only with probability \(\approx e^{-N^2/q}\). A fixed modulus therefore needs \(q=\Omega(N^2)\) for typical inputs, and a worst-case guarantee needs about \(N^2\log N\). Either way the span is \(\ge N^2\). So the implicit \(N^2\)-pair coverage costs \(\Omega(N^2)\) span-bits, or \(\Theta(M)\) without hashing.

The same accounting kills Fourier and power-sum variants. A head computes at most \(m\) sender-side "frequencies", while a single-needle detection in a universe of size \(U\) needs \(\Theta(U)\) of them, with \(U\ge N^2\) after hashing.

### 4.3 Sidon single-triple, explicit-value routing (heuristic barrier, not a theorem)

On Sidon inputs there is no additive structure to compress. Every successful \(p=O(\log N)\) design I tried (sorting into groups, CRT residue classes, almost-linear hashing, Fredman-type difference ranks) ends with rows holding explicit values and checking pairs among them. A row receiving \(k\le mHD\) explicit values checks at most \(k^2\) pairs. Covering the \(\Theta(N^2)\) live pairs of a generic Sidon instance then forces \(Nk^2\gtrsim N^2\), i.e. \(mHD\gtrsim\sqrt N\).

Fredman's trick reduces *comparisons* but not this storage. The block pair \((u,v)\) still needs the merged order of \(g^2\) differences, or \(g\) explicit values per block. Order- and range-pruning only remove non-live block pairs.

Breaking the barrier needs implicit pair coverage by aggregates, which is exactly what B5.1 does. Section 4.2 prices that at \(\Omega(\text{span}\cdot\log N)\) bits. The sibling reports [B1](../B1/REPORT.md), [B3](../B3/REPORT.md) and [B4](../B4/REPORT.md) reach the same worst-case verdict through other mechanisms.

---

## 5. Remaining gap and paths

* **Gap.** Track B needs implicit coverage of about \(N^2\) pairs per receiver at \(O(\log N)\) bits per word. Every implicit mechanism found here pays its cost in internal scale: positional span times \(\log N\). The explicit mechanisms are stuck at \(mHD\gtrsim\sqrt N\).
* **Path 1 (lower-bound side, made sharper by B5.1).** A depth-one or depth-two lower bound must charge \(\sigma\) itself, not \(\log|\text{alphabet}|\). B5.1 gives the concrete benchmark: depth one is achievable with \(mH=O(N)\) and \(\sigma=O(M\log N)\). Any proof that ignores \(\sigma\) is refuted already by B5.1, not merely by the astronomically large CRT scale.
* **Path 2 (structured inputs).** If an instance-adaptive *additive* compression to span \(N^{1/2-\delta}\) is available, the window mechanism inside four-pass jobs gives sub-\(\sqrt N\) cost at moderate \(\sigma\). Examples are Freiman-type small-doubling pieces, or a hidden modulus with light fibers (compare B1, Theorem 1B). The worst-case Sidon regime has no such compression.
* **Path 3 (tightening B5.1).**
  * Reduce \(\sigma\) from \(O(M\log N)\) to \(\widetilde O(N^2)\) with a second block that performs hashed-window detection followed by explicit verification of the \(O(N^2/q)\) false windows.
  * Reduce the width from \(O(N)\) to \(O(1)\). A random choice of \(j\) detects with probability \(\Omega(1/N)\), so a union bound gives \(O(N^2\log N)\) coordinates, which is worse. A deterministic \(O(1)\)-width decoder would need control of wrap cancellations.
  * Formalize Lemmas 1–4 in Lean. They are finite identities plus one tail bound.
