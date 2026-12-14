# Removing low-rank weights from disjointness

Let \(R_n(x,y)=1[x\cap y=\varnothing]\) for subsets of \([n]\), over any field \(\mathbb F\). A sparse factorization of \(M\) with degrees \(a,b\) expresses \(M(x,y)=\sum_i U_i(x)V_i(y)\) with at most \(a\) nonzero terms in \(U(x)\) and at most \(b\) in \(V(y)\). The number of labels and magnitudes of the coefficients are unrestricted. The Lean definition is [Factors](Incidence.lean).

Suppose \(M\) vanishes on intersecting pairs. On disjoint pairs it agrees with a rank-at-most-\(r\) matrix \(W\) that is nonzero on every such pair. Its values off this support can be chosen freely. The following theorem removes the weight even if the denominators take exponentially many distinct values.

**Finite reduction.** For \(0\le d\le m\le n\), if
\[
 r\sum_{i=0}^{m-d-1}\binom ni < \binom nm ,
 \tag{1}
\]
then a sparse factorization of \(M\) of degrees \(a,b\) gives one of \(R_m\) of degrees
\[
 \left(ra\sum_{i=0}^d\binom mi,\ b\right).                                      \tag{2}
\]
The roles of \(a,b\) can be exchanged. This step uses no geometric premise. It is [Face.remove](Face.lean).

**Consequence with spectral prices.** Assume existence of a convex Euclidean spectral plane over the algebraic closure of the field. Then
\[
 \boxed{ 2^{\lfloor n/384\rfloor}\le 2rab. }                                  \tag{3}
\]
See [exponential_penalty](Explicit.lean) for the finite constant and [Bound.lean](Bound.lean) for the sharper parameterized bound. The exact upstream interface is [PlaneExists](Planar.lean). For the replay status of the existence proof see [the build notes](README.md).

## 1. A simultaneous cancellation on one slice

Complement Alice's string, writing it as \(X\), so that a disjoint pair now means \(y\subseteq X\). Write \(W(X,y)=v_y(u_X)\) for vectors \(u_X\in\mathbb F^r\) and linear functionals \(v_y\). Retain the rows \(|X|=m\). By (1), there are coefficients \(c_X\), not all zero, satisfying
\[
           \sum_{X\supseteq T}c_Xu_X=0 \quad (|T|<m-d).
\]
These are fewer scalar equations than unknowns. Choose an \(m\)-set \(S\) with \(c_S\ne0\). Keep all columns \(y\subseteq S\). For each one put
\[
 H_y(A)=\sum_{X\supseteq A}c_Xv_y(u_X).
\]
Then \(H_y(S)=c_S v_y(u_S)\ne0\), since the sole \(m\)-set containing \(S\) is \(S\) itself. Choose an inclusion-minimal \(A=A_y\) between \(y\) and \(S\) with \(H_y(A)\ne0\). Then \(|A|\ge m-d\), so all the choices are indexed by complements of size at most \(d\) in \(S\).

## 2. Recover every entry

Fix a choice of \(A\) and a new row \(z\subseteq S\). Combine original rows with \(X\cap A=z\cap A\), with coefficients \(c_X\). For each column assigned to this \(A\), the result is
\[
 \sum_{X:X\cap A=z\cap A} c_X M(X,y)
   =(-1)^{|A\setminus z|}H_y(A)\,1[y\subseteq z].
 \tag{4}
\]
When \(y\not\subseteq z\), every term is zero because \(y\subseteq A\). Otherwise inclusion-exclusion on \(A\setminus z\) gives
\[
 \sum_{T\subseteq A\setminus z}(-1)^{|T|} H_y((A\cap z)\cup T).
\]
All proper subsets of \(A\) in this sum contain \(y\), so their terms vanish by minimality. The last term gives (4). The signs also work in characteristic two. See [exact_slice](FaceSum.lean).

## 3. Charge only a basis per group

For fixed \(z,A\), express the vector \(\sum_{X:X\cap A=z\cap A} c_Xu_X\) using at most \(r\) of the original vectors **in that same group**. This preserves (4) simultaneously for the assigned columns. In particular the support test stays constant inside the group. Each new row uses at most \(ra\) old labels per choice of \(A\). Divide by the row sign and by the nonzero column scalar \(H_y(A)\). Take disjoint copies of the factorization labels for all the choices of \(A\). Each column uses only its chosen copy and therefore pays at most \(b\). This proves (2). The two operations are [group and byColumn](FaceMix.lean).

This argument compresses after selecting the column's surviving set. The [earlier proof by multilinear differences](face_polynomial.md) had an extra factor \(2^i\) in term \(i\) of (2).

## 4. An absolute constant

Write \(D=\lfloor n/384\rfloor\), \(m=128D\) and \(d=D\). We may assume \(r\le 2^D\), since \(ab\ge1\). The binomial coefficients \(\binom ni\) at least double up to \(i=m\) since \(3m\le n\). This gives (1). For the row overhead \(Q=\sum_{i\le D}\binom{128D}i\), the binomial theorem gives
\[
 128^{127D}Q\le129^{128D}\le 2^{898D},
 \qquad Q\le 2^{9D}.
\]
Both statements are checked in [Tails.lean](Tails.lean). The spectral bound on unweighted \(R_m\) gives
\[
 (3^{64D})^{\sqrt5-2} \le 4(Qrab)^2.
\]
Since \(5(\sqrt5-2)\ge1\), this implies \(3^{64D}\le(2Qrab)^{10}\). If \(2rab<2^D\), the right side is strictly below \(2^{100D}\le3^{64D}\). This proves (3). The small constant is chosen for a short integer certificate.

## 5. What this says about attention

Take \(N=2n+1+l\ge3\), \(M=N^4\) and either index policy. A single tested target suffices. The first layer may use arbitrary embeddings and arbitrary positive pair weights, with exact means and monotone rounding on each returned head coordinate. Let \(h\) count its scalar reads per row, let \(U\) contain all their possible rounded values and put
\[
 B=2N\big(2(n+1)|U|\big)^h .
\]
For the final target, allow arbitrary numerator and denominator terms depending jointly on the receiver record and one sender record, with any deterministic rowwise processing. Suppose the **exact quotient** \(P/Z\) equals the rejection bit. It suffices that \(Z\) admit a rank-\(r\) completion on the disjoint pairs of [one embedded cube](Tags.lean). The first-layer record argument gives degrees \(a=b=B^2\) for \(P\). Hence
\[
 \boxed{2^{\lfloor n/384\rfloor}\le 2r B^4.}
\]
See [Normalized.lean](Normalized.lean) and [quartic_explicit](Explicit.lean). Taking \(l\in\{0,1\}\) and \(|U|\le2^p\) gives \(h(p+\log N)+\log(2r)=\Omega(N)\). In particular the bound remains nearly linear at logarithmic precision and \(\log r=o(N)\).

A final threshold, a floor followed by an arbitrary decision, or a general nonlinear decoder can avoid the exact quotient hypothesis. Also, a sum of local denominator terms can have high rank. Neither hypothesis follows solely from small width. This is a restricted two-layer lower bound.
