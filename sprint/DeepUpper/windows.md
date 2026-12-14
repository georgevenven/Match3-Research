# One rank-one head for Boolean Match3 if the product grid is fine enough

**Result.** For \(N\ge3,M\ge2\), one position-free layer with **one head**, a rank-one nonpositive logit matrix and width **four** for \(N\ge11\) (eight otherwise) computes every row of reuse Match3, including repeated symbols. It uses the exact three floors in [FullHead](../../work/FullHead.lean) and the local interfaces in [PosFree](../../work/PosFree.lean). All stored scalars are dyadics in \([-1,1]\). A common alphabet of size \(O(M^2+N^2)\) suffices in the sense of [TraceWords](../../work/TraceWords.lean). The grid needs \(O(M\log N)\) fractional bits. In particular, the alphabet has logarithmic **index** length for \(M=N^4\), while this implementation costs \(\Theta(N^4\log N)\) with genuine bit precision.

This specializes the universal construction in [precision.md](precision.md) to a much smaller grid by combining the coefficients behind the [two-head construction](../AB/B5/REPORT.md) before taking any product floors. Constant many scales replace an average over residues. There is no implicit local access to the receiver's input. All decisions use only the head outputs. The model is nonuniform in \(N,M\). The allowed input labels are \(0,\ldots,M-1\).

## 1. A centered counting identity

Let \(c_y\) be the histogram, \(U\) its support, and \(t\in U\) the receiver. Subscripts of \(c\) are reduced modulo \(M\). Put
\[
 d_y=c_{-t-y}+N[2t+y\equiv0],\quad D=\sum_y c_y d_y,\quad
 b_y=2D-2Nd_y.
\]
If there is no witness then \(b_y=0\) for all present \(y\). If there is a witness and \(|U|\ge2\) then \(d_y\) varies. Indeed, if \(s=-2t\) is present then \(d_s=N+c_t>N\), whereas every other \(d_y\le N\). Otherwise \(d_t=0\) and some \(d_y>0\). Since these are integers, in the varying case
\[
  \sum_y c_y b_y=0,\qquad N\le A:=\max_{y\in U}|b_y|\le4N^2.             \tag{1}
\]
For a singleton support the answer is \([3t\equiv0]\). A sufficient additional test, valid for all supports, is that all present \(y\) satisfy \(3y\equiv0\). It is safe because \(t\) is present.

## 2. The actual layer

Take \(G=2^{16}N^6\). Choose the least \(L\) with \(T=2^{96L}\ge G^{60M}\) and put \(S=T^2\), \(R=2^L\). For a scalar \(z\) write \([z]_T=\lfloor Tz\rfloor/T\). Define
\[
 q_t=G^{t-14M}+G^{2t-23M},\qquad
 k_y=G^{2y-14M}+G^{y-24M},\qquad u_y=q_t k_y .
\]
Embed \(y\) as \(([q_y]_T,[k_y]_T,[3y\equiv0],1)\), padded as needed. Use one query and key coordinate, giving score \(-[q_t]_T[k_y]_T\). In particular this score is itself an exact grid value at scale \(S\).

Define the **single multiplier**
\[
 J=\sum_{w=0}^2\left(\tfrac12G^{(28-w)M}+G^{(47-w)M}+G^{(56-2w)M}\right).
\]
For \(N\ge11\) use \(\mathcal C=\{8,72\}/64\). For \(3\le N\le10\) use \(\{10,18,34,65\}/64\). For each \(c\in\mathcal C,\ \sigma\in\{-1,1\}\) use one output coordinate. Set
\[
 C=2N\sigma cJ,\qquad B_y=C+1+4N^2 e[3y\equiv 0],
\]
where \(e=1\) only in the first coordinate and zero elsewhere. The value projection uses the constant and indicator features and returns \(B_y/S\). The integer \(G\) is divisible by \(128N^2\), so all constants have the indicated integrality. Both the coefficients and values have magnitude at most one after conversion from ticks.

For absolute clarity the primitive returns the following integer tick \(Y\), divided by \(S\):
\[
 E_y=\lfloor S e^{-[q_t]_T[k_y]_T}\rfloor,\quad
 A_y=\left\lfloor\frac{S E_y}{\sum_z c_z E_z}\right\rfloor,\quad
 Y=\sum_y c_y\lfloor A_y B_y/S\rfloor .
\]
These are mathematical floors also for negative products. The local map subtracts the known \(C\) in each coordinate. In the first, it rounds \((Y-C)/(4N)\) to the nearest integer \(g\) and subtracts \(4Ng\) from the difference. Output one if \(g=N\) or any residual difference is nonzero.

## 3. Why the multiplier works

First use \(\pi_y=e^{-u_y}/\sum_z c_z e^{-u_z}\). With \(F_i=\sum_zc_z u_z^i\), the degree-two part of \(2N^3\pi_y\) is
\[
 P_y=2N^2-2N^2u_y+2NF_1+
      N^2u_y^2-2N u_y F_1+2F_1^2-N F_2.
\]
As a polynomial in \(G^{-1}\) it has integral coefficients of total absolute sum at most \(114N^2\), by the four monomials in \(u_y\). Also \(\sum_yc_yP_y=2N^3\) coefficient by coefficient. For \(U_0=\max_y u_y\le4G^{-25M}\), the error is at most \(100N^2 U_0^3\). For example, on the circle \(|z|=1/(4U_0)\), the mean of \(e^{-zu_y}\) stays within \(e^{1/4}-1\) of one. Applying the geometric tail estimate to the Taylor series in \(z\) there gives the same estimate with \(300N^2 U_0^3\), which already suffices. For the constant 100 one may use the circle \(|z|=1/(2U_0)\) and \(2e^{1/2}/(2-e^{1/2})<10\).

The four depths of \(u_y\) are \(28M-t-2y,\ 37M-2t-2y,\ 38M-t-y,\ 47M-2t-y\). No unwanted linear monomial reaches the probed depths. Only the square of the first family can contribute at the three quadratic depths, since every other pair of depths sums to more than \(58M\). For each \(w\), write
\(f_y=[t+2y=wM]\), \(g_y=[2t+y=wM]\), \(d'_y=c_{wM-t-y}\) using zero **outside** the alphabet in this display only. Let \(F,G',P\) denote the respective sums weighted by \(c_y\). The coefficients of \(P_y\) at the three depths selected by \(J\) are
\[
\begin{array}{c|l}
(28-w)M & -2N^2 f_y+2NF\\
(47-w)M & -2N^2 g_y+2NG'\\
(56-2w)M& N^2 f_y-2N d'_y+2P-NF .
\end{array}
\]
Half the first plus the second plus the third cancels the fixed-point terms. Summing over wraps gives exactly \(b_y\) from (1).

Consequently the input to the product floor in each coordinate satisfies
\[
 A_y B_y/S=I_y+4Ne[3y\equiv0]+\frac1N+
        \sigma c\,b_y/N^2+\eta_y,\qquad
 I_y\in\mathbb Z,\quad \sum_yc_y I_y=C,\quad |\eta_y|<\frac{1}{200N}.      \tag{2}
\]
Here \(I_y\) comes from the strictly positive powers of \(G\) in \(\sigma cJP_y/N^2\). They are integers by divisibility, and summing uses the polynomial identity above. For bounds, all negative powers together cost at most \(1200/G\). The omitted tail costs at most \(3000 G^{56M}U_0^3\). The extra ticks \(1+4N^2 e[3y\equiv0]\) contribute an error at most \((1+4N^2)4U_0/N\) since \(\pi_y\) is within \(4U_0/N\) of \(1/N\). Replacing the exact probabilities by \(A_y/S\) costs at most \(20|B_y|/T\) by the quotient rule, as the two feature errors are at most \(1/T\), each unnormalized weight is above \(1/2\), and flooring before and after normalization costs at most \(1/S\) at each step. Here \(|B_y|\le 22N G^{56M}\). The displayed error terms sum to less than \(1/(200N)\) for the chosen \(G,T\).

## 4. Crossing at least one floor

After subtracting the integers in (2), all pre-floor residuals sum over occurrences to \(1+\sum c_y\eta_y\). Thus the total after floors is in \([-N,1]\), so the nearest-integer step recovers \(g=\sum_y c_y[3y\equiv0]\) uniquely. If all \(b_y=0\), each residual is strictly between zero and one, giving no false trigger.

For a nonconstant \(d\), choose the smallest \(c\) with \(cA/N^2\ge1.01/N\). Such a choice exists by (1). If it is the first scale, \(cA/N^2\le 5/8\). Otherwise it is less than \(1.01\cdot9/N\) for \(N\ge11\), or at most \(1.01\cdot(65/34)/N\) for \(3\le N\le10\). In all cases
\(1.005/N+cA/N^2<1\).
Choose the sign making an extremizer negative. At least one residual is negative and none reaches one. Their floors sum to a strictly negative integer. This proves both directions including exact ties in any other probe.

## 5. Resources, falsification and replication

Only a constant number of values and parameters occurs per coordinate. There are \(O(M)\) features, at most \(M^2\) scores, and \(O(N^2)\) possible outputs because of (2) and the count \(g\). The head outputs have magnitude at most one by the bounds on the constants and the residuals. All Q/K/V projections are exact. The local map may emit just the bit and zeros. Hence the asserted alphabet and width bounds follow.

If the final floor is applied only to the normalized **mean**, a constant value is unchanged. For \((1,2,78)\) and \((1,2,77)\) modulo \(81\), every indicator in the value projection is zero. The normalized-mean version returns identical coordinates, even though the bit at 1 differs. Thus this particular mechanism depends on the per-sender product floors.

[windows.py](windows.py) uses integer alternating-series enclosures for the exponentials, exact signed floors, an independent symbolic check of the coefficients, and a decoder with access only to \(Y\). [windows.txt](windows.txt) records exhaustive small instances and selected larger cases. This is a mathematical construction with finite tests, not a Lean proof. It does not address the strict-index variant or obtain a sub-square-root cost at true logarithmic precision.
