# Private rank-one terms and a shared dictionary of pair counts

This isolates one way a target can use its own information alongside many shared worker summaries. The matrices in the argument are the answers on **different pairs of inputs at a fixed target**. This rank condition has a different meaning from a rank bound on a head's weights on a single input.

## 1. Linear algebra statement

Let \(T=[g]\times[g]\). There are \(k\ge3\) inner indices. For \(t=(a,b)\), let \(M_t\) have rows \((x,i)\), columns \((y,j)\) in \([g]\times[k]\), and entries
\[
       M_t((x,i),(y,j))=c_{t,i}[x=a][y=b][i=j],
                    \qquad c_{t,i}\ne0 .
\]
Work over any field. Suppose these matrices admit decompositions
\[
                 M_t=S_t+L_t,\qquad
          \dim\operatorname{span}\{S_t:t\in T\}\le D,\qquad
                   \operatorname{rank}L_t\le1 .
\]
Every target may choose a completely different rank-one correction. Then
\[
                        D\ \ge\ g^{4/3}/32.                         \tag{1}
\]
The statement includes \(c_{t,i}\) chosen adversarially, independently on each nonzero. The proof below uses only three inner indices. One can also change the two outer coordinates by arbitrary bijections depending on the inner index. For each inner index, the pairs of outer coordinates assigned to the \(g^2\) targets need only be a permutation of \([g]^2\).

## 2. A product inequality for spaces of functions

For functions on a subset of \(T\), products are pointwise. For two subspaces their product denotes the span of all products. The following is a weighted version of the minimal-growth argument in additive combinatorics. We give the finite-dimensional proof since the algebra here has zero divisors.

Let \(A,B,W\) be spaces of functions on a finite set, \(W\ne0\). For any \(\alpha,\beta>0\), take a nonzero \(X\subseteq W\) minimizing
\[
                 \rho=\frac{\alpha\dim AX+\beta\dim BX}{\dim X}.
\]
The minimum exists since the possible triples of dimensions form a finite set. For any scalar function space \(C\),
\[
              \alpha\dim ACX+\beta\dim BCX\le\rho\dim CX.           \tag{2}
\]
Indeed, enumerate a basis \(c_1,\ldots,c_m\) of \(C\). When adding the image \(c_jX\), let \(X_j=\{x\in X:c_jx\in\sum_{i<j}c_iX\}\). The increase in dimension is exactly \(\dim X-\dim X_j\), by rank-nullity into the quotient. In the corresponding sum for \(AX\), the kernel contains \(AX_j\), by commutativity. Hence its increase is at most \(\dim AX-\dim AX_j\). The same holds for \(BX\). Apply minimality to \(X_j\) if it is nonzero, and use zero dimensions otherwise. Summing proves (2). In particular, with \(C=A\),
\[
               \dim ABX\le \rho^2 \dim X/(\alpha\beta).             \tag{3}
\]
Suppose \(\dim AW\le d_A,\ \dim BW\le d_B\), both bounds positive. Choose \(\alpha=1/d_A,\ \beta=1/d_B\), giving \(\rho\le2/\dim W\). Write \(E=\operatorname{supp}X\) for the union of the supports. Then
\[
                  \dim (AB)|_E\le
                  \frac{4d_A d_B}{(\dim W)^2}\,\dim X.             \tag{4}
\]
For this last step extend scalars to an infinite field if necessary. The dimensions of restrictions and products of the given spaces do not change under extension. A generic linear combination of a basis of \(X\) is nonzero on every element of \(E\), since finitely many proper hyperplanes do not cover the coefficient space. Multiplication by this element is injective on the restriction of \(AB\) to \(E\). Alternatively use independent formal indeterminates as coefficients. The inequality (3) continues to hold for the dimensions of these extended spaces.

**Peeling supports.** Suppose on a set \(P\) of size at most \(g^2\) we have \(\dim W\le g\) and \(\dim W|_Q\ge |Q|/g\) on every subset \(Q\subseteq P\). Suppose the bounds \(d_A,d_B\) hold on \(P\). Fix \(0<\lambda\le1\). Repeatedly apply (4) on the remainder while its size is at least \(\lambda g^2\), removing \(E\) each time. The sum of the \(\dim X\)'s is at most \(g\), since at each step \(X\) is in the kernel of restriction to the next remainder. All subspaces are taken in the current restrictions. The dimensions of the two products cannot increase under restriction, and the current \(W\) has dimension at least \(\lambda g\). For the covered set \(P'\) we obtain
\[
          |P\setminus P'|<\lambda g^2,\qquad
          \dim (AB)|_{P'}\le 4d_A d_B/(\lambda^2 g).                \tag{5}
\]
Here the sum of ranks on disjoint pieces is an upper bound for the rank on the union. If a product bound is zero, use any positive bound in its place and pass to zero, or argue directly using the support condition.

## 3. Applying the inequality

Assume \(D<g^{4/3}/32\). Write \(L_t=u_t v_t^\top\), allowing zero vectors. For each inner index \(i=1,2,3\) define the subspaces of functions on \(T\)
\[
 U_i=\operatorname{span}\{t\mapsto u_t(x,i):x\in[g]\},\qquad
 V_i=\operatorname{span}\{t\mapsto v_t(y,i):y\in[g]\}.
\]
They each have dimension at most \(g\). All functions obtained by reading any one entry of \(S_t\) as \(t\) varies are in a common space of dimension at most \(D\), by expressing \(S_t\) in a basis. Thus
\[
                   \dim U_i V_j\le D\quad(i\ne j).
\]
For \(i=j\), the evaluation matrix with rows \(t\) and columns \((x,y)\) is an invertible diagonal matrix minus one of rank at most \(D\). Its rank is at least \(g^2-D\). Choose independent rows for each of the three diagonal evaluation matrices and intersect these choices. On the resulting set \(P\), of size at least \(g^2-3D\), the diagonal products \(U_i V_i\) each span **all functions**, also after any further restriction. Consequently
\[
                  \dim U_i|_Q,\ \dim V_i|_Q\ \ge |Q|/g
                     \qquad(Q\subseteq P).
\]
The case \(D=0\) is impossible because \(M_t\) has rank at least three.

Apply (5) with \(A=U_1,B=U_3,W=V_2,\lambda=1/4\). This gives a subset \(P'\) missing fewer than \(g^2/4\) points of \(P\) and
\(\dim (U_1U_3)|_{P'}\le64D^2/g\).
On \(P'\) apply (5) with \(A=U_1,B=V_1,W=U_3,\lambda=1/4\). This time the two product bounds are \(64D^2/g,D\). Hence on the resulting set \(P''\)
\[
        g^2/4< |P''|=\dim (U_1V_1)|_{P''}
                       \le 4096 D^3/g^2.
\]
This contradicts \(D<g^{4/3}/32\), proving (1).

## 4. Application to a restricted two-layer calculation

Take \(k=3\), \(g=\lfloor (N-1)/6\rfloor\), \(H=3g^2\). Use indices starting at zero. The data labels are
\[
          A_{x,i}=2H+3x+i,\qquad
          B_{y,j}=8H+3gy+2-j,\qquad
          t_{ab}=-10H-3a-3gb-2 .
\]
Use these integers modulo \(N^4\). Insert any subset of each data list, append the single target, and pad with \(30H\). The offsets of each \(A,B\) lie in \([0,H)\), and the largest pair offset \(3(g-1)+3g(g-1)+4=3g^2+1\) is harmless. Two \(A\)'s, two \(B\)'s, extra copies of the target or the pad cannot give a zero sum with this target, for sufficiently large \(N\). The remaining equation
\(3(x-a)+3g(y-b)+i-j=0\)
forces \(i=j,x=a,y=b\). Thus for Boolean indicator vectors \(X,Y\) of the subsets the desired answer is
\[
                     \bigvee_{i=0}^2 X_{a,i}Y_{b,i}.
\]
This is valid under both index conventions. The pad absorbs absent symbols, so the number of rows does not depend on the subsets.

Here is one model where the linear statement applies. A signed real statistic is required to be zero on NO and nonzero on YES. Write it as
\[
 F_t(X,Y)=f_t(X)+g_t(Y)
   +\sum_{\ell=1}^D h_{t,\ell}F_\ell(X,Y)
   +p_t(X)q_t(Y).
\]
There is no bound on the shared functions \(F_\ell\), their signs, their dependence on the two halves, or how they were obtained. The last product can use arbitrary fresh query-specific functions. A positive input-dependent denominator on the entire statistic is harmless for a zero test. Take mixed differences on \(X=e_{x,i},0\) and \(Y=e_{y,j},0\). The matrix on the left is exactly \(M_t\), since the other three evaluations vanish. The shared part has span at most \(D\). The mixed difference of the private product has rank at most one. Thus (1) gives \(D=\Omega(N^{4/3})\).

For example if \(N\) workers compute at most \(b\) shared scalar statistics each and the target combines these linearly with arbitrary address-dependent coefficients plus one private separated product, then \(b=\Omega(N^{1/3})\). If a worker provides up to \(b^2\) shared pair products, this gives \(b=\Omega(N^{1/6})\). Unrestricted first-layer nonlinear functions are allowed *as the fixed statistics*. Their dependence on the address must be limited as displayed. The statistic cannot simply have an arbitrary threshold on the final sum. Even the private correction cannot be replaced by three products, since the sum of the three displayed bit products solves this family. More generally fresh rank \(r\) requires taking \(k>r\). No transfer to arbitrary two-layer softmax follows from (1).

## 5. The two-inner-index boundary

With just two inner indices one can have \(D\le2g\). For \(t=(a,b)\), take \(u_t=(e_a,e_b)\), \(v_t=(e_b,e_a)\), grouped by inner index. The two diagonal blocks of \(u_tv_t^\top\) are the desired \(E_{ab},E_{ba}\). Use the permitted outer permutation at the second inner index. The two off-diagonal blocks are \(E_{aa},E_{bb}\), which span at most \(2g\) dimensions. This shows why three different inner indices occur in the proof. It concerns the permuted version of the linear statement. For identical outer ordering at both indices an additional argument would be needed to draw that conclusion.
