# Large key grids at arbitrary depth

This extension of [the depth-uniform argument](uniform_grid.md) avoids a restriction on the number of possible scalar key levels when score spread is moderate. The price is a weaker exponent. It works by reconstructing an entire signed coefficient vector in the difficult case. It does not require an upper bound on the order of vanishing of every sparse integer polynomial.

## The bound

Use exactly the hypotheses of [uniform_grid.md](uniform_grid.md), including the common arithmetic bounds, and suppose the spread of the products \(qj_i\) in read \(\lambda\) is at most \(B_\lambda\) at every actual receiver. Then
\[
 C+(\log(2N))^{O_a(1)}
     \sum_{\lambda}
         \min\{\sqrt{U_\lambda},N^{2/3}+B_\lambda\}
                    \ \ge\ \Omega(N).                              \tag{1}
\]
The hidden constants do not depend on depth. Thus **any polynomial key grid** is allowed for an exponent \(1/3\) on the total number of reads, up to logarithms, when spread is at most \(N^{2/3}\). As before, an ordinary externally rounded unrestricted final layer costs \(C=O(1+H_Dm_Dp\log^2(2N))\), or include that layer in the sum when eligible. With exponentially selective scores one can also use the unbounded-spread estimate in [uniform_grid.md](uniform_grid.md). At a given nonzero dyadic scale \(Q\) in grid units there is a more precise alternative, given in Section 3.

## 1. Many zero moments leave little freedom

Let \(\ell=\ln(2N)\), \(M_0=\lceil N^{2/3}\rceil\). On a known list of \(s\le2N\) distinct nonnegative integer indices \(j\le N^a\), take rational coefficients \(c_j\) with a common polynomial-size denominator and polynomial total absolute mass. The constants in the polynomial bounds are fixed. Suppose that
\[
                     \sum_j c_j j^i=0\quad(0\le i<M_0).             \tag{2}
\]
Here \(j^0=1\). The following **fixed linear space** contains every such vector, even though we assume only the coefficients themselves have bounded arithmetic complexity.

Clear the denominator and put \(P(X)=\sum_j c'_j X^j\) with integer coefficients. Equation (2) says \((X-1)^{M_0}\mid P\), since falling factorials are polynomials of the indicated degrees. For every prime \(p\le M_0/\ell^2\), \(p^{M_0}>\|P\|_1^{p-1}\) for large \(N\). The cyclotomic argument of [uniform_grid.md, Section 1](uniform_grid.md) gives \(P(\zeta_p)=0\), also true for the zero vector. The polynomial of residue sums
\(\sum_{b=0}^{p-1} X^b\sum_{j\equiv b\bmod p}c'_j\)
is therefore a constant multiple of \(\Phi_p\). Its value at one vanishes. Thus all sums are zero, or, equivalently,
\[
                   \sum_{j\equiv b\bmod p}c_j=0
                 \quad(0\le b<p,\ p\le M_0/\ell^2).                \tag{3}
\]
The index \(p\) in (3) ranges over primes only.

Form the zero-one incidence matrix \(A\), with these prime-residue pairs as rows and the known indices as columns. The matrix \(A^\top A\) has diagonal \(t\), the number of primes used. Every off-diagonal entry is at most \(a\log_2 N\), since each contributing prime divides a fixed nonzero difference. Consequently
\[
  (\dim\ker A)t^2
          \le \|A^\top A-tI\|_F^2
          \le s(s-1)(a\log_2 N)^2 .
\]
The first inequality holds by evaluating on an orthonormal basis of the kernel and completing that basis. The elementary prime count gives \(t=\Omega(M_0/\ell^3)\). Hence
\[
                       \dim\ker A=O_a(N^{2/3}\ell^8).              \tag{4}
\]
In particular a publicly chosen set of this many coefficient coordinates determines every possible vector under (2), by selecting independent rows of a basis matrix for the kernel. This uses exact linear equations and does not bound the height of the reconstruction coefficients.

## 2. Maintaining public candidates at every depth

Use the distinct disjointness encoding of [uniform_grid.md, Section 6](uniform_grid.md). Each row has at most two possible starting labels. Keep a public state for each of these alternatives, including the actual one. The parties need not know which alternative the other selected. This is possible since the comparison procedure in that proof returns signs for every permitted rational query and cut. Each candidate's local map can be run by both parties on the public answers. Give locally invalid alternatives arbitrary default states, and discard candidate keys outside the declared alphabet in a read. No actual candidate can be discarded on the correct protocol path. Even if the spread promise is only on actual receivers, the publicly announced occupied key extrema determine whether a hypothetical query respects it. Only update the candidate receivers whose queries satisfy the promise, using the same public default state on both sides for the rest. The active state at every row remains correct by induction.

Thus, when a read begins, its possible indices are known to both parties and number at most \(2N\). Taking a union of possible keys uses **alternatives for a single row**, not all possible input strings. Use the occupied extremum as the origin as before, dropping public candidates outside the occupied key range, and reverse for the other sign. Duplicate indices are combined. The parties can compute their own coefficients exactly on this same list. All the arguments below are for actual subtotal vectors, regardless of what the inactive alternatives would have contributed.

## 3. Simulating every cut

Normalize, locate the extrema, and announce \(y_0=T(1)/Z(1)\) as in [uniform_grid.md](uniform_grid.md). For a dyadic interval with an actual or eligible query the span \(Q(j_{\max}-j_{\min})\) is at most \(B_\lambda\). At all cuts different from \(y_0\), the modular test and interpolation of [grid_depth.md, Sections 1–2](grid_depth.md) give at most \((1+B_\lambda)\ell^{O_a(1)}\) flagged rational pairs at tolerance \(\exp(-(1+B_\lambda)\ell^{c_a})\).

At \(y_0\), put \(c_j=B_j-y_0 A_j\), where \(A_j,B_j\) are the two level coefficients of [uniform_grid.md, Section 2](uniform_grid.md). These are rational numbers with common polynomial denominator, polynomial total absolute mass and known possible support. Test (2) by one equality fingerprint of the entire vector of moments, comparing the two parties' vectors up to sign. They can clear their announced common denominators, use public fixed-length integer fields with a unique zero, and take \(O_a(\ell)\) independent uniform binary inner products as in [uniform_grid.md, Section 5](uniform_grid.md). This costs \(O_a(\ell)\) bits with inverse-polynomial error. An alternative is \(M_0\) ranked comparisons including ties. Each statistic splits between the parties since \(y_0\) is public. Although an integer moment may have many bits, comparison of its two partial sums still costs only polylogarithmically many bits by ranking their ranges.

If (2) holds, form the public matrix of (3), and exchange the two parties' partial coefficients on the determining coordinates from (4). Each costs \(O_a(\ell)\) bits, including numerator and denominator. Now both know the actual vector \(c\) exactly. They evaluate all \(y_0\) comparisons locally, even if the polynomial vanishes identically. If (2) fails, the first nonzero Taylor coefficient at 1 has order below \(M_0\). Its magnitude is inverse polynomial or larger by the common denominator, since the coefficient is \(\sum_j c_j\binom{j}{m}\). The absolute Taylor coefficient of the composition at zero is that magnitude times \(Q^m\), so this argument does not require any factorial lower bound. The small-scale interpolation argument of [uniform_grid.md, Section 3](uniform_grid.md) works with exponent span \(B_\lambda\) and jet order at most \(M_0\). It gives at most \((M_0+1+B_\lambda)\ell^{O_a(1)}\) flagged rational nodes at tolerance \(\exp(-(M_0+1+B_\lambda)\ell^{c'_a})\). The only dependence on the exponent span there is the bound on the disk of radius eight, and the only dependence on the jet order is \(O_a(M_0\ell)\) in the logarithm of the lower bound and factorial cost.

Taylor statistics, point location and repairs now cost \((M_0+1+B_\lambda)\ell^{O_a(1)}\) bits. Alternatively take the protocol of [uniform_grid.md](uniform_grid.md), giving (1). In fact on each dyadic interval one can take the cheaper of
\[
              1+Q(j_{\max}-j_{\min})+M_0,\qquad 1+1/Q
\]
up to logarithms. For the second quantity use [uniform_grid.md, Section 4](uniform_grid.md) with \(K=\lceil1/Q\rceil\) in the real witness argument, taking \(K\ge1\). No common scalar-anchor restriction is needed at larger query scales. There are only \(O_a(\ell)\) intervals.

The entire comparison list is public at each step, so the induction in Section 2 continues. Capping and the error union use exactly the polynomial budgets of [uniform_grid.md](uniform_grid.md). No additional union over public histories is needed. This proves (1).
