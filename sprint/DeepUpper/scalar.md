# A single rank-one head can encode every equivariant Boolean map if the scale is free

Let \(N\ge3,M\ge2\). For [the fixed primitive](../../work/FullHead.lean) there is a **one-head, width-three, one-layer** network for every permutation-equivariant Boolean sequence function on \(N\) symbols from \([M]\). The logit matrix has rank at most one, all stored entries are in \([-1,1]\cap S^{-1}\mathbb Z\), and the number of stored symbols needed across all inputs is \(O(M^2+N^2)\). Here \(S=2^{192L}\) can be chosen freely. An arbitrary finite stack of identical-width copying layers can follow. The [alphabet interface](../../work/TraceWords.lean) alone therefore admits constant-width solutions even with scalar scores in every layer. There is no logarithmic bit-precision guarantee.

The proof uses the modular remainder argument of [precision.md](precision.md), the packed coordinate from the [independent rank-one checks](../AB/A7/audit_a7.py), and a different choice of exponents. No primality or irreducibility test on binomials is required to prove existence.

## 1. Private prime divisors with a single score product

Let \(\lambda=(t,c)\) range over the \(H\) marked histograms, so \(c_t>0,\ \sum c_y=N\). The desired bit is \(f(\lambda)\). Put \(g(y)=f(y,Ne_y)\), \(b(c)=[\forall y\in\operatorname{supp} c,\ g(y)=1]\). Only \(\lambda\) for which \(f(\lambda)\ne b(c)\) are active. These all have support at least two.

Take \(u_t=M+t\). A useful feature is that the ratio of two distinct exponents is never an odd integer. We will select positive integers \(A_y\) and one prime \(p_\lambda>256N\) per active pair such that
\[
 D_\lambda=\sum_y c_y A_y^{u_t},\quad
 p_\lambda\mid D_\lambda,\qquad p_\lambda\nmid A_y\ \text{for all }y,\qquad
 p_\lambda\nmid D_\mu\ \text{for all }\mu\ne\lambda.                  \tag{1}
\]
Here \(D_\mu\) always uses its own marked receiver's exponent.

Work separately for each active \(\lambda\). Fix \(a\) in its support. Substitute \(A_a=X,\ A_y=(2N^2+1)^y\) for the others, giving integer polynomials \(f_\mu(X)\). The binomial \(f_\lambda\) has a nonzero complex root \(\xi\) of argument \(\pi/u_t\). No other \(f_\mu\) vanishes there. For a different exponent, the power of \(\xi\) cannot be negative real, and a single monomial or a nonzero constant cannot vanish either. For the same exponent, common vanishing implies
\[
 \sum_{y\ne a}(c_a c'_y-c'_a c_y)(2N^2+1)^{yu_t}=0.
\]
All coefficients have absolute value at most \(N^2\), so reduction modulo the base after removing the least nonzero power proves each is zero. Equal totals imply \(c=c'\).

Take a primitive irreducible integer factor \(Q(X)\) having root \(\xi\). By Gauss's lemma it divides \(f_\lambda\) in \(\mathbb Z[X]\). Its constant term is nonzero. Neither the other \(f_\mu\) nor \(X\) has a common root with \(Q\), so the corresponding resultants are nonzero integers. Include their prime divisors, those of \(2N^2+1\) and \(Q(0)\), and all primes at most \(256N\) in a forbidden set. To avoid an uncontrolled recursive size bound, take the \(H\) polynomials \(Q(iX)\), \(1\le i\le H\), and add all their pairwise resultants to the forbidden list. They are nonzero because all the roots of \(Q\) have the same absolute value, and dilation changes that radius.

Take \(X_0\) divisible by \(Q(0)\) times the product of the forbidden primes. Choose a sufficiently large positive multiple so all the integers \(Q(iX_0)/Q(0)\) have absolute value greater than one. Each is 1 modulo every forbidden prime. Any choice of a prime factor for each gives \(H\) distinct allowed primes, since a shared prime would divide a pairwise resultant. At least one was not used for any earlier active pair. For that prime use \(A_a=iX_0\) and the other specified powers as residues. Resultants and divisibility prove (1) modulo this prime. Combine the choices independently for every \(y\) by CRT. Inactive marked histograms are included among the other polynomials throughout.

## 2. Narrow band and the packed value

Let \(P=\prod_{\lambda\text{ active}}p_\lambda\) (empty product 1). Choose a power of two \(U\in[2M,4M)\), and \(d=10^5 U N^3P\). The interval
\[
 d\,\big[\exp(-1/(1000UN^3)),\,\exp(-1/(2000UN^3))\big]
\]
has length more than \(P\), by the mean value theorem. Lift each \(A_y\) into this interval preserving its residues. Use \(q_t=u_t/U\) and \(k_y=U\log(A_y/d)\). These entries and products are bounded by one, the scores are negative, and
\[
 e^{q_t k_y}=(A_y/d)^{u_t},\qquad
 \pi_{\lambda y}=A_y^{u_t}/D_\lambda,\qquad
 |\pi_{\lambda y}-1/N|<1/(500N^4).
\]
The last inequality follows from the ratio of the largest and smallest weights and \(e^z-1<2z\) at \(z=1/(1000N^3)\).

Section 2 of [precision.md](precision.md) applies with \(A_y^{u_t}\) replacing \(A_y B_y^t\) in the numerators. Only (1), near-uniformity and integrality are used. It gives one positive integer \(V\), independent of \(L\), for which \(V\pi_{\lambda y}\) is at distance at least \(\epsilon=1/(128N)\) from every integer on every present pair and
\[
 d_\lambda=\sum_y c_y\{V\pi_{\lambda y}\}\in[1,N-1]\cap\mathbb Z,
 \qquad d_\lambda=1\iff f(\lambda)=b(c).
\]
Put \(T=2^{96L}\), \(S=T^2\). Choose \(L\) sufficiently large so \(U\mid T\), \(V+N^2\le S\), and \((V+N^2)(40/(NT)+1/S)<\epsilon/2\). Embed
\[
                   (q_y,\ \lfloor T k_y\rfloor/T,\ (V+N(N-1)g(y))/S).
\]
The query, key and value projections select these three entries into their respective first outputs, leaving other rows of each matrix zero. The first two floors give a probability \(\widehat\pi_{\lambda y}\) within \(40/(NT)+1/S\) of \(\pi_{\lambda y}\) by the same quotient estimate as in [precision.md](precision.md). The extra term \(N(N-1)g(y)\pi_{\lambda y}\) is within \(1/(500N^2)<\epsilon/2\) of \((N-1)g(y)\). Hence the product floor returns exactly \(\lfloor V\pi_{\lambda y}\rfloor+(N-1)g(y)\) ticks. The unique nonzero output slot has tick
\[
                  Y=V-d_\lambda+(N-1)\sum_y c_y g(y).
\]
For successive integers \(m=\sum c_y g(y)\), the intervals of possible \(Y\) are consecutive and disjoint. The local map first determines \(m\), then \(d_\lambda\), and returns \([m=N]\) XOR \([d_\lambda\ne1]\). This handles singleton histograms without any retained symbol. A bound of \(M^2\) on scores, \(O(M)\) on embedded and projected entries and \(O(N^2)\) on \(Y\) proves the alphabet claim. The output lies in \([0,1]\) since all summands are nonnegative and the sum of the floored probabilities is at most one. For any further layers perform this construction once on the two symbols with desired map equal to the receiver bit, using the same sufficiently large \(L\). The local maps prepare the next three-coordinate embedding.

## 3. Size of the precision parameter

Here is a coarse upper bound, useful for distinguishing a grid size from its bit length. The polynomial coefficients in Section 1 have bit size polynomial in \(M,N\). The leading coefficient of \(Q\) divides the leading coefficient of \(f_\lambda\), and all its roots have the binomial root radius, whose logarithm in absolute value is polynomial in \(M,N\). Expanding the product of linear factors bounds the bit sizes of its coefficients by a polynomial in \(M,N\). Dilation by \(i\le H\) adds \(O(M\log H)\) bits. Every resultant used above is a determinant of order \(O(M)\), hence has bit size polynomial in \(M,N,\log H\). There are \(O(H^2+N)\) such forbidden factors or small primes. Their product, the multiple \(X_0\) (take it also larger than four times the root radius), and every selected prime therefore have bit length polynomial in \(H,M,N\). The same is true of \(P,d,A_y,D_\lambda,\operatorname{lcm}(D_\lambda),V\), and of the necessary \(192L=\log_2 S\).

At \(M=N^4\) this is an upper bound of \(2^{O(N\log N)}\) **bits**. The construction gives no claim that this many bits are necessary for Match3. The [counting construction](windows.md) uses dramatically fewer bits for that particular function. Both results are mathematical proofs with executable checks of finite cases.
