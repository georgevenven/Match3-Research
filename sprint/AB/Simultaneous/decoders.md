# Two-sided bands and multiple exact quotients

These results ask for the **joint number of separated products** required by certain final decoders. The [real threshold theorem](README.md) instead measures the dimension of the span of the output slices. The two measures can differ by a power of the input size.

Use the square case of [the same all-subset model](README.md), $N=3t^2$, $t\ge2$. A shared dictionary of $R$ products has mixed coefficients of the form $\sum_{\ell=1}^R c_{z,\ell}a_\ell(x)b_\ell(y)$. The factors $a_\ell,b_\ell$ must be common to all targets and, for several scores, to all scores. Coefficients may be arbitrary real numbers. Constants and affine terms incur no charge. Separate dictionaries can be concatenated.

## 1. What exact NO values buy an arbitrary decoder

For each target $z$ take a finite list of quotients $Q_j=P_j/D_j$ of affine-bilinear scores with $D_j>0$ on every input. Allow any Boolean function of their joint value, different for each $z$, that classifies all subset pairs correctly. The dictionary covers both numerator and denominator mixed coefficients. On NO inputs define $K_{zj}$ as the number of distinct values of coordinate $j$, and $K_z$ as the number of distinct joint vectors. Put

$$
 b_z=\min\left(K_z-1,\ \sum_j(K_{zj}-1)\right).
$$

**Claim.** At each target, at most $5b_z$ extra rank-one terms suffice to obtain a full, nonzero weighted matching from one linear combination of the centered mixed coefficients. Section 3 gives the product bound. For example, when each coordinate takes only two exact NO values, any Boolean combination of $h$ such coordinates costs at most $5h$ in this repair, even when there are exponentially many joint states.

The counts here are **before** any lossy quantizer. A single bit recording which side of a threshold contains the score does not bound the number of different real scores inside the NO cell.

### A chain argument with signed denominator increments

Fix a set $U$ of independent toggles. In each coordinate let
$$
 Q_j(S)=\frac{p_{0j}+\sum_{i\in S}p_{ij}}{d_{0j}+\sum_{i\in S}d_{ij}},\qquad S\subseteq U ,
$$
with positive denominators on all subsets. Write $\theta_j=Q_j(\varnothing)$. A toggle is active in this coordinate if $p_{ij}-\theta_jd_{ij}\ne0$. There are at most $K_j-1$ such toggles if this coordinate takes $K_j$ values.

Indeed let $T$ consist of the positive excess toggles in one coordinate and temporarily omit $j$. For every nonempty $S\subseteq T$, $q=Q(S)>\theta$ and
$$
 \sum_{i\in S}(p_i-qd_i)=d_0(q-\theta)>0.
$$
Remove any term with positive summand. Its removal strictly lowers the quotient by positivity of the remaining denominator. Repetition gives $|T|$ distinct values strictly above the baseline. Negating the numerator gives the corresponding count below the baseline. Including the baseline proves the assertion, without a sign condition on any $d_i$.

The number of toggles active in **any** coordinate is also at most the number of distinct joint values minus one. To see this, split off the active toggles of the first coordinate. The two chains just constructed produce at least that many joint vectors whose first coordinate differs from baseline. Varying only the remaining toggles keeps the first coordinate at baseline. Induct on the number of coordinates on this subcube. Combining this with the coordinatewise count gives precisely the minimum defining $b_z$.

### Repairing a slice

Fix $z$, put $\theta_j=Q_j(\varnothing,\varnothing)$ and write $\widetilde P_j=P_j-\theta_jD_j$ with coefficients $\widetilde u_j,\widetilde v_j,\widetilde A_j$ and zero constant.

1. Call a column $y$ exceptional if $\widetilde v_j(y)\ne0$ for some $j$. At most $b_z$ columns are exceptional, by setting the left input to empty in the chain argument.
2. Draw a uniform random subset $T$ of the other columns. On this input every baseline $Q_j(\varnothing,T)$ is still $\theta_j$. Allow all left rows whose mates are absent from $T$, including any rows without a mate. Every subset of these rows is NO. The chain argument shows that at most $b_z$ eligible rows have nonzero vector of gains
$$
 \left(\widetilde u_j(x)+\sum_{y\in T}\widetilde A_j(x,y)\right)_j.
$$
3. Mark a row if it has any nonzero $\widetilde u_j$ or any nonzero off-matching coefficient in a nonexceptional column. Its mate, if present among the allowed columns, is absent with probability $1/2$. Conditional on eligibility a nonzero off-matching coefficient gives a fair toggle that changes at least one gain. At least one of the two outcomes is nonzero. In the absence of such a coefficient, a marked row already has a nonzero constant gain. Thus the eligibility and nonzero event has probability at least $1/4$ for every marked row. There are at most $4b_z$ marked rows.
4. Outside these rows and columns every mixed coefficient vector vanishes off the matching. On a matching singleton pair in the remaining rectangle its vector must be nonzero. Otherwise the joint quotient vector is exactly the all-empty NO vector. A generic real linear combination keeps all these finitely many nonzero vectors nonzero, since a finite union of proper hyperplanes cannot cover the coefficient space. Centering and taking this combination preserve the dictionary.
5. Replace the entries in the exceptional columns and marked rows by their desired values, zero off the matching and one on it. Each row or column change costs at most one separated product confined to that slice. The union already covers all possibly missing matching entries. This last observation avoids any additional density loss.

## 2. A single bounded NO interval

Suppose $F_z$ is affine-bilinear and the decoder returns NO exactly on $[a_z,b_z]$. Use $W_z=b_z-a_z$ here. Every nonzero off-matching mixed coefficient has magnitude at least $\eta_z>0$. When all those coefficients vanish use $W_z/\eta_z=0$ by convention. Matching coefficients may have either sign with no upper bound. There is no requirement on how far YES scores lie outside the interval.

**Claim.** The corresponding repair cost per target is at most $4W_z/\eta_z+1$.

For fixed $T$, vary the subset of eligible rows as in Section 1. The difference between the maximum and minimum NO scores is exactly $\sum_x |u_z(x)+\sum_{y\in T} A_z(x,y)|$ over those rows. It is at most $W_z$. Now take uniform $T$ over **all** columns. A row with a nonzero off-matching entry contributes at least $\eta_z/4$ in expectation. Exclude its mate, then use $|r|+|r+A|\ge|A|$ on the independent toggle of that column. This accounts for the first term.

At most one matching coefficient vanishes. Suppose two of them vanish, at pairs $(x_i,y_i)$ for $i=0,1$. Omit $z$ and write $u_i=u(x_i),v_i=v(y_i)$. The singleton hits have scores $c+u_i+v_i$ outside $[a,b]$. If both are above, their sum exceeds $2b$, contradicting the sum of the two NO scores on the left-only and right-only doubletons. The same applies below. In the remaining case take the first above and the second below. The one-sided singleton NO inputs give $v_0>0$ and $u_1<0$. At the cross NO input $(\{x_0\},\{y_1\})$ with score $X$, adjoining $y_0$ gives $X+v_0>b$ and adjoining $x_1$ gives $X+u_1<a$. This forces $v_0-u_1>b-a$, contradicting the NO scores $c+v_0,c+u_1$. Thus one further rank-one change fills any remaining zero. This proof allows $W_z=0$.

One interval matters. With two disjoint NO intervals around $0$ and $B$, the score $(B+2)\cdot\#\text{hits}+B\,1[x_*\in S]1[y_*\in T]$ for an off-matching pair gives an arbitrary off-matching entry $B>0$ while the two interval lengths stay small.

## 3. The shared product price

Let $\bar L$ be the average of the applicable repair costs over all $t^2$ queries. For every integer $\lceil\sqrt t\rceil\le s\le t$ the [weighted rank argument](../../Arithmetic/matrix.md) and [rectangular restriction](../RealAnchors/REPORT.md) give

$$
 \boxed{R\ge st\left(t^{\ln t/(4\ln s)}-\bar L\right).}
$$

Select $s$ outer rows whose queries have average repair cost at most $\bar L$ and restrict to their inputs and outputs. A rank-one term stays rank at most one. After at most $st\bar L$ corrections we have the full weighted matrix product of shape $(s,t,t)$. Its rank is at least $\exp U(\ln s,\ln t,\ln t)=st\cdot t^{\ln t/(4\ln s)}$ in this range. The [upstream dependency and certificate](../../../verification/rank.txt) record the field formula and the square specialization. The decoder deductions here are paper arguments.

Consequently $R\ge(1-o(1))t^{9/4}$ when $\bar L=o(t^{1/4})$. Even if $\bar L=O(t^\beta)$ for any fixed $\beta<1/2$, choose $1/2<\alpha\le1$ with $\beta<1/(4\alpha)$ and $s=\lceil t^\alpha\rceil$. Then $R\ge t^{1+\alpha+1/(4\alpha)-o(1)}$ with exponent strictly larger than two. No small repair bound follows for completely arbitrary unrounded NO scores. The [dimension result](README.md) covers unrestricted scales for one real threshold.
