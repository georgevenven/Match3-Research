# Few distinct NO scores imply low repair rank

This note uses the [signed shared-product model](README.md). For each output $z=(r,s)$ let
$$
 S_z(X,Y)=u_z(X)+v_z(Y)+X^\top A_z Y .
$$
The inputs are flattened Boolean matrices of shape $t\times t$, with the right input indexed by outer column and inner coordinate. The one-party functions are arbitrary. At this output, require $S_z\le0$ if the number of witnesses is zero and $S_z>0$ if it is one. No restriction is made on inputs with more witnesses. Suppose that on the zero-witness inputs the score takes at most $K_z$ distinct real values. These values may depend on $z,t$, may have arbitrarily small differences, and need not form an arithmetic progression.

**Theorem.** In each original, unpaired slice one can subtract a matrix of rank at most $42(K_z-1)+1$ so that the result is supported exactly on the $t$ designated entries and positive on every one. In particular, for $R$ shared products of separate linear forms,
$$
 \boxed{\displaystyle R+\sum_z\bigl(42(K_z-1)+1\bigr)\ge t^{9/4}.}       \tag{1}
$$
More generally, writing $\bar K=t^{-2}\sum_z K_z$, one has $R=\Omega(t^{9/4})$ if $\bar K=O(t^{1/4})$ and, for each fixed $1/4<\beta<1/2$,
$$
 \bar K=O(t^\beta)\quad\Longrightarrow\quad
 R=\Omega\!\left(t^{2+(1-2\beta)^2/(4\beta)}\right).
$$
The last step uses the [weighted matrix product rank theorem](../../sprint/Arithmetic/matrix.md). The bound on the rank to subtract is elementary and independent of that theorem. [Exact checks](check_levels.py) verify the numerical inequalities, the inclusion-exclusion calculation and small examples.

## 1. A finite-image lemma on an unrestricted Boolean rectangle

Suppose $S(x,y)=f(x)+g(y)+x^\top A y$ takes at most $K$ values on a full pair of Boolean cubes. Then
$$
 \operatorname{rank}_{\mathbb R} A\le 14(K-1).
$$
Take a nonsingular $r$-square submatrix, setting all unused input bits to zero. Assume $r>0$. The proof compares two bounds on the rank of a matrix obtained by exponentiating each entry.

**Upper bound.** For every real $u$ the matrix $H(u)_{xy}=\exp(u x^\top A y)$ differs from the entrywise exponential of $uS$ by nonzero row and column scalings. Interpolate the exponential on the at most $K$ attained values of $S$. This gives a polynomial of degree at most $K-1$. Write $k=K-1$. In the expansion of the interpolating polynomial applied to $S$, every row function has the form $f(x)^a \prod_{i\in I}x_i$ with $a+|I|\le k$, since $x_i^2=x_i$. Its other factor depends only on $y$. Count these functions using any $0<\mu<1$,
$$
 \operatorname{rank} H(u)\le \sum_{a+|I|\le k}1
 \ <\ \frac{\mu^{-k}(1+\mu)^r}{1-\mu}.                       \tag{2}
$$
Indeed $\mu^{a+|I|-k}\ge1$ for the counted pairs, and the weighted sum over all $a\ge0$ and all subsets $I$ is the right side.

**Lower bound.** For all sufficiently small nonzero $u$ we have
$$
 \operatorname{rank} H(u)\ \ge\ \sum_{j=0}^r \operatorname{rank}
  \left(\operatorname{per} A_{I,J}\right)_{|I|=|J|=j}
 \ \ge\ c^r\quad(c>1.294) .                                                 \tag{3}
$$
Here the permanent is the sum of the products over all permutations, with no alternating signs. The empty block is $[1]$.

For the first inequality perform Boolean inclusion-exclusion on each side. Replace entry $(I,J)$ by
$$
 \sum_{I'\subseteq I,\ J'\subseteq J}
 (-1)^{|I|-|I'|+|J|-|J'|}\exp\left(u\sum_{i\in I',j\in J'}A_{ij}\right).
$$
These changes of basis are invertible. Each surviving term in the exponential series must involve every row of $I$ and column of $J$, so has order at least $\max(|I|,|J|)$. Divide row $I$ by $u^{|I|}$ and let $u$ tend to zero. Sorting by cardinality gives a block lower triangular limit. In a diagonal block of size parameter $j$ the coefficient at order $j$ is precisely the permanent, because the $j!$ orders of the factors cancel the factorial. Select a maximal nonsingular minor in each diagonal block. Their union is nonsingular in the limit and remains so for small nonzero $u$.

For the second inequality put $L_i=\sum_{j=1}^r A_{ij}z_j$ and work in the graded commutative polynomial algebra over $\mathbb R$. In the quotient by $z_1^2,\ldots,z_r^2$ the products $\prod_{i\in I}L_i$ have as their coefficient vectors exactly those permanent rows on square-free monomials. In the further quotient
$$
 Q=\mathbb R[z_1,\ldots,z_r]/(z_1^2,\ldots,z_r^2,L_1^2,\ldots,L_r^2)
$$
the same products span the whole space. Indeed the $L_i$ form a basis of linear forms, and products with repetitions vanish. Thus the sum of ranks is at least $\dim Q$.

For a finite graded algebra $B$, write $h_B(v)=\sum_j v^j\dim B_j$. Imposing one homogeneous quadratic relation $F=0$ kills at most $\dim B_{j-2}$ dimensions in degree $j$, since the killed space is the image of multiplication by $F$. Therefore $h_{B/(F)}(v)\ge(1-v^2)h_B(v)$ for $0<v<1$. Starting with square-free monomials and adding the $r$ quadratic relations in the $L_i$ gives
$$
 \dim Q\ge h_Q(v)\ge(1+v)^r(1-v^2)^r .
$$
This already gives an exponential lower bound at $v=1/3$. For a better constant, write $q_j=\dim Q_j\le\binom rj$. For $u_0=3/4$, use $v=u_0^5$. Hölder with conjugate exponents $9/4$ and $9/5$ gives
$$
 h_Q(v)\le (\dim Q)^{4/9}\left(\sum_j q_j v^{9j/5}\right)^{5/9}
 \le(\dim Q)^{4/9}(1+u_0^9)^{5r/9}.
$$
Consequently $\dim Q\ge c^r$, where
$$
 c=\left(\frac{[(1+u_0^5)(1-u_0^{10})]^9}{(1+u_0^9)^5}\right)^{1/4}
   > 1.294.
$$
The comparison is rational after raising to the fourth power. No generic-position assumption on $A$ is involved.

When $K=1$, the entrywise exponential has rank one, contradicting $r>0$. Otherwise, take $\mu=1/13$ in (2). If $r\ge14k+1$, we would have
$$
 c^r\le\operatorname{rank}H(u)
 <\frac{13}{12}13^{-1/14}
       \left(\frac{14}{13}13^{1/14}\right)^r
 <1.294^r .
$$
The prefactor is below one and the base is below $1.294$, both checked by raising to the fourteenth power. This contradiction proves the lemma.

## 2. Completing a slice away from its matching

Fix an output and write $x_i,y_i$ for the two endpoints of its $i$th designated coefficient. Take a largest nonsingular square minor $P=A_{I,J}$ whose row and column sets contain no designated pair between them. Write $k$ for its size. Allow the empty minor when $k=0$. All choices of Boolean variables on this rectangle with remaining bits zero are NO inputs at the fixed output. Section 1 gives $k\le14(K_z-1)$.

Write $R_0$ for the rows paired to pivot columns in $J$, and $C_0$ for the columns paired to pivot rows in $I$. Each has size at most $k$. Denote the remaining nonpivot rows and columns by $G$ and $H$, respectively. Begin with
$$
 B=A_{:,J}P^{-1} A_{I,:},\qquad E=A-B,\qquad V=A_{G,J}P^{-1}.
$$
Use zero for the product through an empty pivot. The residual $E$ vanishes on all pivot rows and columns. On $G\times H$ it vanishes off the matching. Indeed we can border $P$ by such a row and column, avoiding the matching. The determinant of the bordered matrix is $\det(P)$ times the residual entry, and must be zero by maximality.

**Recovering exceptional columns.** For $c\in C_0$ let $i\in I$ be its partner. If $V_{:,i}\ne 0$ then
$$
 E_{G,c}=\delta_c V_{:,i}
$$
for a scalar $\delta_c$. To prove this, use two rows $a,b$ of $G$ along with $I\setminus\{i\}$, against $J\cup\{c\}$. The minor has order $k+1$ and avoids the matching. Subtract from the last column the combination of columns in $J$ with coefficients $P^{-1}A_{I,c}$ and multiply the first $k$ columns on the right by $P^{-1}$. Expansion on the pivot rows gives, up to sign,
$$
 V_{a,i}E_{b,c}-V_{b,i}E_{a,c}=0 .
$$
This proves proportionality, also immediate if $|G|=1$. Add $\delta_c$ at $(i,c)$ in the **rightmost** factor $A_{I,:}$ defining $B$. The new product $\widetilde B$ absorbs the residual in rows $G$ of that column. Its only change on pivot rows there is at the matching entry. Make these changes in all such columns. Let $Z\subseteq C_0$ consist of the columns left out because $V_{:,i}=0$.

After deleting the rows $R_0$ and columns $Z$, the residual $A-\widetilde B$ is supported on the matching. On the matching pairs that remain, the restricted matrix $\widetilde B$ has rank at most $k-|Z|$. Indeed, the left factor $A_{:,J}P^{-1}$ is the identity on the pivot rows and $V$ on $G$. For each column in $Z$ its partner row has lost its matching entry, and the corresponding column of this left factor vanishes on all the remaining matched rows.

**Enforcing positivity.** Call a retained matching pair bad if its residual is nonpositive. There are at most $k-|Z|+1$ bad pairs. Restrict Alice to an arbitrary subset $X$ of bad rows and Bob to a singleton $y_j$ of the bad columns. Replacing $A$ by $\widetilde B$ preserves correctness on this rectangle of inputs. On a NO input the score stays fixed. On a YES input it can only increase. Consequently the vectors
$$
 \bigl(u_z(X)+v_z(e_{y_j})+X^\top\widetilde B e_{y_j}\bigr)_{j\ {\rm bad}}
$$
realize every sign pattern, with nonpositive coordinates permitted for NO. Subtract a common positive number smaller than every positive score, making all signs strict. These vectors lie in a translate of a linear space of dimension at most $k-|Z|+1$, spanned by the relevant rows of $\widetilde B$ and the all-ones direction. A proper affine subspace misses an open orthant, as seen by a nonzero normal vector. This proves the count.

Let $D$ be supported on the matching and equal there to $A-\widetilde B$ wherever both endpoints remain and the entry is positive. Put one at every other matching position. Then
$$
 \operatorname{rank}(A-D)\le
 k+|R_0|+|Z|+(k-|Z|+1)\le3k+1\le42(K_z-1)+1 .
$$
The terms pay for $\widetilde B$, the deleted rows and columns, and the bad positions. Each row or column costs one rank-one matrix. When $K_z=1$ the cost can be taken to be zero. Setting either input to zero shows both one-party functions are constant. Testing both bits of a nonmatching singleton gives zero mixed coefficient. Each matching coefficient is positive since it must take the constant NO score to a positive score.

## 3. Applying joint rank

A matrix of rank $c$ in one output costs $c$ shared products to subtract, by using the output unit vector as the third factor. This gives (1). For an integer $\lceil\sqrt t\rceil\le s\le t$ retain $s$ left outer indices and all right indices. Averaging bounds the cost on these outputs by $st(42(\bar K-1)+1)$. Restrict the input dimensions as well. The [rectangular formula and optimization](README.md#shared-products-and-a-gap-on-contaminated-rows) now apply with $m=t$ and $A=42(\bar K-1)+1$.

This condition concerns the cardinality of the set of NO **scores**. A final one-bit decision places no such bound on its input. Even polynomially many possible values may exceed the regime proved here. The argument also works if each full NO rectangle of inputs obtained by freeing coordinates separately has at most $K_z$ attained scores, with a different set of values on each rectangle.

## Related methods

The dimension estimate uses a Hilbert series evaluated at a real argument. For background on inequalities for such series see [Fröberg (1985)](https://journals.msp.org/mscand/article/view/1537). The largest nonsingular minor avoiding a diagonal is the off-diagonal rank in the [diagonal completion problem of Fiedler and Markham (1987)](https://www.sciencedirect.com/science/article/pii/0024379587902072). Here the matching can be partial and the residual must be positive on every matching entry. The two estimates above are self-contained.

The factor 14 leaves room for improvement. A block $x_1(y_1+y_2)+x_2(y_1-y_2)$ on sign inputs has only the two values $-2,2$ and mixed rank two. The sum on $s$ independent blocks takes $s+1$ values and has mixed rank $2s$. Changing signs to Boolean bits only introduces one-party terms and an overall scale. Thus a uniform factor in Section 1 must be at least two.
