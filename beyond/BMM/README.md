# Sharp error bounds for signed Boolean matrix products

The proposed bounds of six after switching and normalization are valid. The best constants are **three** for the sums of row and column maxima and **four** for the squared Frobenius norm. The proof also gives a superquadratic product bound with a gap on contaminated rows. A [second argument](levels.md) instead controls the number of distinct scores on inputs without witnesses.

[Sharp bounds in Lean](Sharp.lean) · [Coloring proof](Coloring.lean) · [Original estimates](Six.lean) · [Finite checks](check.py) · [Transcript](check.txt)

**Without a gap or a restriction on the number of scores**, the shared-product count satisfies $R\ge(2-O(1/\ln t))t^2$. A two-anchor reduction on the original slices keeps every inner index. The main step is a uniform inverse estimate for a random exterior map. [Exterior map](wedge.md) · [Gaussian estimate](gaussian.md) · [Unpaired reduction in Lean](Unpaired.lean) · [Replay](../../verification/unpaired.txt)

## Scope and normalization

Use the [four evaluations in the checkerboard argument](../../sprint/AB/Simultaneous/checkerboards.md). For a $t$ by $t$ Boolean product with $t$ inner coordinates, write $z=(r,s)$. The score may have arbitrary terms depending separately on each input, plus a bilinear form on their bits. All scales are real. At each tested cell only, a positive score must distinguish one witness from zero. Other cells have no promise during this test. Let $R$ count products of left and right linear forms shared across the scores, with output-specific coefficients.

Put $m=\lfloor t/2\rfloor\ge1$. Pair the inner coordinates, retaining the difference of the two basis elements in each pair on both sides. This takes a common restriction of the coefficient tensor and cannot increase $R$. For each cell the resulting matrix $C$ has $m$ designated entries $((r,i),(s,i))$, a partial matching. For ternary vectors $a,b$ choosing one designated pair with both signs positive and no other designated pair, $C[a,b]>0$. Indeed, each nonzero sign chooses one member of its original coordinate pair. Reverse all choices on the left, on the right or on both sides. The two equal-orientation evaluations have one witness and the other two have zero. The alternating difference cancels both one-party terms and equals $C[a,b]$.

Every designated coefficient is positive by the singleton test. Divide each slice by its minimum designated coefficient, another rank-preserving operation. In the current slice call one minimizer $(x_0,y_0)$ the anchor, now of weight one. Let $E$ be the full normalized slice with the designated coefficients replaced by zero.

**Claim.** Uniformly in the slice,
$$
 \boxed{\displaystyle
 \sum_x\max_y|E(x,y)|<3,\qquad
 \sum_y\max_x|E(x,y)|<3,\qquad
 \|E\|_F^2<4.} \tag{1}
$$
In particular the proposed six-unit estimates hold. A six-bit Boolean construction below shows sharpness simultaneously.

## First proof of the six-unit estimates

Remove the anchor row and column temporarily. A rectangle of the remainder containing no designated pair satisfies $|E[a,b]|<1$ for all row and column signs on the rectangle. Test the anchor together with the two signed vectors, reversing the signs independently. The two sums of opposite tests give $1\pm E[a,b]>0$. The same argument varying just one side bounds the absolute sum on each removed strip by one.

For each remaining designated pair independently retain its row or its column with probability one half each. Keep all unmatched endpoints. Each interior off-matching coefficient survives with probability at least $1/4$. On the retained rectangle, averaging $E[a,b]^2$ over independent row and column signs gives the sum of the retained squares, hence at most one. For the row maxima, fix a maximizing off-matching entry in each nonzero interior row before sampling. Give the retained columns independent signs and choose the row signs to make each row contribution nonnegative. A surviving selected entry of size $w$ contributes at least $w$ in expectation since $(|v+w|+|v-w|)/2\ge |w|$. Averaging gives bounds of four on both interior quantities. Adding back each strip costs at most one, also for squares.

## A three-color proof

We can exploit the signs on the strips together with the interior. For any set $I$ of rows excluding $x_0$ and any signed vector $b$ on columns excluding $y_0$, assume $I\times\operatorname{supp}b$ has no designated entry. Minimize the signed test independently in every row of $I$. It says
$$
 \sum_{x\in I}\left|E(x,y_0)+\sum_{y\ne y_0}E(x,y)b_y\right|
 <1+\sum_{y\ne y_0}E(x_0,y)b_y .                     \tag{2}
$$
The anchor endpoints themselves have fixed positive signs.

Identify the two endpoints of each non-anchor designated pair as one vertex. Each unmatched endpoint is a separate vertex. Ignore the two anchor endpoints. For each non-anchor nonzero row choose a largest off-matching entry in absolute value **including** the anchor column. Draw an arrow from its row vertex to its chosen column vertex unless the chosen column is $y_0$. There are no loops. Outdegree is at most one, so the underlying simple graph is a forest with at most one cycle per connected component. A simple cycle, if present, must be directed.

If the anchor row is nonzero let $c$ be its maximizing column and also denote its vertex by $c$. Choose one vertex from each odd cycle, avoiding $c$ and every vertex pointing to $c$. This is possible since a cycle contains at most two of the forbidden vertices, and has length at least three. If the anchor row is zero omit the prohibitions. Give all chosen vertices color 3. They lie in distinct components, and all have an outgoing arrow. The rest of the graph is bipartite, so color it with 1 and 2. This is a proper three-coloring.

Apply (2) separately with $I$ equal to the rows of each color and columns on the other colors. In colors 1 and 2 take independent uniform signs on those columns. The expected right side is one. Each row on the left contributes at least its chosen maximum in expectation, by averaging the chosen column's sign, or by Jensen if the anchor column was chosen.

For color 3, if $c$ exists, fix its sign opposite to the anchor row entry. All other included signs remain independent and uniform. Every row of this color has a chosen column other than $c$ and $y_0$, so its chosen sign is still fair. The expected right side is now $1-\max_y|E(x_0,y)|$. Adding the three inequalities proves the first bound in (1), including the anchor row. Transpose for the second.

For the squared bound, omit the anchor column for the moment. The rest of the anchor row has absolute sum less than one. In any other row, use the one-row interior rectangle containing every column except the anchor column and that row's matching partner, if it has one. Its absolute sum is less than one by the signed test. Thus
$$
 \sum_x\sum_{y\ne y_0} E(x,y)^2
 \le\sum_x \max_y|E(x,y)|\sum_{y\ne y_0}|E(x,y)|
 \le 3.
$$
The omitted column has absolute sum less than one and hence contributes less than one more to squared mass. The strict bounds also follow for the two sums of maxima since (2) is strict even for an empty color.

## A single example sharp for all three inequalities

The bounds hold with strict inequalities but the constants cannot be decreased, even for all-input Boolean scores. For $0<\epsilon<1$ put $u=1-\epsilon$. The switched matrix on the active rows and columns will be
$$
 C_u=\begin{pmatrix}1&0&u\\ u&4&u\\0&u&4\end{pmatrix}.
$$
It has both sums of maxima $3u$ and squared error $4u^2$. It remains to check that this is a genuine score, since the necessary ternary tests alone do not imply sufficiency.

Use six inner bits in the active row and column. Denote the bit vectors by $x,y$ and their paired differences by $a_i=x_{2i}-x_{2i+1}$, $b_i=y_{2i}-y_{2i+1}$ for $i=0,1,2$. Set
$$
 D(x,y)=2\sum_{h<2}x_h y_h+8\sum_{2\le h<6}x_h y_h,\qquad
 S=D+a_0 b_2+a_1(b_0+b_2)+a_2 b_1 .
$$
There are integer one-party tables $f,g$ for which $S+f-g$ is weakly nonnegative on intersections and weakly nonpositive on disjoint pairs. Here is a short finite certificate. Index the 64 bit strings by integers with bit zero least significant. Initialize all entries of $f,g$ to zero. Repeat four full lexicographic passes over $(x,y)$ from $(0,0)$ to $(63,63)$, updating in place. If $x$ and $y$ intersect, set $g(y)\leftarrow\min(g(y), f(x)+S(x,y))$. Otherwise set $f(x)\leftarrow\min(f(x), g(y)-S(x,y))$. [The checker](check.py) evaluates all 4,096 resulting inequalities directly. The number of passes is only a recipe for the certificate.

Now use the score
$$
 \tfrac14\big((1-\epsilon)(S+f-g)+\epsilon(D-1)\big).
$$
The last term separates strictly, including on multiple witnesses. The switch kills both one-party terms. A pair of basis differences turns $D$ into $4\operatorname{diag}(1,4,4)$, and each product $a_i b_j$ into four times the associated matrix unit. Hence the result is exactly $C_u$. One may use this score on each output of a six-by-six product. Arbitrary bits in other rows or columns are ignored. The example concerns the size of the error, with no claim that it economizes on shared products.

## Shared products and a gap on contaminated rows

Let $\ell_z$ count the rows of slice $z$ having any off-matching error. It suffices that each such row have **some** normalized off-matching coefficient of magnitude at least $\eta_z>0$. Arbitrarily small further coefficients are allowed. Then $\ell_z\le 3/\eta_z$. One product removes a whole such row in one output by using the row basis vector, the entire error row and the output basis vector. One can use columns instead or, more generally, a minimum rank decomposition of each error matrix. Put $A=t^{-2}\sum_z\ell_z$.

For $\lceil\sqrt m\rceil\le s\le m$ and $m>1$, restrict to $s$ left and $m$ right outer coordinates. By averaging there is a restriction with at most $smA$ rows to repair. Count and repair the full error rows in those outputs before restricting the two inputs, since a maximizing entry might be outside the chosen input block. The remaining weighted product has every required coefficient at least one. The [finite weighted-rank theorem](../../sprint/Arithmetic/matrix.md) and the [rectangular square-output formula](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean#L19-L23) give
$$
 R\ \ge\ sm\left(m^{\ln m/(4\ln s)}-A\right).                      \tag{3}
$$
Indeed with $\alpha=\ln s/\ln m$ the exponent in base $m$ is $2+(\alpha-1/2)^2/\alpha=1+\alpha+1/(4\alpha)$. The same formula holds with $A$ replaced by the average ordinary matrix rank of the error slices, or an upper bound for it. The exponent theorem is an imported mathematical input.

* In the square case $R+3m^2/\eta\ge m^{9/4}$ for a common gap $\eta$. More generally $A=O(m^{1/4})$ still gives $R=\Omega(m^{9/4})$. If $A\le C m^{1/4}$, choose $s=\lfloor c m\rfloor$ with $0<c<1$ fixed so small that $c^{-1/4}>2C$. The leading term in parentheses is at least $c^{-1/4}m^{1/4}$ for large $m$.
* If $A\le C m^\beta$ for fixed $1/4<\beta<1/2$, choose $s=\lfloor c m^{1/(4\beta)}\rfloor$ with $0<c<1$ and $c^{-4\beta^2}>2C$. Then (3) gives $R=\Omega_C(m^{2+(1-2\beta)^2/(4\beta)})$ with $\beta$ fixed. These choices follow from $1/(a-u)\ge 1/a+u/a^2$ for $0\le u<a$.

## What small errors leave open

The squared off-support mass over the full batch is less than $4t^2$, versus designated squared mass at least $mt^2$. A superquadratic lower bound for ordinary tensor rank at this error scale would suffice. The [robust bound](wedge.md#5-robust-rank-for-weighted-multiplication) gives $(2-o(1))tm$ for this switched tensor. The estimates alone do not make the errors sparse. For example, add $\epsilon$ at every off-matching entry of an ordinary count score and subtract $1/2$, with $0<\epsilon<1/(2t^4)$. This remains correct on every input. To ensure dense noise also survives switching, one may instead add $\epsilon$ only where both inner indices are the first of their pairs and the entry is off the paired matching. The switched errors are then all $\epsilon$ off the matching. More generally the small entries can vary independently in $(0,\epsilon)$. Even a polynomially small dyadic perturbation fits logarithmic bit width, so bit width alone gives no row gap of the required size. A small number of distinct NO scores does have consequences by [a different argument](levels.md). A superquadratic lower bound for unrestricted real scores remains open here.

## Exact product count for the two-by-two case

The minimum number of shared products for $t=2$ is **three**, even allowing arbitrary one-party terms in the lower bound and requiring affine terms in the upper bound. This illustrates why a threshold score need not compute the ordinary counts.

Index the right input by output column first. Put $x_r=X_{r,1}$, $y_s=Y_{s,1}$, $\tilde x=2x-\mathbf1$, $\tilde y=2y-\mathbf1$ with indices starting at zero. Let
$$
 U=\begin{pmatrix}1&0\\1&-1\\1&1\end{pmatrix},\quad
 V=\begin{pmatrix}1&-1\\1&0\\0&1\end{pmatrix},\quad
 W=\begin{pmatrix}2&1&1\\-2&1&1\\2&-3&1\\2&-1&3\end{pmatrix}.
$$
Use the score
$$
 \sum_{i=1}^3 W_{(r,s),i}(U\tilde x)_i(V\tilde y)_i+
 8(x_r+y_s)+9(X_{r,0}+Y_{s,0})-16
$$
with rows of $W$ in lexicographic order. Expanding the centered factors leaves three products of linear forms and affine one-party terms. [Exhaustive evaluation](check.py) gives a minimum YES score of 2 and a maximum NO score of $-1$ across all 1,024 output tests.

For the lower bound choose one member of the single coordinate pair independently in each of the two rows and two columns. Reverse all left choices, all right choices, or both. On each output the alternating sum of the four scores has strict sign $\sigma_r\tau_s$ where $\sigma,\tau\in\{-1,1\}^2$ denote the choices. With $\sigma_0=\tau_0=1$ the four choices give a matrix of scores whose sign pattern is the four-by-four Walsh matrix. The alternating sums factor through the same $R$ products, so the matrix has rank at most $R$. If it had rank at most two, factor its entries as inner products of planar row and column vectors. Scale each column positively so its first entry equals one. The four column vectors now lie on a line. Each other row must split them into two positive and two negative entries by an affine function on that line. Only the middle cut in their sorted order can do this, up to reversal. The Walsh pattern requires three distinct such partitions. This proves the lower bound. In this argument every tested cell has at most one witness.

## Verification

[Six.lean](Six.lean) proves the two six-unit estimates and the column version. [Coloring.lean](Coloring.lean) and [Sharp.lean](Sharp.lean) give the strict bounds in (1) under the local zero-or-one-witness condition. Run `(cd work && lake env python3 -B ../tools/lean_replay.py signed-errors)` in the [prepared environment](../../docs/reproduce.md). The [recorded run](../../verification/signed-errors.txt) checks 14 modules and prints the axioms of 77 declarations. The examples, the finite-image lemma and the application to joint rank are separate mathematical arguments.

From the repository root, run `python3 -B beyond/BMM/check.py` and `python3 -B beyond/BMM/check_levels.py`. Their [example transcript](check.txt) and [finite-image transcript](levels.txt) include the Boolean score certificate, exact rational comparisons, permanent matrices, quadratic quotients and matching-free pivot tests.
