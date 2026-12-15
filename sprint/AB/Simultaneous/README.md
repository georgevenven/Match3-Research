# How many shared features do simultaneous signed thresholds need?

**Strongest version.** [Switching two witnesses](checkerboards.md) proves full independence for $t\ge70$ with arbitrary one-party functions. Both the structural identity and correctness are required only when the queried target has zero or one witness. [Lean theorem](UniqueMatch.lean) · [Replay](../../../verification/simultaneous.txt).

The following proof treats the affine case directly and supplies the common fourth-power estimate.

On the unpadded Boolean matrix product family of Match3, **all $t^2$ mixed coefficient matrices must be linearly independent for $t\ge114$**. Each output may use its own real weights, constant, linear terms and final threshold. There is no restriction on the scores of NO inputs beyond the sign condition. This is a statement about the actual scores on the full Boolean cube. It requires no matrix multiplication exponent theorem.

[Lean theorem on quartic Match3](SquareMatch.lean) · [Shared features and quotients](Workers.lean) · [General query batches](ThresholdRank.lean) · [Replay record](../../../verification/simultaneous.txt) · [Finite tests](check.py)

## 1. Model and result

Use two binary matrices $X\in\{0,1\}^{a\times n}$ and $Y\in\{0,1\}^{n\times b}$. Index their active entries by $S\subseteq[a]\times[n]$ and $T\subseteq[b]\times[n]$, transposing the second index set for convenience. For any batch $Q\subseteq[a]\times[b]$, with $q=|Q|$, the query $z=(r,s)$ asks whether

$$
 E_z=\{((r,i),(s,i)):i\in[n]\}
$$

meets $S\times T$. In the square case $a=b=n=t$, [the distinct-token embedding](../../Arithmetic/BMM/BMM.lean) realizes all $t^2$ queries together on $N=3t^2$ rows modulo $N^4$. Every witness uses three different indices. Both versions of Match3 give the same answers.

For each $z$, take any real score

$$
 F_z(S,T)=c_z+\sum_{x\in S}u_z(x)+\sum_{y\in T}v_z(y)
                  +\sum_{x\in S,y\in T} A_z(x,y)
$$

such that $F_z>0$ exactly for a hit, on **all** subset pairs. A fixed weak threshold can also be converted to this convention by a shift, since the domain is finite. No prescribed quantitative margin is needed. Let $R_{\rm out}$ be the dimension of the span of the matrices $A_z$ over $\mathbb R$. Equivalently, flatten into a matrix with one row per target and one column per pair $(x,y)$.

**Theorem.** For every integer $2<k<n$,

$$
 \boxed{q-R_{\rm out}\ \le\ q\left(\frac{8k}{(k-2)(n-k)}\right)^4.} \tag{1}
$$

Taking $k=3$ gives a loss at most $q(24/(n-3))^4$. Taking $k$ near $\sqrt{2n}$ gives $q((8+o(1))/n)^4$. The rank is full once the right side is less than one. In the square case $k=15$ suffices from $t=114$ onward, since $120^2t<13^2(t-15)^2$. No claim of optimality is made for the finite cutoff.

**What is counted.** Suppose the scores are computed as

$$
 F_z(S,T)=U_z(S)+V_z(T)+\sum_{w=1}^p C_{zw}\phi_w(S,T).
$$

The shared functions $\phi_w$ may be arbitrary nonlinear joint computations, and the one-party terms are free. Evaluate on $(\{x\},\{y\}),(\varnothing,\varnothing),(\{x\},\varnothing),(\varnothing,\{y\})$ with signs $+,+,-,-$. The left side becomes $A_z(x,y)$, so $R_{\rm out}\le p$. This gives $p\ge t^2$ for the square problem, attained by the $t^2$ ordinary hit counts. A positive-denominator comparison $P_z/D_z>\theta_z$ works as well when the numerator and denominator are affine-bilinear and use the same feature pool. Apply the result to $P_z-\theta_zD_z$.

The independence conclusion is stronger than simply asking for $t^2$ different output patterns. The two one-party functions are free and may differ across targets. One shared feature here may itself evaluate an entire inner product. The [weighted rank argument](../../Arithmetic/matrix.md) charges **separate products**, a different resource. A width bound for a general transformer would require a proof that its scores admit the stated representation with a controlled number of shared features. In particular, a nonlinear score that has the correct sign everywhere does not automatically satisfy the affine-bilinear identity.

## 2. From signs to a uniform bound on unwanted entries

Fix one target and suppress $z$. Write $x_i=(r,i),\,y_i=(s,i)$ and $d_i=A(x_i,y_i)$, and put $D=\sum_i d_i$.

**A set of anchors.** Let $L$ consist of $k$ indices whose endpoints are absent from the NO input $(S,T)$. Write $G_i,H_i$ for the score changes from adjoining $x_i$ alone or $y_i$ alone. Adding all the left endpoints keeps the input NO, as does adding all the right endpoints alone. Thus $\sum_{i\in L}G_i,\sum_{i\in L}H_i\le-F$. Each double insertion has score $F+G_i+H_i+d_i>0$. Summing proves

$$
 -\sum_{i\in L}d_i < (k-2)F(S,T)\le0. \tag{2}
$$

In particular $D>0$ by taking the empty input and all $n$ anchors. Individual diagonal weights may be negative. [RealAnchors.lean](RealAnchors.lean) proves (2) on general injectively indexed matchings.

**A signed rectangle.** Define the partial trace
$$
 B_z(u,v)=\sum_i A_z((u,i),(v,i)), \qquad B_z(z)=D .
$$
Take any outer rectangle $U\times V$ missing $z$ and signs $\sigma_u,\tau_v$. For $i\notin L$ split the rows $(u,i)$ of $U$ by the sign $\sigma_u\xi_i$ and columns $(v,i)$ of $V$ by $\tau_v\xi_i$, with fair independent signs $\xi_i$ shared by both sides. The four choices of sign classes all give NO inputs avoiding $L$. The sum of the two equal-sign scores minus the two opposite-sign scores cancels all affine terms. By (2) its magnitude times $k-2$ is at most $2\sum_{i\in L}d_i$.

Average over the signs. Unequal inner indices cancel, since $\mathbb E[\xi_i\xi_j]=[i=j]$. Now average over all $k$-subsets $L$. Each inner index is retained with probability $(n-k)/n$ and charged as an anchor with probability $k/n$. This gives

$$
 \left|\sum_{u\in U,\,v\in V}\sigma_u\tau_v B_z(u,v)\right|
 \le \frac{2kD}{(k-2)(n-k)}.
$$

Partition the complement of $z$ into the rows $u\ne r$ with all columns and row $r$ with columns $v\ne s$. For $P_z=B_z-D\,e_z$ this proves

$$
 \max_{\sigma,\tau}\left|\sum_{u,v}\sigma_u\tau_vP_z(u,v)\right|
 \le \delta D,\qquad \delta=\frac{4k}{(k-2)(n-k)}. \tag{3}
$$

This averaging step replaces the need to control selected small matching weights. See [Rectangles.lean](Rectangles.lean), [Subsets.lean](Subsets.lean) and [ThresholdRank.lean](ThresholdRank.lean).

## 3. Why the fourth power occurs

For a real matrix $P$ satisfying (3), write $r_u,c_v$ for its row and column Euclidean lengths. For any coefficients $a_j$ and a signed sum $X=\sum_j a_j\xi_j$, set $s^2=\sum_j a_j^2$. Its second moment is $s^2$ and its fourth moment is $3s^4-2\sum_j a_j^4$. The inequality
$$
 (|X|-2s)^2 |X|(|X|+4s)\ge0
$$
gives $s\le 2\mathbb E|X|$, also valid at zero. Apply this to each row, with the same signs, then choose row signs to sum absolute values. By (3), $\sum_u r_u\le 2\delta D$. Transposition gives the same bound on $\sum_v c_v$.

For any test matrix $V$, use four-factor Hölder on
$$
 \frac{P_{uv}^2}{r_u},\qquad \frac{P_{uv}^2}{c_v},\qquad
 r_uc_v,\qquad V_{uv}^4
$$
with zero assigned at a zero denominator. Their product is $(P_{uv}V_{uv})^4$. Hence
$$
 |\langle P,V\rangle|^4\le
 \left((\sum_u r_u)(\sum_v c_v)\right)^2\sum_{u,v} V_{uv}^4
 \le (2\delta D)^4\sum_{u,v} V_{uv}^4 . \tag{4}
$$

Let $G$ have entries $G_{zw}=B_z(w)$ for $z,w\in Q$. Taking traces and restricting columns gives $\operatorname{rank}G\le R_{\rm out}$. If $v\in\ker G$, extend it by zero off $Q$ to $V$. Apply (4) to $P_z$ and use $\langle P_z,V\rangle=-D_zv_z$ to get

$$
 |v_z|^4\le (2\delta)^4\sum_{w\in Q}|v_w|^4.
$$

At a largest coordinate this yields $\|v\|_\infty^2\le(2\delta)^4\|v\|_2^2$. Apply this to the projection of each coordinate vector onto $\ker G$. Its coordinate at that index equals its squared length. Thus every diagonal entry of the orthogonal projection is at most $(2\delta)^4$. Summing the diagonal gives (1). See [Signs.lean](Signs.lean), [MixedNorm.lean](MixedNorm.lean), [KerSize.lean](KerSize.lean) and [Compression.lean](Compression.lean).

## 4. The order of the loss is attainable

Here is a matching order example when the outer dimensions can be large. Choose the smallest power of two $m>4n^2$ and tile each output dimension by blocks of length $m$. Take all output cells and suppose the tile sizes divide both dimensions. Let $H$ be the order-$m$ sign matrix obtained by doubling $[1]$ with the block rule $(H,H;H,-H)$. Then $HH^\top=mI$. Write $L_{uv}$ for the ordinary nonnegative hit count. On a tile with local coordinates $u,v$ use the score
$$
 F_{uv}=L_{uv}-\frac12
    -\frac{H_{uv}}{m^2}\sum_{i,j\text{ in tile}} H_{ij}L_{ij}.
$$
Each inner index contributes $x^\top H y$ for two binary length-$m$ vectors. Its absolute value is at most $m^{3/2}$ by Cauchy–Schwarz. Thus the correction is at most $n/\sqrt m<1/2$ and the signs are exact on all inputs. On each tile the ordinary mixed coefficient matrices have disjoint nonempty supports. The modification acts on their rows by $I-hh^\top/m^2$ with $h$ the vector of $H$ entries, a projection losing exactly one direction per tile. The total loss is $q/m^2=\Theta(q/n^4)$ for $n\ge1$. In particular one cannot demand independence for every rectangular batch with arbitrary dimensions.

The upper example concerns the score model. Its large batch is not a claim that more than $N$ target labels can be placed in $N$ rows. A target that varies between inputs can change the available features. Applying (1) across such inputs requires a **single** common feature table across those queries.

## 5. Verification and related questions

* [SquareMatch.lean](SquareMatch.lean) and [Workers.lean](Workers.lean) import the actual Match3 reduction, prove the full square conclusion and give the two shared-feature corollaries. The proof does not use a positive lower bound on individual nonzero coefficients, a restriction on NO score diversity or a tensor exponent hypothesis.
* [check.py](check.py) checks small exact instances and the tile construction. The [verification instructions](../../../docs/reproduce.md) give the independent Lean build and smoke test commands.
* [Other final decoders](decoders.md) treats interval decisions and arbitrary Boolean functions of several exact quotients. Those arguments use different hypotheses on NO values and charge separated products.
