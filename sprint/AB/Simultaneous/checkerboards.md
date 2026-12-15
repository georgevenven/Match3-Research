# Switching witnesses removes all one-party terms

**Theorem.** Consider any $q$ selected entries $Q$ of an $a\times b$ Boolean matrix product of inner dimension $n\ge4$. Use the [transposed notation](README.md) with binary masks $X_{ui},Y_{vi}$, so that the witness count for $z=(r,s)$ is $L_z=\sum_i X_{ri}Y_{si}$. Suppose for each $z$ that **only on inputs with $L_z\in\{0,1\}$**, the score satisfies
$$
 F_z(X,Y)=U_z(X)+V_z(Y)+
       \sum_{u,v,i,j} A_z((u,i),(v,j))X_{ui}Y_{vj},
 \qquad F_z(X,Y)>0\ \Longleftrightarrow\ L_z=1 .
$$
Both $U_z$ and $V_z$ may be arbitrary real functions. There is no bound on scales, cancellation or NO scores. Other targets may have any number of witnesses, even on the inputs used in the proof for $z$.

Write $R$ for the dimension of the real span of the $q$ mixed coefficient matrices $A_z$ and $m=\lfloor n/2\rfloor$. Then
$$
 \boxed{q-R\le q\left(\frac{4}{m-1}\right)^4.} \tag{1}
$$
For $a=b=n=t\ge70$, $R=t^2$ on the full batch. This includes both versions of the [distinct-token quartic Match3 input](../../Arithmetic/BMM/BMM.lean) with $N=3t^2$. One shared hit count per target suffices. The [large rectangular example](README.md#4-the-order-of-the-loss-is-attainable) proves the order $q/n^4$ cannot be improved uniformly.

**Shared features.** If the same scores on these inputs can also be written
$$
 F_z(X,Y)=U'_z(X)+V'_z(Y)+\sum_{w=1}^p C_{zw}\phi_w(X,Y),
$$
then $p\ge R$, even for unrestricted joint functions $\phi_w$. Indeed the alternating difference on two singleton supports, the empty pair, and the two one-sided singletons extracts each $A_z(x,y)$ and kills both sets of one-party terms. These four inputs all satisfy the promise. The resulting flattening factors through the $p$ columns of $C$. Positive-denominator comparisons are included if the cleared score $P_z-\theta_zD_z$ has both representations. The structural assumption is on that actual score. An arbitrary nonlinear function with the right sign need not admit the first representation.

## 1. Four evaluations force a positive bilinear form

Pair the inner coordinates as $(i^+,i^-)$ for $1\le i\le m$, ignoring any leftover. For each target take a new coefficient array
$$
 C_z((u,i),(v,j))=\sum_{\alpha,\beta\in\{\pm1\}}
     \alpha\beta A_z((u,i^\alpha),(v,j^\beta)).
$$
This applies one common linear map to the rows, so the new rank is at most $R$.

Take ternary arrays $a,b$ with entries $0,\pm1$ on the paired coordinates. For sign $h$ let $X^h$ select $(u,i^{h a_{ui}})$ for every nonzero $a_{ui}$. Form $Y^h$ analogously. If $a_{rk}=b_{sk}=1$ and $a_{ri} b_{si}=0$ for all $i\ne k$, the two equal-sign inputs have one witness each, and both opposite-sign inputs have none. Therefore
$$
 C_z[a,b]=F_z(X^+,Y^+)+F_z(X^-,Y^-)
        -F_z(X^+,Y^-)-F_z(X^-,Y^+)>0,                 \tag{2}
$$
where brackets denote bilinear evaluation. The cancellation works for completely nonlinear one-party summands.

## 2. A single anchor bounds a signed rectangle

Write $x_k=(r,k)$, $y_k=(s,k)$, $d_k=C_z(x_k,y_k)$ and $D=\sum_k d_k$. The singleton test in (2) gives $d_k>0$. For ternary backgrounds $a,b$ missing the two anchor endpoints and with $a_{ri}b_{si}=0$ everywhere, test
$$
 C_z[e_{x_k}\pm a,e_{y_k}\pm b]>0
$$
with independent signs. Adding equal-sign tests, then adding opposite-sign tests, gives $|C_z[a,b]|<d_k$.

Let $B_z(u,v)=\sum_i C_z((u,i),(v,i))$. For any rectangle $U\times V$ missing $z$ and signs $\sigma_u,\tau_v$, use backgrounds $a_{ui}=\sigma_u\xi_i$ on $U$ and $b_{vi}=\tau_v\xi_i$ on $V$, both zero at index $k$ and outside their indicated sets. The $\xi_i$ are independent uniform signs shared across both sides. Averaging kills distinct-index terms. Summing over $k$ counts each retained index $m-1$ times, so
$$
 \left|\sum_{u\in U,v\in V} B_z(u,v)\sigma_u\tau_v\right|
 \le D/(m-1).
$$
The complement of $z$ splits into two such rectangles. Thus the signed bilinear norm off $z$ is at most $2D/(m-1)$, and $B_z(z)=D>0$. The [fourth-power kernel estimate](README.md#3-why-the-fourth-power-occurs) now gives (1).

For $t\ge70$, $64t<(t-3)^2$ implies $16t<(\lfloor t/2\rfloor-1)^2$. The loss is strictly less than one, forcing full rank. The floor test also succeeds at $68$ and fails at $69$. This is a sufficient range, with no claim of an optimal cutoff.

## 3. Machine check

* [PairLift.lean](PairLift.lean) constructs the binary choices, evaluates the mixed differences and proves rank monotonicity.
* [Unique.lean](Unique.lean) proves (2) on the local promise. [Isolated.lean](Isolated.lean) gives the single-anchor bound, averaging and fourth-power estimate.
* [UniqueMatch.lean](UniqueMatch.lean) proves `quartic_unique` and `quartic_unique_shared` on the actual Match3 tokens, including the cutoff and the exact-score consequence.
* [Replay log](../../../verification/simultaneous.txt) and [reproduction commands](../../../docs/reproduce.md). [Finite tests](check.py) include nonlinear one-party terms, an unused inner coordinate and inputs with multiple hits at other targets.
