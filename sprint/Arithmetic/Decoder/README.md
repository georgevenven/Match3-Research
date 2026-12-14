# Where does the zero test happen?

On the [cyclic family](../Cycle/Cycle.lean) the public target rejects exactly when three $n$-bit strings agree. These inputs have $N=3n+1+\ell\ge10$ distinct tokens, $0\le\ell\le2$, and modulus $N^4$. Both index conventions give the same answers. Write

$$
S(X,Y,Z)=|\{i:X_i,Y_i,Z_i\text{ are not unanimous}\}|,\qquad D=[S=0].
$$

Two results illustrate why the input to a decoder matters.

* On the **count**, a real polynomial with logarithmically many fractional bits in its attained values needs degree at least $n-O(1)$ even with modular corrections and relative Frobenius error strictly below one.
* On a **different last attention coordinate**, a single affine map suffices with zero error on every row. The network uses two layers, one head per layer, six coordinates, the same parameters under both grid conventions and a logarithmic stored alphabet budget. The last activation is the identity. The first activation still makes comparisons.

The [Lean replay](../../../verification/decoder.txt) checks the finite count bound, the actual target scalars, a rounding exception and the affine construction. The rank argument and the variant for separate input bits below are paper proofs.

## 1. Degree on the disagreement count

Let $P$ have real coefficients. Fix $a,c\in\mathbb R$ and integers $b\ge0$, $q\ge1$. At every input $w=(X,Y,Z)$ suppose

$$
Z_w=P(aS(w)+c)\in 2^{-b}\mathbb Z,\qquad
D_w=Z_w+2^q G_w+E_w,\qquad
G_w\in\mathbb Z,\qquad \sum_w E_w^2<2^n .
$$

The sum is over **all** $2^{3n}$ triples. Its bound is the squared Frobenius norm of the diagonal. A constant average error on uniformly sampled triples is a much weaker standard. The integer corrections may vary arbitrarily within a shell. No bound is imposed on the height or denominators of the polynomial coefficients.

**Finite bound.** For every $t\ge1$ with $\binom nt\ge4^b$,

$$
\deg P\ge n+1-t.
$$

For $b\le B\log_2 n+O(1)$ take any fixed integer $t>2B$ and let $n$ be sufficiently large.

**Proof.** Shell $S=j$ contains $2^n\binom nj3^j$ inputs. Choose the $j$ nonunanimous positions, with six choices on them and two everywhere else. For $j\ge t$ its size is at least $2^n4^b$ since

$$
\binom nt\le\binom nt\binom{n-t}{j-t}
=\binom nj\binom jt\le\binom nj3^j.
$$

If $P(aj+c)$ were outside $2^q\mathbb Z$, every entry in this shell would have absolute error at least $2^{-b}$. That would exhaust the entire budget. Conversely $P(c)$ cannot belong to $2^q\mathbb Z$ since every diagonal entry would have error at least one.

The $(k+1)$st forward difference of a degree-$k$ polynomial vanishes. Its endpoint coefficient is a unit, so $k+1$ consecutive values in $2^q\mathbb Z$ force the preceding value into that same group. If $k\le n-t$, apply this backwards to $P(aj+c)$ from the interval $[t,n]$ until reaching zero. This contradicts the diagonal condition. ∎

The Lean proof splits into [finite differences](Windows.lean), [error accounting](Shells.lean) and [shell counting and `degree_binomial`](Count.lean).

**How sharp is this?** Degree $n$ gives exact values via $\prod_{j=1}^n(1-S/j)$. When $n\ge4$ is a power of two, degree $n-1$ suffices with $b=\log_2 n$. Use $\prod_{j=2}^n(1-S/j)$. Its only error is $1/n$ on shell one, for relative squared error $3/n$. Thus exact degree $n$ would be too strong in the noisy setting.

## 2. Related polynomial models

**Separated rank.** In signs $x_i,y_i,z_i\in\{-1,1\}$ one has $4S=\sum_i(3-x_iy_i-x_iz_i-y_iz_i)$. Each nonconstant term is a product of three one-party functions. Expanding a polynomial of degree $k$ in these $3n$ features uses at most $\binom{3n+k}k$ separated products, including constants. This also covers nonsymmetric polynomials in the features. Each product is a slice, so [the modular collision bound](../syndrome.md) gives

$$
\binom{3n+k}k\ \ge\ \frac{(1-\rho^2)2^n}{36(1+b/q)},\qquad
\rho^2=2^{-n}\sum_w E_w^2 .
$$

This implies $k=\Omega(n)$ even when $(1+b/q)/(1-\rho^2)=2^{o(n)}$, since $k=o(n)$ gives logarithm $o(n)$ on the left.

**Separate input bits.** Suppose instead that $Z$ is a polynomial of total degree $k$ in the $3n$ individual bits, with the same attained-value and error conditions. Then $k\ge 2n-2b$. Fix $X$ with squared error strictly below one on its $(Y,Z)$ section, by averaging. Here $Z$ in the pair denotes the third string. Reduce the polynomial values modulo the additive subgroup $2^q\mathbb Z$ of $\mathbb R$. The value at $(X,X)$ is nonzero in this quotient. Each other nonzero value costs at least $4^{-b}$ in squared error, so the section has at most $4^b$ nonzero values in total.

A nonzero degree-at-most-$k$ function on $m$ bits with coefficients in an additive group has support at least $2^{m-k}$. Indeed, write its multilinear expansion by inclusion-exclusion. If constant the assertion holds. Otherwise take a bit with nonzero difference. The difference on $m-1$ bits has degree at most $k-1$, and each point of its support forces at least one nonzero endpoint. Induction proves the claim. Applying it with $m=2n$ gives the bound. This proof also gives $ck\ge2n-2b$ for polynomials of degree $k$ in features each depending on at most $c$ input bits. It does not bound arbitrary learned features.

## 3. The original network has two different scalar formulas

Let $L\ge2$ with $N\le2^L$ and put $B=2^{192L}$. A tick is $1/B$. Each disagreement contributes precisely two active senders. The original [model](../Model/EndToEnd.lean) reads a uniform mean at the public target. [Scalar.lean](Scalar.lean) computes this actual last coordinate.

| Primitive | Scalar before decoding |
| --- | --- |
| `PosFree.fixed` | $2S\lfloor B/N\rfloor/B$ |
| `PosFree.outputGrid` | $\lfloor 2BS/N\rfloor/B$ |

The first formula is proportional to $S$ and [`fixed_degree`](Scalar.lean) applies directly. The second agrees when $N$ divides $B$. In general the last tick can already encode the decision.

For $v\ge1$ take $N=2^{64v}+1$, $L=65v$ and write $N=3n+1+\ell$ with $0\le\ell\le2$. These are legal choices, including the logarithmic precision bound. Since $192\cdot65=64\cdot195$ with 195 odd, $B+1=Nc$ for an integer $c$. At every input $2S<N$, so with the second scalar $y$,

$$
1+By=1+\lfloor 2cS-2S/N\rfloor=D+2cS.
$$

Thus the affine polynomial works modulo two and its $q$th power works modulo $2^q$. [Parity.lean](Parity.lean) proves the identities and the infinite family. This exception uses the allowed modular correction.

## 4. A different last head needs only an affine map

The following construction works for every permitted $N,L$, with **no modular correction**.

Keep the original first block, which computes a flag $m_i$ for membership in a mixed bucket and a flag $t_i$ for the unique public target $a$. The target has $m_a=0$. The exact answer at row $i$ is

$$
m_i\ \lor\ \big(t_i\land\exists j\ m_j\big).
$$

Choose the smallest integer $k\ge0$ with $2\exp(k/4)\ge N$ and set $g=k/4$. Then $k\le2N$ and $3/2\le N\exp(-g)\le2$. The same $k$ works for all rows and inputs.

In the last head give sender $j$ score zero when $t_j\lor((m_i\lor t_i)\land m_j)$ and score $-g$ otherwise. Only the marked sender $a$ carries a nonzero value, exactly $3/B$. These are shared linear projections of the six coordinates already stored by the first block. The marked sender always has score zero. It is the unique such sender precisely when row $i$ should reject.

Write $h$ for the number of high senders. With low weight $\beta$, the denominator is $h+(N-h)\beta$. In both primitives the low weight lies between $7/(5N)$ and $2/N$, including the possible exponential floor.

* For $h=1$ the denominator is at least two and at most $3-2/N$. Multiplying the marked probability by three gives a number in $[1,2)$ even if the probability is floored first. The lower slack before the probability floor exceeds $3/B$.
* For $h\ge2$ the denominator is at least $2+(N-2)7/(5N)>3$. The marked value contributes less than one tick before the final floor.

The last scalar $y_i$ is therefore **one tick on rejection and zero on acceptance**. The affine expression $1-By_i$ already equals the correct bit. The natural-number conversion in `Model.read` is exact on these two values. At the target, $By_a$ is the full diagonal $D$.

| Checked source | Content |
| --- | --- |
| [TickGate.lean](TickGate.lean) | Calibration and the finite marked-sender calculation for both primitives |
| [TickNet.lean](TickNet.lean) | Shared matrices, identity final activation and equality of the real affine answer on every row |
| [TickWords.lean](TickWords.lean) | `Arithmetic.TickGate.one_head_affine`, including `TraceWords.Fits` on all inputs, cost $12(384L+2)$ and correctness on the promise |
| [check.py](check.py) | Enumerated small cases, a lower-degree example and both rounding extremes |

Taking $L=\lceil\log_2 N\rceil$ gives logarithmic cost. The slope $B$ also has $O(\log N)$ bits. The [stored-word definition](../../../work/TraceWords.lean) accounts for matrix entries, projections, logits, head returns and row states. It does not bound the work inside a primitive or local function. The construction uses exact grid rounding, a designated sender and the cyclic promise. It neither solves unrestricted Match3 nor establishes a lower bound for a general two-layer model.
