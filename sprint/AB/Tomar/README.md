# Tomar v4 and exact readouts of Match3

This note uses Tejasvi Singh Tomar's [Hexagon v4](https://hexagonmath.org/2612.00225v4). Its [Theorem D](https://hexagonmath.org/pdf/2612.00225v4#page=5) and [Theorem 6.12](https://hexagonmath.org/pdf/2612.00225v4#page=71) address Boolean inner product under **Hypothesis F** and the spectral-price results cited in Section 2.2. Hypothesis F is the planar case of the [Euclidean spectral geometry result](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md). Our [Lean replay notes](../../Geometry/README.md) specify where this dependency remains explicit.

## 1. Which function and which gates?

Put $R_n(x,y)=[x\cap y=\emptyset]$. Tomar's $\mathrm{BIP}_n=1-R_n$ detects a common one. The [quartic target embedding](../../Geometry/Tags.lean) computes this last bit with $2n+1$ rows and optional padding. It works with distinct-index or reuse semantics. The unconditional modular inner-product results of Sections 3 and 7 concern different predicates such as $[\sum_i x_i y_i=0\bmod q]$. For example $q$ simultaneous hits indistinguishable from zero modulo $q$ make the two tasks differ.

Under the stated spectral premises, Theorem 6.12 includes exact linear combinations of exact thresholds, thresholds and ReLUs, and a polynomial of degree $D$ over a field in the threshold outcomes. It consequently includes a fixed-prime modular gate over threshold outcomes. Three boundaries explain why this does not give an unrestricted two-layer lower bound.

- A final threshold can test $\sum_i[x_i+y_i=2]>0$ with $n$ bottom tests. An equality-to-zero gate detects rejection at the same cost.
- A prime $p>n$ also allows the exact zero test. For fixed $p$, independent uniform random field coefficients on the hit bits give a false zero with probability $1/p$ on a nonempty intersection. On the promise of at most one hit, the ordinary sum itself computes the desired bit.
- A linear combination matching only the support is insufficient. An arbitrary nonlinear decoder, data-dependent normalization or intermediate rounding does not automatically give a low-degree polynomial. See [Section 6.6](https://hexagonmath.org/pdf/2612.00225v4#page=72) and [Section 9](https://hexagonmath.org/pdf/2612.00225v4#page=136) for the support and final-gate issues.

## 2. Sparse degrees over every field

Write $\operatorname{Factors}(M,a,b)$ for a factorization $M=UV^\top$ with at most $a$ nonzeros in each row of $U$ and $b$ in each row of $V$. The [local sandwich inequality](../../Geometry/Sandwich.lean) bounds the cubed rectangle value of $A\operatorname{diag}(w)B^\top$ by $4T^3(ab)^2$ when $A,B$ are $T$-square and each has this degree pair.

Take $T=2^n$ and a factorization of $R_n$ with degrees $a,b$. Extend scalars to an algebraic closure. This preserves the support bound. Choose $\phi\ne0,1$, for example a primitive cube root in characteristic two. With $M_\phi=\left(\begin{smallmatrix}1&1\\1&\phi\end{smallmatrix}\right)$, direct multiplication gives
$$
 M_\phi^{\otimes n}=D_1 P R_n D_2 R_n,
 \quad D_1=\operatorname{diag}(1,\phi)^{\otimes n},
 \quad D_2=\operatorname{diag}(1,(1-\phi)/\phi)^{\otimes n}
$$
where $P$ complements the row label. This is [Lemma 4.11](https://hexagonmath.org/pdf/2612.00225v4#page=40). The left factor $D_1PR_n$ and right factor $R_n^\top=R_n$ still have the same degrees.

Use Tomar's [Theorem 4.2](https://hexagonmath.org/pdf/2612.00225v4#page=36) with its weighted-swap price premise on the **same** planar system as the sandwich inequality. At side lengths $2,4$ the price is $2(1+\sqrt5)\log_2 T$. The [local rectangle value](../../Geometry/Spectrum.lean) is two raised to price divided by six. Its cube is therefore $T^{1+\sqrt5}$. Comparing the two bounds gives
$$
 2^{n(\sqrt5-2)}\le4(ab)^2 . \tag{1}
$$
For a common degree bound $\tau$ this means $\tau\ge2^{n(\sqrt5-2)/4}/\sqrt2$. Thus one may use the uniform degrees obtained in the proof of Theorem 6.12 with exponent $(\sqrt5-2)/4$ here. This application relies on the degrees individually. The statement is different from a lower bound on the **total** number of wires in an arbitrary circuit, for which see [Theorem 4.12(a) and (b)](https://hexagonmath.org/pdf/2612.00225v4#page=40).

[Certificate.lean](../../Geometry/Certificate.lean) already proves (1) outside characteristic two with the specified plane data. Its all-field version has $3^{\lfloor n/2\rfloor}$ in place of $2^n$. The argument using Tomar's weighted swap for characteristic two above is a paper argument. The exact two-phase swap for ordinary Fourier matrices has a different hypothesis from degeneration to a swap.

## 3. Nonlinear readouts of a bounded number of records

On the disjointness restriction, let $h$ exact, positively normalized scalar reads per recipient be rounded monotonically into an alphabet of size $u$. A recipient symbol takes at most two values. The recipient's input symbol and its $h$ outputs form a record, with arbitrary local processing allowed. This is the [record model](../../Geometry/Records.lean). The output-grid rule in [PosFree](../../../work/PosFree.lean) is an example. Internal per-sender rounding is outside this argument.

By `RowRead.cell`, a fixed record indicator has both degrees at most $(2(n+1))^h$. Summing the indicators on which a table takes a specified coefficient costs at most
$$
 B=2(2u(n+1))^h
$$
in each degree. A function of $k$ fixed records has degree pair bounded by $(B^k,B^k)$ by multiplying indicators and summing over the record values. Products multiply degree bounds by using pairs of factor labels. Sums add them using disjoint label sets.

Suppose the second layer takes $s$ Boolean predicates, each of at most $K$ fixed records, then computes the **exact** bit as a degree-$D$ polynomial of these predicates over a field, $D\ge1$. This includes arbitrary coefficients. Complementing the final answer does not increase degree. On Boolean inputs, multilinearize and expand into at most $(s+1)^D$ monomials, counting the constant term. Each monomial inspects at most $KD$ records. Applying (1) gives
$$
 2^{n(\sqrt5-2)}\le 4\big((s+1)^D B^{KD}\big)^4 . \tag{2}
$$
If every predicate inspects the same target and one sender, replace $KD$ by $D+1$. For $s$ polynomial in $N$, $n=\Theta(N)$ and $h\ge1$ this implies $h(\log_2 u+\log_2(2N))=\Omega(N/D)$ in this shared-target case. The existing ternary estimate suffices for the asymptotic conclusion over every field.

For a modulus $p^e$ with prime $p$, this covers **any accepting set** of residues, with $D=p^e-1$ over $\mathbb F_p$. Reduce each integer coefficient modulo $p^e$ and repeat its Boolean input that many times. For total count $Y$ the elementary symmetric polynomial of degree $p^j$ on this list gives $\binom{Y}{p^j}$, the $j$th digit modulo $p$. This follows by expanding $(1+t)^Y$ by base-$p$ digits in characteristic $p$. Select each desired digit $a$ by $1-(z-a)^{p-1}$ and multiply the tests. Summing over accepted residues costs degree at most $(p-1)\sum_{j<e}p^j=p^e-1$. See [Lemma 6.5](https://hexagonmath.org/pdf/2612.00225v4#page=66). Iterating ordinary mod-$p$ gates to depth $\ell$ gives degree at most $(p-1)^\ell$ when the gates use only Boolean outputs from the previous levels and affine combinations modulo $p$.

There is a second way to charge dense collections of such predicates. Group monomials by the ordered tuple of records they inspect, padding shorter tuples by repetition. This gives `Tables` of arity $KD$, or $D+1$ in the common-target case. Then `read_cost` charges $(NB)^{KD}$ per side independent of $s$. The smaller estimate is available.

## 4. Exact sums of unrounded reads

At one fixed public receiver an unrounded normalized head on the cube is $(A(x)+B(y))/(C(x)+D(y))$ with positive denominator. Thresholding it is a comparison of two local numbers and has degrees at most $n+2$ by a binary prefix partition of the ordered list of at most $2^n$ column values. Equality alone needs degree one. These bounds do not require a score norm bound.

Now allow an exact linear combination of threshold, equality and ReLU outputs, with bias. Let $s$ count gates and $r$ count distinct ReLU denominators. The product $Z$ of those denominators is positive and has rank at most $2^r$. Multiplying the identity for rejection by $Z$ makes each ReLU a positive-part function of a sum of two local numbers times the product of the other denominators. The former factors with degrees at most $2(n+2)$ by multiplying a threshold by a rank-two numerator. The latter has rank at most $2^{r-1}$. All other terms use at most $2^r(n+2)$ per side, including the bias. We obtain a factorization of $Z R_n$ with both degrees at most $2^r(1+s(n+2))$.

The [sharpened weighted face argument](../../Geometry/Sharpened.lean) over the reals therefore gives, under its original plane premise,
$$
 3^{\lfloor n/320\rfloor}\le 2\cdot 2^{3r}(1+s(n+2))^2 .
$$
Consequently $r+\log(1+s(n+2))=\Omega(n)$. The denominators enter the cost explicitly. Nothing here treats an arbitrary nonlinear decoding of the sum.

[Finite algebra checks](verify_tomar.py) and [their transcript](verify_tomar.txt) cover the swap identities, the degree calculations, prime-power digits, clearing denominators and examples separating the models. They do not verify the upstream spectral theorem.
