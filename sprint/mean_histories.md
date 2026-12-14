# Decoding several normalized sums with changing denominators

A scalar or vector softmax head can have very many denominators and just a few exact outputs. The number of outputs suffices for the following bounds. This counts **exact means before rounding**. Quantization alone does not give the required bound.

Use the same \(N\) rows and modulus \(N^4\) as in [signed_profiles.md](signed_profiles.md). We allow public positions, arbitrary local computation, retained symbols and the two index policies. Results for a single unrestricted first layer followed by a restricted suffix concern the original Boolean task. None requires finding or listing witnesses.

## A local expansion

At a receiver with its previous state fixed, consider one exact query with answer
\[
                  y=\frac{\sum_{j=1}^N v_j e^{s_j}}{\sum_{j=1}^N e^{s_j}}.
\]
A term can depend arbitrarily on that receiver, one source state, public data and previous answers at the receiver. The real scores \(s_j\) and vector values \(v_j\) are algebraic. The number of included terms is a known positive constant at this point of the computation, usually \(N\). No condition on the number of distinct possible denominators is imposed.

Suppose there are \(s\) possible exact answers conditional on the current receiver state and the preceding answers. **Every function of this answer is a sum of functions of at most \(s-1\) source states, in addition to the receiver.** This includes exact branch indicators. The sum can have enormous real coefficients.

To see this, replace \(s_j\) by \(t s_j\) and denote the mean by \(y(t)\). If two inputs give the same \(y(1)\), their functions agree for all real \(t\). Clear the two denominators in each component and group the exponentials by the sum of their exponents. By [Lindemann–Weierstrass](https://encyclopediaofmath.org/wiki/Lindemann%E2%80%93Weierstrass_theorem), each grouped coefficient vanishes. Conversely, different answers already differ at \(t=1\). This makes the decision tree below a tree on the answers themselves, even when an answer has many representations.

For scalar component \(v\) write \(c_l=y^{(l)}(0)\). Differentiating the identity for the quotient gives, with \(N\) the known term count,
\[
        c_l=\sum_j \frac1N\left(v_j s_j^l-
             \sum_{a<l}\binom la c_a s_j^{l-a}\right).            \tag{1}
\]
In particular \(c_0=\sum_j v_j/N\). Within a set of answers having all earlier derivatives equal, the next derivative is **additive** in the sources. Pick a component and the first order \(l\) that separates any answers still together, taking earlier derivatives of this component as constants. A separating order exists. Indeed, after cross multiplication the difference is a sum of at most \(N^2\) distinct exponentials, whose first \(N^2\) derivatives starting at order zero determine it by a Vandermonde matrix. The denominators are nonzero at zero.

If this derivative has \(t_0\ge2\) possible values, interpolate each branch indicator by a Lagrange polynomial of degree \(t_0-1\). On each branch continue with the remaining answers. A branch containing \(s'\) answers leaves at least \(t_0-1\) behind. Consequently the sum of the degrees along a path is at most \(s-1\). Earlier factors make a path zero after its first wrong choice, so (1) only has to represent the derivative on its current branch. Expanding products of additive factors proves the claim. For vector answers one can change components at each split. The computation uses derivatives in the proof alone.

The constant-count assumption matters to this proof. An empty head with an input-dependent mask can change the coefficient multiplying \(c_l\) in (1). If a count is obtained by a previous allowed query, the later query can use that count. The same argument works for general analytic families whose equality at the evaluation point implies equality as germs, whose numerator and denominator are additive in the source states and whose denominator at the expansion point is a known nonzero constant.

## Several layers

At layer \(a\ge2\), allow a finite tree of such queries at every receiver. On a path charge \(s-1\) for a query with \(s\) conditional outcomes, and let \(L_a\) be one plus the largest total on any path at any receiver. Branches with one outcome cost zero. One can also intersperse the few-total real queries from [signed_profiles.md](signed_profiles.md). A conditional table can depend on the receiver's own state. For a joint function of \(u\) receivers take the products of their path indicators and sum over paths. Each term needs at most \(u L_a\) previous states. This assertion counts a single copy of each receiver, no matter how many queries it makes. To keep each set of indices fixed, sum over the source choices and absorb coefficients and branch choices into the functions of the receiver states.

Put \(K=\prod_{a=2}^D L_a\), with the empty product equal to one.

* For an ordinary \(h\)-bit first-state protocol, \(K(h+\log(2N))=\Omega(N)\) unconditionally. Apply the [signed representation](signed_profiles.md) to the exact rejection indicator. This includes a tick-bounded internal-grid first layer. It permits public coins with no false negatives and worst-case rejection probability at least \(2/3\) on negatives. The first layer may be deterministic after fixing the coins.
* For an exact, output-rounded first layer and a **deterministic** solver, \(K H_1m_1(p_1+\log(2N))=\Omega(N)\) follows under the linear-circuit hypothesis in [comparison_wires.md](comparison_wires.md). The same conditional implication covers the common-prime residue expansion in [signed_profiles.md](signed_profiles.md), separately from the real expansion.
* For an arbitrary output-rounded first layer one can dispense with this hypothesis in the next two cases. The first has a single subsequent layer. The second permits arbitrary depth with a bound on the first separating orders.

In the last two cases use \(J=H_1(m_1+1)(p_1+\lceil\log_2(2N)\rceil)\) and the comparison or tick convention in [zeros.md](zeros.md). In both, the tape can be public with no false negatives and rejection probability at least \(2/3\) on each negative input.

## Unconditional bound for the final receiver

Let the final receiver have the above query tree of exact normalized vectors, immediately after the unrestricted first layer. Assume algebraic logits, grid values of numerator magnitude at most \(2^u\) in a common unit per component at each node, and at most \(m_2\) components per query. An input-dependent denominator and masks are allowed here provided the denominator is nonzero. Write \(L=L_2\). Then
\[
                  L\big(J+u+\log(2Nm_2)\big)=\Omega(N).           \tag{2}
\]

In this case we need no derivatives. At each node, compare the exact mean against one representative of every possible answer. For each alternative, clear the denominator against the representative and form the sum of the integer energies (4) of [zeros.md](zeros.md) across all components. It is zero for equality, and at least one otherwise. To follow a branch multiply the energies for all **other** alternatives. Multiply these factors along each rejecting path, and add over rejecting paths. The result is zero on acceptance and at least one on rejection, regardless of the magnitude on rejection. On the true path the representatives are correct. On a false path its first disagreement supplies a zero factor. Arbitrary continuation tables off that prefix are harmless.

There are at most \(2^{L-1}\) paths since \(s\le2^{s-1}\). Each path has at most \(L-1\) energy factors, each using at most \(m_2N^4\) summands with coefficient magnitude at most \(2^{2u+2}\) and two actual source states per summand. Table choices depend only on the receiver and the path. After padding terms, the logarithm of the factorization norm is \(O(L(J+u+\log(2Nm_2)))\). The disjointness test (3) in [zeros.md](zeros.md) proves (2). One can use the same proof through any exact expanding intermediate layers there, replacing \(J\) by their expansion factor times \(J\).

The proof only uses that a rejecting branch can be certified by a product of boundedly many *disequalities*. For example, an OR of exact equalities is covered even if the query itself has exponentially many possible values. Tests whose rejecting paths require a positive equality claim are outside this extension. In particular swapping the two outcomes is unsafe.

## Unconditional bound with bounded separating orders

Suppose for each query the scores, after subtracting a common shift and removing a fixed nonzero algebraic scale, are integers of magnitude at most \(2^g\). Take integer value units of magnitude at most \(2^u\). Use a common such description across all alternatives at that node. Interpolate using the integer scores. Equality of original means still implies equality at every temperature by the same argument. If every split used in the proof needs derivative order at most \(d_0\), put
\[
             G=u+1+(d_0+1)\big(g+\log_2(2N(d_0+1))\big).
\]
For an arbitrary number of these subsequent layers,
\[
                           K(J+G)=\Omega(N).                      \tag{3}
\]

Indeed \(N^{l+1}c_l\) is an integer by (1) and induction, so distinct answers to a derivative test differ by at least \(N^{-(l+1)}\). With \(V=2^u,\ U=2^g\), (1) gives \(|c_l|\le V(2U)^l l!\), and each source term in (1) is bounded by this number divided by \(N\). For the induction, at \(l=1\) the two normalized terms sum to one, and for \(l\ge2\) the normalized bound is
\(2^{-l}/l!+\sum_{i=1}^l2^{-i}/i!\le1/8+e^{1/2}-1<1\).
The case \(l=0\) is immediate. Thus every Lagrange factor is a sum of \(N\) source terms of magnitude at most \(2V(2U)^l l!N^l=2^{O(G)}\) after splitting its constant uniformly.

The product and sum expansion for one receiver costs at most \((2N)^{L_a-1}\) terms with coefficient bound \(2^{O(G(L_a-1))}\). With \(u'\) receivers raise both bounds to the \(u'\)-th power. Pad the decision trees to these term bounds using zero terms so that variable pre-states require no additional enumeration. Composing layers, the sum of the exponents \( (L_a-1)\prod_{b>a}L_b\) telescopes to \(K-1\). The exact rejection indicator therefore has factorization norm at most \(2^{O(K(J+G))}\) by the first-state bound in [zeros.md](zeros.md). Apply its weighted disjointness test to obtain (3).

The order is a real cost in this last argument. For example, on \(2^d\) sources with logits \(0,\ldots,2^d-1\) use values \((-1)^{\mathrm{popcount}(j)}\) and compare with the identically zero answer. The difference numerator is \(\prod_{a=0}^{d-1}(1-e^{2^a t})\), which first differs at derivative order \(d\). In particular just substituting \(t=0\) loses information.


## Many score units and the sums of two scores

The single scalar scale in (3) is unnecessary. Even rational independence of the chosen scale units can be dispensed with by using the following direct condition. At a node, let \(\mathcal S\) be the set of all scores that can occur there. Assume an assignment \(s\mapsto m(s)\in\mathbb Z^b\) with each coordinate of absolute value at most \(2^g\), such that
\[
 s_1+s_2=s_3+s_4
 \quad\Longleftrightarrow\quad
 m(s_1)+m(s_2)=m(s_3)+m(s_4)                                   \tag{4}
\]
for scores in the set. It suffices to preserve and reflect equalities between sums appearing in each cross multiplication. This is a Freiman isomorphism of order two. Use a common assignment at the node, evaluable from a single score given the receiver and query history. There is no charge for the number \(b\) of coordinates. As in (3), the values are integers in common units of size at most \(2^u\) in each component. The scores are algebraic, possibly up to a common additive offset, which cancels.

Replace each exponential by \(\exp(\langle m(s),z\rangle)\) with \(b\) real variables. By cross multiplication, grouping equal pair sums and Lindemann–Weierstrass, two answers agree at the original scores iff their new quotients agree as analytic germs at \(z=0\). For the reverse implication, finitely many different exponent vectors yield independent exponentials by restricting to a line that separates their dot products. Thus every split needed for a decision tree can be made by one mixed partial derivative. Let \(d_0\) bound their total orders, always choosing a first differing order in the chosen component. Then (3) holds with **the very same** \(G\), independent of \(b\).

Indeed, with multiindices \(\alpha,\beta\), \(c_\alpha=\partial^\alpha y(0)\), and \(m_j=m(s_j)\), the derivative formula is
\[
 c_\alpha=\sum_j\frac1N\left(v_j m_j^\alpha-
       \sum_{\substack{0\le\beta\le\alpha\\\beta\ne\alpha}}
                   \binom{\alpha}{\beta} c_\beta m_j^{\alpha-\beta}\right).
\]
All lower partial derivatives in this expression are common at the split. The same denominator bound \(N^{|\alpha|+1}\) holds. The magnitude induction is identical because
\(\sum_{\beta\le\alpha,\,|\beta|=a}\binom{\alpha}{\beta}=\binom{|\alpha|}{a}\).
Only the **chosen** derivative is used as an additive branch test. Its individual source terms may be arbitrary bounded functions of the source, receiver and fixed prefix, so there is no need to expand the inner sum into separate terms. The earlier factorization argument applies unchanged.

Two useful cases follow.

* For scores \(\sigma+\sum_a m_a\lambda_a\) with rationally linearly independent algebraic \(\lambda_a\), use their coefficient vectors. Any separation by the original scalar temperature derivative of order \(l\) implies separation by some mixed partial of order at most \(l\), by restricting to \(z=t\lambda\).
* If, after a common shift of the integer vectors, all coordinates are nonnegative and every vector has coordinate sum at most \(d\), use \(d_0\le2d\) and \(g=\lceil\log_2(\max(1,d))\rceil\). Under \(X_a=e^{z_a}\) each cross multiplication is a polynomial of total degree at most \(2d\). A nonzero polynomial of that degree cannot vanish to higher order at the all-ones point. The change of variables is locally invertible there and the two denominators are nonzero. In particular, if the algebraic scores form a **Sidon set** (equal sums force equal unordered pairs, allowing repetition), assign each distinct score its own unit vector. This gives \(d=1\), \(g=0\), \(d_0\le2\), independent of the number, sizes or spacings of the scores.

For the last case, the bound is \(K(J+u+\log(2N))=\Omega(N)\) for a suffix of any depth satisfying these hypotheses. Here \(K\) still charges the **exact conditional answers** at all the queries. If each subsequent layer uses \(O(Hm)\) such queries with a bounded number of exact answers and logarithmic word bounds, the cost exponent is at least \(1/D\) up to logarithms at fixed depth. These conditions do not follow from a bound on the rounded alphabet.

