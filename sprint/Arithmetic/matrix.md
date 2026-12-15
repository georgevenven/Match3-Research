# What the nine-fourths theorem gives for Match3

The balanced simultaneous Boolean matrix product is still a candidate for Track A. At length \(N=3t^2\), a shared decomposition into products of separate functions followed by a zero test needs at least \(t^{9/4}\) products. This includes answers that differ from the arithmetic product on every YES input. For a strict signed threshold there is a second result below, under a hypothesis on the mixed coefficients. Neither claim yet covers arbitrary two-layer attention.

**Machine check.** [Checked.lean](Rank/Checked.lean) imports `FieldFormula` and discharges `SquareFloor` for every field. [The Lean 4.34.1 record](../../verification/rank.txt) includes `omega_eq`, `checked_zero`, `checked_zero_workers`, `checked_partial`, `checked_signed` and `checked_signed_workers`. The two signed statements require characteristic zero and the indicated anchor and separation hypotheses. The derivation assumes the specified decoder form throughout.

**Real thresholds.** A separate [output-span theorem](../AB/Simultaneous/README.md) gives full rank $t^2$ for the output flattening at $t\ge70$ for a bilinear score with [arbitrary one-party summands](../AB/Simultaneous/checkerboards.md) on zero or one witness per tested cell. It uses no exponent hypothesis or lattice. The [interval and quotient results](../AB/Simultaneous/decoders.md) use weighted rank to count separated products under different assumptions.

## 1. Finite rank, including weights

Fix a field \(F\). Let \(x=(a,i),\, y=(j,b),\,z=(r,s)\) index three copies of \([t]^2\). Put
\[
 E_z(x,y)=[a=r][i=j][b=s].
\]
A separated product is \(A(x)B(y)C(z)\). Charge the total number \(R\) of such products in one sum shared by all outputs. Each \(C\) is an arbitrary vector. For any weights \(w_{abi}\ne0\),
\[
 \sum_{\ell=1}^R A_\ell(x)B_\ell(y)C_\ell(z)
       = E_z(x,y)w_{abi}
 \quad\Longrightarrow\quad R\ge t^{9/4}. \tag{1}
\]
If a fraction \(\rho\) of the weights is nonzero, \(R\ge\rho t^{9/4}\).

This is a **finite** consequence of OpenAI's [November 24 manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/README.md) and its accompanying Lean library. It avoids any ambiguity about the infimum defining an exponent. The source at commit `0a7d702` gives the following direct derivation for \(t>0\).

1. [Weights.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Weights.lean#L7-L22) defines precisely this `WeightedRankLE`, with the order of the weights given by output row, output column, inner index.
2. [Dual.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Dual.lean#L313-L326) proves `density_bound`. Divide by \(t^3\), or use `WeightedRankLE.full` directly for full support.
3. The exponential of the exponent at \((\log t,\log t,\log t)\) is the asymptotic rank of the ordinary tensor by `ordinary_rank`. [Consequences.square_rank](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean#L32-L34) identifies this with \(t^{9/4}\). The [scope statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/107.md) separately describes the division-free circuit theorem.

In the distinct-token encoding, two \(t\times t\) input tables use \(2t^2\) tokens, and the \(t^2\) public target tokens are always present. Every setting of the input bits occurs. Only the answers at those targets are needed. Thus a solver of all rows with at most \(P\) separated products per worker must satisfy
\[
 P\ \ge\ \frac{t^{9/4}}{3t^2} = \frac{N^{1/8}}{3^{9/8}}.
\]
For uneven loads this bounds the average and hence the maximum. If a compilation instead costs \(R\le N W^c\), the exponent for \(W\) is \(1/(8c)\). A single local lookup or real-valued state can encode many products. A product count requires an actual compilation bound.

## 2. A Boolean use of weighted rank

For sets \(S,T\) of active entries in the two input tables, suppose
\[
 F_z(S,T)=\sum_{\ell=1}^R f_\ell(S)g_\ell(T)c_\ell(z),\qquad
 F_z(S,T)\ne0\ \Longleftrightarrow\ (S\times T)\cap E_z\ne\varnothing.
\]
The functions \(f_\ell,g_\ell\) can be nonlinear. Restrict to \(S=\{x\},T=\{y\}\). All off-support entries vanish. On the matching support define \(w_{abi}=F_{(a,b)}(\{(a,i)\},\{(i,b)\})\). These values are nonzero. Equation (1) now applies. Only this singleton correctness is needed. There can even be false negatives on a fraction \(1-\rho\) of the matching singletons at cost \(\rho\) in the bound, provided there are no off-support false positives.

A quotient \(P_z/D_z\) with a defined nonzero denominator can be compared for *equality* to a public \(\theta_z\) by taking \(P_z-\theta_z D_z\). If each has a separated decomposition, their term counts add. A zero test on \(P_z/D_z\) costs the numerator alone. On the other hand, a strict sign test on singleton pairs costs at most ten terms, since
\[
 1-2\big((a-r)^2+(i-j)^2+(b-s)^2\big)>0 \iff E_z(x,y)=1 .
\]
This example only solves the singleton promise. The next argument uses all subsets.

## 3. Integer signed thresholds with three inexpensive matching entries

Suppose that for each output \(z\), an integer-valued score
\[
 F_z(S,T)=c_z+\sum_{x\in S}u_z(x)+\sum_{y\in T}v_z(y)+
                  \sum_{x\in S,y\in T}A_z(x,y)
\]
is strictly positive precisely on a hit, for **every** pair of subsets. All coefficients are integers. Independent positive rescalings for different \(z\) are allowed before applying the theorem. Let \(R\) be the rank of the **joint** tensor \(A_z(x,y)\) over a characteristic-zero field. No rank charge is imposed on the first three terms. For \(t\ge3\), choose any three different edges \((x_i,y_i)\in E_z\). Write
\[
 L_z=\sum_{i=1}^3 A_z(x_i,y_i)-3 .
\]
Then \(L_z\ge0\), and
\[
 \boxed{\quad R+\sum_z(4L_z+7)\ \ge\ t^{9/4}.\quad} \tag{2}
\]
In particular \(R=\Omega(t^{9/4})\) when the average of \(L_z\) is \(o(t^{1/4})\). Only the three least expensive matching entries per output need be considered. At the minimum \(L_z=0\), the NO scores away from the chosen endpoints are exactly zero.

**Step 1. Force a short interval on NO inputs.** Fix \(z\) and omit the six endpoints from the available rows and columns. For any NO pair \(S,T\) write \(F=F_z(S,T)\). Let \(p_i\) and \(q_i\) be the gains from inserting \(x_i\) alone or \(y_i\) alone. The relation is a partial matching. Inserting all three left endpoints alone preserves NO, so \(\sum p_i\le-F\). The same holds on the right. Inserting a matched pair gives \(1\le F+p_i+q_i+A_z(x_i,y_i)\). Sum over \(i\) to get \(3\le F+\sum_i A_z(x_i,y_i)\). Thus \(-L_z\le F\le0\). Taking the empty base with two anchors gives \(2\le A_{11}+A_{22}\) for any two distinct matching entries. At most one matching coefficient is nonpositive. See [ThreeHits.lean](ThreeHits/ThreeHits.lean).

**Step 2. Bound the number of contaminated rows.** Choose a uniform subset \(V\) of the remaining columns. Among the remaining rows let \(U(V)\) consist of those whose matched column is absent, including all rows with no mate. For every \(U'\subseteq U(V)\) the score lies in \([-L_z,0]\). Subtract its minimum from its maximum over \(U'\) to find
\[
 \sum_{x\in U(V)}\left|u_z(x)+\sum_{y\in V}A_z(x,y)\right|\le L_z .
\]
If a remaining row has a nonzero off-matching coefficient at a remaining column \(y\), the row is eligible with probability at least \(1/2\), independently of inclusion of \(y\). Toggling \(y\) gives a difference of magnitude at least one, so the expected contribution is at least \(1/4\). At most \(4L_z\) rows are contaminated. See [OffRows.lean](OffRows/OffRows.lean).

**Step 3. Repair the support exactly.** Retain every nonzero matching coefficient and replace any zero on the matching by one. Zero all off-matching entries. At fixed \(z\) the difference is supported on the three omitted rows, three omitted columns, at most \(4L_z\) contaminated rows, and at most one more row. Each row of the difference, multiplied by the indicator of \(z\), costs one separated product. Charge columns after removing the rows already paid for. The resulting tensor has full matching support, so (1) gives (2). If the three smallest entries are chosen, they include any nonpositive coefficient, and \(+7\) improves to \(+6\).

**Scope.** The unit of measurement matters. A log-bit representation can allow \(L_z\) polynomially larger than \(t^{1/4}\). For instance \(H\cdot\#\mathrm{hits}-H/2+|S||T|\) is correct for even \(H>2t^4\), despite every off-matching entry being nonzero. Also, an arbitrary local function of a mixture of sketches of \(S,T\) need not be affine in each set. A proof that relies on (2) must justify both the mixed-degree condition and the precision cost.

## 4. Parameters and the previous compiler

For \(N=2tn+t^2\), the [rectangular formula](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/107.md#scope) gives the exponent of separated arithmetic products relative to \(N\).

| Power-law dimensions | Exponent of total rank | Excess over \(N\) in the exponent |
|---|---|---|
| \(t=N^{\alpha+o(1)},\,n=N^{1-\alpha+o(1)},\ 0<\alpha\le1/2\) | \(1+\alpha^2/(4(1-\alpha))\) | \(\alpha^2/(4(1-\alpha))\) |
| \(t=N^{1/2+o(1)},\, n=N^{\beta+o(1)},\ 0<\beta\le1/2\) | \(1+(\beta-1/4)_+^2/\beta\) | \((\beta-1/4)_+^2/\beta\) |

With additional padding and \(t=n=N^{\gamma+o(1)}\), the ordinary arithmetic rank is \(N^{9\gamma/4+o(1)}\). Below \(\gamma=4/9\) there is polynomial slack for fixed-block arithmetic constructions. At equality there is only an exponent statement, which by itself gives neither polylog overhead nor an attention compiler. Padding with identical symbols in a position-free model cannot provide independently addressed workers.

The implication in [BMMBreak §2](../AB/BMMBreak/REPORT.md) is compatible with \(9/4\). The earlier interpretation that balanced BMM had to be abandoned is withdrawn. The missing step for Track A is a bound on joint separated cost for the actual rounded and locally decoded transformer, or a different way to control mixed states. In particular, neither (1) nor (2) implies that every signed sum of arbitrary worker functions has large width.
