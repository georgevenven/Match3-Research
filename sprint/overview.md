# Match3 at a quartic modulus

**Research notes for independent review · 14 December 2026**

On \(N\) input symbols in \(\mathbb Z_{N^4}\), the bit at row \(i\) asks whether some \(j,k\) give \(x_i+x_j+x_k=0\). The main model allows index reuse, has exactly \(N\) rows with no positions, and measures \(W=mpHD\) using width, word precision, heads and depth. Statements with more general read counts specify their own parameters.

**Open question.** The results here do not establish a polynomial lower bound for every unrestricted constant-depth transformer at this modulus. No construction in these notes achieves \(N^{1/2-\epsilon}\) for a fixed positive \(\epsilon\) on every input. A lower bound for a special case needs its hypotheses even if its exponent agrees with a general upper bound.

[Sanford, Hsu and Telgarsky, Appendix C.5, Conjecture 19](https://proceedings.neurips.cc/paper_files/paper/2023/file/73bf692447f174984f30499ec9b20e04-Paper-Conference.pdf#page=23) presents a heuristic for a polynomial obstruction across moduli. It does not specify a square-root exponent. A result only for \(M=N^4\) would address this regime. A statement about all \(M\) has a different quantifier.

## Where to start

| Question | What the draft establishes | What remains outside the proof |
|---|---|---|
| How small can a solver be? | [Four deterministic passes](four_pass.py) with \(O(\sqrt N\log N)\) cost, and [two randomized passes](two_pass.py) with \(\widetilde O(\sqrt N)\) cost and a detectable failure option | The implementations and mathematical arguments have no end-to-end Lean verification. |
| Can dimensions and head count grow when scores are arbitrarily selective? | [Piecewise rational sender functions](piecewise.md) give a two-layer square-root exponent for a scalar input embedding with up to six fixed ReLU layers of width \(O(W)\), under the stated external grid and range bounds. | A freely chosen embedding table, a binary expansion supplied at the input and internally rounded weights need separate arguments. |
| What if the input is a binary expansion? | [Digit restrictions](binary.md) allow logarithmic query-key dimension with unbounded scores on a receiver-dependent subset of sender digits. Under the stated small residual condition a sublogarithmic subset gives the two-layer square-root exponent, and any fixed fraction below half gives a positive power. | Dense large coefficients on every digit can defeat the rank argument. The [underlying criterion](cross_rank.md) is on the unnormalized weights and score differences between two alphabets. |
| Can the bound be uniform over growing depth? | [Scalar keys on a common grid](uniform_grid.md) give an additive cost over layers. A span of at most \(N\) grid steps gives a square-root exponent up to logs, even at logarithmic depth, with no score-spread bound. | A polynomial number of grid steps can exceed \(N^2\). Many independent query directions can also exhaust this bound. |
| How far does the depth bound extend? | [Residue constraints](residue_span.md) handle any polynomial key grid with moderate spread. [A frequency window](window.md) removes the spread bound when there are few shared cut values. | The window proof by itself pays separately for each threshold, and the common denominator hypotheses are substantive. |
| Which results survive internal rounding? | [Few score levels](score_levels.md) uses exact level indicators and explicitly handles both conventions under separate payload hypotheses. | Few levels per query is stronger than a word-length bound. |
| What about an arbitrary embedding in small dimension? | [Deterministic query features](opposite.md), [shared sender features](sender_groups.md), [shifted weights](shifted_groups.md) and [three-dimensional partitions](vertical.md) study two layers with arbitrary spread. | The dimension, randomness and spacing hypotheses differ. These proofs use repeated symbols. |
| What about several layers with externally rounded real means? | [Interactive simulation](interactive_depth.md), [vector queries](vector_depth.md), [scalar scores](rational_depth.md), [grid keys](grid_depth.md), [polynomial curves](curve_depth.md) and [one general layer](checkerboard.md) state different sufficient restrictions. | Fixed-depth exponents must not be extrapolated to a growing number of layers without checking constants. |

## Arithmetic matters

The [numerical audit](numerics.md) gives explicit counterexamples, sufficient transfer inequalities and a regression test for the two-layer copy heads. The matrix model applies a scalar primitive separately to each head and value coordinate. Head results are then summed before a local map. Let \(Q_S(u)=\lfloor Su\rfloor/S\), with \(S=R^{192}\) in the source. For a row with scores \(t_j\) and values \(v_j\), the two primitives are

\[
 \mathrm{outputGrid} = Q_S\!\left(\frac{\sum_j e^{t_j}v_j}{\sum_j e^{t_j}}\right),\qquad
 \mathrm{fixed} = \sum_j Q_S\!\left(Q_S\!\left(\frac{E_j}{\sum_i E_i}\right)v_j\right),
 \quad E_j=Q_S(e^{t_j}).
\]
In the second definition the source code uses total division, so a vanishing denominator gives zero. Even with equal scores and all values one the two expressions need not agree. With three rows and \(S=2^h\) for positive integer \(h\), the first returns one and the second returns \(3\lfloor S/3\rfloor/S<1\). A threshold at one distinguishes them at every such precision. A lower bound for one convention does not automatically cover the other.

## Evidence and review status

The proofs are research drafts. Independent AI-assisted adversarial reviews are useful checks, not peer review. The newer claims require checking against their exact hypotheses. Start with the two-layer and depth-uniform arguments, then inspect [curvature](curvature.md), [rational interpolation](rational_depth.md) and [communication](interactive_depth.md), which supply their main imported lemmas. Finite checks exercise edge cases. They do not establish asymptotic correctness.

[Transfer](transfer.md) separates the formal Boolean-to-witness and reporting results from their attention realizations. The three [standalone Lean files](../work/standalone/README.md) for transfer and reporting check specified reductions and finite lemmas. They do not certify the full mathematical lower bounds. See [README](README.md) for the module list, verification commands and dependency versions.
