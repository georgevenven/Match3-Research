# Where rounding happens and which results survive it

The order of arithmetic is part of each claim. This note records the comparison against the definitions in `work/PosFree.lean`, `FullHead.lean`, `RealHead.lean`, `Grid.lean`, `GridReplication.lean` and `TraceWords.lean`. The standalone tests are [numeric.py](numeric.py). The ordinary mathematical symbol for a floor below is a signed floor, including on negative products.

## 1. The two models

Write \(Q_S(u)=\lfloor Su\rfloor/S\). In the source definitions \(S=R^{192}\). Let \(t_j\) be the score at sender \(j\), \(v_j\) its scalar value, \(w_j=e^{t_j}\), \(Z=\sum_j w_j\) and \(\mu=\sum_j w_j v_j/Z\). In both models the projections and score dot products are evaluated exactly. The output of one head coordinate is determined as follows.

| Operation | `outputGrid`, or `RealHead` | `fixed`, or `FullHead` |
|---|---|---|
| Exponential | \(w_j\) | \(E_j=Q_S(w_j)\) |
| Normalize | \(w_j/Z\) | \(p_j=Q_S(E_j/\sum_i E_i)\) |
| Weight the value | \(w_jv_j/Z\) | \(Q_S(p_jv_j)\) |
| Sum over senders | \(Q_S(\mu)\) | \(\sum_j Q_S(p_jv_j)\) |
| Combine heads | Exact addition | Exact addition |

The fixed primitive uses total division, so if all \(E_j\) vanish it returns zero. For integer values the product floor has no further effect. Neither primitive applies a floor after summing the heads. The arbitrary local map can of course perform its own operations on that sum.

The external affine-grid proofs generalize the left column to a mesh \(\epsilon\) and offset. They may assume a bound on the value range divided by \(\epsilon\). The rational-cut proofs impose the separate arithmetic hypotheses at the head of each theorem. `TraceWords.Fits` together with \(\#\mathcal S\le2^p\) bounds an alphabet of stored scalars in matrices, states, projections, logits, head outputs and their sums. It neither bounds the number of bits in a rational representative nor measures the intermediate ticks for unnormalized masses and per-sender products. A set of two scalars can have an arbitrarily small separation or an arbitrarily large range. Even a single logit can have an exponential of enormous bit length. A common polynomial denominator does not follow from a bound on alphabet size.

## 2. Tests that distinguish the models

* **No underflow required.** For three identical zero scores and all values one, the two answers are \(1\) and \(3\lfloor S/3\rfloor/S\). The second is strictly smaller for every binary \(S\), including \(2^{192L}\). A test for equality with one distinguishes them at arbitrary precision.
* **Order reversal.** Take \(S=2^{192L}\), \(L\ge1\). Three equal positive weights and values two give \(\mu=2\) and fixed output \(2-2/S\). Weights \((2,1,1)\) with values \((2,2-4/S,2)\) give \(\mu=2-1/S\) and fixed output exactly \(2-1/S\). The fixed output increases as the exact mean decreases. Thus a monotone decoder of the exact mean cannot generally simulate this primitive.
* **Score shifts.** With two equal zero scores and values one, both primitives output one on an even binary grid. Shifting both scores to \(-267\) on \(S=2^{384}\) underflows the fixed masses. The exact mean remains one. A proof shifting all scores by a receiver-dependent constant has to justify that step in the fixed model.
* **Replication.** Replicating every sender \(k\) times preserves the exact mean. In the fixed model it keeps the exponential mesh \(1/S\) and changes the two subsequent meshes to \(k/S\) on the compressed input, since \(kQ_S(z/k)=\lfloor zS/k\rfloor k/S\). With weights \((1,1/3)\), values \((1,0)\), \(S=4\), \(k=2\), the original answer is \(3/4\), the replicated answer is \(1/2\), and changing the entire original grid to \(S=2\) gives \(1\).
* **Rounding the sum of heads.** With two senders and input bits \(a,b\), give the first head scores \((2a,1+2b)\), values \((1,0)\), and the second scores \((1+2a,2b)\), values \((0,1)\). On equal inputs the sum of the exact means is \(2/(1+e)<2/3\). On unequal inputs it is \(1/(1+e^3)+e/(1+e)>2/3\). Thus a single threshold after adding both ratios has crossing acceptance sets. It cannot be replaced by a single comparison between one Alice scalar and one Bob scalar. The usual protocol compares each head separately.

## 3. When transfer is justified

Let \(V=\max_j |v_j|\), \(\Delta_v=\max v-\min v\), and \(I=0\) if all values are integers, \(I=1\) otherwise. Suppose \(\sum E_j>0\), for instance if \(Z>N/S\). For the fixed head \(Y\),
\[
          |Y-\mu|\le \frac{N}{S}\left(\frac{\Delta_v}{Z}+V+I\right).
\]
Indeed \(\mu_E=\sum E_jv_j/\sum E_j\) lies in the value interval and
\[
          \mu-\mu_E=Z^{-1}\sum_j(w_j-E_j)(v_j-\mu_E).
\]
The normalization floor costs at most \(NV/S\) and the product floor at most \(NI/S\). For the difference from `outputGrid` add \(1/S\). With \(k\)-fold replication replace \(V+I\) by \(k(V+I)\) in the comparison to \(\mu\). A network transfers by induction if every local map, including the output decision, stays constant throughout the corresponding perturbation boxes around the reference raw sums on reachable inputs. Sum the error bounds over the heads writing to each coordinate. This is a sufficient condition. Without an explicit argument about the decision, numerical closeness alone does not imply equal answers.

For the constructive routing heads there is a more direct guarantee. Suppose \(c\ge1\) senders have score zero and all other scores are at most \(-C_0\), with \(S=2^{C_0}\) and \(C_0\) a positive integer. Let \(T\) be the sum of the selected integer values, all values in \([0,V]\). Then for \(4N^2(V+1)<S\), either head output \(Y\) satisfies \(|cY-T|<1/4\). On the fixed grid every off-target mass vanishes and \(Y=T\lfloor S/c\rfloor/S\). For the other head the total off-target mass is less than \(N/S\). Multiplying by \(c\) bounds its contamination by \(NV/S\), and the final floor adds at most \(N/S\). Nearest-integer decoding therefore recovers \(T\) if \(c\) is known. If the selected values are all the same integer, rounding \(Y\) to nearest recovers that integer even without \(c\). Taking the bare floor can lose one at an integer boundary.

A final layer also admits separate communication proofs. At an externally rounded coordinate a cut is a comparison of two signed subtotals after clearing the positive denominator. On a fixed grid with \(p\)-bit integer masses and product ticks, the parties first exchange total mass, then evaluate their own product floors using that shared denominator and exchange coordinate sums. This costs \(O(H(m+1)(p+\log(2N)))\) bits at one public query. This sufficient tick hypothesis is stronger than an alphabet bound. Neither argument authorizes replacing one primitive by the other earlier in the network.

## 4. Execution audit

The [two-layer randomized construction](two_pass.py) and [four-layer deterministic construction](four_pass.py) use explicit equality or cell selection with integer values. Their estimates have slack for nearest-integer decoding under both conventions. An independent audit located a missing simulation of the equality-copy heads and a coordinate cap that counted the bin code but missed \(C_0(M-1)^2\) in the former implementation. The repaired simulator executes both copy heads, includes this term and the linear term in its bound, and supplies the local maps only their decoded input channels and the permitted public constants. The original word budget already included \(M^2\). Suite 9 includes negative controls that reject the old bound and detect bypass of the copy outputs.

Direct small instances evaluate the full head matrices or enclosing intervals. Larger stress runs use grouped sums for selected routing heads. The logs distinguish these checks. The arithmetic arguments apply at the indicated grid sizes. No conclusion about general-purpose floating point, such as IEEE binary64, follows. The simulators supply finite evidence alongside mathematical proofs and do not constitute end-to-end Lean proofs of either network.

