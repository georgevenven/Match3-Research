# One layer of sliding-window triadic attention

For one receiver, draw an edge between each pair of sender positions that any head is allowed to combine. If two disjoint sets of $k$ positions have **no edge between them** and the receiver is outside both, a single layer with $h$ scalar normalized reads of $p$ bits each needs

$$k \le 256hp.$$

This covers position-dependent scores, arbitrary pair values, positive total denominators, exact real softmax followed by monotone scalar quantization, and arbitrary decoding of the rounded reads at that receiver. The allowed edge sets are public. Per-coordinate masks may differ. A fixed public superset also works if each individual pair determines its own contribution locally. All bounds below concern exact deterministic answers in the worst case.

## A public gap costs no communication

Take the all-output Boolean Match3 problem modulo $M=N^4$, with $N\ge4$. Give the public receiver token $1$. At the $i$th private position of Alice, put $i+2$ if $a_i=1$, and $1$ otherwise. At the corresponding private position of Bob, put $M-1-(i+2)$ if $b_i=1$, and $1$ otherwise. Indices start at zero. Fill every other position with $1$.

A witness at the receiver must use exactly one low and one high token. The required low token is at least $2$, so a filler never works. The two indices must agree. This proves equivalence to set intersection, including when repeated indices are allowed. The argument permits public row positions and any fixed permutation of this layout.

Each permitted sender pair sees at most one private input. Its contribution can be assigned to one party, including the arbitrary case of a pair of public tokens. The numerator and denominator therefore have separate sums $A(a)+B(b)$ and $C(a)+D(b)$. A threshold test on the ratio at $s$ becomes the one real comparison

$$A(a)-sC(a) \ \ge\ sD(b)-B(b).$$

Binary search on the attained ordered outputs of a monotone quantizer uses at most $p$ comparisons. Equality at a cut is handled by ordering actual preimages on this finite family. The [comparison-tree lower bound](../../work/GT.lean) and [quantizer simulation](../../work/RatioProtocol.lean) give the displayed bound. No bit encoding of those four real numbers is needed.

For the common pair mask $\lvert j-l\rvert\le w$, place $k=\lfloor(N-w-1)/2\rfloor$ private positions on either side of $w$ public fillers, with the receiver first. The nearest private positions are $w+1$ apart. Hence for $0\le w<N$,

$$\boxed{N \le w+2+512hp}.$$

In particular $h=Hm$ for $H$ heads returning $m$ scalar coordinates each. At $w=\lfloor\sqrt N\rfloor$, the read budget remains linear. Conversely $hp=o(N)$ requires $w=N-o(N)$, a stronger conclusion than a boundary-token exchange argument gives.

## Internal rounding

For a fixed-grid implementation, assume each allowed pair supplies an integer mass of magnitude at most $2^p$. After the denominator totals are known, it supplies $m$ integer contributions per head with the same bound. Sender-local truncations and arbitrary functions of the public denominators are allowed. Let $b=p+2\lceil\log_2 N\rceil+2$. Every half-sum is a signed integer of magnitude at most $N^2 2^p$, so $b$ bits suffice.

In the first round each side sends its $H$ mass sums. In the second it sends its $Hm$ contribution sums. The receiver can decode exactly. By the [two-round transcript bound](../../work/Transcript.lean), $k\le 2H(m+1)b$. [Protocol.lean](Protocol.lean) proves the resulting bound in `lower_linear_sq` for both index conventions,

$$N\le w+2+4H(m+1)(p+2\lceil\log_2 N\rceil+2).$$

This proof charges actual tick sums. An alphabet of $2^p$ arbitrary real numbers does not automatically supply the assumed magnitude bound in tick units.

## Which windows does this address?

| Window at the query | One-layer consequence |
| --- | --- |
| $\lvert j-l\rvert\le w$, either sender anywhere | The public-gap inequality above. |
| Both senders within radius $w$ of the query | At an endpoint even one invisible token can change the answer. Exact all-output computation needs $w\ge N-1$ in the pure local model. |
| One sender from a common set of $s$ positions, the other global | Use the remaining positions for both private blocks. Then $N\le s+2+512hp$. A union of different short arms uses the size of their union. |
| Rectangular query-local masks with a common short arm | Apply the previous row to the short arm. If the whole layer is local, the invisible-token argument is also available. |

For the invisible-token argument, hold the target at $1$ and another visible or invisible position at $2$. Change just the unseen token from $1$ to $M-3$, keeping every other token equal to $1$. The target bit flips in both index conventions.

**Scope of the compute claim.** Explicit enumeration of the complete ordered pair strip costs $N[N(2w+1)-w(w+1)]$ pair visits for all queries when $0\le w<N$. For sublinear read budget the inequality forces $\Theta(N^3)$ such visits. It does not give a cubic runtime lower bound against factored evaluation, a different sparse graph, preprocessing, additional communication layers, or repeated computation. In particular it does not separate trained loops from chain-of-thought.

## Sources and verification

[Sanford, Hsu and Telgarsky, Theorem 18](https://arxiv.org/pdf/2306.02896#page=27) give a full third-order attention construction with one head and dimension five. [Fast and Simplex, Section 3](https://arxiv.org/pdf/2507.02754#page=5) studies rectangular windows and a multilayer architecture with interleaved attention. Its two window dimensions are different from the sender-distance strip.

[RealPairs.lean](RealPairs.lean) proves the arbitrary-mask separation lemma and the exact normalized-read bound. [RealWindow.lean](RealWindow.lean) proves `real_window_lower` using the quartic tags in [Embedding.lean](Embedding.lean). The [finite checks](check.py) independently enumerate small instances and ordered pairs. See the [replay guide](../../docs/reproduce.md).
