# A first-layer constraint on unrestricted quartic Match3

**Claim.** For every sufficiently large \(N\) there is a distribution on length-\(N\) inputs of distinct residues modulo \(N^4\) for which every answer is no. Every deterministic position-free solver correct on *all* inputs has, with probability \(1-2^{-\Omega(\sqrt N)}\) on this distribution, \(N\) distinct states immediately after layer one, provided the layer's communication parameter \(h=o(\sqrt N)\). This holds for every positive depth, for either index policy. One may replace little-oh by a sufficiently small absolute constant times \(\sqrt N\).

The state includes everything retained by the row. Later maps must treat equal states equally. In the checkpoint model there is no positional signal or hidden skip path. For exact means and monotone \(p\)-bit rounding per head coordinate take \(h=2Hmp\). For the grid rule with individual exponential and weighted-summand ticks of magnitude at most \(2^p\), take \(h=4H(m+1)(p+\lceil\log_2 N\rceil+2)\).

This rules out guaranteed merging of even one pair on all no-instances at low first-layer cost. Copying the original symbol in \(O(\log N)\) bits already avoids merging. The result supplies no polynomial lower bound on the full product.

## A probability bound for one pair

Freeze the two queried symbols. Suppose the remaining rows split between two parties holding \(r\)-bit inputs \(a,b\), and any nonempty intersection forces the two final answers to differ. With all later layers shared, equality of the two first states certifies disjointness. Write \(E\) for this equality event.

An exact mean is \((A+B)/(C+D)\), where one side knows \(A,C\) and the other \(B,D\). Any threshold is one real comparison. Binary search on the ordered finite set of possible outputs gives the two first states in at most \(h\) comparisons. On disjoint inputs chosen independently per bit from \(00,01,10\) with equal probabilities,

\[
\Pr(E)\le 100^h (16384/19683)^{r/9}.
\]

Indeed on an \(a_0\times b_0\) rectangle the accepted count \(z\) satisfies
\(z^9\le16^r(100^9)^h(a_0 b_0)^5\). Apply the checkpoint's median split to the *accepted* pairs. An accepting leaf is entirely disjoint, hence has at most \(2^r\) entries by injectivity of bitwise union, and a rejecting leaf contributes zero. At the root \(a_0=b_0=2^r\). The comparison argument builds on [Chattopadhyay, Lovett and Vinyals](https://doi.org/10.4230/LIPIcs.CCC.2019.14).

For the grid rule first exchange both sides' denominators and then their weighted sums for each of the two queries. The transcript costs at most \(h\) bits. Accepting rectangles contain at most \(2^r\) pairs each, giving \(\Pr(E)\le2^h(2/3)^r\).

## An input where every pair admits that test

Take \(d=\lceil\sqrt{N/1080}\rceil\). Use vertices \((c,v)\) with three colors \(c\bmod 3\) and positions \(v\bmod 15\). Between different colors draw a link \(u\to v\) when the position difference is in \(S=\{1,2,4,8\}\). No reverse link exists and no three steps sum to zero. Thus every triangle has a unique vertex with two outgoing links. Conversely each edge of step \(s\) is opposite such a center at the tail position minus \(s\) in the third color, since \(2S=S\). It is the only such center, since the only sums of two steps that belong to \(S\) double one step. The graph has 360 links.

Each vertex has \(3d\) labels \((\ell,t)\) with \(0\le\ell<d\) and \(0\le t<3\). Each center and index has its own control pair \(a_{u\ell},b_{u\ell}\). For every link \(u\to v\), index \(\ell\), and label \(j\) at \(v\), create a possible row. Its label at \(u\) is \((\ell,0)\) if enabled and its control bit is 1. Otherwise it is \((\ell,1)\) for head color \(c_u+1\), and \((\ell,2)\) for head color \(c_u-1\). Use control \(a\) in the first case and \(b\) in the second. Enablement is a fixed mask specified below. Take the first \(N\) of the \(1080d^2\) slots ordered by \(\ell\) first. All slots for the first \(\lfloor d/2\rfloor\) indices exist for large enough \(N\).

Orient the same edges cyclically by color for arithmetic, independently of the links. Number the \(45d\) labeled vertices of each color from 1. An address is its number times \(R^c\), \(R=135d+1\). The input row is the address at the cyclic tail minus that at the cyclic head, modulo \(N^4\). All rows are distinct even when controls intersect. Each directed difference identifies its endpoints, since its signed digits are unique. Three differences vanish exactly when they form a triangle on labeled vertices. Indeed the absolute sum is less than \(N^4\) for large \(N\), and all signed digit sums are strictly between \(-R\) and \(R\). Balance forces one edge of each cyclic type, then equality of the two labels at each vertex. In particular no repetition is possible. At the link center the two incident labels can agree only at \((\ell,0)\) with both controls true. Draw all control pairs independently from the three disjoint choices. Every resulting input has zero matches.

## Separating the supports

At a center there are \(12d\) possible destinations on each side, counting the four steps and \(3d\) head labels. Give each destination a binary codeword of length \(4q\) where \(q\) is the least power of two with \(q^2\ge12d\). Write its number as two base-\(q\) digits. Concatenate their two length-\(q\) Walsh parity words and then their complements. For any two distinct destinations at least \(q/2\) coordinates are 1 for the first and 0 for the second, by pairing parity inputs that differ in one nonzero coordinate of the digit difference.

Use blocks of \(8q\) controls within the first \(\lfloor d/2\rfloor\) indices. In the first half enable the cyclic-out side by its code and the other side unconditionally. Swap sides for the second half. Repeat whole blocks and disable unused slots. Each potential opposing pair is enabled together on at least half of each block. Two distinct opposing pairs differ in an arm, giving at least \(q/2\) indices per block that enable the first pair without the second.

For any two rows fix the unique center \(w\) opposite the first. Freeze every control pair off \(w\), and if the second row has link tail \(w\), freeze its **entire control pair** too. This fixes both row symbols. All remaining controls at \(w\) are still independent. If the second row also has center \(w\), its supporting pair differs from the first. Otherwise it cannot be activated by varying controls at \(w\), since it either has a different opposing center or is itself an incident link whose whole control pair was frozen. Choose
\[
r=\left\lfloor\frac{\lfloor d/2\rfloor}{8q}\right\rfloor q/2-1=\Omega(\sqrt N)
\]
indices enabling the first pair and excluding the second when necessary. Freeze all other pairs to disjoint choices. This choice of indices depends only on variables already frozen. On the remaining \(r\) pairs we can now vary both sides arbitrarily. They affect separate input rows. The first answer is exactly intersection and the second is always no. This proves the needed property on every conditional section. Average the preceding probability bound and take a union bound over fewer than \(N^2\) row pairs.

**Verification scope.** `OneSided.lean`, `FirstState.lean`, `GridRare.lean` and `UnionBound.lean` check the comparison, persistence, transcript and finite counting lemmas. The graph-to-input construction and application of the lemmas above are a mathematical proof outside Lean. `all_states.py` checks the finite graph, arithmetic, code distances and adversarial variants. No checkpoint files are changed.
