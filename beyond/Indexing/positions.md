# Arbitrary fixed sender biases, including causal ALiBi

A softmax layer can prefer any prescribed positions, with a different preference for each head. The linear communication bound survives if the preference is a fixed additive bias on the **sender** score. It may be arbitrarily large and specified by arbitrary real numbers. This includes either sign of a linear relative bias on a causal mask. The proof also allows the grid to depend on the receiver's absolute position.

## 1. The result

In the models of [one bidirectional pass](README.md) and [one causal pass](../Inference/README.md), allow first-pass scores
$$
 s_h(i,j)=q_h(x_i)\cdot k_h(x_j)+b_h(x_i,i)+\ln\psi_h(j),
 \qquad \psi_h(j)>0.
$$
The symbol tables and positional multipliers are fixed before the input and the model's random tape. In the two-list model a symbol includes its list tag. Values depend only on the sender symbol. Each head uses the exact normalized mean on its mask, then applies a coordinatewise affine-grid floor. Receiver grids may depend on symbol, position, head, coordinate and public tape. In each grid's mesh units let the value range be at most $N^a$ and any distinct values be separated by at least $N^{-a}$, for a fixed $a\ge1$. Set
$$
 u=a+4,\quad a'=1000u^2,\quad g'=\log_2(256(a'+4)).
$$
Suppose $H m\le\log_2 N/(2g')$, where $H$ counts heads and $m$ bounds key and value dimensions. We keep the other hypotheses of the respective models. In particular the input can use repeats and the later computation is measured in transmitted bits and real comparisons.

**Theorem.** For $M=N^2,N^4$, and also for $M=N$ when the first dimensions and head count are fixed, all the following one-query lower bounds hold.

* The late pair-sum query after the bidirectional pass has cost $C=\Omega(N)$ on fixed addresses, including for two lists. At $M=N^2,N^4$ with arbitrary $s$-bit joint advice the bound is $(s+1)(C+1)=\Omega(N)$.
* Bidirectional Match3 at a designated row has the same linear bound without advice.
* At the last symbol of a causal sequence, deciding if $x_i+x_j+x_N=0\bmod M$ for some $i<j<N$ has $C=\Omega(N)$ after layer one through position $N-1$. At $M=N$ the same holds for ordered Count3 modulo $N$, with index reuse allowed and either including or excluding position $N$ as a partner. In the two-layer generated-token model this gives $(T+1)w=\Omega(N)$ with $w$ the total returned bit budget of the two layers per step, including the initial target step.

The spacing assumption can also be removed under the additional dimension restrictions of [Section 7](README.md#7-without-any-separation-of-values). For the causal result the same restrictions suffice. In particular no spacing is required at fixed dimensions and head count.

An ALiBi term $-\alpha_h(i-j)$ gives $\psi_h(j)=e^{\alpha_h j}$ and a receiver-only term that cancels. An arbitrary bias depending jointly on the two positions is outside the theorem. For instance, a bias concentrating on the sender exactly half a prompt behind a receiver can copy an entire private half into the other half in parallel. The present simulation would then fail.

## 2. A selection lemma for arbitrary positive weights

The following distribution depends only on a list of weights. In particular it does not depend on the symbols in a later query, the floor, or the ratio of the two symbol weights under comparison.

Set
$$
 m_0=2\lfloor N^{1/50}/2\rfloor,\quad
 d=\lceil60u\rceil,\quad K_0=8u,\quad \gamma=N^{-K_0},\quad
 \sigma=N^{-K_0d},\quad \varepsilon=N^{-4a'-12}.
$$
Take at least $\lfloor N^{1/10}\rfloor$ real weights in $[1,\infty)$, with largest weight $L$. Pin a position of weight $L$, setting it aside. For the remaining positions we can randomly select a subset with weight sum $X$ in one of two ways.

1. There are at least $N^{a+3}$ equiprobable sums, pairwise separated by at least $\sigma/2$.
2. We have $X=X_0+\sum_{i=1}^{m_0}d_i b_i$ for independent fair bits $b_i$, with fixed $X_0$ and some $D\ge\sigma$ satisfying
   $$
        D\le d_i\le (1+\gamma)D,\qquad d_i\le L.
   $$

**Proof.** First select greedily a chain starting at the smallest remaining weight and always taking the smallest available weight at least three times the current one. If its length is at least $\lceil(a+3)\log_2 N\rceil$, the subset sums of the chain are separated by at least $1/2$, by considering the largest differing term. Otherwise $O_a(\log N)$ intervals of the form $[v,3v)$ cover the list. Choose the most populated interval.

Think of each weight as a positive *increment* between two choices on a private set of positions, initially a singleton. All such supports are pairwise disjoint. The positive difference of two increments is another available increment on their union, by taking opposite choices on the two supports and then reversing both.

At stage $j=0,\ldots,d-1$ we have $N^{1/10-o(1)}$ or more disjoint increments in $[D_j,3D_j)$ with $D_0\ge1$. If some interval of length $\gamma D_j$ contains $m_0$ of them, choose these increments with independent fair bits. Taking $D$ as their minimum gives option 2. Otherwise reserve $m_0$ increments for this stage and set them aside. Sort the rest, in consecutive groups of $2m_0$, ignoring a short last group. In each group pair the first half with the second half in order. The resulting differences exceed $\gamma D_j$ since each paired interval contains at least $m_0$ increments. All but at most $2N^{1/20}$ groups have total width at most $D_j N^{-1/20}$, since their widths sum to at most $2D_j$. Discard the wider groups. This loses $O(N^{1/20+1/50})$ increments and leaves $N^{1/10-o(1)}$ usable differences. Use half-open intervals $[2^l\gamma D_j,2^{l+1}\gamma D_j)$ for $0\le l\le\lfloor\log_2(N^{-1/20}/\gamma)\rfloor$. This gives the next interval with
$$
 \gamma D_j\le D_{j+1}\le D_jN^{-1/20}
$$
at a cost of $O_a(\log N)$ in population. There are only constantly many stages. Every increment remains at most $L$ and every $D_j$ is at least $\sigma$.

If no cluster was used, at each stage choose an integer uniformly from $0$ to $m_0$ and turn on that many of the reserved increments in a fixed order. The choices at different stages use disjoint supports. At their first difference the sums differ by at least $D_j$, and all later differences total at most $3m_0D_j N^{-1/20}/(1-N^{-1/20})<D_j/2$. The $(m_0+1)^d$ sums have the required size and separation. Unused positions can always take fixed choices. $\square$

## 3. Rounding along the selected sums

Two symbols are assigned to the positions in this block. A selected position uses the first and an unselected one the second. At the pinned position always use the first symbol. Divide the symbol weights by the larger one and order the symbols so these weights are $1$ and $1-b$, respectively, with $0<b\le1$. Use grid units with integer cuts $0\le k\le U=\lceil N^a\rceil+2$ and $|v_i-k|\le U$ for either symbol. All other rows are fixed. The full signed sum, including the pinned position, is
$$
 F_k(X)=A_0+A_1 k+b(c-k)X,\qquad
 c=\frac{v_1-(1-b)v_2}{b}.                                         \tag{1}
$$
The total denominator, the negative of the coefficient of $k$, is at least $L$. The number $c$ need not be polynomially bounded. We claim
$$
 \mathbb E_X\,\#\{k:|c-k|\ge1/2,\ |F_k(X)|\le 8\varepsilon b U\}
 \le N^{-1/100+o(1)}.                                              \tag{2}
$$
Call such a test a hit. For the first distribution above, each $k$ can hit for at most one sum since $32\varepsilon U<\sigma/2$. Hence (2) follows by summing over $k$.

For the second distribution put $P=1+|c|+U$ and $\eta=\gamma/P$. If at least $m_0/2$ increments are in an interval of length $\eta D$, keep that many of them and condition on all other bits. Replace each kept increment by their minimum $D'$. With $l$ the number of selected bits among them, dividing the modified signed sum by $bD'$ gives
$$
              Q(k,l)=a_0+a_1 k+l(c-k).
$$
Every original hit has $|Q(k,l)|\le 8\varepsilon U/\sigma+m_0\gamma\le N^{-4u}$. With the kept bits all zero the true denominator is at least $L$. Turning on $l$ modified bits adds $b l D'\ge0$, so the modified normalized denominator is at least $L/(bD')\ge1$. The [integer-line argument](README.md#5-why-only-a-small-number-of-comparisons-need-repair) now gives at most $N^{o(1)}$ distinct pairs $(k,l)$. The argument uses $3UN^{-4u}<1$ and $24Um_0N^{-4u}<1$. Thus the maximal atom of a fair binomial distribution gives (2).

Otherwise pair the sorted lower half with the sorted upper half. Each pair difference exceeds $\eta D$. Condition on the **number** of selected bits in each pair. Except with probability $\exp(-\Omega(m_0))$, at least $m_0/8$ pairs have one bit selected, leaving independently fair orientations. Across all these orientations $X$ varies by at most $m_0\gamma D$. At most one integer $k$ can hit anywhere among them. Indeed $|b(c-k)|\le2U$, so a hit at one orientation gives
$$
 |F_k(X')|\le 8\varepsilon b U+2Um_0\gamma D<L/3
$$
at any fixed orientation $X'$. Two such cuts would contradict the denominator bound at $X'$. For this one $k$, switching a pair from the smaller to the larger increment changes $F_k$ in the same direction each time by at least
$$
 b|c-k|\eta D\ge \frac{b\gamma\sigma}{4U+3}>16\varepsilon bU .
$$
Here $P\le 1+|c-k|+2U$. Thus the hitting choices of orientations form an antichain. Their probability is $O(m_0^{-1/2})$ by the middle binomial coefficient bound. Indeed a uniform maximal chain in the Boolean cube meets an antichain at most once, and it contains each set of size $j$ with probability $1/\binom{m}{j}$ in dimension $m$. The exceptional probability contributes at most $(U+1)\exp(-\Omega(m_0))$. This finishes (2).

There is at most one exceptional integer with $|c-k|<1/2$. For a **fixed** cut one can use any other block in which the signed slope is nonzero and the unresolved interval has radius at most $8\varepsilon$ times that absolute slope. The probability is at most $O(m_0^{-1/2})$. For option 1 use $\sigma/2>16\varepsilon$. For option 2 use the antichain argument directly, since every increment is at least $\sigma>16\varepsilon$. This fixed-cut observation needs no weight difference at all. The estimates are uniform in the other rows. They can be added by linearity of expectation, including when the same block is used twice.

## 4. Assigning positions without changing the answers

Use [the bidirectional proof](README.md) with $a'$ in place of $a$ when choosing the feature spaces, rectangle thresholds, and transmission accuracy. Thus its $\varepsilon$ is exactly ours. Retain $U=\lceil N^a\rceil+2$ for the actual cuts. All the domination, near and far conditions concern the **symbol** weights alone, before multiplication by the position factors. These conditions are independent of positions.

**Bidirectional pass.** Use the private labels, references and alternatives of [Section 2](README.md#2-a-family-of-inputs) or the multiple queries of [Section 6](README.md#packing-many-sums-at-quadratic-modulus). Give each side half of the positions, respecting the list tags if present. Set aside the designated final position if applicable. Each private bit has a fixed address and either of two possible labels. All public positions on each side use its own references, extra copies of its occupied labels or the prescribed filler. Thus every potential extra match is excluded just as before. The choice of which labels to copy can depend on the private strings, and is made public at the cost of the summary. The extra positions and their symbols are fixed before the model tape.

**Causal pass.** Take Alice's region to be the first $\lfloor N/2\rfloor$ positions and Bob's to be the remaining positions through $N-1$. Only the direction from Alice to Bob needs a summary. Apply the same selection in that direction with Alice in $4L+[0,L)$ and Bob in $12L+[0,L)$, $L=\lfloor M/100\rfloor$. Complete the geometric selections for all heads and coordinates first. We can choose pivots on the **entire surviving Alice alphabet** before selecting the private pairs. In each near case include the prescribed base reference as in the bidirectional proof. Reserve one surviving sender label $j$ for Alice's filler and for the extra label in every ordinary-far case, including both lifted cases. In lifted far, $j\ne z_1$ since $L_j\le N^{-8(a'+4)}L_1<L_1$. Remove all these public labels and all references from the set of permissible private Alice endpoints. There are $O(rN^{0.8}+H+1)$ removals, where $r=\sum_h m_h$. These are negligible since the pre-removal sizes are $\Omega(N)$ or larger. In the lifted-near case of Section 7 take the whole surviving sender set for $Y$. All approximation bounds are uniform on these enlarged sets.

Choose a sum $z=16L+v$ by averaging as in the bidirectional proof. All public references are on the Alice side and every chosen Bob endpoint has its unique Alice partner outside the public labels. Take $3n+1$ distinct pairs with $n=\Theta(N)$ a sufficiently small multiple of four. Use the first $3n$ pairs for private alternatives as before. Use the final Bob endpoint for every unused Bob position. Its Alice partner never occurs. Fill unused Alice positions with a reserved Alice label. Put $x_N=-z\bmod M$ at the target. No public label participates in any solution. Thus strict Match3 computes non-disjointness and the ordered count is exactly twice the intersection size, even if the target itself is allowed as a partner. This gives the non-disjointness bit from Count3 modulo $N$ since $2n<N$. In particular we never duplicate an active private label to prove the counting result.

**Locations of the blocks.** In each sending region mark, separately for each head, the $\lfloor N/(16H)\rfloor$ largest positional multipliers in the region, breaking ties publicly. Choose the $n$ private positions outside the union of the marks. For a given head divide all its positional factors by the largest factor on its private sending positions. This common change of units is applied to the entire signed test for that direction. It gives private multipliers at most one and marked multipliers at least one.

Use disjoint blocks of $\lfloor N^{1/10}\rfloor$ positions from the appropriate marked sets. Reserve the following pairs of symbol choices for each head, coordinate and direction.

* In ordinary near, use the base reference $z_1$ with each pivot. When Section 7 uses $z_0$ as base, use it instead.
* In ordinary far, use each reference with the fixed extra sender label $j$ of that side. In the bidirectional case this is any one named active private label. In the causal case it is the reserved sender above.
* For the version without spacing, in lifted far use both $(z_0,j)$ and $(z_1,j)$. In lifted near use $(z_0,j)$ and all pairs of $z_0$ with a pivot. If the value differences vanish throughout, only $(z_0,j)$ is needed.

The first label in every pair used for (1) dominates the second at every pertinent receiver. The pair $(z_1,j)$ in lifted far is used only for the fixed-cut estimate, which permits either ordering. Equal labels require no block. Allocate all blocks greedily, even when marked sets for different heads coincide. There are at most $N^{0.85}$ blocks and the total number of positions used by them is at most $N^{0.95}=o(N/H)$. One may pad the list of blocks to a public predetermined size. Additional fixed copies of public labels fit as well. For each block sample the positions of the first label independently using Section 2 of this note. This completes the input construction.

## 5. Weighted summaries and repairs

In the communication of [Section 4 of the bidirectional proof](README.md#4-transmitting-the-approximations), send the coefficients for the sum of the private feature columns weighted by their normalized positional factors. The absolute coefficient bound remains $n$, and the interpolation and rounding error estimates are unchanged since all these factors are at most one. Replace $n$ in the known base contribution by the public sum of the private positional factors. Use one weighted subtotal
$$
       V_*=\sum_{j\ {\rm private}} \psi_h(j)
                (v^{\rm raw}_{x_j}-v^{\rm raw}_{z_1})
$$
in the second test, with $\psi_h$ here in the normalized units. Its value is common to all receivers of this coordinate, even with different grids. Each receiver sees all the private senders in the relevant direction. Sorting the implied endpoints and locating this single subtotal by comparisons therefore still works. Far-case bounds for dropping the private terms also continue to hold.

For a private bidirectional receiver, or **any** receiver in Bob's causal region, fix the two strings, tape, receiver address, head and coordinate. The symbol here is fixed. Alice knows her entire causal region locally. Bob knows the entire part of his prefix in his own region, under either inclusive or exclusive masking. Fixing the strings and tape does not fix the independent subset choices. We apply Section 3 to the full signed sums. No conditioning on the transcript is needed.

1. In ordinary near let $b=\max_{y\in P_0}(1-W_y/W_1)$. If $b=0$ the second test is exact. Otherwise take the block with a maximizing pivot. The criterion (2) of the bidirectional proof gives $|F_k|\le2\varepsilon bU$ in $W_1$ units since $D_G\le bU$. This is covered by (2) above. At the possible exceptional cut, use the block for a pivot attaining $D_H$. Its absolute slope is exactly $D_H$, and a zero value leaves nothing to repair.
2. In ordinary far and lifted far use $(z_0,j)$ first. Here $1-W_j/W_0\ge1/2$. In $W_0$ units any unresolved cut has $|F_k|\le2\varepsilon A_k/W_0\le2\varepsilon U$. At the possible exceptional cut take a reference attaining $A_k$ and use its block with $j$. The absolute slope in original units is at least $A_k/2$ because the contribution of $j$ at this cut is at most $A_k/2$. This argument includes the case of identical values with just one reference.
3. In lifted near, the same first block has $1-W_j/W_0\ge1/2$ and the bound in $W_0$ units is $2\varepsilon D_H\le4\varepsilon U$. At the exceptional cut take the block attaining $D_H$ as in case 1.

The main pair, the possible exceptional cut and the pair for that cut were all determined independently of the random subsets. For each estimate condition on every other block. The estimates can be added even if the two chosen blocks coincide. Thus the expected total number of unresolved cuts at the receivers under consideration is at most $rN^{1-1/100+o(1)}$.

The remaining bidirectional receivers at public block positions and at fixed extra copies number $O(N^{0.95})$. Compute their coordinates by direct binary searches using $O_a(r\log N)$ comparisons per row. There may also be linearly many identical filler labels. For a given filler symbol and coordinate all these rows have exactly the same unrounded mean, since any receiver-only score shift cancels. Sort the union of their public cuts and locate the common mean with $O_a(\log N)$ comparisons. This also handles the designated row. No computation at a public position requires a public announcement of a private sender's real subtotal.

Repair unresolved cuts as in the bidirectional proof, also naming the receiver address. Cap the repair communication at $\lceil N^{0.995}\rceil$ with probability $o(1)$ of abort. All costs through this point are $o(N)$. The comparison lower bound and the joint-advice proof in [Section 6](README.md#6-finishing-the-simulation-with-and-without-advice) apply verbatim. For the causal case follow the [generated-token simulation](../Inference/README.md) from the target onward. Every comparison has parties with their own strings and a common transcript, and all later sender positions are public. This gives the stated conclusions. $\square$
