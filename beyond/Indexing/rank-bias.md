# A low-rank positional factor across each direction

The [distinct-set theorem](sets.md) extends to position factors that depend on **both** addresses. Low rank is required only across the split between the two halves, separately in each direction. For example this covers bidirectional ALiBi with either sign of each slope.

Use the model, notation, dimension bound and value spacing of [the theorem](sets.md#statement). For each head and each direction from one region into the other, let the first-pass weights at receiver position $i$ and sender position $j$ be
$$
        \Psi(i,j)\exp(q_h(x_i)\cdot k_h(x_j)).
$$
The fixed public nonnegative matrix $\Psi$ can differ by direction and head, and must have ordinary real rank at most $R\le N^{1/200}$, with $R\ge1$ integral. Zero entries can be used for masked positions. A receiver-only factor can be dropped. As in the original proof, take the two regions to be the two lists or the two consecutive halves of the array, excluding the last position when it is designated. The causal case needs only the Alice-to-Bob rectangle. Terms within the receiving region and any contribution from the public target can use arbitrary fixed positional biases. The sender values remain symbol-only, and the rule for an empty denominator is public.

**Theorem.** Both conclusions of [the distinct-set theorem](sets.md#statement) hold in this model, including the arbitrary joint advice bound for a late query.

For $-\alpha|i-j|$, each cross-region multiplier factors as $e^{\pm\alpha i}e^{\mp\alpha j}$. The signs are determined by the direction. This gives rank one, with no bound on $\alpha$. The rank assumption is on the **multipliers**. A low-rank matrix of raw logits can have a full-rank entrywise exponential.

## 1. Simultaneous coverage of many receiver positions

Restrict the nonnegative matrix to the available sending addresses. Fix a row basis of this restricted matrix. On those rows choose a column basis maximizing the absolute determinant of the resulting square minor. Every available column has coefficients of magnitude at most one in the basis. Consequently in **every** row the largest basis entry is at least the largest available entry divided by $R$. If the matrix is zero we take the empty basis. Call the basis positions padded to $R$ different available addresses a bundle. When we reserve bundles successively, the property holds relative to the positions available just before that reservation. There are always more than $R$ positions available during reservations.

Replace each single pin by $R$ distinct dominating pin labels, using an upper family in the first selection of [Section 1](sets.md#1-uniform-near-and-far-families). This costs at most one additional bit of size loss per head in the sum of receiver and sender exponents. Indeed, keeping the lower family in a disjoint selection costs $2^{d_h+2}$ on the sender side, compared with $2^{d_h+1}$ for the original pin. Thus $P\le22Hm$, still with $2^{2P}\le N^{44/(3g_*)}$ and $44/(3g_*)<1/2$. The number of fixed references is still at most $N^{1/28}$.

In each sending region process the heads in a fixed order. For each head reserve a bundle for its pins first, then one bundle for every individual far choice, and $g=\lfloor|P_0|/2\rfloor$ bundles for a near group that uses $g$ labels. Never reuse an address. Reserve all the private bit addresses **after** the bundles. In total the reservations occupy
$$
        O\big(R(H+rm_0 N^{0.8})\big)=o(N^{0.85})
$$
positions. Before building the near groups, set aside $\lceil N^{0.85}\rceil$ fresh candidate endpoints on each side for spare positions. Take only one endpoint of each matched pair, deleting the pair from the pool. These additional $o(N)$ deletions are harmless in the bin count. Once the group sizes are known, give each bundle or group a fixed disjoint list of the required number of spares. Unused spares stay out of the database.

Fix a receiver row for the analysis. If it gives zero weight to all private bit addresses of this sender, it needs no simulation of private terms. Otherwise divide all positional factors in this test by the maximum on these private addresses. Each reserved bundle for this head has an address of factor at least $1/R$, and its pin bundle covers all later addresses of the same head within factor $R$. Put
$$
      P'=\min_{p\ {\rm pin}} W_p\cdot
               \max_{j\ {\rm pin\ address}}\Psi(i,j)
$$
using the rescaled entries. The actual denominator is at least $P'>0$, and any single potentially switched term has weight at most $RP'$. This remains true even if the largest pin factor and smallest pin symbol weight occur at different addresses. All pins dominate the switched labels in symbol weight.

## 2. Placing the label choices

Put each far choice at a uniformly random address in its own bundle. For each near group make the same uniform permutation of labels as before, and place the first $g$ labels at uniformly sampled ordered distinct addresses in the union of its $g$ bundles. Use independent randomness for all groups. Fill its remaining addresses by address order after placing the used labels. The locations of the spares depend only on the sampled addresses. No group uses labels from another group. This placement precedes the model coins. Treat every bundle address as public, including the spare positions. Once the addresses are revealed the spare labels affect only the constant terms of the switch estimate.

For a fixed receiver, a far choice lands at a factor at least $1/R$ with probability at least $1/R$. For each integer cut for which $m_0$ high labels supply the required distance, the probability that fewer than $m_0/(2R)$ of them land at such factors is at most $\exp(-\Omega(m_0/R))$. The same bound holds for the number of useful denominator choices. Take a union bound over the polynomially many integer cuts. After exposing only the addresses the high-versus-low choices are still fair.

In a near group, specify the pair witnessing a diameter. The pair is split with probability at least $1/2$, and then the unique used member is at an address of factor at least $1/R$ with probability at least $1/R$. Reveal the permutation up to the identity of that member, exactly as in [the group argument](sets.md#sampling-the-groups), as well as the assigned addresses. With probability $1-\exp(-\Omega(m_0/R))$ at least $m_0/(4R)$ groups in the batch yield a fair orientation at a useful position. This exceeds $N^{1/40}$ for large $N$ since $1/32-1/200>1/40$. As before, the second batch can be analyzed after the exceptional cut from the first batch is fixed.

Normalizing by $P'$ now gives $0<d_i\le R$ on useful denominator choices and $|e_i|\le2RU\le N^u$. The lower bounds on all useful denominator and signed increments in [Section 5](sets.md#5-applying-independent-switches) lose at most a factor $R$ with $P'$ in place of $P$. The switch lemma allows these bounds. We next check the other side of the comparison, the transmission error.

## 3. Sharing weighted contributions

Restrict this direction's positional matrix to the private bit addresses. Normalize each nonzero row by its maximum there. These public rows have entries at most one and rank at most $R$. Choose a maximum-volume basis, **of rows** this time. Every normalized row is a known linear combination with coefficients bounded by one in magnitude.

For each needed summary send rounded pivot coefficients once per basis row. The bit cost is $O_a(r R N^{0.8}\log N)$. Interpolating the summaries at a receiver increases the absolute error bounds by at most $R$. In the ordinary near case we still need the exact weighted raw-value term for the second test. Alice holds the vector $x$ of raw-value sums on the basis rows. The raw-value sum at a receiver is $a_i\cdot x$, where $a_i$ is its public coefficient vector. The signed test with an interval of uncertainty asks for two comparisons of $a_i\cdot x$ with endpoints known to Bob. There are polynomially many tests per scalar coordinate. The available normals are the public vectors $a_i$ and their negatives, determined by addresses. The [private-offset point location lemma](offsets.md) finds all answers, including ties, in
$$
           O_a\big(R(R+\log N)\log^2 N\big)
$$
units per coordinate. A valid public box has radius $1+N\max_y |v_{\rm raw}(y)|$. In the other direction exchange the roles. No real vector is sent.

For clarity, the coarsest possible loss in the near estimate is now
$$
        8\varepsilon U N^{0.8} R^2 < N^{-81000u^2}.
$$
The far-case estimate is even smaller since private positional factors are at most one. The switch and one-cut estimates therefore give the same repair probability. The cost of all extra summaries, point locations and public address computations is $o(N)$. The original communication lower bound follows. $\square$

The proof uses the cross-region restriction whenever a receiving row depends on private inputs across the split. Terms on the same side and at a public target are locally computable. For a designated target as receiver, evaluate its coordinates directly by one binary search per scalar, charging that cost in the causal controller. For example, excluding the current row from a full mask changes none of the cross-region positions. Joint biases that can copy the entire opposite region to paired addresses are beyond the rank hypothesis.
