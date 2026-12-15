# A late target after one causal attention pass

**Result.** For strict Match3 at modulus $N^2$ or $N^4$, two causal softmax layers under the conditions below need
$$
 \boxed{(T+1)w=\Omega(N)}
$$
when they generate at most $T$ extra tokens and read $w$ quantized bits per generated position, counting both layers. In particular, a fixed number of logarithmic-bit scalar reads requires $\Omega(N/\log N)$ generated tokens. The same bound holds at modulus $N$ for fixed first-layer dimensions and head count, including for Count3. A [deterministic one-layer construction](upper.md) attains this bound at the linear modulus. At $N^2$ and $N^4$ a [randomized construction](tight.md) attains it for strict Match3 with logarithmic-dimensional second-layer keys. Thus these models have sharp worst-case generated length $\Theta(N/\log N)$ when the total number of returned bits at each step is $O(\log N)$.

If every prompt label must be distinct, [a separate proof](../Indexing/sets.md) gives the same lower bound at quadratic and quartic modulus with a smaller constant in the dimension budget. For fixed first-layer dimensions [the threshold result](../Indexing/alphabet.md) gives a linear bit bound above $(2+\delta)N$ for fixed $\delta>0$ and a sublinear protocol for $M=2N+o(N)$. The protocol allows unbounded local computation.

The reason a single contextualization pass still leaves work is that its records can be reconstructed cheaply on a particular family of prompts. The difficult records are close to rounding boundaries. Two public multiplicities per head let us count such records even when one party's share of the softmax denominator is arbitrarily large. No promise of a margin from the grid is needed.

[Inverse-grid proof in Lean](InverseGrid.lean) · [Verification](../../verification/inverse-grid.txt) · [Fixed-dimensional upper bounds](upper.md) · [Nested hash](tight.md) · [Hash arithmetic in Lean](NestedHash.lean) · [Finite checks](check.py)

## Model and claim

Take $N$ prompt positions, repetitions allowed, and modulus $M=N^2$ or $N^4$. At the last input $x_N$ decide whether some $i<j<N$ satisfies $x_i+x_j+x_N=0\bmod M$. There are $H\ge1$ first-layer heads, $r=\sum_h m_h$ scalar means, and $1\le d_h,m_h\le m$. The first causal layer has fixed scores $q_h(x)\cdot k_h(y)+b_h(x)$ and sender values $v_{ho}(y)$. The causal mask is the only position dependence of the first-layer means. It may include the current token or omit it, with a public empty convention. Arbitrary real logits are allowed.

Each exact normalized mean is floored on an affine grid with positive mesh $\epsilon$. Offsets and meshes can depend on the receiver symbol, head, coordinate and independent public coins. They cannot vary with a receiver's absolute position as the reference counts change. Assume the sender values in units of this mesh have range at most $N^a$, and unequal values differ by at least $N^{-a}$ for a fixed $a\ge1$. We give a version without the latter assumption below. The first-layer score and value tables are deterministic and fixed before seeing any inputs. Local processing **after** flooring is arbitrary. Each record can retain the original token and its address.

Assume
$$
 Hm\le\frac{\log_2 N}{2\log_2(256(a+4))}.
$$
Partition the prompt as described below. Suppose that once each party has its own first-layer records through position $N-1$, the rest of the computation can be simulated at cost at most $C$ with error at most $1/100$. The computation itself succeeds with probability at least $2/3$ on every input. A unit of cost is a transmitted bit or a comparison of an arbitrary real number computed by Alice with one computed by Bob, with ties exact. Both functions may depend on the transcript and public coins. This cost includes the last prompt receiver, generated tokens and final answer.

**Theorem.** Under these assumptions $C=\Omega(N)$. With constant first dimensions and head count the claim also holds for $M=N$. The same reduction at $M=N$ applies to the number of ordered pairs modulo $N$, allowing reuse, either including or excluding the last position as a partner. Constants at the linear modulus may depend on the dimension and head bounds.

On the hard prompts the public reference counts are drawn independently of the strings and the model's coins. A solver must succeed for each such prompt. This allows fresh counts when repeating the communication protocol for the same two strings.

## One-way extraction and input

Set $L=\lfloor M/100\rfloor$. Start with Alice's sender alphabet $4L+[0,L)$ and Bob's receiver alphabet $12L+[0,L)$ of integers. Invoke [the two selection lemmas and their application](../../sprint/Columns/logarithmic.md#2-two-finite-consequences-of-yaoyao) only in this direction. At each head, ordinary domination, one equality-pattern choice, a second domination and threshold selection produce public Alice reference labels $z_0,z_1$ for that head. For every remaining Bob receiver,
$$
 W_0\ge W_1\ge W_y,\qquad W_u=\exp s_h(x,u).
$$
Either all retained Alice private senders have $W_y/W_1\in[e^{-\Delta},1]$, or all have $W_y/W_1\le e^{-\Delta}$, with $\Delta=(6a+24)\ln(2N)$. If the two reference values agree, so do all the private values in that coordinate. Thus for every cut $\theta$, putting $A_\theta=\max_{l=0,1}W_l|v_l-\theta|$ gives
$$
 W_1 |v_y-\theta|\le 4N^{2a}A_\theta .
$$
This follows by the triangle inequality and the spacing at the two references in the unequal case.

The respective losses per head are at most $2^{3d_h+m_h}$ on Alice's side and $2^{5d_h+1}$ on Bob's. Hence the product of surviving sizes is at least $L^2 2^{-P}$ where $P=\sum_h(8d_h+1+m_h)\le 10Hm$. Remove all reference labels from Alice's private alphabet, costing at most half of it for large $N$. A common offset sum $t$ has at least $L2^{-P}/4$ disjoint pairs. As $2^P\le N^{5/\log_2(256(a+4))}$ this is $\gg N$ for $M\ge N^2$ and $\Omega(N)$ for fixed dimensions and $M=N$. Choose $n=4\lfloor cN/4\rfloor$ with $c>0$ small enough that $3n+1$ pairs are available and $2n<N/4$. Assign the first $n$ matched pairs as the one-bit labels for two independent bit strings. Alice's zero-bit alternatives use the left endpoints of the second $n$ pairs. Bob's zero-bit alternatives use the right endpoints of the third $n$ pairs. Reserve the right endpoint of one extra pair for padding.

The prompt starts with $2H$ public slots for the head references. Each slot has an independent uniform multiplicity from $1$ to $B=\lfloor N/(8H)\rfloor$. Slots may use identical labels. Next come Alice's $n$ symbols once each, then Bob's $n$ symbols once each. Insert enough copies of the reserved Bob label to reach $N-1$ positions. End with the public target $-16L-t\bmod M$. Alice owns the references and her private rows. Bob owns his private rows and all padding. Ownership and multiplicities are public. No reference or padding partner can occur. Only opposite alphabets with offset sum $t$ can match, and the target itself creates no additional pair. The result is non-disjointness. The ordered count is exactly twice the intersection size, less than $N$.

## Simulating all prefixes

The references and Alice's own records are local to Alice. Each Bob or padding receiver sees every Alice symbol. For fixed strings, tape and receiver occurrence (number a padding row by its index among padding copies), all other visible symbols are fixed except the reference counts. We may simply ignore count vectors for which a padding occurrence is absent.

Alice sends one summary per head-coordinate for every Bob and padding prefix simultaneously. In the far case drop the private part, with signed-numerator radius $4N^{2a+1}e^{-\Delta}A_\theta$. In the near case write $u_y=s_h(x,y)-s_h(x,z_1)$ and use the degree $D=\lceil4\Delta\rceil$ Taylor polynomial of $\exp(u_y)$, with uniform absolute error $\le N^{-6a-24}$ by Taylor's theorem. Use the stacked feature columns of monomials through degree $D$ in $k_h(y)-k_h(z_1)$ with multipliers $1,v_y$. The dimension is at most $2R_h$, $R_h=\binom{D+d_h}{d_h}$. Name a maximum-volume basis of the occupied columns on an independent row minor. Replacement of one column shows every expansion coefficient has magnitude at most one. Transmit the coefficients of the column sum to absolute error $N^{-6a-24}$, each in $O_a(\log N)$ bits including the column label. For any receiver and cut the Taylor evaluation is linear on these columns. The polynomial has magnitude at most two, and every basis label is occupied. Thus the Taylor and coefficient errors combined, after multiplying back by $W_1$, are at most $12N^{2a+1}N^{-6a-24} A_\theta$. In both branches use the common radius $N^{-4a-20} A_\theta$ for large $N$. The same [binomial estimate](../../sprint/Columns/logarithmic.md#1-result-and-scope) gives $R_h\le N^{0.67}$. Communication so far is $o(N)$.

Bob computes the signed-numerator intervals locally over all grid cuts in the value range. A lower endpoint at least zero is sufficient for acceptance. An upper endpoint below zero is sufficient for rejection. In particular a zero radius always settles the comparison. Every unresolved test satisfies
$$
 |F_\theta|\le 2N^{-4a-20}A_\theta,\qquad A_\theta>0,
$$
where $F_\theta$ is the true signed sum. Here the exact prefix denominator can be arbitrarily large compared with reference weights.

## Invert the possible cut

Fix a head, coordinate, actual receiver occurrence and all counts except this head's two references. Rescale weights by $W_0$, shift the grid and rescale values so that cuts in range are integers $k$ in $[0,U]$ and $|v_i-k|\le U$, with $U=\lceil N^a\rceil+2$. The two variable slots contribute $c_0(v_0-k)+c_1 w(v_1-k)$ to $F_k$ in the new units, where $0<w\le1$. Use the two directions $(1,0),(1,1)$. For each unresolved test some direction has signed slope at least $A_k/2$ in magnitude, since the slopes are $u$ and $u+v$ with $A_k=\max(|u|,|v|)$. Assign to one such direction. Each direction partitions the square into at most $2B$ integer lines. Along a line, with integer parameter $0\le j\le B$, the test has the form
$$
 F_k(j)=a_0+a_1 k+j(b_0-b_1 k),\qquad 1\le b_1\le 2 .
$$
For the assigned pair $(k,j)$, the coefficient of $j$ is nonzero, has magnitude at most $2U$, and
$$
 |j-J(k)|\le \lambda:=4N^{-4a-20},\qquad
 J(k)=-\frac{a_0+a_1 k}{b_0-b_1 k}.
$$
A fixed $k$ gives at most one $j$. At any $j$ the actual mean lies within $2N^{-4a-20}U$ of an unresolved grid cut, since the normalized denominator contains at least one copy of the first reference. Thus distinct hits have distinct integer coordinates.

Any three hits are noncollinear. Otherwise $j=r k+s$ on the triple with $|r|\ge1/U$. The quadratic $F_k(rk+s)$ has leading coefficient $-r b_1$ and is bounded by $2U\lambda$ in absolute value at the three distinct integers. Lagrange interpolation bounds that coefficient by $6U\lambda$, impossible. On any four hits the determinant with rows $(1,k,j,kj)$ is zero. Replacing its last column by $F_k(j)$ multiplies it by $-b_1$, and the absolute value afterward is at most $48U^2 B\lambda<1$. The original determinant is integral.

If at least three hits exist, cofactors of three rows give a nonzero integer relation $(c k+d)j=e k+f$ on every hit. The coefficients have polynomial magnitude. Noncollinearity forces $c\ne0$ and distinct coordinates on both axes force $cf-de\ne0$. Hence $(ck+d)(cj-e)=cf-de$. Each hit gives a distinct signed divisor of one fixed nonzero polynomial-size integer. The divisor estimate gives $N^{o(1)}$ possibilities uniformly. Indeed, for any fixed $\eta>0$, on all sufficiently large primes $p$ one has $e+1\le 2^e\le p^{\eta e}$. For each of the finitely many smaller primes the supremum of $(e+1)/p^{\eta e}$ is finite. Multiply these estimates and take $\eta$ arbitrarily small. Thus each coordinate of each occurrence needs repair with probability at most $N^{o(1)}/B$. This proof never conditions on a transmitted summary. It fixes the receiver by its role and its occurrence within that role, which is why no position-dependent tables were needed.

## Exact repairs and the communication lower bound

Bob names the ambiguous tests in order, sending the occurrence, head, coordinate, receiver identity and cut. For a private receiver one additional bit specifies which of the two possible symbols it is. For padding the symbol is public. The header uses $O_a(\log N)$ bits. Alice can now compute her contribution $S_A$ to the original signed numerator. Bob computes $S_B$, including all the public terms exactly once. The comparison $S_A\ge -S_B$ settles the floor exactly, even at a tie. One control bit per listed test and a final stop bit suffice to delimit the list.

The expected total repair cost for fixed inputs before taking the public counts is at most $1+rN^{1+o(1)}/B=N^{o(1)}$, uniformly in all permitted grid parameters. Cap this part at $\lceil\sqrt N\rceil$ units and abort on overflow. Markov's inequality gives $o(1)$ error. All earlier operations, including the basis summary, are deterministic given the public tape. In particular there is no accumulated comparison error. On successful simulations each party has its exact records through $N-1$. Cap the remaining simulation at $C$ units. On any fixed transcript the records held by a party are functions of its own string and the transcript, so later adaptive comparisons remain valid comparisons on the original strings.

Here is the lower bound for these units. Take the hard string length $n$ to be a multiple of four. For $j=0,1$, let $\mu_j$ be uniform on pairs of $n/4$-subsets intersecting in $j$ elements. The [comparison-tree corruption inequality](../../sprint/gt-product.md#from-rectangles-to-comparison-trees) at one intersection says that every disjointness acceptance event $E$ of a depth-$h$ tree satisfies
$$
 \mu_0(E)-4\mu_1(E)\le100^h(n+1)^3 2^{-\gamma n/8}
$$
for an absolute $\gamma>0$ and sufficiently large $n$. This estimate uses the signed rectangle bound and the recursive comparison split in that note. A bit is a special case of a comparison. The inequality is linear in the acceptance probabilities, so it holds after averaging over public random tapes.

Convert the simulated answer to a disjointness bit, using zero for the ordered count test. Repeat a constant number of times with fresh coins and counts and take a majority to make the error below $1/20$. The left side is then at least $3/4$, forcing $h=\Omega(n)$. As $h=O(C)+o(N)$ and $n=\Theta(N)$, this proves the theorem.

## Generated tokens and frozen records

For a two-layer autoregressive computation start at the last prompt symbol. Its input is public. At every new receiver the first-layer query is known from the current symbol, public state and transcript. The first-layer result then determines the second-layer query. For a scalar, comparing an exact normalized mean to a threshold requires one comparison of signed subtotals. A monotone quantizer with at most $2^p$ outputs takes at most $p$ such comparisons by binary search, with the correct equality convention. Queries may depend on every previous answer. Coins for sampling the next symbol can be shared, so both parties produce the same generated symbols and local records. Future rows cannot change earlier records. Unneeded second-layer outputs at old prompt rows never enter a later two-layer read.

If the per-position budget is $w$ across both layers and the final answer is public from these results, the cost is at most $(T+1)w+O(1)$. Thus $(T+1)w=\Omega(N)$. The cost may vary across iterations, in which case use the sum. The same lower bound with $T$ replaced by a worst-input bound on its expectation follows by truncating at $\lceil40\,\mathbb E_{\max}T\rceil$ and repeating. Any exact mergeable summaries can be charged by their actual bit costs. For instance a fixed-address word probe with public ownership and public address needs only the returned word. An adaptive query controller may have unlimited public working memory, including generated scratch tokens, as long as its access to the frozen prompt is charged. This proves a bound for a cache containing **one layer of contextualized records** as well as the uncontextualized symbols.

## Removing the value spacing hypothesis

Keep the polynomial bound on the value range in grid units. Here is a tradeoff valid even with arbitrarily small, nonzero value differences. Define
$$
 P_*=\sum_h\left[4d_h+1+m_h+m_h\big(4(d_h+1)+1\big)\right],
 \quad F_*=\sum_h (1+m_h)\binom{D+d_h+1}{d_h+1}.
$$
For $M=N^2,N^4$ the same conclusion follows whenever $2^{P_*}\le N$ and $F_*\log N=o(N)$. In particular fixed heads of fixed dimensions need no value spacing, including at $M=N$. More generally if $P_*=o(\log N)$ the dimensional costs are $N^{o(1)}$ and the same proof gives $C\ge N^{1-o(1)}$ at $M=N$.

For each head use one ordinary domination and one threshold step to get $z_0$ and a near or far window relative to it. Restrict sender labels to one pattern of equalities to $v(z_0)$ across coordinates. The loss so far in the product of the sizes is at most $2^{4d_h+1+m_h}$. For each coordinate with $g(y)=v(y)-v(z_0)\ne0$ throughout, run another domination and threshold step on the score
$$
 \widetilde s(x,y)=s(x,y)+\ln|g(y)|
$$
in $d_h+1$ dimensions. This produces a reference $z_1$ in the already restricted set, now specific to the coordinate. It satisfies $W_1\le W_0$ by ordinary domination. Every coordinate in the zero case uses a separate second slot with label $z_0$ and needs no logarithm. Use $H+r$ independent slots and $B=\lfloor N/(4(H+r))\rfloor$ instead of the original choices. Remove all reference labels from the private alphabet. This gives exactly the stated upper bound $P_*$ on the combined loss. At $M=N$ one takes $n$ of order $N2^{-P_*}$ when $P_*$ grows, which still dominates the stated simulation overhead for $P_*=o(\log N)$.

For each private term use the identity
$$
 W_y(v_y-\theta)=W_y(v_0-\theta)
     +\operatorname{sgn}(g(y))\exp(\widetilde s(x,y)).
$$
Omit the last term when $g=0$. For the first term use the ordinary window and pivot $z_0$. For the second use the lifted window and pivot $z_1$. Its multiplier at the pivot satisfies
$$
 W_1|g(z_1)|\le W_1|v_1-\theta|+W_1|v_0-\theta|\le 2A_\theta.
$$
Thus the near Taylor sums can use plain monomials in the ordinary keys, and monomials times the sign in the lifted keys. Both use the same maximum-volume argument, each in its own basis. Their far tails can be discarded separately. The combined error is at most $O(N N^{-6a-24})A_\theta$, well within the previous radius. Conditional on the other counts each coordinate still uses two independently varied slots with $0<W_1/W_0\le1$. The same inverse-grid estimate and repairs now apply.

## Scope and evidence

[Tomlinson et al., Definition 2.5 and Theorem 4.2](https://arxiv.org/pdf/2602.02909) obtain a linear token requirement in a prefix-oracle model. [Xie et al., Theorem 6 and Section 4.3](https://arxiv.org/pdf/2612.12433#page=7) analyze repeated frozen reads and how initial contextualization changes the question. Here the first-pass restriction, the exact normalized means and the location of the floors are explicit. The proof permits unbounded logits and does not assume an attention-bandwidth axiom.

In particular it does not cover first-layer positional keys or queries, head mixing before the grid floor, arbitrary internal rounding of exponential weights, or a third full prompt-mixing layer. As an illustration, a positional head could route Bob's $i$th private receiver to the corresponding Alice row at relative offset $n$ on this particular prompt. Repetition of reference symbols is essential to this proof.

[InverseGrid.lean](InverseGrid.lean) verifies the two-direction choice, coordinate uniqueness, noncollinearity, integer determinant and divisor reduction. Its [axiom audit](../../verification/inverse-grid.txt) includes `InverseGrid.invert_possible_cut_twoRef_line`. The geometric selection, summary, communication and architectural steps are mathematical proofs. Run `python3 -B beyond/Inference/check.py` for finite checks and `(cd work && lake env python3 -B ../tools/lean_replay.py inverse-grid)` in the [prepared environment](../../docs/reproduce.md) to rebuild the arithmetic certificate.

The finite checks run without third-party packages from this directory.

| Command | Coverage | Output |
| --- | --- | --- |
| `python3 -B check.py` | Modular reduction, real cut tests, inverse curves and constants | [Log](check.txt) |
| `python3 -B check_histograms.py` | Dyadic selection, histogram coding, both causal masks and interval enumeration | [Log](histograms.txt) |
| `python3 -B check_hash.py` | The two fixed-key hashes and the public-state filter with exact histogram queries | [Log](hash.txt) |
| `python3 -B check_nested.py` | Linked storage, multiscale cost, target subtraction and a separate numerical mask and decoder test | [Log](nested.txt) |
