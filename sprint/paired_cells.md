# When one other learned row can certify a positive target

## The result

Take exactly \(N\) input rows modulo \(N^4\). Let a first attention layer use ordinary exact normalized softmax with a monotone \(p\)-bit rounding rule for each returned head coordinate. It has \(H\) heads and \(m\) coordinates per head, arbitrary scores and arbitrary local computation. It may use positions, public coins independent of the input, and retained symbols. Let \(Z_i\) be the resulting state, including any retained information.

Suppose the second step can decide a positive at target \(i\) by
\[
                 \bigvee_{z=1}^N g_{i,z}(Z_i,Z_z).
                 \tag{1}
\]
The pair predicates are arbitrary. On the inputs below it suffices to succeed with probability \(2/3\) on a unique positive and have false-positive probability at most \(N^{-9}\) on a negative. In particular deterministic exact answers and randomized certificates with zero false positives are covered. Then
\[
            Hm(p+\log(2N))=\Omega(\sqrt N/\log(2N)).
            \tag{2}
\]
This gives \(mpHD=\widetilde\Omega(\sqrt N)\) at depth two. It includes finding **one** witness when a row can make a claim from these two states, the algorithm accepts if there is any claim, and on successful runs claims are sound. It only asks for Boolean certification. Neither enumeration of all triples nor correct decoding of any particular participant is used.

An arbitrary final softmax can use the total of many terms, negative evidence, or interactions in the local decoder. Such a layer need not have (1). A maximum-priority receiver that can be overruled by a higher-priority negative claim also need not have (1). The first-layer assumption on rounding matters. In particular floors of individual normalized probabilities **inside** a sum are not covered. For OR with a larger false-positive probability and for a fixed number of priority levels, see (8)–(10) below.

## A query and two sets of labels

Take \(n=\lfloor(N-1)/2\rfloor\), \(K=10N\) and indices \(i,j\in\{0,\ldots,n-1\}\). Encode Alice's bits by \(K+i\) for \(X_i=1\) and \(7K+i\) otherwise. Encode Bob's bits by \(3K+j\) for \(Y_j=1\) and \(10K+j\) otherwise. The target at a fixed position is \(-4K-t\bmod N^4\) for \(0\le t\le2n-2\). If needed use one pad \(13K\). For all sufficiently large \(N\) these are distinct, and all signed sums have magnitude less than \(N^4\). The offsets have magnitude less than \(K\), and the only three tags summing to zero with reuse are \(-4,1,3\). Thus the target asks for
\[
                     f_t(X,Y)=\bigvee_{i+j=t} X_iY_j .
                     \tag{3}
\]
Both index policies give the same answer. The hard positive has only one unordered triple globally. Multiplying the displayed values by a suitable unit of the group simply permutes the alphabet and preserves the test.

First work with a more abstract model. Each party separately computes a \(b\)-bit cell for each possible query \(t\) and a \(b\)-bit cell for each worker \(z\) in a set of size \(N\). Within one party **all** these cells are functions of that party's string and public coins alone. A query's predicate at \(z\) may inspect the two parties' cells at \(t\) and \(z\), as well as \(t,z\) themselves. The output is the OR over \(z\). There are two disjoint types of cells. This is a simultaneous encoding used for analysis. It does not introduce any extra attention rows.

We show that \(b=\Omega(\sqrt n/\log(2n))\). At the end we simulate a full first attention layer by these cells on the relevant distributions. Even exact real internal sums are permitted.

## Hiding a single hit

Put \(\lambda=(80\ln(2n))^{-1}\), \(\alpha=1-8\lambda\). Select \(i,j\) independently uniformly and set \(t=i+j\). Give each party an allowed mask, and put independent fair bits on allowed slots, zero elsewhere. The masks at \(i,j\) are forced on, and there the bits are forced to one. At each other pair \(u+v=t\), choose only Alice allowed with probability \(\lambda\), only Bob with probability \(\lambda\), and neither otherwise. At unpaired slots choose independently with probability \(\lambda\). Make these choices independently across the pairs and unpaired slots.

Call this law \(P_{11}^{ij}\). Also use \(P_{01}^{ij}\) and \(P_{10}^{ij}\), changing just the forced bit indicated by the subscript. The latter two laws are negative. It suffices to have average success at least \(3/5\) on the first and average false-positive probability at most \(n^{-8}\) on each of the others, averaging over \(i,j\), masks, bits and public coins.

In the one-party marginal experiment \(P_*\), every slot is allowed independently with probability \(\lambda\), with a fair bit if allowed. Conditional on a designated slot being allowed and equal to one we get precisely that side of \(P_{11}^{ij}\). This costs a factor \(2/\lambda\) for event probabilities. In particular Alice's marginal does not depend on \(j\) at fixed \(i\).

### A correlation inequality

For events \(E,F\) of the two parties' own masks and strings at fixed \(i,j\), under any of these three laws with the forced bits fixed,
\[
             P(E,F)\le (P(E)P(F))^\alpha .                       \tag{4}
\]
Fix public coins before using this. Here are details since conditioning away all other hits can otherwise make two apparently rare choices align.

At a single disjoint pair let \(f,g\ge0\) be functions of the two separate allowed indicators. Normalize their marginal expectations to one, discarding the trivial zero case. Let \(x=\lambda f(1)-\lambda,\ y=\lambda g(1)-\lambda\). Direct expansion gives
\[
                E[fg]=1-xy/(1-\lambda)^2 .
\]
For \(q=1/\alpha\), Jensen applied under the density \(f\) gives
\(\ln\|f\|_q\ge(1-1/q)D(\lambda+x\Vert\lambda)\), using natural-log Bernoulli divergence. Suppose \(x\ge0\ge y\). The second derivative \(1/(u(1-u))\) gives \(D(\lambda+x\Vert\lambda)\ge x^2/(2(\lambda+x))\) and \(D(\lambda+y\Vert\lambda)\ge y^2/(2\lambda)\), by continuity also at endpoints. If \(x\le\lambda\), their sum is at least \(|xy|/(2\lambda)\). Otherwise the first divergence alone is at least \(x/4\ge |xy|/(4\lambda)\), since \(|y|\le\lambda\). The same bound holds on exchanging the parties. Thus \(\|f\|_q\|g\|_q\ge E[fg]\), since \((1-\lambda)^{-2}\le2\). Equal signs are immediate. Independent private bits within allowed slots can be averaged first by Jensen. Apply this functional inequality one coordinate pair at a time, replacing each function by its conditional \(q\)-norm at every step. Independence of the coordinate pairs and the common exponent give the full product inequality. Apply to indicators for (4).

## What an accepting cell must reveal

Fix the public coins. Use Alice's mask as side information in this proof. For each pair of cells \(t,z\), mark an allowed index \(i\) if its posterior probability of being one given the mask and those two Alice cells under \(P_*\) is at least \(1-\gamma\), where \(\gamma=n^{-5}\). Do the same independently for Bob. These marks are defined by the cell encoders. They are not additional information supplied to the predicates.

With zero false positives one can instead require certainty. If a claim is made and another allowed completion with the same Alice cells has \(X_i=0\), keep Bob fixed. No other pair on that diagonal can be a match, by disjointness of the masks away from \(i,j\). This would be an erroneous claim. The same reasoning applies to Bob.

For the quantitative version fix the masks, Bob's data, the indices and coins. The event that worker \(z\) claims and \(i\) is unmarked is a union of Alice cell fibers. In each such fiber the likelihood of the cell pair under \(X_i=1\) is at most \(1/\gamma\) times its likelihood under \(X_i=0\). Indeed the prior on the allowed bit is fair, and the remaining Alice bits are independent fair on their allowed positions. Average and sum over workers. The probability of any claim with a missing mark on either side under \(P_{11}^{ij}\), averaged as above, is at most
\[
              (N/\gamma)(P_{01}[\text{yes}]+P_{10}[\text{yes}])
              =O(n^{-2}).
\]
Consequently with probability at least \(1/2\) there must be a worker whose two cells on **each** side mark their corresponding index.

## Packing the marks

The following argument is one-sided, for Alice or for Bob separately. In the marginal experiment define \(G_i\) to be the bipartite graph of pairs \((t,z)\) marking \(i\). Write
\[
                    a=8(b+\lceil\log_2(10N)\rceil).
\]
With probability \(1-O(n^{-2})\) under \(P_*\), simultaneously **every** set of \(k\ge1\) cells induces edges marking at most \(ak\) distinct indices. To see it, first discard the event that any of the at most \(2nN n\) marks is wrong, of probability \(O(n^3\gamma)\). Conditional on any mask and a specified set of cells, each possible string of their \(kb\) bits specifies all indices marked by internal edges. The probability that more than \(ak\) specified active bits are all one is at most \(2^{-ak}\). Union-bound over at most \(2^{kb}(2n+N)^k\) choices and all \(k\). This argument counts the event jointly with all marks being correct. It does not assume independence after conditioning on cell contents.

On a realization satisfying this capacity property call \(z\) popular for \(i\) if its degree in \(G_i\) is at least \(\sqrt n\).

* **Infrequent workers.** There are at most \(O(a n^{3/2})\) pairs \((i,t)\) incident to any worker that is not popular for \(i\). Keep one such edge for each such pair. For a given \(i\), let \(l_i\le2n\) be the number kept. Independently sample each cell with probability \(\rho=1/\sqrt n\). The number \(U_i\) of kept edges with both ends sampled satisfies
\[
 E U_i=l_i/n,\qquad E U_i^2\le (l_i/n)^2+l_i/n+l_i\sqrt n\,\rho^3
                    \le 4l_i/n .
\]
The query ends are all distinct and the worker degrees are below \(\sqrt n\). Cauchy–Schwarz gives \(\Pr[U_i>0]\ge l_i/(4n)\). The expected number of distinct marked indices is at most \(a(2n+N)\rho\), proving the assertion.
* **Popular workers.** Write \(I_z\) for the indices at which \(z\) is popular. For any set \(Z\) of workers keep them all and sample query cells with probability \(\rho\). Every index in \(\bigcup_{z\in Z}I_z\) is seen with probability at least \(1-e^{-1}>1/2\). Therefore
\[
                    |\bigcup_{z\in Z}I_z|\le2a(|Z|+2\sqrt n).
\]
Greedily choose a worker adding more than \(4a\) new indices until none exists. Fewer than \(2\sqrt n\) workers are chosen, and their union \(U\) has size at most \(8a\sqrt n\). With a public tie rule this defines events on one party's data alone. Each residual \(I_z\setminus U\) has size at most \(4a\).

On a failed capacity realization set all residuals empty. Under the planted law, the probability on Alice's side of capacity failure, \(i\in U\), or any infrequent edge at \((i,t)\), is
\[
               O((n^{-2}+a/\sqrt n)/\lambda).
\]
Here conditioning the marginal on the forced slot costs \(2/\lambda\), and \((i,j)\mapsto(i,t)\) is injective. Similarly for Bob.

It remains to bound simultaneous residual popularity. For fixed coins put \(p_{iz}=P_*[i\in I_z\setminus U]\), \(q_{jz}\) its Bob counterpart. For each worker their two sums are at most \(4a\) each. By (4), the marginal conditioning costs and concavity, the planted probability that there exists any worker with both residual memberships is at most
\[
 \frac{(2/\lambda)^{2\alpha}}{n^2}
       \sum_z \left(\sum_i p_{iz}^\alpha\right)
               \left(\sum_j q_{jz}^\alpha\right)
 \ \le\ N\left(\frac{8a}{n\lambda}\right)^{2\alpha}
 \ =\ O(a^2/(n\lambda^2)).
\]
The last step uses \(n^{2(1-\alpha)}=O(1)\) and \(a\ge1\). All bounds are uniform in the coins. A simultaneous mark with probability at least \(1/2\) therefore forces \(a=\Omega(\lambda\sqrt n)\). This proves the abstract lower bound, since \(\log n=o(\lambda\sqrt n)\).

The deterministic counting steps are also checked in `MarkPacking`, `MarkPopular` and `MarkPairs`. Taking \(r=\lceil\sqrt n\rceil\), `MarkPairs.decompose` gives at most \(40ar^3\) exceptional bit-query pairs and at most \(4a\) remaining indices per worker. When *both* marking relations are fixed across all queries, `MarkPairs.paired_bound` bounds their joint coverage by \(80ar^3+64a^2r^2\) for a query function injective in either argument with the other fixed. In the experiment the joint distribution changes with the query, which is why (4) and the two separate marginal bounds are needed.

The exponent is tight for this cell problem. Storing one block of Alice and one of Bob at each worker for every pair of blocks of length \(\lceil\sqrt n\rceil\) covers all pairs using at most \(n\) workers. That worker's arbitrary predicate can test every pair in its two blocks against \(t\), and give a witness for a hit. It uses \(O(\sqrt n)\) bits per side and no query cell. This is a cell construction only.


## Compressing a real softmax layer on these distributions

We construct a simultaneous two-party encoding for each first-layer state. Revealing either party's entire sum to infinite precision would make the bound meaningless. Instead we use the geometry of threshold comparisons and the weak dependence in (4).

Fix the original public coins. Consider a *worker* at a fixed position and one of its at most two possible input symbols. Prepare both possibilities and include its own bit on the appropriate side. For the target, prepare one cell per possible \(t\). For any fixed receiver choice, head and output coordinate, the normalized expression has the form
\[
          \frac{A_1(X)+B_1(Y)+c_1(t)}{A_2(X)+B_2(Y)+c_2(t)} .
\]
Both \(A\) and \(B\) are points of the plane. The public part includes the target contribution and any pad. Fixing the receiver choice fixes its query. The source contributions from each party then use only that party's symbols. For a worker the two points do not depend on \(t\). For a query cell they may depend on its own \(t\). Any hypothetical unneeded receiver choice may still use the same fixed query. The denominator is positive. The \(p\)-bit monotone quantizer on reachable values is determined by at most \(2^p\) threshold tests, with either convention for equality. With the other point and \(t\) fixed each such test is the sign of an affine form in the unknown point. Binary search is not needed.

Assume \(Hm\le N\), otherwise (2) already holds. Let
\[
                    \xi=(2^p\, 10N)^{-100}.
\]
For a worker take the menu of all possible target values \(t\). For a target cell use just its own value. We need Alice's label to work even under the correlation between the strings. It would be insufficient to check each pair of Alice points separately, because there are exponentially many possible points.

Take \(s=\lceil100(N+p+1)/\xi\rceil\) independent Bob strings from \(P_*\), discarding the masks. For each string draw the lines on Alice's plane given by all tests in this menu. Add a sufficiently large public box with all actual Alice points in its interior. Triangulate the resulting polygons with diagonals between existing vertices. Use relative interiors of triangles, edges and vertices as the pieces of the partition. With at most \(s(2n)2^p+4\) lines we have \(R=O((s(2n)2^p+1)^2)\) pieces by counting vertices, segments and incidences. Constant tests need no lines. Repeated lines do not increase the bound.

There exists a choice of samples for which **every** resulting piece has probability at most \(\xi\) of having any two points distinguished by any menu test from a fresh marginal Bob string. Indeed all conceivable boundary lines before triangulation belong to a fixed universe of size at most \(2^n(2n)2^p+4\), including the box. Every possible piece is described by at most three vertices, each an intersection of two lines. Union-bound over at most \(3(2^n(2n)2^p+4)^6\) candidates. For a candidate with distinguishing probability greater than \(\xi\), the probability of no sample distinguishing it is at most \(e^{-s\xi}\). Each actual piece has constant sampled signs by construction. Fix a good table for each receiver choice and coordinate.

Alice sends her piece identifier. Fix one actual representative per occupied piece. In Bob's plane form the arrangement of **all** tests for all representatives and all menu entries. It has \(O((R(2n)2^p+1)^2)\) sign cells, including boundaries. Bob can send his own cell identifier without seeing Alice's message. The decoder uses the representative and the corresponding exact signs furnished by Bob's label. Each label needs \(O(p+\log(2N))\) bits. Only the realized answer for the actual receiver matters.

For a fixed \(i,j\) and any of the three laws, let \(E_d\) be the event that Alice lies in piece \(d\), and \(F_d\) that some Bob test distinguishes two points there. The latter event is a function of Bob's string alone. It has probability at most \(2\xi/\lambda\) under the forced marginal. Thus (4) gives
\[
           P[\text{simulation error}]
           \le \sum_d (P(E_d)P(F_d))^\alpha
           \le R^{1-\alpha}(2\xi/\lambda)^\alpha .
\]
With the displayed choices this is below \(N^{-20}\) for large \(N\), uniformly in \(p\). Indeed \(\alpha\to1\) and \(\ln R=O(p+\log(2N))\). A union bound over all rows, both receiver possibilities and all coordinates costs \(O(NHm)\). Every local computation, and hence every pair predicate, is then exact on the simultaneous success event. The possibly huge sign tables describe a communication proof with unrestricted encoders. They are not parameters in an attention construction.

The resulting cells have \(b=O(Hm(p+\log(2N)))\), including the original symbol choice at the worker. All worker labels are fixed before \(t\) is known. The target as its own potential certifier needs only its query cell. The error is small enough for the three average guarantees in the abstract argument. This proves (2).

## A dense signed threshold with controlled cancellation

There is a different consequence of the same experiment. Instead of (1) form the signed score
\[
                    S=\sum_z f_{t,z}(Z_{\rm target},Z_z).
\]
Allow arbitrary signs. On every input and tape suppose \(\sum_z |f_{t,z}|\le C\), with \(C\ge1\), and suppose the **expected score** is at least \(1\) on positives and at most \(-1\) on negatives. This allows an unrestricted crossing threshold with a specified absolute budget after scaling the margin to one. It includes deterministic decisions of this form and randomized decisions with a corresponding numerical expectation gap. A probability guarantee about the sign alone does not automatically give such a gap.

For \(C=O(1)\) this gives a lower bound of \(\widetilde\Omega(N^{1/3})\) on \(mpHD\) at depth two. In particular no bound on the number of nonzero terms is needed. The proof permits a softmax denominator when it lies within a constant factor of a known scale and the final normalized value has a constant margin relative to the value bound. In that case move the threshold inside the numerator and divide by the known scale. Input-dependent normalization with unbounded range or a nonlinear decision on several coordinates is a separate problem.

We prove this for the cell model. In transferring the argument from attention to cells, clip each individual term to \([-C,C]\) in the decoder. The first-layer simulation is simultaneously correct except with probability \(O(N^{-18})\), also under the all-zero forced law \(P_{00}^{ij}\). On failure the absolute sum can be \(NC\). Thus in the proof it suffices to bound both the first and second moments of the absolute sum by \(2C\) and \(2C^2\) respectively, under each of the four laws averaged over \(i,j\) and coins. The resulting change in expectation is negligible. In what follows we can assume \(C\le n^{1/10}\), or just take it constant.

### A contrast for thresholds

Mix the four forced laws equally, so both special slots are allowed and their private bits are now independent fair bits. Put \(\sigma_i=2X_i-1\) on allowed slots and zero elsewhere, and define \(\tau_j\) in the same way. Then
\[
                       E[S\,\sigma_i\tau_j]\ge 1/3               \tag{5}
\]
for large \(n\). This contrast matters because a threshold for two **known** bits can implement AND with a linear score whose mixed difference is zero.

To verify (5), average over the unknown special pair. Conditional on \(t\), write \(d_t\) for its number of representations. The special pair is uniform among them. The observation is just the strings and \(t\), without the masks or the location of the pair. On the \(d_t\) aligned pairs, the ordinary disjoint background symbols are iid with
\[
     \pi_{10}=\pi_{01}=\lambda/2,\qquad \pi_{00}=1-\lambda .
\]
The law with a uniform slot forced to a negative symbol \(c\) has density \(\#c/(d_t\pi_c)\) relative to the background. Its mean absolute difference from one is at most \(1/\sqrt{d_t\pi_c}\) by the binomial variance. Off the diagonal there is no change. Since \(t\) has probability \(d_t/n^2\) and \(\sum_t\sqrt{d_t}\le\sqrt{2n^3}\), all three negative expected scores differ by at most \(O(C/\sqrt{n\lambda})\), comparing the original scores bounded by \(C\) and then accounting for simulation errors. The positive score differs from them by at least two before simulation. Taking one quarter of the alternating sum proves (5).

### Revealing a few additional query cells for the proof

Partition the worker cells into blocks \(G\) of size at most \(s\), \(1\le s\le n\). There are \(O(n/s)\) blocks. Write \(F_G\) for the signed sum in one block. Fix the coins and work on one party's marginal \(P_*\). In addition to this party's mask and worker cells in \(G\), reveal a set of at most \(s\) of this party's query cells, chosen independently of the data and of the actual query. For Alice let
\[
   u_i=E_*[\sigma_i\mid\text{these observations}],\qquad
   u_{it}=E_*[\sigma_i\mid\text{these observations and cell }t].
\]
There is a choice with
\[
              \sum_i E_* u_i^2=O(sb),\qquad
              \sum_{i,t}E_*(u_{it}-u_i)^2=O(nb).                \tag{6}
\]
Indeed conditional on the mask the allowed bits are independent and fair. For any \(k\) observed cells the sum of the squared posterior means in expectation is at most \(2kb\ln2\). The Bernoulli divergence from a fair bit is at least half the squared mean. Subadditivity bounds the sum of individual mutual informations by the entropy of the cells given the mask. For the second claim start with the block's worker cells and add \(s\) independent uniform query cells with replacement. The total increase of the first quantity is \(O(sb)\), by the same bound. At each step the increase is exactly the sum of expected squared changes by orthogonality of conditional expectations. Average over the step and the earlier revealed indices, and fix a prefix with expected increase \(O(b)\) for a fresh uniform query. This proves (6). Take a separate prefix for each block and party. They are public objects in the proof.

Given the two masks and the forced indices, the private bits on all allowed slots are independent. Thus conditioning on both sets of observations including \(t\) gives posterior means \(u_{it}\) and \(v_{jt}\) from the separate marginal calculations. The product of the two means is the posterior expectation of \(\sigma_i\tau_j\). In particular
\[
             E[S\sigma_i\tau_j]= E\sum_G F_G u_{it}v_{jt},
\]
where the posterior quantities inside the sum depend on \(G\). Cauchy–Schwarz, \(\sum_G|F_G|\le\sum_z|f_{t,z}|\) and the second moment assumption imply
\[
           1/(18C^2)\le \sum_G E[u_{it}^2 v_{jt}^2].              \tag{7}
\]

### Estimating the right side

All means have magnitude at most one. Bound each squared product by three times the sum of \(u_i^2 v_j^2\), \((u_{it}-u_i)^2\) and \((v_{jt}-v_j)^2\). By (6) and conditioning on the special slot being allowed, the latter two expectations are \(O(b/(n\lambda))\) per block, since the indexing by \((i,t=i+j)\) is injective. For the first one the functional version of (4) and \(0\le u_i^2,v_j^2\le1\) give
\[
 E[u_i^2 v_j^2]\le
   \frac{1}{n^2}\sum_{i,j}
        \left(\frac{E_*u_i^2\,E_*v_j^2}{\lambda^2}\right)^\alpha
    = O\!\left((sb/(n\lambda))^2\right).
\]
The last inequality uses concavity, (6), and \(n^{2(1-\alpha)}=O(1)\). Summing (7) yields
\[
                1/C^2=O\left(\frac{b}{s\lambda}
                            +\frac{s b^2}{n\lambda^2}\right).
\]
For \(b\ge1\), take \(s=\lceil\sqrt{n\lambda/b}\rceil\) if \(b\le n\lambda\); the other case already suffices. Consequently
\[
                  b=\Omega(n^{1/3}\lambda/C^{4/3}).
\]
All distributions used here concern a single queried target. The argument works on distinct inputs with either zero or one unordered hit. With no bound on the number of hits, see [the signed margin bound](planted_xor.md) for a stronger conclusion if the score has polynomially bounded terms and small total range.

### Randomizing the blocks in the proof

A stronger form uses \(|S|\le C_0,\ \sum_z f_{t,z}^2\le C_2^2\) on the four input distributions, with both constants at most \(N\), and the same expected margin one. It allows a large sum of absolute terms. The result is
\[
        b=\Omega\left(\lambda\min\left\{
            n^{1/3}/C_2^{4/3},\ n/C_0^2\right\}\right).
\]
If \(C_0\) is at least a small constant times \(\sqrt{n\lambda}\), the result follows already from \(b\ge1\). Otherwise (5) holds with an absolute lower bound by the same calculation using \(C_0\). In the attention reduction clip the individual terms to \([-C_2,C_2]\) on simulation errors. This changes expectations by \(O(N^{-17}C_2)\) and second moments by at most \(O(N^{-16}C_2^2)\). Here \(C_2^2\ge1/N\) by Cauchy–Schwarz and the expected margin, and \(C_0\ge1\).

Use a uniform permutation of the workers before forming the blocks. Every distinct pair lands in the same block with a common probability \(\theta\le(s-1)/(N-1)\). Thus
\[
      E_{\rm partition}\sum_G F_G^2
         =(1-\theta)\sum_z f_{t,z}^2+\theta S^2.
\]
The public query prefixes in (6) may be chosen separately for each partition. Cauchy–Schwarz over the blocks, partition and data therefore gives
\[
 1=O\!\left((C_2^2+(s/N)C_0^2)
       \left(\frac{b}{s\lambda}+\frac{s b^2}{n\lambda^2}\right)\right).
\]
The same choice of \(s\) gives the result. In particular a bound of one on each absolute term together with \(\sum_z |f_{t,z}|\le C\) permits \(C_2^2=C\). A threshold whose signs are correct but with no numerical margin or range restriction remains outside this argument.


## Errors and negative overrides

The posterior calculation also controls **two-sided errors** and first-match decisions at any fixed number of priority levels. Here is a consequence where the upper layer can issue both YES and NO. Use the same two types of cells as before. At each priority level every worker can flag or abstain using its own and the target's cells. All flags at one level have the same sign. Return the sign of the first nonempty level, and a constant default otherwise. Equivalently, each worker may offer a signed proposal at one of these ordered levels. Merge adjacent levels of the same sign, and absorb a bottom level agreeing with the default. Allowing the target and an arbitrary worker to choose between different signs **within** a level would require a specified tie rule. Here each tier has a fixed sign, even if the possible sources are input-dependent. The rule can use arbitrary orderings of workers if all the workers in one tier returning a decision agree with that tier.

For all large \(N\), with error at most \(N^{-9}\) per input, let \(j\ge1\) be the number of YES levels. Write \(x=(b+\lceil\log_2(10N)\rceil)/\lambda\). Then
\[
 \begin{array}{ll}
  x=\Omega(n^{1/(3\cdot 2^j-4)}) &\text{for default NO},\\
  x=\Omega(n^{1/(4\cdot 2^j-4)}) &\text{for default YES}.
 \end{array}                                                       \tag{8}
\]
In particular a NO veto above a YES level with default NO still gives the square-root exponent. The constants in the logarithm of \(x\) and the implicit constants are immaterial here. For the attention version replace \(b\) by \(O(Hm(p+\log(2N)))\) using the simultaneous sign-cell construction. This places no precision restriction on the comparison of the **first** layer's exact sums. The theorem allows unrestricted computation inside a pair predicate. It leaves open a priority order with an unbounded number of sign alternations.

For an OR of YES claims alone, suppose success on positives is at least \(2/3\) and error on negatives at most \(\epsilon\), with no soundness assumption on any individual worker. A separate consequence is
\[
               x=\Omega\big(\min(n^{1/3},1/\sqrt\epsilon)\big).
                                                                    \tag{9}
\]
Use \(+\infty\) for \(1/\sqrt 0\). For very small error the earlier bound (2) is stronger. For example, at error \(N^{-1/2}\), (9) gives a fourth-root bound up to logarithms. At constant error it gives no polynomial exponent.

### Two directions of probability transfer

Condition the index experiment on \(d_t\ge n/2\). This costs a constant factor. Let \(P_+\) be the distribution \(P_{11}\) and \(P_-\) the equal mixture of \(P_{01},P_{10}\), averaging over those indices, input randomness and coins. For any union \(U\) of flags computed by pairs of cells, put \(u=P_+(U), v=P_-(U)\). The flags in this statement need have no interpretation as decisions. We claim
\[
        u\le C x\sqrt{v+x/n},\qquad
        v\le Cxu+e^{-\Omega(\lambda n)}.                         \tag{10}
\]
The second inequality uses \(b\le c\lambda n\) for a sufficiently small absolute \(c\). Above that cutoff (8) and (9) already follow.

For the first inequality use \(g\) blocks of workers of size at most \(\lceil N/g\rceil\), \(1\le g\le n\). Let \(A_G\) say that the block contains at least one flag. Include the auxiliary observations from (6), and write \(a_{dc}=P_{dc}(A_G)\) with the middle-query conditioning. In the uniform mixture of the four laws, the posterior product from (7) gives
\[
 a_{11}-a_{10}-a_{01}+a_{00}
     =4E[1_{A_G}u_{it}v_{jt}]
     \le \tfrac14\sum_{d,c}a_{dc}+4E[u_{it}^2v_{jt}^2].
\]
This uses \(4|y|\le1+4y^2\). Dropping the resulting nonpositive coefficient of \(a_{00}\) and summing over blocks gives
\[
              u\le C(gv+xg/n+x^2/g).
\]
Indeed \(P_{01}(A_G)+P_{10}(A_G)\le2v\), while the second-moment bound follows from (6) with block size \(O(n/g)\). The argument of (6) is valid also for up to \(N\) worker cells, allowing repeated auxiliary queries. Choose \(g=\lceil x/\sqrt{v+x/n}\rceil\) when this lies in range. If \(x\sqrt{v+x/n}\ge 1/2\) the claim is trivial, and otherwise that choice is in range. This proves the forward bound and (9), absorbing any first-layer simulation error of \(O(N^{-18})\).

For the other direction fix coins and \(t\), put \(m=d_t\), and use the disjoint background \(P_0\) with no planted location. For each aligned pair the independent mask choice is Alice only, Bob only, or neither with probabilities \(\lambda,\lambda,1-2\lambda\). For any rectangle \(R=R_A\times R_B\) in the two strings let \(\mu=P_0(R)\). We prove
\[
       P_-(R\mid t)\le 16P_+(R\mid t)+e^{-\Omega(\lambda m)}.     \tag{11}
\]
We give the entropy argument since the small additive error is needed after combining cells.

Choose a uniform pair on this diagonal and expose all masks except there. Let \(a_d,b_c\) be the two conditional probabilities of the respective rectangle sides when that pair's bits are set to \(d,c\). The remaining bits are independent given the exposed masks. Put \(z=\sqrt{a_0 b_0}, X=\sqrt{a_1 b_0},Y=\sqrt{a_0 b_1}, w=\sqrt{a_1 b_1}\). In particular \(wz=XY\). Write upper-case \(Z=\|z\|_2\) and \(U_1=\|X-z\|_2,U_2=\|Y-z\|_2\). Then
\[
 \mu=(1-\lambda) Z^2+\tfrac{\lambda}2 E[X^2+Y^2],
 \qquad U_1^2+U_2^2\le \frac{4\mu\ln(1/\mu)}{\lambda m}.
\]
To see the inequality, when Alice is the allowed party, her fair bit conditioned on the rectangle has success probability \(q=a_1/(a_0+a_1)\) whenever the conditioning has positive mass. The identity
\((X-z)^2=(a_0+a_1)b_0(1-2\sqrt{q(1-q)})\)
and \(1-2\sqrt{q(1-q)}\le (2q-1)^2\le2D(q\Vert1/2)\) give the factor four times the conditional rectangle probability times the divergence of that bit. Sum over pairs and both mask choices with probability \(\lambda\) each. For fixed full masks these individual divergences sum to at most the joint divergence from the independent-bit prior. Multiplying by the conditional probability of \(R\) and averaging costs at most \(\mu\ln(1/\mu)\), by concavity. Zero-probability cases contribute zero.

If \(\mu<e^{-\lambda m/128}\), each negative forced law has density at most \(2/\lambda\) with respect to the background, which suffices. Otherwise \(U_1^2+U_2^2\le\mu/32\). For \(\lambda\le1/10\), the mean identity and \(\|X\|_2\le Z+U_1,\ \|Y\|_2\le Z+U_2\) imply \(0.9\mu\le Z^2\le(10/9)\mu\). Cauchy–Schwarz gives
\[
      \|w\|_2 Z\ge E[XY]\ge Z^2-Z(U_1+U_2)-U_1U_2.
\]
Thus \(P_+(R\mid t)=\|w\|_2^2\ge\mu/4\), while \(P_-(R\mid t)=E[X^2+Y^2]/2\le2\mu\). This proves (11).

Partition the workers into \(O(b/\lambda)\) blocks of size at most \(\lfloor c'\lambda n/b\rfloor\), with \(c'\) sufficiently small and \(b\ge1\). Reading both sides of the query cell and one block partitions the input into at most \(2^{2b(1+\lfloor c'\lambda n/b\rfloor)}\) disjoint rectangles. Apply (11) to the rectangles where that block flags. The total additive error remains exponentially small. Sum over blocks on the negative side and upper-bound each positive probability by \(u\) after averaging. This gives the reverse bound of (10).

### Alternating levels

Let \(Y_l\) be the probability on positives of reaching **any flag** among the first \(l\) YES levels, counting flags even if they are overruled. A NO level can fire on a positive only if there was an earlier YES or the algorithm erred. By the reverse inequality, the probability on negatives of any NO flag up to the next YES level is \(O(x(Y_l+O(n^{-9})))+e^{-\Omega(\lambda n)}\). Similarly on negatives a YES flag either loses to an earlier NO or is an error. In particular the first YES level has negative probability \(O(n^{-8})\), even if preceded by a NO level. The packing proof applies to this first union alone. Its proof before the final lower-bound step gives
\[
                 Y_1=O(x/\sqrt n+x^2/n+n^{-2}) .
\]
The middle-query conditioning costs only a constant, and the \(O(n^{-8})\) error enters the missing-mark estimate with the same \(O(n^{-2})\) result. The simulated layer contributes smaller errors. Assume \(x\le\sqrt n\). Now (10) implies
\[
         Y_{l+1}\le C x\sqrt{xY_l+x/n},\qquad
         Y_j=O\!\left(x^{3-2^{2-j}} n^{-1/2^j}\right).
\]
For default NO, \(Y_j\) must be bounded below by a constant. For default YES, apply the reverse inequality once more to the NO union to get a constant lower bound on \(x(Y_j+O(n^{-9}))\). These are precisely (8). The constants are uniform in \(j\). Indeed the successive upper-bound constants obey \(K_{l+1}=C\sqrt{2K_l}\), bounded by \(\max(1,K_1,2C^2)\). Thus \(j\le(1-\xi)\log_2\log_2 n\) for fixed \(0<\xi<1\) already forces \(x\ge\exp(\Omega((\log n)^\xi))\).

With two-sided error \(\epsilon\le1/4\), set \(e=\max(1/n,\epsilon)\). Use (10) in place of the packing estimate on the first YES union, giving \(Y_1=O(x^{3/2}\sqrt e)\) even with an initial NO level. Each subsequent YES union has \(Y_{l+1}\le Cx\sqrt{xY_l+xe}\). This gives \(Y_j=O(x^{3-3/2^j} e^{1/2^j})\) by the same uniform recurrence. Hence \(x=\Omega(e^{-1/(3\cdot2^j-3)})\) for default NO and \(x=\Omega(e^{-1/(4\cdot2^j-3)})\) for default YES. If only NO flags occur under the original small-error hypothesis, the reverse inequality alone forces \(b=\Omega(\lambda n)\) at this error. This reasoning concerns algebraic flags at each tier. It does not treat softmax probabilities as if they were independent pair predicates.


## Why the order of rounding matters

Here is an explicit counterexample to applying the cell argument unchanged to internal probability floors. It solves the **tagged family in this proof**, not unrestricted Match3. The target itself can ask for a witness by OR of pair predicates with learned worker states. The complete tagged Boolean vector can also be produced in two fixed-grid layers. There are no extra positions or public row indices. The construction uses the known tags and the promise that exactly one target is present.

Let \(B\) be the least power of two at least \(256N^2\), \(D_0=B-(N-1)\), and let \(S\) be a power of two at least \(B^4\), polynomial in \(N\). For the grid of the repository, \(S=B^{192}\) works. Write \(q=S/B\). Precompute \(a=\lfloor S\ln D_0\rfloor\). This is a single size-dependent integer of \(O(\log N)\) bits. Give both data roles their own index \(i\) from the symbol, and use index zero for a receiving target or pad.

At a data receiver of index \(i\), two heads have offsets \(d=0,1\). The scores are

* \(16j/S\) for either data source of index \(j\),
* zero for a pad,
* \((a+16(t-i+d)-8)/S\) for the target.

These are dot products of constant dimension. In particular the last line is a source-only term plus the receiver index times a target indicator. The value has two coordinates, respectively the indicator for an active Alice source and for an active Bob source. The two heads write into different coordinates. The raw values and scores are position-free functions of the tagged symbols.

Put \(u=t-i+d\). After the exponential floor the data masses are \(1+16j/S\) exactly. Indeed \(0\le e^v-1-v\le v^2\) for \(|v|\le1\), and \((16j)^2<S\). For the target set \(d'=16u-8+a-S\ln D_0\). Its mass differs from \(D_0+D_0d'/S\) by at most \(D_0(d')^2/S^2+1/S\). Consequently the total mass \(Z\) obeys
\[
                   \left|\frac{S(Z-B)}B-(16u-8)\right|<2 .
\]
In detail \(|d'|\le16N+9\), the log floor costs less than one in this display, the replacement of \(D_0/B\) by one costs at most \((N-1)(16N+9)/B\), the ordinary-source increments cost \(16n(n-1)/B\), and the remaining error is at most \((16N+9)^2/S+1/B\). These estimates hold throughout the tested range \(N\ge9\). The exponential remainder also follows directly by summing the absolute Taylor terms of degree at least two.

The probability in ticks for a data source before flooring is
\[
               \frac{S+16j}{Z}
              =q+\frac{16j-S(Z-B)/B}{Z}.
\]
The second term has magnitude below one. It is strictly positive for \(j\ge u\) and strictly negative for \(j<u\). Its floor contribution is therefore \(0\) or \(-1\). Multiplying by an indicator leaves the last product floor exact. Subtracting the head for \(d=1\) from that for \(d=0\) and multiplying by \(S\) returns the two bits \(X_{t-i},Y_{t-i}\), with out-of-range bits zero. All data of a role go through the **same two heads**. A first-layer worker uses the opposite bit and its own active indicator to decide its participation. It also knows the mate's index if the query is supplied.

A third head copies the receiver's complete symbol, with score \(-C(x-y)^2\) and integer \(C>\ln S\). The tagged symbols are distinct, so the floored exponential is exactly one on the receiver and zero elsewhere. In the second layer a uniform head averages the positive worker flags; this is positive precisely if at least one exists since \(S>N\). A copy head preserves the symbol and local flag. The target uses the OR, data rows use their local flag, and the pad returns zero. A one-hot role code, index, constant, symbol and squared symbol, and a fixed number of disjoint output slots suffice. For example one can use \(m=32\), \(H=3\) with unused heads zeroed, \(D=2\), \(p=O(\log N)\). Every stored quantity lies on a polynomial-size dyadic grid within polynomial magnitude. The exponential operator is the primitive specified in the model. The local operations are integer comparisons, dyadic scaling, and decoding the public tags.

The construction exploits a term from the query entering the denominator before the probability of **each source** is rounded. Rounding just the final weighted mean omits these individual threshold decisions. A tagged lower-bound instance must therefore be checked against the precise arithmetic convention.
