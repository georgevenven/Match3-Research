# Three December preprints and their consequences for Match3

This guide separates what each source establishes, the additional arguments in this repository and the obstruction that remains. The extensions have finite checks. Their mathematical proofs are in the linked notes.

## From one 3SUM witness to every row

[Liu, v1](https://hexagonmath.org/2612.02029v1) gives a deterministic 3SUM algorithm. For short integers, the key ingredients for Match3 are [Lemmas 2.2 and 3.1](https://hexagonmath.org/pdf/2612.02029v1#page=2). In the equal-list case the relevant projection exponent in [Appendix F](https://hexagonmath.org/pdf/2612.02029v1#page=30) is $1+0.33985514$. Distributing even one full such array over $N$ rows takes a fixed power more than $N^{1/3}$ entries per row.

* [All-output RAM corollary](../sprint/AB/LiuProjection/README.md). Assuming those two lemmas and their short-integer costs, three ordinary sum requests per distinct target suffice for deterministic $O_\varepsilon(N^{1.83399743+\varepsilon})$ work. Under strict indices, at most three distinct ordered source pairs for a request can fail the multiplicity test. This is why a certificate of sufficiently many true pairs is useful even without a list. The external listing certificate has not been independently verified here.
* [Attention filter](../sprint/AB/LiuProjection/filter.md). With $N^{1/3+o(1)}$ cost, $O(\log N)$ layers and logarithmic words, compute an interval containing each witness count. Recover small projected lists exactly. With $d$ distinct symbols and $A=2^{\lceil\lceil\log_2(2N)\rceil^{2/3}\rceil}$, an unresolved ordinary request has at most $d^{2/3}/(4A^2)$ true ordered symbol pairs. This construction is independent of the listing lemmas.
* [Final pass](../sprint/AB/LiuProjection/small.md). If at most $\lceil N^{1/3}\rceil$ target values remain, a constant-depth construction with three heads settles every row.
* [Obstruction](../sprint/AB/LiuProjection/README.md). Explicitly bringing surviving **raw pairs** together can require near-square-root width. The hypothesis concerns which original records meet at a worker. It leaves implicit tests open. The filter also has a family with $2^n$ possible patterns of answers where every value remains unresolved.

## Which threshold lower bounds transfer?

[Tomar, v4](https://hexagonmath.org/2612.00225v4) treats several functions and gates. The Boolean intersection results in [Theorem 6.12](https://hexagonmath.org/pdf/2612.00225v4#page=71) use Hypothesis F and the indicated spectral premises. The unconditional modular inner-product results concern a different function.

The [transfer note](../sprint/AB/Tomar/README.md) gives the degree calculation for characteristic two, prime-power gates and bounded-depth modular readouts. A final threshold on the sum of hit bits can solve intersection directly, so it falls outside the exact-sum argument. [Sharpened.lean](../sprint/Geometry/Sharpened.lean) checks two finite charge bounds with explicit spectral assumptions. [The replay](../verification/sharpened.txt) records the local declarations.

## From a gap embedding to two rounds of comparisons

[Hermes Agent, v1](https://hexagonmath.org/2612.01007v1) studies deterministic one-sided gap embeddings of disjointness. [Theorem 1.2](https://hexagonmath.org/pdf/2612.01007v1#page=3) controls a ratio of row spread to promised gap. The external Lean solution was inspected at the source level. The two-round result below is separate.

The [spread note](../sprint/AB/Spread/README.md) proves a lower bound of order $\sqrt m/\log(2m)$ comparisons on $4m$ input bits at polynomial score rank and bounded spread-to-gap ratio, even with a second adaptive round and an arbitrary Boolean readout. The gap is needed on the actual execution, while the range bound for a fixed transcript covers the whole opposing input domain. For the specified two-token softmax model a log-odds identity gives these comparisons. In the many-sender model, summing the comparison counts over all recipients may already exhaust the bound.

## Reproduce the finite checks

From the repository root run `python3 -B tools/smoke.py`. This includes the [projection](../sprint/AB/LiuProjection/check.py), [filter](../sprint/AB/LiuProjection/filter.py), [small-set](../sprint/AB/LiuProjection/small.py), [circuit](../sprint/AB/Tomar/verify_tomar.py), [spread](../sprint/AB/Spread/verify_spread.py) and [comparison-batch](../sprint/AB/Spread/batch.py) checks. These exercises of small cases do not certify an asymptotic claim.
