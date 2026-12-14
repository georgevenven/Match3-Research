# What two rows can certify after arbitrary preprocessing

**Scope.** Suppose that for each true triple there exist at most two rows whose joint stored information certifies that specific triple. This means all other inputs with the same information in those rows have the same triple. Preprocessing may be nonlinear, the addresses may depend on the whole input, and the certificates need only exist on positive instances. Let each of \(N\) rows hold \(b\) bits. Then \(b=\Omega(N^{1/3})\). If a choice of certificates uses each pair of rows at most \(L\) times for any one input index, then \(b+\log N=\Omega(\sqrt{N/L})\). In particular, assigning at most a constant number of triples to each pair requires square-root capacity.

The proof works for stored transcripts of all layers combined. An arbitrary Boolean answer need not certify its individual witnesses. Even capturing all witnesses can be done implicitly, as the earlier Fourier examples demonstrate.

## Proof

Put \(n=\lfloor N/4\rfloor\) and encode \(4n\) independent uniform bits, one in each of \(n,n,2n\) slots in three roles. At bit value one, their labels are
\(4n+i,\ 12n+j,\ N^4-16n-k\), respectively, with zero-based indices. At bit value zero add \(30n,30n,-100n\), respectively. Pad at most three extra rows with distinct unused constants. For each \(i,j<n\), the triple with \(k=i+j\) is a match exactly when all three bits are one. Two role indices in a triple determine the third, and any one index has degree at most \(n\).

For any cell set \(U\), call a bit forced if all inputs agreeing on these cells have that bit equal to one. Put \(B=b+\lceil\log_2 N\rceil+8\). With probability at least \(1-\sum_{s\ge1}2^{-8s}\), *every* set \(U\) forces at most \(B|U|\) bits. Indeed a fixed pattern forcing more has probability at most \(2^{-B|U|}\), and for size \(s\) there are at most \(N^s 2^{bs}\) patterns. The expected number of positive prescribed triples is \(n^2/8\), so some input satisfying this uniform bound has at least \(n^2/16\) positive triples. Fix this input and any valid assignments, adding an arbitrary second cell to each single-cell certificate if necessary. When a congestion condition is used, count it after this padding.

Draw an undirected edge on the assigned pair per positive triple. A set of cells spanning an edge forces the three incident role bits. In the multigraph belonging to a single role index, a cell pair has multiplicity at most \(2B\) by the bound on forced bits and uniqueness of the third index. Let \(L\) be the maximum such multiplicity. We prove \(B=\Omega(\sqrt{n/L})\). Assume \(L\le n\), the other case being immediate.

Set \(p=\sqrt{L/n}\) and \(t=np\). In each index's graph call a cell a hub when its degree is at least \(t\), counting multiplicities. Either at least \(n^2/32\) edges have an index with no hub endpoint, or at least \(n^2/32\) edges have a hub endpoint for every one of their three indices.

* In the first case \(\Omega(n)\) indices have \(\Omega(n)\) edges left after deleting their hubs, by the degree bound \(n\) per index. Sample each cell independently with probability \(p\). For one such graph with \(m\) remaining edges, let \(X\) count sampled edges. Its mean is \(\mu=mp^2=\Omega(L)\). Classifying ordered pairs of edges as disjoint, sharing one endpoint, or parallel gives
  \(\mathbb E X^2\le \mu^2+2tmp^3+Lmp^2=O(\mu^2)\).
  Cauchy–Schwarz gives \(\Pr(X>0)=\Omega(1)\). Thus the sample forces \(\Omega(n)\) bits in expectation and \(BNp=\Omega(n)\).
* In the second case, for each cell \(v\), form \(H_v\) from the indices for which it is a hub. At least two of the three indices of each selected edge have a common hub endpoint. The \(H_v\) thus cover \(\Omega(n^2)\) distinct index pairs. Greedily choose \(\lceil\sqrt n\rceil\) sets maximizing the number of new indices. Their union \(U_*\) has size \(\Omega(n)\). Otherwise each remaining set contributes at most \(|U_*|/\lceil\sqrt n\rceil\) new indices, and the total pair count is at most \(4n|U_*|+N|U_*|^2/n\), forcing the same conclusion. Add to the chosen cells an independent sample of all cells at rate \(p\). Each index in \(U_*\) has a chosen hub with at least \(t/L=1/p\) different neighbors. With probability at least \(1-e^{-1}\) some such neighbor is sampled. Therefore \(B(\lceil\sqrt n\rceil+Np)=\Omega(n)\).

Both cases give \(B^2L=\Omega(n)\). Substituting \(L\le 2B\) and absorbing the additive logarithm yields the universal cube-root bound for this certificate model.

The script `adaptive_pairs.py` checks the bit embedding, the forced-information tail for small nonlinear encodings, and second moments on weighted graphs. It also includes a decoder retaining only final Boolean answers on the first two roles, which fails to certify all true triples. The argument above is a mathematical proof, outside Lean.
