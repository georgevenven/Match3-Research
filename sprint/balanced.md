# A square-root lower bound with bounded attention weights and few rounded outcomes

Consider the two-layer setting of [repeated.md](repeated.md), with exactly \(N\) rows modulo \(N^4\), arbitrary repetitions and either index convention. The task is the Boolean output on a designated row with variable target value. Assume that in the first layer

* the \(r\) scalar head values \(v_c(y)\) depend only on the sending symbol, and their tables are fixed independently of the network tape,
* for a given receiver and head, the ratio of any two positive weights is at most \(A\ge1\), with all weights positive,
* each external rounding rule is monotone with at most \(K\) outcomes.

The first layer is position-free. Weights, thresholds and local maps may otherwise be arbitrary. In particular there is no bound on the dimension needed to represent the scores, no lower bound on grid spacing and no stability assumption. Network success at the designated row must be at least \(2/3\) on every input. This includes deterministic exact solvers. The fixed-value-table assumption is automatic for a deterministic network.

Let \(C\ge1\) be the last-layer simulation cost in [repeated.md](repeated.md) and \(\ell=\lceil\log_2(2N)\rceil\). Then
\[
                A K r(C+r\ell)\ell^{7/2}=\Omega(N).              \tag{1}
\]
Thus in the two usual last-layer models with common positive parameters and a monotone externally rounded first layer,
\[
              mpHD=\widetilde\Omega\!\left(\sqrt{N/(A K)}\right).
\]
For constant \(A,K\), this gives the square-root exponent even if the final layer has logarithmic precision and unrestricted logits. It does not prove that exponent for arbitrary first-layer softmax. For example \(K\) may be comparable to \(N\), or the logit range may be much larger than \(\log N\). The restriction on value tables is used in selecting the difficult inputs. A public collection of \(r'\) possible value functions covering every tape works too, replacing \(r\ell\) inside the parentheses by \(r'\ell\).

## Choosing a reference list

Use two-party non-disjointness on \(n\) bits. We will take \(n\) to be a sufficiently large constant times \(C+r\ell\), rounding up. Assume \(n=o(N)\) for exposition. The proof only needs \(A n/N\) smaller than an absolute constant and \(n\ge c_0 r\ell\). For the enlarged collection use \(r'\) in the latter condition and in the choice of \(n\).

Generate an even list of \(L=2n\) public symbols \(U_l\), a target \(t\), and **\(2n\)** pairs of private slots with alternatives \(A_i^0,A_i^1,B_i^0,B_i^1\), as in [repeated.md](repeated.md). The public symbols, target and first three options per index are independent uniform. The fourth option is \(B_i^1=-t-A_i^1\). There is no extra zero symbol here. Each of the four lists of alternatives separately is iid uniform and independent of the reference list. With probability \(1-O(n^2/N^4)\) no unintended target hits occur for any selection of slots. We will keep only \(n\) pairs.

For every fixed scalar value function and each list of alternatives, sort the list merged with the references by value, with independent random tie breaking. Each ordering of the two types of entries is equiprobable. With positive probability the following events hold together with no unintended hits.

1. In either order, every prefix of length at least \(d=\lceil 256\ell\rceil\) has at least a quarter of its entries from the reference list. Indeed for length \(k\) the hypergeometric lower-tail bound is at most \(\exp(-k/8)\) by Hoeffding's inequality for sampling without replacement. Take a union bound over the prefixes, two directions, four lists and all value functions.
2. The target's value lies between the two reference extremes for each function. The chance of failure for one function is at most \(2/(L+1)\) by exchangeability.

For every function and each of the four lists, discard the indices of its first and last \(d\) entries in the sorted list of alternatives. This discards at most \(8rd\) indices in total. Keep any \(n\) remaining indices when \(c_0\) is sufficiently large. Within each of the four retained lists, the number of entries above any value threshold is at most three times the number of references above that threshold, and likewise below. A shorter prefix has no retained entry, and the longer prefixes have the ratio in item 1. The use of strict tails avoids problems with ties.

For every real \(\theta\), put
\[
       s^2=\sum_l(v_c(U_l)-\theta)^2.
\]
Integrating these tail bounds for the squared distances above and below \(\theta\) yields
\[
 \sum_{i,\ {\rm four\ options}\ z_i}(v_c(z_i)-\theta)^2\le 12s^2,
 \qquad (v_c(t)-\theta)^2\le s^2 .                              \tag{2}
\]
This is simultaneous for all thresholds. Fix a public construction with these properties. It uses only the value tables and no sampled network coins.

## Predicting the private contribution

Independently permute the **indices jointly on the two sides**, using a uniform public permutation of the \(n\) surviving indices. This preserves non-disjointness. Communicate the two Hamming weights in \(O(\ell)\) bits. For each fixed input, each side's permuted string is uniform at its given weight. Independence between sides is unnecessary.

Consider the at most \(L+4n+1\) formal receivers, including hypothetical private options. Normalize each weight into \([1/A,1]\) using a receiver-dependent factor. For a fixed receiver, scalar and cut put \(g(z)=w(q,z)(v_c(z)-\theta)\). Approximate the private sum by using the corresponding side's fraction of ones to average each pair of alternative contributions. The target contributes its exact \(g(t)\). Call the resulting sum \(P_0\). It is public and independent of the upcoming reference multiplicities. By (2) and Cauchy–Schwarz, \(|P_0|\le 10\sqrt n\,s\).

On a side where the fraction is \(p\), use independent Bernoulli-\(p\) switches conditioned on their sum being \(np\). The conditioning event has probability at least \(1/(n+1)\), since \(np\) is a mode. The sum of squared ranges is at most \(24s^2\) by (2). Hoeffding and a union bound over both sides and the \(O(nrK)\) tests show that the true private sum plus target differs from \(P_0\) by at most \(100\sqrt\ell\,s\) simultaneously, except with probability \(O(N^{-8})\). Here we may take \(r,K,C\le N\), as larger parameters make (1) immediate. This argument fixes a candidate symbol without conditioning on its being used. The tape may be fixed for the estimate since it is independent of the construction. If \(s=0\), the prediction is exact.

## Using the same public rows for every coordinate

Write \(N-2n-1=bL+e\), \(0\le e<L\). Let \(J=\lceil 1000\ell\rceil\), \(B=\lfloor b/(2J)\rfloor\). For each \(j\) draw an independent uniform balanced sign vector \(\varepsilon^j\) on \(L\) positions, with exactly half of its signs positive. Take independent uniform integers \(c_j\in\{0,\ldots,B\}\), and give \(U_l\) the multiplicity
\[
              m_l=b+\mathbf1_{l\le e}+\sum_{j=1}^J c_j\varepsilon_l^j .
\]
All multiplicities are between \(b/2\) and \(2b\) for \(b\ge2\), with the desired total. The input is independent of network coins.

Write \(g_l=g(U_l)\), \(\bar g=L^{-1}\sum_l g_l\), and \(d_l=g_l-\bar g\). Since \(\|g\|_2\ge s/A\), two cases suffice for \(s>0\).

* If \(\|d\|_2<s/(16A)\), then \(|\bar g|>0.99s/(A\sqrt L)\). Consequently
\[
 \left|\sum_l m_l g_l\right|
 \ \ge\ (bL)|\bar g|-2b\sqrt L\,\|d\|_2
 \ >\ \frac{b\sqrt L\,s}{2A}.
\]
When \(b/A\) is at least a sufficiently large constant, \(n\ge c_0\ell\) makes this greater than \(10\sqrt n\,s+100\sqrt\ell\,s\). The sign is settled for every draw of the multiplicities. If \(b/A\) is bounded by that constant, (1) already follows from the choice of \(n\).
* Otherwise, a uniform balanced sign vector has \(|\varepsilon\cdot g|\ge\|d\|_2/2\) with probability at least \(3/64\). To see this, take a uniform perfect matching of the positions, and orient the signs independently and oppositely within each matched pair. The law is uniform by symmetry. The second moment is \(L\|d\|_2^2/(L-1)\). Given the matching the fourth moment is at most three times the square of the sum of squared paired differences, hence at most \(12\|d\|_2^4\). Apply Paley–Zygmund to the square. With probability at least \(1-N^{-20}\), some sign vector works. Condition on the signs and all but that first working integer \(c_j\). The public prediction \(P_0+\sum_l m_l g_l\) then advances in steps of magnitude at least \(s/(32A)\). The probability it is within \(100\sqrt\ell\,s\) of zero is
\[
             O\!\left(\frac{A\ell^{3/2}}b\right)+N^{-20}.
\]

The first case explains why a nearly constant list of contributions is harmless. Its common offset dominates everything the private slots could change. In the second case a single random direction, chosen from a short list **after** fixing the test in the analysis, gives the desired estimate. All actual multiplicities are shared across tests.

## Final simulation

For each unresolved test use the exact comparison protocol of [repeated.md](repeated.md) with \(O(\ell^2)\) public-coin bits. The candidate list and unresolved tests are public. With high probability both parties learn all public first states and each side knows its private first states, so the last-layer simulation applies. The expected cost before the final simulation is at most
\[
               O\!\left(\ell+\frac{A K r n^2\ell^{7/2}}{N}\right)+o(1).
\]
Take \(n=\lceil a(C+r\ell)\rceil\) with a sufficiently large constant \(a\). If (1) failed with a sufficiently small constant, the size requirements would hold, \(C\) and the displayed cost would each be an arbitrarily small fraction of \(n\), and capping the first part by a small constant times \(n\) would add less than \(1/50\) error. The network error, final simulation error and all other errors together would be below \(2/5\). This contradicts the [randomized non-disjointness lower bound](https://people.cs.uchicago.edu/~razborov/files/dis.pdf).

The proof extends to arbitrary integer \(M\) with \(n^2/M\) sufficiently small under the same resource contradiction. It uses no score-alphabet hypothesis. A randomized network with arbitrarily tape-dependent value functions is covered by [repeated.md](repeated.md) at a weaker exponent.

