# How small can the distinct alphabet be?

These are consequences of the [distinct-label construction](sets.md) when the number of heads and both per-head dimensions are fixed. Keep its fixed positive sender multipliers, receiver-dependent grids and polynomial value range. We can use [the additional selections](sets-values.md) if sender values have no minimum spacing. Throughout, $M$ is polynomially bounded in $N$. All constants can depend on the fixed dimensions, the range exponent and any fixed $\delta$ below.

## A single late target

**Corollary 1.** With no advice, $C=\Omega(N)$ for $M\ge c_0 N$ for some sufficiently large constant $c_0$. This holds for the one-set and the two-list models.

All selections now retain a constant fraction of each alphabet. After removing all reference endpoints, there are still $\Omega(M^2)$ pairs. Excluding $O(N^{1/14})$ reference sums costs at most $O(MN^{1/14})$. Some remaining sum gives at least $cM$ matched pairs for a fixed $c>0$. Choose $c_0$ large enough for $cM\ge 4N$. Only $o(N)$ pairs are used to construct groups. There are enough pairs for each bit's three alternatives and for a separate discarded mate at every spare position. The rest of the single-query proof is unchanged.

## A nearly linear alphabet with arbitrary advice

**Corollary 2.** For every fixed $\delta>0$, $M\ge N^{1+\delta}$ gives $(s+1)(C+1)=\Omega(N)$ for a late query on one set or two lists.

Only the slack for packing many sums needs attention. Put $\theta=\min(1/2,\delta/2)>0$. The product of the two surviving alphabet sizes divided by $L=\lfloor M/100\rfloor$ is $\Omega(M)\ge N^{1+\theta}$. Use the [packing proof](README.md#packing-many-sums-at-quadratic-modulus) with $\kappa=\theta$, requesting $2t$ bins with $Q=\lceil 2tN^{\theta/3}\rceil$. Take $m_0=\lceil N^{\theta/32}\rceil$ and at most $N^{\theta/28}$ references. The reference sums delete $O(N^{\theta/14})$ bins, the loops delete $O(N^{\theta/28})$ more and the remaining graph has degree $O(N^{\theta/28})$. Thus $Q^{1-o(1)}$ good bins still suffice to keep $2t$ independent ones. Each provides $\Omega(N^{1+2\theta/3}/t)$ pairs. Deleting $o(N)$ pairs for the public groups cannot deplete half the pairs in each of $t$ bins.

For the probability bound use the [switch lemma](switches.md#1-statement) with size parameter $N'=N^\theta$ and exponent $u'=u/\theta$, so $(N')^{u'}=N^u$ as before. One may round $N'$ up. There are at most $2m_0\le N'$ increments in a batch and at least $(N')^{1/40}$ useful ones except with exponentially small probability in $m_0$. Set $A=10^6u^2/\theta$ throughout the geometric selections and approximations. The lemma allows relative tolerance at least $N^{-81000u^2/\theta}$ for large $N$, since
$$
 40u(\lceil2000u/\theta\rceil+2)<81000u^2/\theta .
$$
This leaves slack in all near, far and lifted estimates. For fixed dimension the larger Taylor degree is still $O(\log N)$ and the feature count is polylogarithmic. The expected repair cost is $N^{1-\theta/2000+o(1)}$. Cap it at $\lceil N^{1-\theta/4000}\rceil$ and apply the same [advice argument](README.md#simultaneous-queries-with-free-global-advice).

## The density threshold for a causal target

**Corollary 3.** In the causal model with either mask, for every fixed $\delta>0$ and $M\ge (2+\delta)N$, strict last-symbol Match3 on distinct inputs requires $(T+1)w=\Omega(N)$. The comparison version assumes the post-pass budget $C$ holds for the contiguous split immediately before Bob's private rows. Adaptive quantized attention reads and fixed-address probes have the same simulation cost at any such split.

Use the matching of Corollary 1, now only guaranteed to have size at least $cM$. Choose the private length $n$ to be a multiple of four with $n=\Theta(N)$, $4n<cM$ and $4n<\delta N/4$. Only Alice has to send first-pass information. Keep the Alice pins, choices and groups, delete their matched pairs, and allocate the $3n$ bit pairs. Put the $n$ rows for Bob immediately before the target, and put Alice's bit rows and public groups before Bob. The marks for each head can be taken within the last $2n$ positions before Bob. There are only $o(n)$ switches and pins. For instance mark the largest $\lfloor n/(4H)\rfloor$ factors per head there, assign public choices as in [the address construction](sets.md#3-addresses-and-completion-of-the-database), and use $n$ unmarked addresses for the bits.

It remains to fill all spare addresses before Bob. The involution $y\mapsto z-y$ on $\mathbb Z_M$ has at least $M/2$ orbits. Discard every orbit meeting the target $-z$, a possible bit label on either side or a possible public label for the pins and choices. There are just $4n$ possible bit labels and $o(N)$ possible public labels. Thus more than $N$ orbits remain. Put one fresh element of a different such orbit in each spare address. Even a fixed point of the involution is harmless because the two witness indices must differ.

All these extra rows are public. Their own causal records can be computed on Alice's side. Every Bob receiver sees their known first-layer contributions, which add to the constant terms of the switch estimate and cannot decrease the denominator. No geometric restriction on those extra symbols is needed. Bob's private receivers therefore have the same repair estimate. The strings have linear length and the final receiver and generated positions are simulated as in [the causal proof](../Inference/README.md#generated-tokens-and-frozen-records).

Conversely, if $N-1>(M+2)/2$, every distinct prompt has a solution. At most two residues are fixed points, and a set avoiding a distinct pair contains at most one member of each orbit. The next proposition treats the remaining range around $2N$.

## A short protocol at the threshold

[Lean certificate](Orbit.lean) · [Replay log](../../verification/orbit.txt)

**Proposition 4.** For distinct symbols and a public target sum $z$, write $n$ for the number of eligible positions ($N-1$ for strict last-symbol Match3), and let
$$
       D=\frac{M+|\{y:2y=z\bmod M\}|}{2},\qquad k=D-n.
$$
If $k<0$ the answer is always yes. Otherwise there is a public-coin protocol of one-sided error at most $1/3$ with cost
$$
                   O\!\left(1+\log_2\binom Dk\right).
$$
There is no preprocessing requirement. The protocol also works for a single set with a late query and distinct witness indices. If the designated target must first be communicated, add $O(\log M)$ bits.

**Proof.** The involution $y\mapsto z-y$ has exactly $D$ orbits. The occupancy vector $v$ of the eligible positions has integer entries $0,1,2$ and total $n$. A no instance means exactly that $v$ is the indicator of the complement of a $k$-element set of orbits. This uses distinctness for the two-element orbits and allows one occurrence at any fixed point.

Set $b=\lceil\log_2(3\binom Dk)\rceil$ and choose independent uniform public $h_O\in\mathbb Z_{2^b}$ for the orbits. Each party forms the sum of $h_O$ over its own positions, counting occurrences, and Alice sends her sum to Bob. Bob adds the two sums. He declares no if and only if the result equals
$$
                     \sum_{O\notin S} h_O
$$
for some $S$ of size $k$. No instances are always accepted as no. In a yes instance every candidate indicator differs from $v$ in some coordinate by $1$ or $-1$. Indeed a double occupancy forces more than $k$ empty orbits, so one of those empty orbits lies outside $S$. Conditioning on all other random coefficients, the probability of equality with this candidate is exactly $2^{-b}$. A union bound proves the claim. One further bit makes the answer public. $\square$

For $M=2N+o(N)$ we have either the automatic yes case or $k=o(N)$, uniformly in the target. When $k>0$,
$$
             \log_2\binom Dk\le k\log_2(eD/k)=o(N).
$$
Thus in the comparison model the leading constant **two** is sharp for the causal distinct-input problem. A fixed positive fractional surplus permits a linear lower bound, whereas a sublinear surplus permits sublinear communication. At $M=2N$ the deficit is only one or two. The search over the $\binom Dk$ candidate sums can take exponential local time. [The bucket protocol](buckets.md) removes the logarithmic overhead near this threshold. It uses $3(k+1)$ comparisons with simple local counting, or one $12(k+1)$-bit message with an unrestricted local search. The same note gives a matching post-pass lower bound when $N^\eta\le M-2N\le N$ for fixed $\eta>0$.

**Formal scope.** In [Orbit.lean](Orbit.lean), `orbit_count` proves the exact formula for $2D$, `fixed_count` bounds the number of fixed residues and `dense` proves the automatic yes case. `no_match` and `match_error` formalize the two error guarantees for any finite abelian hash group of order at least $3\binom Dn$. Lean uses the occupied subset of size $n$, equivalent by complementation to the $k$ missing orbits. The asymptotic estimate and the attention implementation below are separate mathematical arguments.

### Realization by a wide attention read

The same upper bound on returned bits, up to an additive $O(\log N)$, holds for a [frozen-record controller](../Inference/README.md#generated-tokens-and-frozen-records) with an unrestricted second-layer key dimension. Here is the implementation, to distinguish communication from a literal read. Take a trivial first layer retaining the raw symbol and the address. Use an auxiliary receiver immediately after the designated target. The target row at position $N$ has zero key and value one. Each eligible row has the coordinate vector of its symbol as key and value zero. Give any extra visible rows zero key and zero value. The query has coordinate $\ln(1+h_{O(y)})$ at symbol $y$, using integer representatives for $h$. Both $z$ and the public tape are available when forming this query. The exact normalized result is
$$
             \frac{1}{n+c+\sum_O v_Oh_O},
$$
where $c$ is the known number of other visible rows including the anchor. A floor of mesh $1/(2(n2^b+c+1)^2)$ separates all possible reciprocal integers. This costs $O(b+\log N)$ returned bits and recovers the fingerprint by reduction modulo $2^b$.

With $O(\log N)$ bits per position and unrestricted controller memory, take $b_0=\lceil\log_2(2N)\rceil$, and use $\lceil b/b_0\rceil$ independent fingerprints modulo $2^{b_0}$ instead. Test the **same** candidate against every fingerprint. Its collision probability is at most $2^{-b}$. The extra zero rows keep $c$ polynomial, so the precision per read is logarithmic. This uses $O(1+b/\log N)$ positions. The construction charges the returned bits. It uses $M$ key coordinates, a public random table, unrestricted local computation and, for the multi-read version, storage for earlier replies. It gives no such upper bound for logarithmic keys or a controller restricted to a single small state.

[Exact finite checks](check_sets.py) enumerate the orbits including both types of fixed-point behavior, test the padding and verify the unit coefficient in the collision argument.
