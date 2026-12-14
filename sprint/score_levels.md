# What the score patterns force in deep attention

A query may attend to the whole sequence. This argument imposes no limit on how many keys receive positive weight. It exploits how many **different exact dot products** occur in a single row before exponentiation. The levels may change with the input, query, layer, head, and public coins.

Use \(N\) tokens, modulus \(N^4\), and worst-input success at least \(2/3\) on the whole output. Let \(D,H,m,p\ge1\) denote depth, heads, width and bits. Keys, queries and value vectors use at most \(m\) scalar coordinates each. Keys and queries have public word codes of at most \(p\) bits. Token-local maps are unrestricted, and positions are allowed. Scores are exact dot products or a fixed scaling of them. A constant coordinate can absorb a key bias. An independent arbitrary bias for every pair of positions would change the hypothesis.

For head \(h\) in layer \(a\), assume at most \(\ell=\ell_{ah}\) distinct scores in **each** query row on every input. Put
\[
 R_{ah}=\min\left(N,\binom{m+\ell-1}{\ell-1}\right),\qquad L=p+\lceil\log_2(2N)\rceil .
\]
The following bounds hold with an absolute implied constant. Each line gives an upper bound on the communication needed per direction for that head.

| Arithmetic at a head | Bits up to an absolute factor |
|---|---|
| Normalized exact exponential mean, with any final rounding, values on a common grid with signed \(p\)-bit numerators | \(R_{ah}mL\) |
| Internal floors as in `FullHead.head`, integer values of \(p\) bits | \(R_{ah}mL\) |
| Internal floors, signed integer parts of \(p\) bits and at most \(U\) public possible fractional parts per coordinate | \(R_{ah}m(L+U\log(2N))\) |
| Either convention, or any scalar function of the multiset of score and scalar value pairs, with at most \(U\) possible real values for each coordinate | \(R_{ah}m(L+U\log(2N))\) |

**Lower bound.** The sum of the indicated costs over all heads and layers is \(\Omega(N)\). In particular, with \(O(\log N)\)-bit common-grid values and output rounding, or with integer values and internal floors, at most two scores per query give
\[
 DHm^2\log(2N)=\Omega(N),\qquad mpHD=\Omega(\sqrt{N/\log(2N)}).
\]
With \(p=\Theta(\log N)\) the product bound improves to \(\Omega(\sqrt{N\log(2N)})\). A constant cap \(\ell\) gives exponent \(1/\ell\) up to logarithms. The same conclusions hold with polylogarithmic \(U\) up to logarithms.

The common-alphabet model `TraceWords.Fits` alone allows arbitrary real word values. For a public alphabet of size \(K\le2^p\) including the **exact** scores, take \(\ell=U=K\). Every such network obeys
\[
 DHm (p+K\log(2N))\binom{m+K-1}{K-1}=\Omega(N).
\]
Thus fixed \(p\) forces exponent at least \(1/2^p\) up to logarithms, and polylogarithmic \(DHm\) forces \(p\ge\log_2\log_2 N-\log_2\log_2\log_2 N-O(1)\). For the latter claim one can assume \(K\le\log_2 N\) and bound the binomial by \((m+K)^{K-1}\). This does not prove a fixed positive exponent at logarithmic precision. A two-level row can use high precision for the rest of the computation. A single two-symbol alphabet for *everything* can be much more restrictive.

## Exact simulation with input-dependent score levels

Split the rows between Alice and Bob. To update Alice's rows, she needs the effects of Bob's keys and values. Neither party needs to learn the other party's full state. Both may perform arbitrary local computation.

1. Bob lifts each key \(k_j\) to the vector of all monomials of total degree at most \(\ell-1\), including the constant. He chooses actual keys whose lifts form a basis of the lifted vectors, and sends their original coordinates. The number sent is at most \(R_{ah}\). The case of no remote keys is immediate.
2. For any one of her queries \(q\), Alice can now discover **every** score \(s\) among Bob's keys. Indeed, let \(T_q\) be the true set of such scores. For \(s\in T_q\),
   \[
     P_{q,s}(k)=\prod_{u\in T_q\setminus\{s\}}
         \frac{\langle q,k\rangle-u}{s-u}
   \]
   is linear in the lift. On the actual keys it indicates the level \(s\). If this level were absent from the basis, the polynomial would vanish on all keys, a contradiction. Thus Alice can use just the basis scores to construct \(T_q\), including for a constant row.
3. Alice forms the zero-one vectors of these indicators restricted to the basis keys, over every \(q,s\). She chooses a maximal independent subset of these vectors. There are at most \(R_{ah}\) in total, even when the number of different levels **across** rows is huge. She describes each by sending \(q\) and the index of one basis key giving the desired level. Linear relations on the restricted vectors hold on **all** actual keys because each polynomial is linear in the lift. This is why the protocol does not need a histogram request per level per basis query.
4. Bob returns the count and the appropriate scalar summaries on the indicated subsets. Alice extends these summaries by the same linear combinations to every query and every level. Coefficients for that extension are obtained from a zero-one matrix and can be taken rational. The parties need no coding of intermediate coefficients. For arbitrary finite alphabets the summaries are exact value histograms. For output rounding with grid payloads, integer numerator sums suffice. For internal floors, first recover the global denominator from counts. The probability at a level is a known grid number \(\pi\). Writing \(v=z+f\) with \(z\in\mathbb Z,\ 0\le f<1\), one has \(q_R(\pi v)=\pi z+q_R(\pi f)\), also for negative values. Thus integer sums and histograms of fractional parts suffice. In every case Alice adds her own contributions according to the primitive, and performs her local update.

Reverse the roles for Bob, using the unchanged input states of that layer. Induction gives a public-coin protocol. For finite sets of word symbols the choices above can be hardwired, irrespective of whether the reals have efficient arithmetic. The proof counts bits of communication, not the cost of computing a basis.

Use the one-block case of [the direct-product encoding](direct-product.md) with \(r=\lfloor(N-1)/2\rfloor\). Alice and Bob own their respective data rows. The public target belongs to Alice. Its bit solves non-disjointness, whose randomized communication complexity is [linear in \(r\)](https://arxiv.org/pdf/0908.2940#page=7). Equivalently, apply the cited strong direct product theorem to a constant number \(t>2/\alpha\) of blocks with \(r=\lfloor(N-t)/(2t)\rfloor\) and use joint success. This proves the lower bound. The hard inputs are distinct, so the argument also works with distinct-index witnesses.

## One arbitrary layer

An unrestricted **last** layer costs only the one-target simulation from [the same proof](direct-product.md). Replace its term in the sum by \(C=Hmp\log(2N)\) for monotone per-head output rounding, or by \(C=H(m+1)L\) under the internal tick bounds there. The sum remains \(\Omega(N)\). In particular a two-layer solver with a two-level first pass has the square-root bound under the stated word assumptions even if the final layer gives every key a different score.

For an arbitrary layer in the middle let \(a\) be the total prefix cost and \(s\) the total suffix cost, including both directions. Then
\[
 a+(s+1)C=\Omega(N).
\]
Simulate the prefix exactly by interaction, placing the public targets on Alice's side. Alice sends the chosen layer's target queries to Bob in \(O(tHmp)\) bits. For each comparison the query and the prefix transcript are now public. Each party's possible private inputs still number at most \(2^{tr}\), as needed by the real comparison protocol.

After the exceptional layer use a new cut separating the \(t\) target rows from *all* other rows. The suffix transcript is now taken for this cut. Its existence on the real full input suffices, even though neither party can compute the nontarget states after the exceptional layer. Guessing the transcript lets the target side compute its entire next state at every suffix layer by replay. Through the exceptional layer simulate just the \(t\) targets with communication \(O(tC)\), including the exchange of queries. The transcript guess is correct with probability \(2^{-s}\). The strong direct product proof with \(t=\lceil(s+2)/\alpha\rceil\) now applies. Default and cap all incorrect guesses. At logarithmic precision this yields a cube-root bound up to logarithms with two-level scores everywhere except one arbitrary layer. It yields a square-root bound when the exception is last.

## Limits

Three or more different exact scores can collapse to two rounded exponential weights. The proof needs a polynomial for the preimage of each level, and counting only the rounded weights can fail. For example, the score \(-C(i-j)^2\) with large \(C\) has a diagonal weight and zero off-diagonal weights on the internal grid. The diagonal indicator matrix has rank \(N\), even though the scores use three dot-product coordinates. Sharp equality heads and high-precision Fourier heads both remain outside the two-level argument. No general polynomial bound for unrestricted quartic Match3 follows here.
