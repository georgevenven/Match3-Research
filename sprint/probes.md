# A square-root bound for two adaptive reads

Fix the quartic Match3 task. Every token must receive the correct Boolean answer, or one genuine pair on a positive token and an indication of absence on a negative token. The first proof assumes joint success at least \(2/3\) for every input. The stronger result below needs only a separate guarantee on each output. The hard inputs have distinct tokens. Both rules on index reuse give the same answers there.

**Model.** Split the input into data and queries. An arbitrary encoder stores \(S\) cells of \(b\) bits. A common message of \(s\) bits can depend on the entire input. The encoder may depend on the data and this message. Each output uses the public model, random coins, its own query and position, and the common message. It reads at most \(r\) cells, one at a time. Addresses can depend on earlier answers, and the decoder can combine the contents arbitrarily. All coin tosses can be public, including a separate random tape for each output. There is no computation bound.

**Theorem.** For fixed \(r\ge1\) and \(S\ge N\), either \(s=\Omega(N)\) or
\[
 S(b+\log(2N))=\Omega_r(N^{1+1/r}).
\]
In particular \(S=N,\ s=o(N),\ r=2\) forces \(b=\Omega(\sqrt N)\). If all snapshots of \(N\) workers over \(D\) stages can be used as the \(S=ND\) cells, this gives \(D(b+\log(2N))=\Omega(\sqrt N)\). The proof also gives the latter bound with \(b\) in place of \(b+\log(2N)\) when \(S=N\), or when \(D\log N=o(\sqrt N)\). A decoder reading a whole row of \(m\) words uses \(b=mp\). More heads or more stages may make many more reads possible.

The reduction uses cell sampling, a standard idea in data structure lower bounds. [Chung and Larsen, Theorem 2](https://arxiv.org/pdf/2203.09334#page=2) give an adaptive logarithmic query lower bound for 3SUM indexing. Here the exponent for a specified small number of probes matters. We give the argument explicitly, including the batch message and the allowed error. No priority claim is needed.

## A hard distribution with many negative answers

For large \(N\) choose an odd prime \(N/8<n\le N/4\) by Bertrand's postulate. Let \(V=\{2ni+(i^2\bmod n):0\le i<n\}\). All nonzero ordered differences are unique. Indeed equality of two differences forces equality of the index differences by the low digits. Reducing modulo \(n\) and cancelling that nonzero difference gives equality of the index sums modulo \(n\). Since \(n\) is odd the indices agree.

Take \(X\) to be a uniform \(n\)-subset of \([0,6n^2)\). Use \(Q=[2n^2,6n^2)\) as the universe of queries of size \(H=4n^2\), and put \(K=20n^2\). The data consist of \(K+x\) for \(x\in X\) and \(3K+v\) for \(v\in V\), in a fixed order. Use \(N-2n\) uniform distinct query values \(u\) in random order, represented by \(-4K-u\bmod N^4\). There is no padding. All triples have signed sums of magnitude below \(N^4\) and low parts of magnitude below \(K\). The only possible zero tags use one row of each kind. Hence a query is positive exactly if \(u\in X+V\). At most \(n^2=H/4\) queries are positive for any \(X\).

For any fixed \(m\le n/2\) distinct queries, their translates \(u-V\) lie inside the data domain and intersect pairwise in at most one point. Their union has size at least \(mn-\binom m2\ge3mn/4\). Thus
\[
 \Pr_X[\text{all }m\text{ are negative}]
 \le(1-m/(8n))^n\le e^{-m/8}.
\]
Even having at least a \(127/128\) fraction negative has probability at most \(e^{-m/16}\). To see this, union-bound over the choices of exactly \(\lceil127m/128\rceil\) negative positions and use the natural entropy bound \(\binom m{\lfloor m/128\rfloor}\le e^{h(1/128)m}\). The resulting exponent is at most \(h(1/128)-127/1024<-1/16\).

## Why adaptivity does not prevent replay

Fix all coins. For fixed data and a common message, each query slot now defines a deterministic answer for every possible query, irrespective of the remaining slots. Invalid message paths are capped and given default answers. Write \(\epsilon=1/2048\). If every slot has error fraction above \(\epsilon\), the chance of getting the entire random batch right is at most \(C_0 e^{-\epsilon N/2}\). This is immediate for independent draws. Conditioning on distinctness costs only an absolute constant \(C_0\), since \(H=\Theta(N^2)\). A union bound over \(2^s\) messages allows the encoder to see the batch through the message.

Otherwise consider a slot with error fraction at most \(\epsilon\) over all \(H\) possible values. Pad each query's probe set to exactly \(r\) distinct cells by skipping repeated reads and adding deterministic unused addresses. Let
\[
 k=\min\{S,\ r+\lceil S(n/H)^{1/r}\rceil\},\qquad m=\lfloor n/2\rfloor .
\]
A uniform \(k\)-subset of cells contains a fixed probe set with probability \(\binom kr/\binom Sr\ge n/H\). For the given data the actual path is fixed even when addresses are adaptive. A partial memory can replay the path until an unavailable read. Complete replies, including the deterministic padding, are exactly those whose entire path lies in the subset.

Give a captured true negative weight 1, a captured false negative weight \(-256\), and all other replies weight zero. The expected weight is at least
\[
 (n/H)\bigl(3H/4-257\epsilon H\bigr)>n/2 .
\]
Hence some subset certifies at least \(m\) negative predictions with false fraction below \(1/257\). Here the weights are a proof device. The decoder never receives a correctness bit.

Fix the slot, message, cell addresses and cell contents. The set of completed negative predictions is now a *fixed* subset of \(Q\), independent of the random data. If it has at least \(m\) elements and false fraction below \(1/257\), a fresh uniform \(m\)-subset has false fraction at most \(1/128\) with probability at least \(1/2\) by Markov. Averaging in the other order and using the negative-query estimate bounds the probability of this transcript property by \(2e^{-m/16}\). This step avoids pretending that a data-dependent choice of which queries are correct is free.

Averaging over coins, joint success is therefore at most
\[
 2^s\left(C_0 e^{-\epsilon N/2}
 +2N\binom Sk 2^{kb}e^{-m/16}\right).
\]
For \(s=o(N)\), constant success forces \(k(b+\log_2(eS/k))=\Omega(N)\). Substituting \(k\) proves the theorem. The same conclusion holds with \(s\le cN\) for sufficiently small absolute \(c>0\).

## A version allowing access to all query values

Suppose the stored memory is fixed given only the data and the coins. Give every decoder the **entire query batch** as well as its own slot, and allow a fresh data-dependent \(s\)-bit message per batch. Each decoder still makes at most \(r\) private reads. Then for fixed \(r\), \(S=N\),
\[
 (s+1)(b+\log(2N))^r=\Omega_r(N).
\]
Here is a proof. The case \(s\ge cN\) is immediate. Take \(J=\lfloor cN/(s+1)\rfloor\) disjoint batches drawn by random permutation of \(Q\), for a sufficiently small absolute \(c\). Since \(n>N/8\), \(H>N^2/16\), so there is room. Each batch has the original marginal distribution. The expected number of negative queries in fully successful batches is at least \((3/4-1/3)J(N-2n)\). This uses only separate batch guarantees. Thus one can fix the query lists and all coins so that, with constant probability over data, there are at least \(J(N-2n)/4\) such queries. Use one common preprocessing random tape shared among the batches and arbitrary public decoder coins. Exact independence among batches is unnecessary.

For those data encode the \(J\) messages and \(J\) flags telling which full batches succeeded. Sample \(k=\min(N,r+\lceil N(4m/(J(N-2n)))^{1/r}\rceil)\) common cells. On taking \(c\) small enough, cases of bounded \(J\) may be absorbed in the trivial \(s=\Omega(N)\) regime. Some sample completes at least \(m\) negative queries from the flagged batches. All those predictions are correct and their values are distinct. Replay chooses the first \(m\) completed negatives in the public order. The transcript count is at most \(2^{J(s+1)}\binom Nk 2^{kb}\). Each transcript's \(m\) chosen queries are all negative with probability at most \(e^{-m/8}\). Since \(J(s+1)\le cN\), the claimed bound follows by taking \(c\) sufficiently small. This argument requires the *same memory* across batches.

## More reads and separate error guarantees

The same model admits a stronger bound. For absolute constants \(c_1,c_2>0\), suppose \(s\le c_1 N\), \(1\le r\le c_2\log_2 N\), and \(S\ge N\). It is enough for **each individual query** to be correct with probability \(2/3\) on every input. Then
\[
              S\left(b+\frac{\log_2(2N)}{r}\right)
                 =\Omega\!\left(rN^{1+1/r}\right)
                 \tag{1}
\]
with an absolute implicit constant. Thus with linear space in words and \(O(\log N)\)-bit words one needs \(\Omega(\log N)\) adaptive reads. Indeed \(r=o(\log N)\) would require \(N^{1/r}/(\log N/r)=O(1)\), impossible. If more than \(c_2\log_2 N\) reads are already made this last conclusion holds directly.

The main change is to exhibit a much larger set of queries on which a short replay predicts absence with unusually few mistakes. The probability estimate must now decay exponentially in \(Nr\), even though the database has only \(\Theta(N)\) elements.

### A quadratic curve with few repeated differences

Take an odd prime \(N/24<n\le N/12\) and the additive group \(G=\mathbb F_n^2\). Let \(V=\{(i,i^2):i\in\mathbb F_n\}\). Choose \(X\) uniformly among the \(\lfloor n/4\rfloor\)-subsets of \(G\). The query \(u\in G\) asks whether it belongs to \(X+V\). At least three quarters of the \(n^2\) queries are negative, for every \(X\).

Encode the two field coordinates by their integer representatives in \([0,n)\), using \(e(a,b)=a+3nb\) and \(K=30n^2\). Use data rows \(K+e(x)\) and \(3K+e(v-\sigma)\), where \(x\in X\), \(v\in V\), and \(\sigma\in\{0,n\}^2\) is subtracted in the integers. The remaining \(q=N-4n-\lfloor n/4\rfloor=\Theta(N)\) rows are distinct uniform queries \(-4K-e(u)\) modulo \(N^4\), in random order. Every possible low-part triple has absolute sum below \(K\), and no nonzero signed total can wrap modulo \(N^4\). The tags force one row of each kind. In the first coordinate the signed difference is strictly between \(-2n\) and \(2n\), so the radix \(3n\) forces both coordinates separately. The four copies handle the two possible carries in each coordinate. All input symbols are distinct, and a query is matched precisely when its answer is yes.

For distinct \(i,j\) the difference \((i-j,i^2-j^2)\) determines \(i-j\) and \(i+j\), hence determines the ordered pair. For any fixed \(U\subseteq G\) of size \(m\) and a uniform \(x\in G\), the number \(Z=|(x+V)\cap U|\) satisfies
\[
 E Z=m/n,\qquad E[Z(Z-1)]\le m(m-1)/n^2,\qquad
 \operatorname{Var} Z\le m/n .
\]
The second inequality counts two different queries that can be covered by the same \(x\). Each ordered pair has at most one such \(x\).

### The tail for a large set of predictions

Take \(t=2^{40r}\) and **any fixed** \(U\) with \(m=|U|\ge nt\). First draw \(\lfloor n/4\rfloor\) independent points of \(G\). Remove from \(U\) all queries covered by the new translate at each step. While at least \(5m/6\) remain, the conditional mean of the removal count is at least \(5m/(6n)\), and its conditional variance is at most \(m/n\). By Chebyshev the conditional probability of removing fewer than \(3m/(4n)\) is at most \(144n/m\le144/t\). Define a bad step to require both the large remaining set and the small removal.

If the total removed is at most \(m/6\), at most \(2n/9\) steps could have removed at least \(3m/(4n)\). There are at least \(n/40\) bad steps for large \(n\). For each specified set of step numbers multiply the conditional bounds in their time order. Union-bound over step sets and condition on no repeated point, an event of probability bounded below by a positive absolute constant. This gives
\[
 \Pr_X[|U\cap(X+V)|\le m/6]
 \ \le\ O(1)2^{n/4}(144/t)^{n/40}\ \le\ 2^{-nr/2}
 \tag{2}
\]
for all large \(n\). In particular no assumption of independence among the answers is needed.

### Locating a useful replay with marginal error

Score a negative prediction by \(1\) if correct and \(-5\) if false. Score positive predictions by zero. The expected average score of the actual query slots is at least
\[
 (2/3)(3/4)-5(1/3)(1/4)=1/12 .
\]
This uses the separate guarantee on each valid input and slot. The probability the average is at least \(1/24\) is bounded below by a positive constant, since scores never exceed one.

Fix the database and the coins. For a fixed message and slot the padded decoder now defines a function on \(G\). If every slot's mean over \(G\) is below \(1/48\), the probability this message achieves average at least \(1/24\) on independent queries is at most \(\exp(-\Omega(q))\) by Hoeffding for independent variables in \([-5,1]\). Conditioning the \(q\) queries to be distinct costs a constant because \(q=O(n)\) and \(|G|=n^2\). Take a union bound over the \(2^s\) messages and choose \(c_1\) small enough. With constant probability over database and coins, some slot and message have mean at least \(1/48\).

Take \(r\le\log_2(n)/80\), which holds by making \(c_2\) small enough. Sample
\[
 k=r+\left\lceil S(48t/n)^{1/r}\right\rceil
\]
cells. This is below \(S\) for large \(n\). By padding and replay as above, the expected captured score for the good slot is at least \((48t/n)n^2/48=nt\). Fix a sample achieving this. All its completed negative predictions form a set \(U\) of size at least \(nt\) with fewer than a sixth false. Each choice of slot, message, cell addresses and contents fixes this entire set, so by (2) and a union bound the probability over the database for each fixed tape is at most
\[
 q\,2^s\binom Sk2^{kb} 2^{-nr/2}.
\]
Comparison with the constant lower bound yields \(k(b+\log_2(eS/k))=\Omega(nr)\). Here \(k=O(Sn^{-1/r})\), including the additive \(r+1\) since \(S\ge N\), and \(\log_2(eS/k)=O(\log(2N)/r)\). This proves (1).

### If each decoder also sees the batch

For the whole-batch decoder with **one shared data-only memory** across batches, put \(J=\lfloor c_3 N/(s+1)\rfloor\) for a sufficiently small absolute \(c_3\), and suppose \(1\le r\le(\log_2 J)/80\). Then
\[
          S\left(b+\frac{\log_2(2N)}{r}\right)
             =\Omega\!\left(rN J^{1/r}\right).
\]
Draw \(J\) disjoint query batches by a common permutation of \(G\), possible since \(Jq\le n^2\). The expected average score is again at least \(1/12\). Fix the batches and tapes giving average at least \(1/24\) with constant probability over the data. Allow all \(Js\) message bits. Sampling \(k=r+\lceil S(24nt/(Jq))^{1/r}\rceil\) cells yields a replay with captured score at least \(nt\). Query values are all different, so (2) applies directly to that replay. The transcript count is at most \(2^{Js}\binom Sk2^{kb}\). Using \(Js\le c_3N\) and \(k=O(SJ^{-1/r})\) proves the bound. If the database itself may be recoded after reading every query, even a one-bit answer array can be stored. Thus the order of information matters.

### Relation to static indexing

For a single query with no batch message, the good-slot argument is immediate from the mean score. This gives the same (1) for randomized adaptive 3SUM indexing in a cyclic group of appropriate quadratic size. For input sets of size \(l\), choose \(l/24<n\le l/12\) as above. Use the two positive data tags, pad each set to \(l\) by distinct values at tags \(10K,12K\) with offsets \(0,\ldots,l-1\), and ask for the sum \(4K+e(u)\) modulo \(40K\). The padded sums cannot answer these queries, and no sum wraps. The proof uses only \(n=\Theta(l)\) and applies with \(l\) in place of \(N\). This identifies the improvement relative to the expression \(\Omega(\log l/\log(Sb/l))\) in [Chung and Larsen, Theorem 2](https://arxiv.org/pdf/2203.09334#page=2) at linear word space and logarithmic word length. It does not assert priority over all data structure results.


## Limits of the result

A sequence of two probes can combine two replies arbitrarily. This is stronger than a single reporting cell for each answer. Conversely, general attention can access all keys, can change its entire state array in response to a batch, and can depend on absent keys through its normalization. Having just two layers or two heads does not imply a two-probe algorithm. No result here forces the same exponent for unrestricted attention.

`check_probes.py` checks the arithmetic encoding, the negative-set bound, adaptive address replay and counterexamples to invalid simplifications. The proof itself is mathematical.
