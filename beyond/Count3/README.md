# Count3 in sequential scans

## What the counterexample changes

In [Ewer et al., equation (6) and Conjecture 6.1](https://openreview.net/pdf/6e2465ba26fb7c39999bc472f3fa366de1286376.pdf#page=7), the input has length $n$. Return
$$
 \left|\{(i,j)\in[n]^2:x_i+x_j+x_n=0\bmod n\}\right|\bmod n.
$$
The pairs are ordered. Equal indices and occurrences of the last symbol count. For the read-only repeatable input convention used here, a first scan can learn $x_n$ and $n$. The extra scan costs $O(n)$ time and $O(\log(2n))$ bits, even if charged entirely to time after seeing the last symbol. Take residues in $[0,n)$ or reduce word-sized inputs on the fly.

Partition the residues into consecutive blocks of length $b$, shortening the last as needed. For each block, scan once for its histogram. Scan again and for each $x_i$ add the stored count at $(-x_n-x_i)\bmod n$ if this complement belongs to the block. Each ordered pair contributes exactly once in the block containing $x_j\bmod n$. Reduce the answer at each addition. This costs $O(n\lceil n/b\rceil)$ word operations and $O(b\log(2n))$ auxiliary bits, including all length-specific workspace. At $b=\lceil\sqrt n\rceil$ both costs are little-oh of their respective conjectured alternatives. This is the residue-blocking algorithm proposed in the Beyond Match3 note.

**This refutes the stated dichotomy under the read-only scan convention.** Appendix E of the [preprint, where Count3 is equation (4)](https://arxiv.org/pdf/2410.01600v3#page=5) already allows rereading the input in the constant-space baseline. The counterexample invalidates an assumption used to argue for depth in Lemma 6.2. It does not construct a transformer, derive a contradiction to the conclusion of a conditional implication, or perform the computation at all prefixes in the displayed time.

A separate [causal decoder construction](allprefix.md) computes every prefix from one network for a maximum length $N$. Its memory, positional features and numerical operations are specified there. The scan lower bound below does not apply to that decoder.

## Tight tradeoff in bits

**Theorem.** For every $\lceil\log_2(2n)\rceil\le S\le n$, deterministic Count3 takes $O(\lceil n/S\rceil)$ full sequential scans of the read-only input, $O(S)$ auxiliary **bits** and $O(n\lceil n/S\rceil)$ word operations. This includes the costs of all lookup tables and their construction. On a word RAM with $\Theta(\log(2n))$-bit words, $S=\lceil\log_2(2n)\rceil$ gives $O(1)$ words and $O(n^2/\log n)$ time.

Conversely any bounded-error algorithm with $P$ such scans and $S$ bits of state needs $PS=\Omega(n)$. Thus the time bound is sharp up to constants when each pass scans the entire array. No lower bound for unrestricted random-access query sequences is asserted.

### Matching upper bound

Set $B=S$. Let $q$ be the largest power of two at most $\max(1,\lfloor(\log_2 B)/4\rfloor)$. Thus $q=\Theta(\log(2B))$. Starting at the first unprocessed residue $r$, consider the next $B$ bins, shortening this window at the end of the universe. Divide it into groups of $q$ bins, with a possibly shorter last group.

1. Scan the input for the mass of each group, clipping each count at $B+1$. Select the longest prefix of whole groups of combined mass at most $B$. If some group remains, call the next one the crossing group. Clamp the end of the whole groups to the actual end of the window.
2. Scan again and record the whole groups' frequencies using the packed representation below. For the crossing group count its at most $q$ bins individually, clipped at $B+1$. Take as many successive bins as fit the remaining occurrence budget. Process **one further bin** as the overflow bin. The clipped counts identify it exactly, and all preceding counts are exact. If the entire window fits, process it all without an overflow bin.
3. In a final scan, for each input symbol request the frequency of its complement. If the complement is in the processed part before the overflow, add that frequency. For the overflow bin, if present, count both its true frequency and how many times it was requested. Add their product. Keep the answer modulo $n$. Advance $r$ past all bins processed this round, including the overflow bin.

If a window failed to fit, more than $B$ occurrences were consumed, even if they all had the same value. Otherwise the algorithm consumed $B$ bins or finished. These charges give at most $2\lceil n/B\rceil$ rounds. Each ordered pair contributes once, in the unique round processing its second residue.

**Space and access time.** We describe the implementation because a word per group would exceed $O(B)$ bits for some budgets. Use a word RAM with shifts, bitwise operations and arithmetic on words of $\Theta(\log(2n))$ bits. For specificity [packed.py](packed.py) rounds $2\operatorname{bitlength}(n)+10$ up to a power of two for the word size. This accommodates counts up to $n$, the overflow product up to $n^2$ and all offsets. Only a constant number of global counters need full words. The remaining fields have $O(\log(2B))$ bits, including all local pointers. Round field widths up to a power of two as well, so indexing uses a word number and an in-word shift. A constant number of packed arrays costs at most $O(\log(2n))=O(S)$ extra bits for partial words.

A **chunk** stores at most $q$ occurrences on $q$ bins as runs of ones separated by a zero after every bin. The code fits in $2q$ bits. From the first scan the mass $m_j$ of each whole group is known, so preallocate $\lceil m_j/q\rceil$ contiguous chunks by prefix sums. These total at most $2\lceil B/q\rceil$. During the second scan the next occurrence updates chunk number $\lfloor\text{seen}_j/q\rfloor$ in that group. A table indexed by the chunk code and bin gives its new code. Empty groups allocate no chunks.

Between scans two and three, decode the chunks of one group at a time into $q$ temporary counters, taking $O(q)$ operations per chunk. Re-encode consecutive bins in maximal segments of cost at most $q$, where a bin costs one plus its count. A larger bin forms a singleton segment with a flagged ordinary counter. Pad a short group with empty bins. Any two consecutive segments together cost more than $q$, and the group's total cost is $q+m_j$. Pairing consecutive segments shows that there are at most $3+2m_j/q$ segments. Hence the overall allocation of $6\lceil B/q\rceil$ records in the implementation suffices. Each segment is a unary code or a flagged counter, in a field of the same width.

A header gives the first segment address and a $q$-bit mask of bin positions starting segments. A lookup on the mask and bin returns both the segment offset and the index within that segment. Another lookup decodes a unary count. The crossing group uses direct packed counters. All headers, chunks and segments occupy $O(B)$ bits. The temporary counters cost $O(q\log(2B))=O(B)$ bits. The conversion takes $O(B)$ time per round.

All the tables are uniform. Enumerate bit strings of length at most $2q$ and bin indices, ignoring invalid entries. Constructing and storing them costs at most $2^{2q}\operatorname{poly}(q)=O(B)$ time and bits. This includes the table for segment masks and requires no hardware population-count or leading-bit instruction. The few bounded sizes with $q=1$ only affect the absolute constant. This proves the upper bound, even for $B=\lceil\log_2(2n)\rceil$.

### Lower bound for complete scans

Let $k=\lfloor(n-1)/2\rfloor$. Give Alice and Bob independent $k$-bit strings $a,b$. At her position $i$, Alice inserts $i$ if $a_i=1$ and zero otherwise, for $1\le i\le k$. Bob's next $k$ positions contain $n-i$ if $b_i=1$ and zero otherwise. Pad the end with zero. Zero can be encoded by $n$ for a positive-integer input convention. Since $2k<n$, only opposite labels and two zeros can match. If $z$ is the number of zeros, the answer is
$$
 z^2+2\langle a,b\rangle\pmod n.
$$
The parties exchange their zero counts in $O(\log n)$ bits. Subtracting $z^2$ modulo $n$ and taking the representative in $[0,n)$ recovers twice the **integer** inner product, even at even moduli. Divide this integer by two and take parity.

A complete scan transfers at most one state across the split and one more on restarting. Include control state and retained information in $S$. A randomized algorithm can use a public random tape with fresh independent coins per phase. Thus its simulation computes inner-product parity with $c\le 2PS+O(\log n)$ bits including the final output bit. To see that $c=\Omega(k)$, fix coins with average error at most $1/3$ on the uniform inputs. For the sign matrix $H_{ab}=(-1)^{\langle a,b\rangle}$ one has $HH^\top=2^k I$. The absolute sum on any rectangle $U\times V$ is at most $2^{k/2}\sqrt{|U||V|}$ by Cauchy–Schwarz. A deterministic $c$-bit protocol partitions the input into at most $2^c$ monochromatic transcript rectangles for its own prediction. Summing the preceding bound and applying Cauchy–Schwarz again gives
$$
 1/3\ \le\ \text{correlation}\ \le\ 2^{(c-k)/2}.
$$
Consequently $PS=\Omega(n)$. The same calculation permits scans in either direction with public starting ends. It includes all preprocessing passes. Freely supplied input-dependent advice is outside this model.

## What was checked

* [reference.py](reference.py) implements the proposed square-root block algorithm. The independent quadratic oracle passed [50,069 exhaustive and 1,000 seeded cases](reference.txt), including the length-one case.
* [packed.py](packed.py) simulates packed word arrays. Its [test run](packed.txt) includes the smallest and largest budgets at small lengths, forced multi-bin groups, clipped counts, uneven final groups and the inner-product reduction. Python object overhead and the separate testing oracle are excluded from the word RAM analysis.
* [CountBlock.lean](CountBlock.lean) proves the ordered-pair identity, including the cases $i=j$ and $i=n$ or $j=n$, for residue intervals of every positive length. [Count3Algo.lean](Count3Algo.lean) proves that an executable array implementation computes that specification. [CountComplexity.lean](CountComplexity.lean) bounds its table length, entry sizes and loop lengths for $b=\lceil\sqrt n\rceil$. In particular, `count3_blocking_beats_dichotomy` proves the simultaneous little-oh statements. [CountAxioms.lean](CountAxioms.lean) lists the audited declarations. See the [replay](../../verification/count3.txt).
* The formal cost counts loop iterations, initialization and table bits for the simple version. The packed tradeoff and communication lower bound above are mathematical proofs. The Lean files make no assertion about runtime allocation, garbage collection or the cost of a particular machine instruction.

To reproduce the checks from the repository root with the [prepared Lean environment](../../docs/reproduce.md), run

```sh
python3 -B beyond/Count3/reference.py
python3 -B beyond/Count3/packed.py
(cd work && lake env python3 -B ../tools/lean_replay.py count3)
```
