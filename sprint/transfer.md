# From decisions to one witness without added rows

Let \(M=N^4\), with index reuse. At target \(i\), the unknown set consists of the distinct partner values
\[
 S_i=\{v\in X:\ (-x_i-v)\bmod M\in X\}.
\]
An answer of zero means empty. An answer \(2+Mv+w\) gives two values occurring in the input and summing to \(-x_i\) modulo \(M\). One denotes an unresolved target. Position-free recovery of a particular row index among interchangeable copies would require additional information.

### Masking the same sequence

A query asks for the intersection bit of every \(S_i\) with a common filter \(F\). `SameMask.exact_mask` realizes it for \(M\ge90\) from a fixed batch of ordinary Boolean queries of the same length and modulus. Write \(b=\lfloor M/90\rfloor\) and label each token by \(2\lfloor x/b\rfloor+[F(x)]<360\). Enumerate two prospective partner labels, a wrap, a carry, and a target marker. Encode the low digit together with markers 1 and 3 for the two labels, using just 1 when equal. After subtracting the target's marker, a marker sum of 4 forces both distinct labels, whereas 2 forces the repeated one in the equal-label case. The carry and wrap recover the full sum. Only pairs including a marked partner are accepted. There are \(360^2\cdot27=3{,}499{,}200\) padded queries per mask. This is an asymptotic construction with very large constants.

For each bit position ask both possible polarities within a mask. A nonempty intersection is a singleton exactly when every pair has one true answer. The bits then recover the unique value. This test rejects every ambiguous reply from an exact oracle, even if several input rows carry the same value.

### Randomized, same depth, formalized for attention

For \(N\ge4\), let \(L=\lceil\log_2 N\rceil\), \(B=24L\), \(r=12L\). `WitnessBridge.params` supplies a prime \(P\ge\max(3N,M)\), \(P\le2^B\). Each independent draw uses uniform \(a,c\) in the field. Test every threshold \(2^j\) for \(0\le j\le B\) on \((av+c)\bmod P\). For every nonempty \(S_i\), some threshold gives expected intersection size \(\mu\in[1/3,2/3]\). Pairwise independence gives singleton probability at least \(\mu-\mu^2\ge2/9\). The same draw is shared across every target and threshold. The chance that any target remains unresolved on a fixed input is at most \(N(7/9)^r\le N^{-3}\). The stored draw sequence uses \(O(\log^2 N)\) bits. Uniform field elements can be obtained by rejection sampling.

For a position-free exact solver with width \(m\), word budget \(p\), head count \(H\) and depth \(D\), use
\[
 J=1+3{,}499{,}200\,(2r(B+1)B)+B .
\]
One ordinary call certifies absence. The final \(B\) calls carry the row's own input through the solver even without a residual. Relabel a true bit by zero, a false bit by one. The Boolean response equals the bit because three ones sum to less than \(M\), positive mixed sums cannot vanish, and the zero row may reuse itself. Block-diagonal parallel execution gives width \(Jm\), heads \(JH\), unchanged depth, and exactly \(J^2mpHD\) cost. The stored alphabet is preserved if it includes zero. Otherwise include zero, costing at most one extra bit. Arbitrary token-local maps are part of the model. This formal statement charges every lane including the large padding.

`WitnessBridge.always`, `simultaneous`, `same_words` and `resources` prove these assertions in `Match3Witness.lean`. Every seed gives a correct witness, a correct negative, or an explicit failure. The theorem assumes a correct Boolean solver. A bounded-error solver can first be repeated independently and voted on, using a union bound for all relevant calls. The resulting reduction permits a small probability of wrong answers unless witnesses and negatives are independently certified.

Consequently a lower bound for randomized simultaneous witness recovery at depth \(D\) transfers to exact Boolean Match3 at the same depth up to \(O(\log^6 N)\) and the zero-symbol convention. Such a bound must hold for the parallelized networks. Individual reporting or a restricted readout need not survive this transformation.

### Deterministic, adaptive

`Match3Adaptive.lean` proves an oracle version for every \(k\ge3\), with Lean parameter \(k-1\). There are \(k\) batches. Write \(d\) for the number of distinct values, \(A=\lceil d^{1/k}\rceil\), \(l=\max(1,\lceil\log_2 d\rceil)\), \(h=2l\), \(t=1024l\), \(q=8At\), \(K=64hq\). The mask count per stage is at most \(2^{256}+2^{20}\lceil N^{1/k}\rceil\max(1,L)^2\), before bit testing. When \(K^2\ge d\), the verified loose bound \(d\le2^{256}\) lets one test all singleton ranks directly.

Otherwise a fixed family of \(K\) masks on ranks has rank degree at most \(h\), and each nonempty set of at most \(q\) ranks has more than \(h/2\) times its size in incident masks. This gives a singleton by counting incidences. Every larger set meets at least \(K/128\) masks. `BuildMasks` proves existence by counting functions with small images. A second fixed table of \(d\) lists of at most \(t\) masks each misses any given set of density at least \(1/256\) on fewer than \(K\) lists, by `DenseLists.build`. These tables are nonuniform and independent of the input.

Start with all ranks in a common pool \(U\). Test every mask inside \(U\) with both bit polarities. Record all singletons and ignore solved targets. If a surviving target still has partners, its set meets at least \(K/128\) masks. Discard masks containing more than \(|U|/(2At)\) ranks of \(U\). At most \(K/256\) are discarded by the degree bound. Every active target now has a dense set of light masks hitting it. By averaging there is a list missing at most \(K\) active targets. Another list hits every missed target since \(K^2<d\). Keep only the light masks from these two lists and intersect their union with \(U\). This preserves a partner for every active target and shrinks \(|U|\) by a factor of at least \(A\). After \(k-1\) reductions there are at most \(A\) ranks left. The final batch solves all survivors. `PoolMatch.quartic` gives the correct answer at every row under the original oracle.

### Attention accounting for adaptive control

The following compilation is a mathematical argument separate from the Lean oracle theorem. Use the checkpoint's binary-prefix rank algorithm, two attention passes with all prefix lengths in parallel, to obtain ranks and multiplicities. Use fixed widths for the worst allowed \(d\le N\), with row-local table selection and unused lanes zeroed. A stage uses \(O((K+1)\log N)\) parallel solver lanes including carrying the row's state bits. Prior to these lanes each row needs only its own input, rank, multiplicity, pool membership, and any already recovered answer. Tags and filters are token-local. All large vectors of replies are processed before the next bank of solver calls.

A uniform head counts distinct ranks inside each mask by sending \(\lfloor(N+1)/m_x\rfloor\) from each copy of value \(x\) of multiplicity \(m_x\). Round to the exact integer sum first, then divide by \(N+1\) and take the ceiling. The deficit is below \(N+1\). For each rank's proposed list use its incidence vector as a query. A target key is its vector of hit light masks. The negative dot product times a large constant selects zero intersections. Count missing active targets using the same multiplicity weights. Split the ranks into two nonempty halves. For each half use the other half as a zero-score reference, returning a reference indicator and the selected payload. The ratio, multiplied by the reference population from a uniform head, recovers the sum. This avoids both empty denominators and loss of the reference row's own answer.

Choose the first eligible rank by testing for an earlier eligible rank in every sibling prefix at once. Equality on the parent prefix ensures a nonempty denominator. A uniform head broadcasts the winning rank, with its bit positions decoded by presence. Repeat for the second list after removing covered targets. Equal-value copies agree. Within these layers preserve needed local vectors with an equality head on rank. The case \(d=1\) is local. All control uses a constant number of layers per stage.

For these extra layers assume the usual dyadic grid \(1/S\), \(S\ge N\), and a public scale of logarithmic bit length in its numerical representation, as in the checkpoint. Equal selected masses in the internally floored model give the same nonzero coefficient to each selected row if off-masses floor to zero. Use integer payloads and divide one returned sum by another to cancel this coefficient, including an all-ones channel when group size is known. For exact normalized means rounded at output one can scale payloads by \(16(N+1)^5\) and take scores 0 or at most \(-C\) off the selected set with \(C\ge 20\ln(N+2)+\ln S\). The least reference fraction is \(1/N\), payloads before scaling are at most \(N+1\), and the resulting additive error after ratio recovery is below \(1/2\). Increasing \(C\) by one ensures strict underflow when needed. These integer scores, vectors and reference counts require \(O(\log N)\) extra bits under the checkpoint scales. Distinct control channels, routing heads, and bit copies are included.

With arbitrary local maps, the resulting coarse bounds are \(O(k(D+1))\) depth and
\[
 O\!\left(k N^{2/k}\log^6(2N)\,(p+\log(2N))\,mH(D+1)\right)
\]
total product. The constant is independent of \(k\), including the loose fallback. This is a reduction overhead multiplying a Boolean solver's resources. It gives no small Boolean solver by itself. Taking \(k=\lceil\log_2 N\rceil\) for large \(N\) yields polylogarithmic overhead with growing depth. A claimed fixed-depth lower-bound transfer must track the new depth and any depth dependence in the exponent.

The selection idea is related to [Alon and Naor's deterministic witness extraction](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/deran.pdf). Here the only oracle replies are Boolean, the masks are shared across targets, and the number of physical rows stays fixed.
