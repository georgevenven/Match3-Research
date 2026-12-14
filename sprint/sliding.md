# A position-free tradeoff for reporting witnesses

For \(M=N^4\), \(N\ge2\), and an integer \(k\ge2\), let \(b=\lceil N^{1/k}\rceil\) and \(B=\lceil N/b^2\rceil\). Replace \(k\) by \(\min(k,\max(2,\lceil\log_2 N\rceil))\), which preserves \(b\). Exactly \(N\) physical rows suffice for deterministic Boolean answers at **all** targets under both index rules in the checkpoint model. The following bounds include state retention and padding.

* Shared width \(m=O(b)\) with an absolute constant, at most ten heads, precision \(p=O(\log N)\), depth \(11k+9B-6\).
* Thus \(mpHD=O((kb+N/b)\log N)\). For fixed \(k\) the exponent is \(1-1/k\). Cube-root width costs cube-root depth, giving exponent \(2/3\) in the product. The best product here still has exponent \(1/2\).
* Every row uses arbitrary deterministic local maps. They can use \(O(b)\) words of scratch and \(O(b^2)\) word operations per layer by a two-pointer search for each sorted target. These maps are charged for storage. No small ReLU circuit theorem is assumed.

The sorted-block starting point is related to [Hajiaghayi, Lattanzi, Seddighin and Stein](https://arxiv.org/abs/1905.01748). The issue below is how to use less than square-root storage with a fixed set of workers and no positional labels.

## Rank and load balancing

Use \(4k\) base-\(b\) digits. Make two top-down passes of one layer per digit. In the first, each row selects rows sharing its prefix and receives the mean of one-hot next digits. Starting with population \(N\), multiply by the current population and round to recover the next population. At the leaf this gives the multiplicity \(m_x\). In the second pass do the same and also send \(\lfloor(N+1)/m_x\rfloor\) in the selected digit slot. Round the scaled mean to an integer, then divide by \(N+1\) and take the ceiling. In each digit class the total remainder over distinct values is at most \(N\), so the result is its exact diversity. The root gives total diversity \(d\). Summing counts of strictly smaller siblings gives zero-based rank \(z\). Equal symbols remain identical throughout.

Let \(g=\max(1,\lfloor d/b\rfloor)\), \(h=\lfloor d/g\rfloor\), \(J=\lceil g/h\rceil\). Group \(p\) has ranks from \(\lfloor pd/g\rfloor\) through \(\lfloor(p+1)d/g\rfloor-1\). Group lengths are between \(h\) and \(2b-1\). For \(d\ge b\), \(h\ge b\) and \(g\le N/b\), so \(J\le B\). For \(d<b\), \(g=J=1\). Rank \(z<gh\) owns \(a=\lfloor z/h\rfloor\) and up to \(J\) consecutive values of \(c\) starting at \((z\bmod h)J\), clipped to \(c<g\). This partitions \([0,g)^2\). Repeated rows can perform identical work since the return operation is OR.

## Searching without storing the endpoints

Process \(S=0,M,2M\) sequentially. Write \(E(p)\) for the largest symbol in group \(p\), with \(E(p)=3M\) for \(p\ge g\). For fixed \(a,c\) store the **integer**
\[
t=\min\{\ell:E(\ell)+E(\ell+a)+E(\ell+c)\ge S\}.
\]
It exists and is at most \(g-\max(a,c)\), including when a padded endpoint supplies the first crossing. Reject padded triples at the fetch stage. Every matching triple occurs at its crossing. Rotate its groups so a minimum comes first, then subtract that minimum to get offsets \(0,a,c\). The three maxima there reach \(S\), while all three maxima at any earlier step are strictly below the corresponding summands.

Initially \(0\le t<2b^{k-1}\). With \(\Delta=b^{k-2},\ldots,b,1\), maintain \(\ell_0\le t<\ell_0+2b\Delta\). Probe \(s=\ell_0+j\Delta\) for \(0\le j<2b\). Replace each in-range endpoint index by the preceding multiple of \(\Delta\), keeping padded endpoints at \(3M\). Each of the three shifted lists touches at most three aligned segments of \(b\Delta\) groups. A segment head selects by \(\lfloor p/(b\Delta)\rfloor\), and receives exactly the \(b\) sampled endpoints as presence/value pairs from group maxima. Nine heads suffice. For a segment entirely outside the range, select segment zero and ignore the result.

Use the first passing \(s\), or \(s=\ell_0+2b\Delta\) if none passed. We have \(t\le s\). If \(s>\ell_0\), failure at \(s-\Delta\) implies \(s<t+2\Delta\), since the rounded indices there would otherwise dominate all indices at \(t\). Thus \(\max(\ell_0,s-2\Delta+1)\) is the next lower endpoint. At \(\Delta=1\) probes are exact and \(s=t\).

Increasing \(c\) by one makes every tested sum lie between its old value and the old value one step later. Consequently the new crossing is \(t\) or \(t-1\), even at the padded boundary. Test just \(t-1\) with three head reads, except that \(t=0\) stays put. This is the source of the additive \(k+N/b^2\) depth.

## Fetch, compute, return

Fetch three groups with one head each. Each group sends its values and multiplicities, with a presence coordinate, indexed by within-group rank. Rotate the three groups in all three ways. For each target \(u\) check \(u+v+w=S\) locally. Strict mode additionally needs \(m_v>[u=v]\) and \(m_w>[u=w]+[v=w]\).

Use two return heads per rotation. Split ranks at zero versus positive. Each head sends the flags from one half by target group, with the other half serving as always-selected zero-valued references. A sender with no job uses the dummy key \(g\). Read the slot at the target offset, threshold at \(1/(2N)\), and OR over heads and rounds. If \(d=1\), all rows compute \(3x\bmod M=0\) locally, additionally requiring \(N\ge3\) for strict mode. Use harmless all-zero heads in idle layers with all scores zero. All rows pad to the public \(B\) batches and perform only local calculations on their own state and replies.

A copy head matching the symbol retains state at each layer. All other score and payload coordinates are computed locally and projected by sparse selections. There are at most nine search heads with \(2b\) output coordinates each, three fetch heads with \(6b\) each, or six return heads with \(4b\) each, plus the copy and a constant number of scalar labels. The depth is \(8k+3[(k-1)+2B+(B-1)]\).

## Finite precision

Let \(L=\lceil\log_2(4N(M+1)+1)\rceil\), \(R=2^L\), and \(P=R^4\) or \(R^{192}\). Equality uses \(-(\log_2 P)(q-r)^2\), a dot product of three integer coordinates. Reference keys use the zero vector. Each requested class is nonempty, redirecting unused lookups to a nonempty class. Nonselected exponentials are below \(1/P\). All live integer labels, retained registers and payloads are below \(R\) in magnitude (nonnegative payloads). For an integer payload with exact selected mean \(\mu\), either grid gives absolute error at most \(\eta=(NR+1)/P\). In fixed arithmetic only the probability floor contributes, since off-class exponentials round to zero and multiplication by integers stays on the grid. In output-rounded arithmetic use the leaked mass and the final floor.

Thus known-size sums round exactly. At a nonempty slot, if fraction \(f\ge1/N\) sends the identical integer \(v\le M\), the decoded quotient differs from \(v\) by at most \((1+M)\eta/(1/N-\eta)<1/2\). Empty slots and flags are detected at \(1/(2N)\). Ratios can use exact integer division of ticks. All scores, partial products and local registers fit a constant times \(L\) bits, for example \(768L\) with the larger grid. Powers \(b^{4k}\le 2^{4k}N^4\) used in digit extraction are public constants with \(O(\log N)\) bits. Exact exponential evaluation before its prescribed rounding is part of the model.

`sliding.py` checks the schedule, every decoded payload interval and all answers independently. It merges identical requests, omits inactive layers, and spot-checks the copy mechanism and explicit score matrices. It does not simulate dense zero-padded matrices at every stage.

## What is optimal here

Suppose a computation with \(N\) workers and \(T\) stages has at most \(w\ge2\) bits in any worker's complete state at a stage. For each true triple of distinct positions require that **some** state certifies that the given indices match, or certifies that the three named values are present. The choice can depend on the whole input and the triple. Under either reporting convention,
\[
\lfloor N/4\rfloor^2\le4NTw^2.
\]
This applies to the local fetch states here. General Boolean solvers and implicit counting methods can avoid this premise.

Put \(n=\lfloor N/4\rfloor\) and choose a uniform subset \(X\subseteq[0,n)\). Use \(n+i,5n+i\) for active symbols in the first two roles and add \(16n\) to both when \(i\notin X\). The third role contains \(N^4-6n-j\) for \(0\le j<2n\). For the designated triple \(i,j,i+j\) membership of both \(i,j\) in \(X\) is necessary and sufficient. The remaining at most three rows have unused fixed values.

A worker message forcing \(u\) active indices occurs with probability at most \(2^{-u}\). For integers \(w\ge2,u\ge0\),
\[
u^2+2w+1\le w^2+(2w+1)2^{u-w}.
\]
For \(u\ge w\) the right-hand excess over \(w^2\) doubles at each step and dominates by induction. For smaller \(u\) check \(w-1\) and \(w=2,u=0\) directly, and otherwise use \((w-2)^2+2w+1\le w^2\). Multiply by the message probability and sum over at most \(2^w\) messages. This gives \(\mathbb E u^2\le w^2\), bounding the expected number of certified pairs. Yet \(\mathbb E|X|^2\ge n^2/4\). Sum over workers and stages.

`WorkerBits.lean` and `Reporting.lean` prove this lower bound including the quartic embedding. `worker_bits.py` tests arbitrary nonlinear encoders. The scheduling proof above is separate from this lower bound.
