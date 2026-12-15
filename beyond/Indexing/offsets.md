# Point location with public normals and private offsets

The comparison model permits a search in which only one party knows the query point and only the other knows the offsets of the hyperplanes. The subtlety is that the querying party cannot evaluate a new normal depending on the other party's private offsets. The following proof uses a vertical decomposition to keep every new normal public.

## Lemma

Alice holds $x\in[-B,B]^d$, with $B>0$ public. Bob holds numbers $b_i$ and normal vectors $a_i$ for $1\le i\le n$. Every $a_i$ can be specified by $\ell$ bits using a public list. The list can also be fixed by previous messages. Coordinates and offsets may be arbitrary reals. Bob can recover **all** signs, including equality,
$$
                       \operatorname{sign}(a_i\cdot x-b_i),
$$
at cost
$$
             O\big(d(d+\ell)\log^2(2+n+d)\big)
$$
transmitted bits and real comparisons. If the entire indexed list of normals is public, take $\ell=\lceil\log_2(2+n)\rceil$. No distributional assumptions are required.

### A region described by few choices

Give Bob any sublist of $m$ tests. He sends the normal indices to Alice. With $O(m)$ comparisons they get all signs on that sublist, doing two tests for equality when needed. Orient every tested halfspace so that $x$ satisfies its weak inequality, keeping equality constraints as two inequalities. Include both box inequalities on each coordinate. The resulting system has $O(m+d)$ constraints.

Write $z=(y,t)$. View all inequalities with a nonzero last coefficient as upper or lower bounds on $t$, dividing by that coefficient with the correct orientation. At $y=x_{1:d-1}$ choose a largest lower bound $L(y)$ and smallest upper bound $U(y)$. The box ensures both lists are nonempty. Ordinary tournaments cost $O(m+d)$ comparisons. In each test Alice evaluates the inner product of $y$ with a **known** difference of two scaled normals, while Bob handles the offset difference. Both parties learn the answers. They therefore agree on the orientations and winners without extra messages, using a public order to break ties.

Continue on the first $d-1$ coordinates with

* the constraints independent of $t$,
* $L'\le L$ for every other lower bound, and $U\le U'$ for every other upper bound,
* $L\le U$.

Keep the projected coordinate box explicitly, avoiding duplicate copies of its existing constraints. All normals are computable from the original normals and choices, and all offsets by Bob. The two winning bounds merge into one consistency constraint and every other bound produces at most one constraint. Hence elimination never increases the list size, and the total cost after specifying the normals is $O(d(m+d))$. Record whether $t=L$, $t=U$ or $L<t<U$ at the query, including the case of both equalities.

After $d$ steps Bob can describe a nonempty region $R$ containing $x$. Reconstruct from dimension zero in reverse order. At each stage impose the recorded relation of $t$ to $L(y)$ and $U(y)$, with exact ties. The projected region already preserves the signs of all comparisons of the candidate bounds with the winning bounds. Thus every original inequality has the same status, strict or tight, throughout $R$ as at $x$. This proves by induction that every test on the sublist has constant sign on $R$.

Fix Bob's full input. The number of possible descriptions of $R$ across all sublists and queries is at most
$$
                          (C(n+d))^{C d}                            \tag{1}
$$
for an absolute constant $C$. In fact $R$ itself requires only the successive two winning constraints and the status of the coordinate between them. A projected constraint is either a previously existing constraint, one updated by the current winner on its side, or the new consistency inequality. Thus a winner can be described by its original signed index or by the level of its creation as a consistency constraint. All transformations on it are determined by earlier winners, since the sign of each eliminated coefficient is then determined. Use a canonical orientation for inequalities and retain the orientations under projection. Nothing about discarded constraints is needed to reconstruct the region. This gives (1), including for lower-dimensional faces.

### Reducing the list

Say an index conflicts with $R$ if its sign varies anywhere on $R$. A sublist sampled independently and uniformly with replacement misses any fixed conflict set of size greater than $n/2$ with probability at most $2^{-m}$. By (1), some sublist of size $m=O(d\log(2+n+d))$ meets every such set. Bob can choose it deterministically with unrestricted local computation. He needs only his own hyperplanes for this existence argument.

Run the preceding procedure. Since all sampled signs are constant on the resulting region, at most $n/2$ indices conflict. Bob can compute their identities and the remaining constant signs locally, for instance by real linear feasibility with strict and weak inequalities. Repeat on the conflicts, sending fresh normal indices in each round. When fewer than $m$ remain use direct comparisons. This costs $O((d+\ell)m\log(2+n+d))$ units, proving the lemma. $\square$

### How the lemma is used

In [the positional extension](rank-bias.md) Alice's $x$ consists of a few weighted sums of private values. Bob needs their projections along many known directions at many unknown cut endpoints. The proof does not give Alice access to the endpoints, and does not charge an unbounded-precision coefficient as one bit. Each real comparison charges one unit under the precise convention in [the indexing proof](README.md#1-model-and-conclusions).
