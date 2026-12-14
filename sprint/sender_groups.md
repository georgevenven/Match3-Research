# A two-layer lower bound with a shared sender embedding

A position-free attention layer can use many heads on a single embedding. Counting the dimensions of their queries separately can give a poor bound. Here we use the dimension of the common **sender** features. This also lets the queries vary arbitrarily with the network's random tape.

## Theorem

Use \(N\) rows and \(M=N^4\), allowing repetitions and either convention on reusing indices. All rows carrying the same input symbol behave identically for fixed network coins. Assume success probability at least \(2/3\) at a designated row of every input. Local maps and the final decision are arbitrary.

In the first layer assume a fixed map \(u:[M]\to\mathbb R^d\), \(d\ge1\) fixed. Each head's score at \(x\) against \(y\) is
\[
                  s_h(x,y)=b_h(x)+q_h(x)\cdot u(y).
\]
The queries and shifts can be arbitrary functions of the receiver symbol and network tape. Each first-layer scalar value is affine in a fixed map \(z:[M]\to\mathbb R^f\), with \(f\) fixed. Assume at least one head. The affine form may depend on the tape, head and value coordinate. One may take \(z=u\). The number of heads can **grow** with \(N\). Write \(r\) for the total number of scalar reads before head mixing, counting at least one read per head.

A first-layer read is the affine-grid floor of the exact softmax mean, as in [opposite.md](opposite.md). The mesh \(\epsilon>0\) and offset can depend on the receiver, tape and read. In each such read suppose the sender value range is at most \(N^a\epsilon\) and distinct values differ by at least \(N^{-a}\epsilon\), for fixed \(a\ge1\). Scores have arbitrary magnitudes, and **means may lie exactly on grid boundaries**. Let \(C\ge1\) be the capped cost of the last-layer one-target protocol in [interactive_depth.md](interactive_depth.md), using error at most \(1/100\). This permits arbitrary dimension and unrestricted score spread in the last layer.

For each fixed \(\eta>0\) the two inequalities
\[
                 r(C+r)\le N^{1-\eta},\qquad
                 r^{2d}(C+r)\le N^{4-\eta}                       \tag{1}
\]
are incompatible for all sufficiently large \(N\). In particular
\[
      C+r\ \ge\ N^{\min(1/2,\,4/(2d+1))-o(1)}.                     \tag{2}
\]
Thus \(d\le3\) gives a square-root lower bound up to subpolynomial losses, even with unboundedly many heads. For \(r=N^{o(1)}\) the last-layer cost has to be \(N^{1-o(1)}\) for every fixed \(d\).

For the position-free matrix model an input-independent embedding that is fixed across tapes suffices. Take \(u=z=\mathrm{embed}\), with the key matrix absorbed into the queries, so \(d=f=m\). Even random first-layer matrices are allowed. For external monotone rounding to \(p\)-bit coordinates at the last layer, \(C=O(1+H_2 m_2 p\log^2(2N))\). In particular (2) applies to \(mpHD\) up to logarithms at \(D=2\) with a fixed common width, under the numerical assumptions above. A restriction to \(2^p\) word symbols alone does not bound either the total range in grid units or the distance between distinct values. This proof also does not simulate a floor on each normalized weight in the first layer.

## 1. Select groups before the inputs and coins

All constants below can depend on \(a,d,f,\eta\) and the numerical error budgets. Put \(\ell=\log(2N)\), \(L=\lfloor M/100\rfloor\). Use the two offset alphabets \(4L+[0,L)\) and \(12L+[0,L)\) of [opposite.md, Section 2](opposite.md). Let
\[
        T=\lceil r\ell^8\rceil,\qquad
        J=\lceil (r\ell^{10})^d\rceil,\qquad
        \Delta=\lceil(10a+50)\ell\rceil .
\]
On each alphabet partition the features \(u(y)\) into \(J\) disjoint groups of size \(k=\lfloor L/(2J)\rfloor\), leaving unused symbols, by the partition lemma in [opposite.md, Section 1](opposite.md). For any affine test on \(u\), the fraction of groups with varying ternary sign is \(O_d(\ell J^{-1/d})\). Coincident features present no problem. Each group \(G\) has a fixed nonempty representative list \(B_G\subseteq G\), of length at most \(f+1\), whose vectors \((1,z(s))\) form a basis of the span for the group. For **every** value projection, constancy on the representatives implies constancy on the whole group.

In each alphabet independently draw one prospective private group \(G\) and \(T\) reference groups uniformly with replacement. Their draws are all independent. Use all the representatives of the reference groups as public slots, preserving duplicates. In the following local estimate a receiver \(x\) comes from the other alphabet. Fix it, a tape and a read before considering the draws on the sender side.

Order the public sender slots by decreasing score for \(x\). Let \(s_0\) be the first and let \(s_1\) be the first with value different from \(v_{s_0}\), if it exists. In this paragraph scores and values refer to the fixed read. Call the receiver and read exceptional in this direction in any of these cases.

1. Some comparison of \(s_h(x,s_i)-s_h(x,y)\) with \(0\) or \(\Delta\), for an available \(i\in\{0,1\}\), changes ternary sign over \(y\in G\).
2. A representative in \(B_G\) has strictly higher score than \(s_0\).
3. A representative in \(B_G\) of value different from \(v_{s_0}\) has strictly higher score than \(s_1\), with a missing \(s_1\) interpreted as score \(-\infty\).

The first event has probability \(O_d(\ell J^{-1/d})\), since the reference list and receiver fix at most four affine tests independently of \(G\). For the other events consider **all** \(T+1\) lists of representatives together. Break ties in score by independent continuous priorities on the slots. The group containing the first slot and the group containing the first slot differing from it in value account for at most two of the \(T+1\) group indices. Unless the prospective private group is one of them, deleting it leaves both records unchanged, with the same convention for a missing second record. Thus neither strict failure can occur. This argument also bounds failure for any fixed ordering of tied public slots. Indeed if top-score public slots have distinct values, the second record has top score under every ordering and only a strictly higher private score can cause a failure. Otherwise the common top value and the best differing score are invariant. Exchangeability of **group indices**, including repeated draws and unequal list lengths, proves the bound
\[
               p_* = O_d(\ell J^{-1/d})+2/(T+1)
                         =O_d(1/(r\ell^8)).                      \tag{3}
\]

For a nonexceptional read, \(s_0\) dominates every sender in \(G\) in score. If any private label has a different value from \(s_0\), the spanning property gives a representative of different value, so \(s_1\) exists and dominates that representative. By constancy of the comparison at zero it dominates **all** of \(G\). Consequently the two-reference estimate [opposite.md, (2)](opposite.md) holds throughout the group for every cut. In addition a given reference is either within \(\Delta\) above every private score, or above every one by more than \(\Delta\), when it dominates the group.

## 2. Fix the references and form a matching

For a receiver label \(x\) in its own prospective private group let \(e_x\) be the expected number of exceptional reads at \(x\) over the network tape, using the opposite private group and opposite public list. Define \(e_x\) the same way at every public receiver slot. The two alphabets are sampled independently, so (3) applies to the random choice of these receivers also. In each direction the expected average \(e_x\) over the prospective private group is \(O_d(\ell^{-8})\). The expected **sum** over the public slots in each direction is \(O_{d,f}(T\ell^{-8})\), by conditioning on their own alphabet's draws. Fix all the groups and lists so that the sum of the two private averages and the two public sums divided by \(T\) is \(O_{d,f}(\ell^{-8})\), by averaging. Keep at least half of each private group by retaining labels with \(e_x\le K_{d,f}\ell^{-8}\), and remove every public label from those sets. The estimates for the original groups still apply to these subsets. All of these choices precede the two private strings, the multiplicities and the actual tape.

Assuming (1), choose \(n=\lceil c_0(C+r\ell^{c_1})\rceil\) with sufficiently large fixed constants, \(c_1>10\). Then \(J^2n+JT^2=o(N^4)\), since \(d+2\le2d+1\) for \(d\ge1\). There are \(\Omega(L/J)\) labels left on each side. By the matching argument of [opposite.md, Section 2](opposite.md), some \(t\) avoiding all public-public sums has at least \(3n\) disjoint pairs with offset sum \(t\). Choose the one-bit and zero-bit alternatives exactly as there. Every private label used has its unique complementary label outside the public slots. The designated target is \(-16L-t\bmod M\), and its Boolean answer is non-disjointness.

Include \(2n\) private slots, the two lists of public representatives, and one target slot, giving \(S=O(n+T)=O(n)\). Each slot receives \(1+c_i\) copies, with independent uniform \(c_i\in\{0,\ldots,\lfloor N/S\rfloor-1\}\). Fill with the target to length \(N\). All counts are public. A receiver slot carrying a public symbol is assigned to the party of its alphabet, and only that party needs its first-layer state. Compute the target state publicly by the single-receiver procedure of [opposite.md, Section 3](opposite.md).

## 3. The varying choice of reference is free

Consider Bob's contributions at all Alice's candidate private labels and public representatives. For the small-spread branch use the public basis test and small-spread protocol of [opposite.md, Section 3](opposite.md). In the remaining branch the exceptional receiver-read pairs are publicly identifiable, since the test uses the full fixed group and the public lists. Resolve them individually by rank comparisons of the exact two signed subtotals. One such read needs \(O_{a,c}(\ell^3)\) bits including binary search of the actual grid index and comparison error \(N^{-c}\) for any fixed \(c\). By Section 2 the expected number of these pairs in both directions is \(O_{d,f}((n+T)\ell^{-8})\). This includes the public reference receivers. There is no dependence on which of the private alternatives is actually active.

For all remaining receiver-read pairs, the argument of [opposite.md, Section 3](opposite.md) applies with one change. The reference used to center the Taylor polynomial can vary with the receiver. However the entire private sender group at this receiver is either dropped or approximated around **one** reference. Thus for each scalar read Bob sends one basis of the monomials in \(u(y)\) and their products with \(v_y\), with the rounded sum coefficients of the occupied private senders. These features are uncentered and independent of the receiver. For a dominating reference \(s\) within \(\Delta\) of all private scores, the polynomial
\[
                e^{s_h(x,s)}P_l(q_h(x)\cdot(u(y)-u(s)))(v_y-\theta)
\]
is a linear form on these same basis features. Its absolute evaluation on each named basis column is bounded by \(8N^{2a}R_\theta\) with \(R_\theta=\max_i e^{s_h(x,s_i)}|v_{s_i}-\theta|\) over the available references. Here one uses only references dominating **all** private senders. If \(s_1\) is present but some private sender scores higher, all private values equal \(v_{s_0}\), and \(s_0\) suffices. When neither applicable reference is close, drop the entire private contribution. This also covers a zero error radius. The pointwise bound (4) there follows with no new precision cost. Alice adds the public and own private counts exactly. Bob does the symmetric computation.

Now repair unresolved cuts by [opposite.md, Section 4](opposite.md), with expected communication \(N^{o(1)}rnS/N=o(n)\) by (1). Its count-cube bound is for fixed input strings and tape. We never condition it on the realized moment messages. The exceptional reads already cost \(o(n)\) in expectation. All other first-layer costs are \(r\ell^{O_{a,d,f}(1)}\), since the number of heads is at most \(r\). Choose \(c_1\) to cover their logarithmic factors. Capping both random expenses below a small fraction of the linear disjointness lower bound fails with probability \(o(1)\). The last simulation costs \(C\). Taking \(c_0\) large and comparison errors small gives a sub-budget public-coin protocol for non-disjointness with success above \(3/5\) on each input, the same contradiction as in [opposite.md, Section 4](opposite.md). This proves (1)–(2).
