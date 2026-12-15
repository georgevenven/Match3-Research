# Beyond Match3

The proofs concern three different resources. A short decoder can spend a lot of work on the prompt. A short communication protocol can use enormous local computation. A small number of bilinear products can use arbitrary coefficients. Comparisons between these resources require an explicit simulation.

## Choose a question

| Question | Result in this collection | Boundary |
| --- | --- | --- |
| Can many copies of a low-dimensional gap embedding implement disjointness? | [Li's Open Problem 3](Li/README.md) has a negative answer for the stated domain-wide, vector-by-vector embedding. [Paper](Li/paper/main.pdf) | This excludes a reduction, with no implication that general fast attention is impossible. |
| How many products can signed Boolean matrix multiplication share? | [The unpaired construction](BMM/wedge.md) and [a random projection](BMM/gaussian.md) give $(2-O(1/\ln t))t^2$ products in the square case. The bound rises to $\Omega(t^{9/4})$ when the [average number of distinct NO scores](BMM/levels.md) is $O(t^{1/4})$. | A superquadratic bound for arbitrary real scores remains open. The rank is joint tensor rank. |
| Can a small table count all pairs? | [Count3 with rereads](Count3/README.md) takes $O(n^2/S)$ time with $O(S)$ bits over a wide range. | The matching lower bound applies to sequential scans. |
| Can one causal network answer at every prefix? | [The all-prefix decoder](Count3/allprefix.md) uses $O_\varepsilon(N^{1/2+\varepsilon})$ layers with width fixed for each $\varepsilon>0$. | It uses absolute positions, logarithmic precision, polynomial logits and a specific arithmetic construction. |
| How many generated positions are required? | [Two-layer inference](Inference/README.md) gives $(T+1)w=\Omega(N)$ and a [matching Match3 construction](Inference/tight.md) at quadratic and quartic modulus with logarithmic-dimensional second-layer keys. | The lower bound needs the first-layer restrictions. The construction uses public randomness. |
| Does a single pass help if the target arrives later? | [The indexing theorem](Indexing/README.md) requires $(s+1)(C+1)=\Omega(N)$ even with $s$ arbitrary free advice bits. [The distinct-input version](Indexing/sets.md) covers two genuine sets. | Preprocessing has fixed addresses, deterministic tables and rounded exact means. A general static data structure has more freedom. |

## Experiments

The [frozen-cache benchmark](Cache/README.md) compares zero, one and two passes with a target supplied before or after prefill. Each matched pair has the same context and opposite answers. The [learned lookup](Cache/lookup.md) has a finite score certificate. The [recurrent controls and paired diagnostics](Cache/protocol.md) distinguish finding a witness from getting the decision right by another route. These tests impose no lower bound on trained models.

## Follow one proof

For the distinct-input result, start with [the construction](Indexing/sets.md). Two groups of fresh labels replace the repeated copies in the first indexing proof. The [switch estimate](Indexing/switches.md) controls all but one rounding boundary at once. A second group handles that boundary. The [Lean calculation](Indexing/Switching.lean) covers the two-sample counting step. The [positional extension](Indexing/rank-bias.md) bounds the rank of the cross-region **weight multiplier** and uses [comparison point location](Indexing/offsets.md). An [additional selection](Indexing/sets-values.md) removes minimum value spacing.

The distinction between a set and an array matters at linear modulus. For strict causal Match3 on distinct inputs, [the alphabet analysis](Indexing/alphabet.md) gives a linear communication bound for $M\ge(2+\delta)N$ with fixed $\delta>0$ and fixed first-layer dimensions. At $M=2N+s$ for $0\le s\le N$, [bucket counts](Indexing/buckets.md) take $O(s+1)$ comparisons. This is tight even after the restricted causal pass for $s\ge N^\eta$ and fixed $\eta>0$. The [one-way alternative in Lean](Indexing/BucketCode.lean) takes $O(s+1)$ bits with unrestricted local search. With repetitions allowed the [causal lower bound](Inference/README.md) already applies at $M=N$.

## Reproduction

From the repository root use `python3 -B tools/smoke.py --beyond` for the 14 finite transcript checks. They exercise proof steps and examples. They cannot verify asymptotic claims. [The replay instructions](../docs/reproduce.md#beyond-match3) give the Lean groups and their scope. [Li's separate replay](Li/REPLAY.md) uses a different toolchain and a pinned dependency.
