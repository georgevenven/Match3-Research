# Match3 transformer complexity

For each row $i$ of a sequence of $N$ residues modulo $M$, output one bit.

$$ y_i = \mathbf 1\{\exists j,k \text{ such that } x_i+x_j+x_k=0 \pmod M\}. $$

This repository collects the research papers, Lean proofs, proof drafts, referee reports and finite checks for that question. The main case is $M=N^4$ with no positional information. The default allows repeated indices. Results for distinct indices say so explicitly.

**Two questions remain open here.** Can every deterministic two-layer model at the quartic modulus be proved to require $W\ge N^{0.01}$? Can a worst-case solver with logarithmic depth and genuinely logarithmic precision beat $N^{1/2}$ by a fixed power? The restricted results below do not settle either question.

[Results and scope](docs/results.md) · [Reproduce the checks](docs/reproduce.md) · [Corrections](docs/corrections.md) · [Full catalog](docs/catalog.md)

## Start with a result

| Question | What this collection establishes | First source |
| --- | --- | --- |
| When do two layers suffice? | With public row positions and $N<M\le CN$, a two-layer construction costs $O(C^2\log^3 N)$ in the stated model. | [Linear-modulus theorem](sprint/LinearModuli.lean) |
| What works without positions at $M=N^4$? | Five-layer constructions solve Boolean matching and exact counts with $O(\sqrt N\log N)$ cost. | [Decision](work/FiveSafe.lean) · [Counts](work/CountSafe.lean) |
| When does cube-root width suffice? | Every positive row must have a witness using two locally selected sets, each with at most $\lceil N^{1/3}\rceil^2$ symbols. The sets may overlap. | [24-layer construction and tests](sprint/AB/CubeRoot/README.md) |
| Does changing the alphabet change eventual subpower feasibility? | The $N+1$, $N^3$ and $N^4$ versions are equivalent for the specified exact-mean output-quantizer families. | [Transfer](work/AlphabetTransfer.lean) |
| What can an OR of separate summaries recover? | For simultaneous Boolean matrix product with at most $3t^2$ workers and equal side budgets, $t\le 48p^2+96$. | [Summary model](sprint/MultiTarget/README.md) |
| How far can a fixed shared embedding go? | With exact-mean output floors, polynomial tick range and spacing, and a short-word second layer, dimension $d$ forces $H\ge N^{\min(1/2,4/(2d+1))-o(1)}$ at fixed $d$. The final decoder is arbitrary. | [Proof](sprint/Columns/shared.md) · [Without spacing](sprint/Columns/shared-values.md) |
| Can limited triadic attention see every match? | With one sender-distance window, exact normalized reads obey $N\le w+2+512Hmp$. | [Window theorem](sprint/Triadic/README.md) |
| What does the matrix exponent imply? | A shared separated-product zero test on the unpadded Boolean product family requires $R\ge t^{9/4}$ for $N=3t^2$. This counts products. | [Matrix argument](sprint/Arithmetic/matrix.md) · [Lean certificate](sprint/Arithmetic/Rank/Checked.lean) · [Verification](verification/rank.txt) |
| How many directions survive a final real threshold? | For $N=3t^2$, $t\ge70$, all $t^2$ mixed coefficient matrices are independent even with arbitrary one-party terms and a zero-or-one-witness promise per target. | [Proof](sprint/AB/Simultaneous/checkerboards.md) · [Sharp rectangular loss](sprint/AB/Simultaneous/README.md) · [Lean](sprint/AB/Simultaneous/UniqueMatch.lean) |
| Can a diagonal tensor certify a two-layer bound? | An explicit low-cost model solves a promise whose rejection tensor contains an exponential diagonal. This obstructs a general conversion based on that restriction alone. | [Arithmetic tensor geometry](sprint/Arithmetic/README.md) · [Lean certificate](sprint/Arithmetic/Model/EndToEnd.lean) |
| Does an affine final readout avoid the diagonal obstruction? | One head and six coordinates suffice on every row of the cyclic promise. On the original disagreement count a modular polynomial needs degree $n-O(1)$ with logarithmic fractional precision. | [Decoder theorems](sprint/Arithmetic/Decoder/README.md) · [Lean](sprint/Arithmetic/Decoder/TickWords.lean) |
| Can sparse modular listing beat square-root width? | A deterministic cube-root-cost filter gives certified partial answers. There are inputs on which every target remains unresolved. | [Projection filter](sprint/AB/LiuProjection/filter.md) · [Three preprints](docs/december-work.md) |
| How much do simultaneous Euclidean and modular errors buy? | For one three-party diagonal with fixed relative error $0<\rho<1$, minimum slice rank scales as $1+d/(1+b/q)$. This is a bound on the decoded table. | [Short proof](sprint/Arithmetic/syndrome.md) · [Rank and wire exponents](sprint/Arithmetic/digit-tradeoff.md) · [Finite Lean bound](sprint/Arithmetic/Robust/RobustNet.lean) |

## Beyond Match3

[Guide to the models and proofs](beyond/README.md) · [Reproduce the checks](docs/reproduce.md#beyond-match3)

**Fast attention.** [Li's Open Problem 3](https://hexagonmath.org/pdf/2611.00132v1#page=22) has a negative answer for the stated vector-by-vector embeddings. A product of signed witnesses rules out even polynomially many copies at bounded spread and polylogarithmic feature dimension. [Paper](beyond/Li/paper/main.pdf) · [Proof and scope](beyond/Li/README.md) · [Lean theorem](beyond/Li/SpreadProduct.lean) · [Replay](beyond/Li/REPLAY.md)

**Signed Boolean matrix products.** For each switched output, the sharp bounds on the normalized sums of row and column maxima are both 3, and the sharp squared error bound is 4. The full signed model needs $(2-O(1/\ln t))t^2$ shared products. A restriction on the number of distinct NO scores gives superquadratic bounds. The unrestricted exponent remains open. [Proof and examples](beyond/BMM/README.md) · [Lean](beyond/BMM/Sharp.lean) · [Few distinct scores](beyond/BMM/levels.md) · [Robust rank](beyond/BMM/wedge.md) · [Gaussian proof](beyond/BMM/gaussian.md)

**Count3 with rereads.** Blocking residues refutes the proposed time–space dichotomy on a read-only input. A packed algorithm takes $O(n^2/S)$ time with $O(S)$ auxiliary bits for $\log_2(2n)\le S\le n$, optimal up to constants for complete sequential scans. [Argument](beyond/Count3/README.md) · [Executable Lean proof of the basic algorithm](beyond/Count3/Count3Algo.lean) · [Packed code](beyond/Count3/packed.py)

**Count3 at every prefix.** A causal decoder with absolute positions, polynomial logits, ReLU arithmetic and logarithmic precision computes all prefixes at depth $O_\varepsilon(N^{1/2+\varepsilon})$ for each fixed $\varepsilon>0$. The width depends only on $\varepsilon$. [Construction and hypotheses](beyond/Count3/allprefix.md) · [Fourier identity](beyond/Count3/CountFourier.lean) · [Continuous integer readout](beyond/Count3/CountReadout.lean)

**Generated tokens.** With a fixed deterministic first layer, no first-layer positional features and logarithmic-bit scalar reads, the two-layer lower bound is $\Omega(N/\log N)$ at the stated first-layer dimension budgets. At $N^2$ and $N^4$ a one-sided randomized Match3 algorithm attains it with logarithmic-dimensional second-layer keys. The linear-modulus Count3 algorithm is deterministic and fixed-width. [Model and proof](beyond/Inference/README.md) · [Optimal algorithm](beyond/Inference/tight.md) · [Fixed dimensions](beyond/Inference/upper.md) · [Lean arithmetic](beyond/Inference/InverseGrid.lean)

**A frozen index.** One small, rounded bidirectional pass on fixed addresses leaves $\Omega(N)$ bits or real comparisons per late pair-sum query. Even with an unrestricted extra $s$-bit global summary, $(s+1)(C+1)=\Omega(N)$ at quadratic and quartic modulus. The result allows adaptive probes and quantized dense reads. [Theorem and model](beyond/Indexing/README.md) · [Sender biases and causal ALiBi](beyond/Indexing/positions.md) · [Integer lines in Lean](beyond/Indexing/SwapLine.lean)

**Distinct inputs.** The lower bound survives the promise that no input label repeats, including across two sets of prescribed sizes. For strict causal Match3 at $M=2N+s$, [communication is of order $s$](beyond/Indexing/buckets.md) when $N^\eta\le s\le N$ for fixed $\eta>0$. The lower bound allows one rounded pass of fixed first-layer dimensions. The upper bound uses a public target and wide keys for the attention implementation. [Proof](beyond/Indexing/sets.md) · [Low-rank positional multipliers](beyond/Indexing/rank-bias.md) · [Threshold near $2N$](beyond/Indexing/alphabet.md) · [Two-sample inequality in Lean](beyond/Indexing/Switching.lean)

**Frozen-cache experiments.** In a matched-pair benchmark, eight reads cover four sources for a learned lookup with supplied modular arithmetic. A finite certificate explains its decisions, and a separate recurrent sweep shows where repeated reads can lose accuracy. [Results](beyond/Cache/README.md) · [Score certificate](beyond/Cache/lookup.md) · [Reproduction](beyond/Cache/README.md#reproduce)

## Read by topic

- **[Foundations](foundations/README.md)** contains the original positional proof and five volumes, with PDF and Typst sources.
- **[Lean core](work/README.md)** contains 349 modules and a [single-file edition](work/standalone/README.md). Start with the [model](work/PosFree.lean), the [word budget](work/TraceWords.lean) and the [declaration list](work/Verify.lean).
- **[Track A](docs/track-a.md)** covers lower bounds, communication, geometry, restricted final layers and the limits of rank arguments.
- **[Track B](docs/track-b.md)** covers general and promise-class algorithms, precision accounting, and failed constructions.
- **[Research notebooks](sprint/README.md)** include exact counterexamples, adversarial audits, runnable finite experiments and the [multi-target study](sprint/MultiTarget/README.md).
- **[Training snapshot](experiments/README.md)** reports held-out results of 192 completed two-layer fits. It is separate from the complexity results.

## Check the repository

From the repository root with Python 3.11 or newer, run

```sh
python3 -B tools/check_repository.py
python3 -B tools/smoke.py
```

The first command checks the archive, links and import coverage. The second reruns selected finite tests in temporary directories. [Lean replay](docs/reproduce.md) separates the Lean 4.24 project from the Lean 4.34.1 extensions. No compiler caches or model checkpoints are distributed here.

## How to interpret a claim

$W=mpHD$ charges feature width, word precision, number of heads and depth in the stated attention model. Local computation time and the number of evaluated scores are separate quantities. The cardinality of a stored alphabet can conceal a much larger internal arithmetic scale.

An axiom audit checks dependencies of the declarations printed by Lean. Hypotheses in those declarations still matter. Research notes and AI-assisted audits are working documents. Finite experiments can refute a proposed lemma or catch implementation errors. They cannot establish an asymptotic theorem. Read the [correction register](docs/corrections.md) alongside the older reports.
