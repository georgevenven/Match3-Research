# Simultaneous Match3 queries
14 December 2026

## What was proved

**A sharp communication bound on a restricted family.** Take two n-by-n Boolean matrices, make N = 3n² tokens modulo N⁴, and ask for all n² output entries simultaneously. An output is yes exactly when a row of the first matrix and a column of the second share a 1. A query labelled (j, i) asks for entry (i, j). The tags implement actual modular Match3 for either convention about reusing indices.

Each worker gets a p-bit summary of the entire first matrix and a q-bit summary of the entire second. Each summary can be an arbitrary function of its own side. Workers can use any test of those summaries and the public query. The answer is yes if any worker says yes. There is no separate learned query state in this model.

* [StarMatch.lean](StarMatch.lean) gives n³ ≤ 4W(2p² + 2q² + 8) for W workers. With W ≤ 3n² and equal budgets, n ≤ 48p² + 96. Thus the necessary budget per side grows at least as N^(1/4).
* When n = r², n² workers and r bits per side suffice. Assign each worker an inner index k, a block of r rows and a block of r columns. It stores the r left flags and r right flags for k, then tests the two offsets requested. This proves matching scaling on those sizes in the stated communication model.
* [StarSingle.lean](StarSingle.lean) proves n ≤ 256 × coordinates × bits for one normalized layer at a fixed target, with positive weights, monotone scalar quantization and arbitrary decoding.
* [IdentityBatch.lean](IdentityBatch.lean) gives a separate result for exact attention responses. On a fixed left identity input, all but at most H(K + V) targets have at least (⌊L/2⌋ + 1)²/50 attainable response vectors as the right list of length L+1 varies. See [Memory.lean](Memory.lean) for the shared, context-independent right keys and values. [NarrowStates.lean](NarrowStates.lean) shows that postprocessing by rounding can shrink this count while preserving decisions.
* [QueryUpper.lean](QueryUpper.lean) proves a query and reply require at least n combined bits when the right side learns about the left side only through that query. Arbitrary rounding and decoding are allowed.

## Why the worker bound holds

Allow disjoint sets of inner indices on each side, except for a single shared index k. At that index every possible positive forms a Cartesian product of two sets of bits. A worker that makes a sound positive claim must certify both bits. Otherwise, replacing one side by an input with the same summary and a missing bit would produce a false claim.

[ForcedBits.lean](ForcedBits.lean) bounds the average square of the number of certified bits by 2p² + 4 for a p-bit summary. Overwriting the certified bits loses no information when the message is kept. This gives the counting bound. The masking trick in [StarMasks.lean](StarMasks.lean) lets us sum over all k while charging each summary once. [StarClaim.lean](StarClaim.lean) and [StarBound.lean](StarBound.lean) finish the argument.

## What remains open

The OR and independent-summary assumptions are essential to this proof. A general second attention layer may use a learned query state and combine many weak signals. This does not settle unrestricted two-layer Match3 or Conjecture 19.

The grouped communication algorithm is proved. A separate two-layer softmax implementation passed the numerical checks in [star_results.txt](star_results.txt) on 81 inputs and 50,957 designated queries. Empty groups require a zero **key vector** for nonmembers of the sending role. The deliberately failing scalar-zero baseline is retained. The tests use high-precision Decimal calculations. The Lean files prove the token semantics and the normalized binary read under rounding separately. The complete end-to-end attention wiring is unfinished.


## Verification and replay

These sources target Lean 4.34.1 and mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The 55 research modules are accompanied by nine local support files. Several have compatibility edits for this compiler. Use this folder as its own import root. Mixing identically named modules from the Lean 4.24 project in the same build can give incorrect results.

The [archived logs](verified) retain nonempty reports from the original checks. The [replay instructions](../../docs/reproduce.md) describe the core and extended builds. The latter needs two modules from the pinned [OpenAI math checkout](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). The [geometry notes](../Geometry/README.md) track the separate upstream geometric premise.

Python checks cover [batches](check_batch.py), [ratios](check_ratios.py) and [star masks](check_stars.py). See the [arithmetic comparison](../Arithmetic/matrix.md) for the difference between an OR of local predicates and a shared signed sum.
