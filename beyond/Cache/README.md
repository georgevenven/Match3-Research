# What can a frozen cache answer?

Given a context $x_1,\ldots,x_n$, decide whether some $i<j$ satisfy
$x_i+x_j+t=0\bmod M$. In the **late** condition the reader gets $t$ after the cache is frozen. Every test context has two targets giving opposite answers. The late reader uses the same keys and values for both. The **early** condition permits a separate prefill with each target.

**The clearest result is a coverage effect.** A small learned score, combined with supplied modular arithmetic, recognizes a complement whenever it is queried. On 48 distinct symbols, eight dense reads examine four source symbols. They find the witness in 85 of 512 positives. Examining all 48 finds all 512. There are no false positives in either case. An [exact calculation](lookup.md) explains these decisions, including what happens to the score after rounding its keys.

A separate recurrent reader stays near chance even with the target available early, unless supplied with a target-dependent lookup. Its failures cannot establish that late queries are intrinsically harder. The [indexing lower bounds](../Indexing/README.md) have independent mathematical hypotheses and proofs.

## Results at equal read budgets

Each column uses the same 512 positive and 512 negative queries per split, modulo 4,096. Each row reports balanced accuracy. A dense read issues one query against the whole cache. Cost per read varies by method.

| Reader | 12 distinct | 24 distinct | 48 distinct | 24 slots, 8 values |
| --- | ---: | ---: | ---: | ---: |
| Learned score, late, 8 reads | 79.10% | 65.33% | 58.30% | 85.25% |
| Hand-designed, late, at most 8 reads, 0 passes | 79.10% | 65.33% | 58.30% | 85.25% |
| Hand-designed, late, at most 8 reads, 1 pass | 79.10% | 65.33% | 58.30% | 85.84% |
| Hand-designed, late, at most 8 reads, 2 passes | 79.10% | 65.33% | 58.30% | 90.23% |
| Recurrent, late, 8 reads, 0 learned passes | 49.70% | 49.91% | 50.24% | 50.24% |
| Recurrent, late, 8 reads, 1 learned pass | 49.01% | 49.26% | 50.17% | 49.92% |
| Recurrent, late, 8 reads, 2 learned passes | 49.60% | 50.23% | 50.22% | 49.16% |

The first four rows have 100% specificity. The first row's positive recall is **58.20%, 30.66%, 16.60%, 70.51%**, respectively. Only the first three columns have one positional witness per positive. The repeated column has 4–16. The recurrent entries average nine FP32 fits per cell with no supplied lookup. [All read budgets](lookup.md#the-complete-coverage-curve) · [Counts and costs](results/controls.txt) · [Learned score by seed](results/positive.csv) · [Recurrent recall, paired accuracy and ranges](results/summary.txt)

Two full sweeps of the same learned score illustrate the scheduling choice. Early computation makes $n$ complement queries during prefill, then pools once. Late computation alternates address and complement reads for $2n$ reads. Both answer every held-out query correctly for each of three fits. The algorithm supplies the complement calculation, the address code and the aggregation rule. It learns 145 score parameters from binary labels. These schedules output a decision. The hand-designed controller also reports a witness on the single-value-pair benchmark.

## What changes with more passes or reads?

* **Removing duplicate work.** The hand-designed first pass marks the first occurrence of each value. The second assigns those occurrences consecutive addresses. On the repeated split this raises eight-read recall from 70.51% to 80.47%. With distinct values neither pass saves a lookup. More prefill can cost more than the saved reads for a single query. See the [traffic accounting](protocol.md#cost-of-the-constructive-readers).
* **Reusing the same information.** On a fresh length-48 diagnostic, recurrent readers given an early equality kernel and no learned prefill pass fall from 97.30% on the first read to 62.08% on the eighth. Feeding the same first pooled vector into every update gives 97.14%. The cache never changes. [Paired intervals](results/contrasts.txt) quantify variation across contexts for these fixed fits.
* **Rounding a working lookup.** At gain 8, all three learned scores retain a certified gap after four-bit quantization of transformed keys. With the same intercept and three bits there are explicit false positives. This depends on the scale and encoding. [Proof and examples](lookup.md#rounded-keys)
* **Recognizing a shortcut.** A table recording which residues occur as pair sums modulo 256 attains 89.16% on length 12 without recovering a witness. The [leakage checks](protocol.md#shortcuts-and-paired-null) measure particular alternatives to retrieval. High decision accuracy alone cannot demonstrate a retrieval mechanism.

## Reproduce

Run from the repository root. The first command uses the Python standard library. It regenerates and exhaustively labels the data, checks result tables, prediction masks, intervals and exact score bounds, and runs 17 tests. Add `--benchmark` to recompute the constructive and quantized controls.

```bash
python3 -B beyond/Cache/replay.py
python3 -B beyond/Cache/replay.py --benchmark
```

For the full CPU replay use an environment with NumPy and PyTorch. The archived run used CPython 3.12.13, NumPy 2.5.5 and PyTorch 2.15.0+cpu. No external data or pretrained weights are needed.

```bash
python3 -B beyond/Cache/replay.py --benchmark --null --train
```

`--null` refits the grouped probes under paired label swaps. `--train` refits 111 models, compares all 5,760 original evaluation rows, the 3,528 pairs of diagnostic prediction masks, the raw-target results and the three fitted score matrices. Replay uses single-threaded kernels and checks exact archived outputs. Other library versions or CPU math kernels can change the fitted numbers. Keep Python assertions enabled. The scripts leave the archive unchanged.

[Protocol, costs and limitations](protocol.md) · [Score certificate](lookup.md) · [Benchmark generator](CacheControl/dataset.py) · [Constructive simulator](CacheControl/simulator.py) · [All result files](results/)
