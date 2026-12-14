# Two-layer training study

The completed [factorial study](two_layer.csv) has 192 CPU fits. On the planted quartic distribution, the mean balanced token accuracy was 50.001%. Across those 72 fits, none recovered even one complete held-out sequence. On the structured $2N$ distribution, the mean was 56.166%. This measures the specified training setup. It provides no worst-case lower bound or evidence that all optimizers must fail.

## What was measured

Each row is one trained model. Balanced accuracy is the mean of positive recall and negative recall over all test tokens. Exact accuracy counts the sequences whose **entire** answer vector was correct. Test metrics are averaged equally over fits below. The maximum is descriptive and uses the same test splits. The fits share data, so they are not 192 independent samples of generalization error.

| Input family | Fits | Mean balanced accuracy | Best balanced accuracy | Mean exact accuracy |
| --- | ---: | ---: | ---: | ---: |
| Small, $M=2N$ | 72 | 56.166% | 72.810% | 2.683% |
| Planted, $M=N^4$ | 72 | 50.001% | 50.680% | 0% |
| Matched diversity, $M=N^4$ | 24 | 50.005% | 50.386% | 0% |
| Lifted small inputs, $M=N^4$ | 24 | 56.035% | 66.564% | 2.116% |

The [generator](data.py) uses index reuse. Small inputs draw a restricted number of distinct symbols and randomize their multiplicities. The large family plants triples. The matched control also matches the small family's distinct count and targets a similar positive rate. The lift maps $x$ to $xN^4/(2N)$, preserving every modular equation in the small instance.

**The lift is an implementation control.** The [encoder](models.py) maps both sides of each paired comparison to the same integer grid, then supplies binary and sine/cosine features. All 24 width-32 pairs produced identical held-out logits byte for byte. The small row in the table pools three widths, whereas the lift uses one. This experiment cannot establish that training independently invented Fourier features. Demonstrating use of a particular algorithm would require causal interventions.

## Reproduce

The grid uses $N\in\{16,32,64,128\}$, positions on and off, seeds 137, 271 and 563, and widths 16, 32 and 64 for the primary families. Controls use width 32. Each fit uses 8,192 training sequences, 512 test sequences, 500 AdamW updates with batch size 16, learning rate 0.002, split seed 84007, and CPU float32. See [the trainer](fit.py) for exact schedules and split logic.

Run from the repository root. The first command needs only Python. The second needs NumPy and PyTorch. The reference CPU environment used Python 3.12.13, NumPy 2.5.5 and PyTorch 2.15.0+cpu.

```sh
python3 -B experiments/summary.py
python3 -B experiments/repeat.py 0
```

[The summary](summary.txt) validates the design, confusion counts, accuracy identities and paired digests. [The replay](repeat.py) accepts a zero-based row from 0 to 191. Its predictions and checkpoint stay in a temporary directory. It checks the input digest, reports whether the logit digest matches and prints the archived and new metrics. Floating-point implementations can differ across machines.

During packaging, the source and prediction file hashes were checked against the completed trial records. An independent pair-sum implementation recomputed all 491,520 label bits across the 16 distinct test sets. All 192 metric rows were reconstructed from the saved predictions. Each input digest uses row-major little-endian int64 and each logit digest uses row-major little-endian float32. Raw runs, host logs and checkpoints are excluded. This snapshot covers only the completed two-layer grid.

