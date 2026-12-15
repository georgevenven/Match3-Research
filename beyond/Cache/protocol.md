# Experimental protocol and limits

## Sampling unit

The [generator](CacheControl/dataset.py) draws a context first. It chooses two different values from that context, sets $t^+$ to the negative of their sum, and rejects ambiguous or degenerate cases. It then searches for a negative $t^-$ on the identical ordered context. At modulus $2^{12}$ the two targets agree modulo 4 and on the indicators $t\in X$ and $-t\in X$. Both exclude every solution of $2x_i=-t$. These conditions define a selected distribution. The experiment does not sample unrestricted uniform targets.

The [independent enumeration](audit.py) tests every $i<j$. All positives have exactly one unordered **value pair**. A repeated value can occupy several slots. On the repeated split, 5, 118, 30, 224, 129 and 6 positive examples have respectively 4, 6, 8, 9, 12 and 16 **position pairs**. Comparing this split with the distinct split at length 24 changes both support size and witness multiplicity.

| Split | Seed | Contexts | Slots | Distinct values | Position pairs per positive |
| --- | ---: | ---: | ---: | ---: | ---: |
| Training | 2001 | 4,096 | 12 | 12 | 1 |
| same | 2002 | 512 | 12 | 12 | 1 |
| long | 2003 | 512 | 24 | 24 | 1 |
| longer | 2004 | 512 | 48 | 48 | 1 |
| repeated | 2005 | 512 | 24 | 8 | 4–16 |

No two contexts coincide up to permutation across these 6,144 draws. The [logs](results/width32.log) pin the split digests. The positive and negative targets stay in adjacent rows. Late prefill happens once per context. Both decodes receive the same frozen arrays. The code can repeat the arrays for batching, and each query incurs its own read costs. Early prefill sees the requested target and must be repeated for a new target.

For $m$ pairs, balanced accuracy is $(TP+TN)/(2m)$, positive recall is $TP/m$, and paired accuracy counts contexts where **both** decisions are right, divided by $m$. A reader ignoring the target gets exactly half the individual answers right and zero pairs right if it predicts deterministically. Single-witness recall refers to the distinct splits or to the one-position-pair views below. Every query is scored, including those that exhaust their budget.

## Recurrent readers

The [main experiment](train.py) uses widths 16, 32 and 64 and seeds 0, 1 and 2. Every run embeds bipolar bits of $x_i$ and a second word plus one scalar. The second word is $-x_i-t$ early and $-x_i$ late. Computing it takes one external modular operation per row. A zero scalar gives the baseline. In the supplied-kernel control the scalar is $10(1-p_{\rm null})$, with a zero-logit null and row scores

$$
g\,(\langle B(-x_i-t_{\rm known}),B(x_j)\rangle-12+b),
\qquad t_{\rm known}=t\ \text{early},\quad t_{\rm known}=0\ \text{late}.
$$

Here $B$ denotes bipolar bits. The gain $g$ starts at 3 and is clipped to $[1,12]$, and $b$ starts at 1. These two parameters are trained. The functional form already encodes equality. Early, the signal can identify witness rows. Late, it tests an unrelated sum and is identical within a matched pair. **This comparison changes the information supplied to the reader.** It cannot isolate the effect of timing.

Zero, one or two learned self-attention blocks with residuals, layer normalization and a GELU MLP precede the final key and value projection. Each decode starts from the target bits. A recurrent query obtains a single softmax-weighted average at each read, updates a GRU, and predicts from the state. Training averages binary cross-entropy at reads 1, 2, 4 and 8. AdamW uses learning rate 0.003, weight decay 0.01 and gradient norm clipping at 1 for 700 batches of 32 pairs sampled with replacement. All results use the final iterate.

The first sweep had 72 fits across both timings, three widths, three seeds and four architectures (0, 1, 2 plain passes or 1 pass with the supplied kernel). Another 18 fits added the supplied kernel alone. The combined archive contains $90\times4$ splits $\times4$ storage formats $\times4$ read counts, or 5,760 rows. Individual files are [width 16](results/width16.csv), [width 32](results/width32.csv) and [width 64](results/width64.csv). All 72 fits lacking a target-aware supplied kernel stay near chance on the same-length split at eight FP32 reads, including the early plain readers given complements. This is a negative result about the architecture and training recipe.

For a closer timing contrast [18 additional fits](raw.py) at width 32 use the raw target bits early and the encoding of zero late in place of complements. Both use a zero scalar. The mean eight-read accuracies at length 12 range from 48.50% to 51.69% across the six conditions. [Raw results](results/raw.csv) · [Ranges and recall](results/contrasts.txt)

A separate [three-fit positive control](lookup.md) learns the matching score with arithmetic, address scheduling and aggregation supplied. This establishes an attainable calculation on these splits, with different architectural assumptions. It cannot diagnose why the recurrent reader failed.

### Storage and traffic

With $P$ learned passes, $K$ equal to one when the supplied kernel is present, and $r$ reads, the dense score counts are $Pn^2+Kn(n+1)$ in prefill and $rn$ in decode. A scan at width $w$ with $b$ bits per scalar uses $\lceil 2nwb/8\rceil$ logical bytes plus eight bytes for integer formats. The CSV records this cost multiplied by $r$. These counts exclude the weights and local arithmetic.

FP16 storage rounds once. For INT8 and INT4 the maximum absolute entry of each key or value array divided by 127 or 7 sets its own scale, with a unit scale for all zeros. Both scales are FP32. Decoding uses reconstructed FP32 values. At the smallest width even INT4 allows 128 bits per row, compared with 12 bits to store a symbol. This probes sensitivity to rounding and supplies no capacity lower bound. For the early supplied-kernel fits INT4 changes balanced accuracy on 36 of 288 aggregate rows, by at most 0.78 percentage points. The [transformed-key test](lookup.md#rounded-keys) studies a working lookup under a different, model-wide quantizer.

## What fails at length 48?

At eight reads on the original 48-symbol split, the early supplied-kernel reader with no learned pass has 62.10% balanced accuracy, 24.20% recall and 100% specificity. Means can hide large effects of the fit. The nine individual accuracies range from 50.00% to 99.90%.

[Seven diagnostic variants](views.py) start with 512 new length-12 pairs, seed 2006. They retain the two targets. Three extensions add fresh distinct symbols to lengths 24, 48 and 96, preserving the unique witness, both membership indicators and the self-complement exclusion. Three length-24 variants instead retain the original 12 values. In `uniform` all multiplicities double. In `background` and `witness` six symbols occur three times and six once. The former triples only nonwitness values. The latter transfers two of those triples to the witness values. The three variants have 4, 1 and 9 positional witnesses respectively. [Digests](results/views.txt) pin all variants.

[Post hoc interventions](diagnose.py) keep the fitted weights. In `fixed` the reader injects the first pooled vector into the same recurrent update eight times. In `bias` it retains one extra bit per row for $1-p_{\rm null}>1/2$ and adds $\ln((n-2)/10)$ to attention logits for marked rows. This compensates for the increase in background slots relative to the two witness slots at training length 12. It relies on the early kernel.

| Learned passes after supplied kernel | First read | Eighth read | Fixed pool at 8 | Bias at 8 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 97.30% | 62.08% | 97.14% | 100% |
| 1 | 99.44% | 93.96% | 99.36% | 100% |

Entries are balanced accuracy on the fresh `extra48` variant. With zero learned passes 70.44% of all positives switch from correct to wrong between reads one and eight, with none switching back in the endpoint comparison. Specificity stays at 100%. Replacing the changing pool while retaining the recurrence recovers 35.06 percentage points (paired 95% interval 34.70–35.41). The result localizes a failure of adaptive pooling on this distribution. On the multiplicity comparison, moving triples onto the witnesses raises eight-read recall by 6.62 points (6.01–7.25) with zero learned passes and 0.50 points (0.30–0.72) with one.

The [mask archive](results/diagnostics.csv) stores two hexadecimal correctness masks per row, with bit $i$ representing pair $i$. [Analysis](analyze_views.py) verifies all 3,528 rows. [Intervals](contrasts.py) use 2,000 percentile bootstrap resamples of the 512 contexts. Each resampled context keeps its two targets, all variants, read counts and all nine fixed fits together. The intervals address context sampling only. They omit retraining uncertainty and multiplicity adjustment. These interventions were chosen after inspecting the first sweep. [Full diagnostics](results/diagnostics.txt) · [Intervals](results/contrasts.txt)

## Shortcuts and paired null

[The probe suite](CacheControl/leakage.py) covers target residues and Fourier features, context statistics, parity, unary indicators, distances and a combined logistic model. Folds are assigned by pair. A feature identical within each pair forces 50% balanced accuracy for any deterministic probe of that feature. We also [refit the 15 probes](paired_null.py) with independent within-pair label flips in 199 randomizations, preserving the grouping. Each randomization takes the maximum over the same probes and four splits. The observed maximum, 54.00% for target Fourier features on repeated contexts, is met or exceeded by 63 of 199 randomized maxima. The plus-one fraction is 0.32. This is a reference calculation under within-pair exchangeability. It cannot exclude other shortcuts. [All probe scores](results/null.txt)

A [separate decision rule](controls.py) stores a bit for each attainable pair sum modulo $2^k$ using all $i<j$, with quadratic preprocessing and $2^k$ bits. It tests the bit for $-t$. Recall is always 100%. For $k=8$ it rejects 401, 173, 7 and 453 of the 512 negatives in the four splits. It can thus score well on short or repeated contexts while returning no witness. This calculation is outside the restricted attention preprocessing model.

## Cost of the constructive readers

The [simulator](CacheControl/simulator.py) scores bipolar words by a dot product and ties a public sink with exact matches. With gain 8 a one-bit mismatch costs at least 16 in logit. For $c$ matches the inverse sink mass minus one is $c$ plus the relative mass of other slots. The latter is at most the number of other slots times $e^{-16}$ in real arithmetic for these heads. Rounding recovers counts at the tested lengths. The float32 tests simulate scalar rounding of this deliberately well-separated representation. The recorded `max_count_err` is distance to the nearest integer. Label and witness checks provide separate tests of correctness.

The sequential reader fetches a position and looks up its complement. With one pass, prefix and full counts supply a first-occurrence bit and multiplicity. This saves a complement probe at each duplicate. Two passes add consecutive first-occurrence addresses and the distinct count. With $d$ distinct values on a negative instance, the sequential read counts are $2n,n+d,2d$. A pipelined reader can overlap two heads per step. A budget-capped unfinished search returns negative. For an early target in its own slot, the first pass distributes the target and the second computes witness flags. A single final read detects a leader. If there are several distinct leaders, their averaged payload need not identify a witness. The implementation then reports the decision alone.

The following **separate** example uses 12 matched contexts at modulus $2^{20}$, $n=128$, $d=19$. The dense score budget charges the square of the slot count per prefill head, even where masking saves work. Each late pass has two heads on 129 slots including the sink. A decode visit charges one slot for one head. Early prefix uses 130 slots including the target. Decode means average over both labels, with early stopping.

| Late passes | Scalars per slot | Negative steps, sequential | Negative steps, pipelined | Prefill scores | Mean sequential slot visits | Prefill + visits | Prefill / 10 + visits |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 54 | 256 | 129 | 0 | 17,909.5 | 17,909.5 | 17,909.5 |
| 1 | 65 | 147 | 128 | 33,282 | 10,653.2 | 43,935.2 | 13,981.4 |
| 2 | 87 | 38 | 20 | 66,564 | 3,397.0 | 69,961.0 | 10,053.4 |

Ten queries is a hypothetical reuse calculation holding the mean decode cost fixed. An early target costs 67,600 prefill scores and 130 decode visits per query and has no such amortization. Slot visits do not account for width. Reading all fields per visit would multiply the visits by the corresponding scalars per slot. The code implements control flow, scalar arithmetic and complements in Python. None of these counts measures physical memory traffic or runtime.

[Benchmark JSON](CacheControl/results/benchmark_summary.json) also covers a separate three-context-symbol task, lifted grids, naive sampling and precision checks. These are constructive simulations. The learned readers use the 12-bit splits specified above.
