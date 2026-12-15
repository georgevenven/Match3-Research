# A learned score with a finite certificate

On this benchmark one can separate the question “Does this read recognize a match?” from “Did the reader issue the right query?” The calculation below covers all $4096^2$ possible query–key pairs for each fitted score. It does not depend on the test distribution.

## Training

Let $B(x)\in\{-1,1\}^{12}$ encode the bits of $x\in\mathbb Z_{4096}$, least significant first. We supply modular complementation and use

$$
q_i=B(-x_i-t),\qquad k_j=B(x_j),\qquad
g(q,k)=q^\top A k+c,\qquad c=b-\operatorname{tr}A .
$$

[Training](positive.py) starts the $12\times12$ matrix $A$ and scalar $b$ at zero. The input to binary cross-entropy with logits is $\log \sum_{i,j}\exp g(q_i,k_j)$. There is one label per query, with no witness or individual equality labels. We use Adam, learning rate $0.05$, 2,000 updates, 32 randomly sampled matched pairs per update and seeds 3333 through 3335. We keep the last iterate. The [archive](results/weights.json) stores $A$ and the *effective* offset $c$.

There is a strong prior here. For a uniform bipolar word $q$, $\mathbb E[q^\top A q]=\operatorname{tr}A$. Thus $b$ controls the average score of identical words throughout optimization. The matched data exclude $2x_i+t=0$, so an unmasked diagonal never gives a true match. The reader would need a distinct-index check on general inputs with self-complements.

## Evaluating by softmax

Append a null slot of logit zero to the logits $\gamma g(q_i,k_j)$ for each $i$. Write $p_{i0}$ for its mass. The ratio of total non-null mass to null mass is

$$
u_i=\frac{\sum_{j=1}^n p_{ij}}{p_{i0}}=\sum_{j=1}^n e^{\gamma g(q_i,k_j)} .
$$

The implementation computes the numerator directly. It accepts if the sum of $u_i$ over the sources examined exceeds 1. Gain $\gamma=1$ is the training rule. Gain 8 is an explicit post-training sharpening. Neither gain uses a fitted test threshold.

* With the target available early, compute the $n$ ratios in parallel during prefill. Store one per row and multiply a single uniform read by $n$.
* With a late target, freeze a public 10-bit address and the 12-bit word for each row. For each source, read its word by address, compute its complement locally, and issue one matching read. The address head scores $8$ times the bipolar address dot product. A wrong address loses at least 16 in the logit. For $n\le1023$ the total ratio of wrong to correct mass is at most $(n-1)e^{-16}<1$, so every sign bit is recovered exactly in real arithmetic. A cap of eight reads covers the first four sources. The full schedule covers all $n$. [The implementation](positive.py) batches the address reads for evaluation and charges each of them.

The early route has $n(n+1)$ prefill scores, $n$ decode scores and $n$ stored scalar visits during decode. With $r$ late sources the corresponding counts are $0$, $r(2n+1)$ and $34rn$. Each address query uses 10 address and 12 value scalars per slot. Each matching query uses 12 key scalars and a public null. These counts omit the public null's constant data, arithmetic, projections, intermediate activations and the per-row complements. The latter require $n$ modular calculations early or $r$ late. A read counts as one query even when several are batched. No speed comparison follows from these counts alone.

## Score certificate

**Claim.** For each of the three archived fits at gain 8, in real arithmetic, this decision is positive exactly when an examined source has a complementary word among the stored keys, for $1\le n\le1023$ and at most $n$ source queries. On inputs with no self-complements, examining every source therefore solves the distinct-index problem. Multiple witnesses and repeated words are allowed.

**Proof.** For fixed $q$ let $m_j=q_j(q^\top A)_j$. The matching score is $c+\sum_j m_j$. A different word flips a nonempty set $S$ of coordinates, losing $2\sum_{j\in S}m_j$. The [checker](certificate.py) parses all weights as binary64, verifies exact representability in binary32, and clears their common power-of-two denominator. For every bipolar $q$ it checks $m_j>0$ for all $j$. Thus the best unequal word flips one coordinate with the minimum $m_j$. Taking extrema over the 4,096 choices of $q$ proves the following bounds. Values in the table are rounded for display.

| Fit | Smallest equal score | Largest unequal score |
| ---: | ---: | ---: |
| 0 | 3.39503 | −3.13150 |
| 1 | 3.67923 | −2.95739 |
| 2 | 3.67354 | −2.89190 |

The exact minima exceed 3 and the exact unequal maxima are below $-11/4$. One match contributes more than 1. In its absence the whole sum is at most $1023^2 e^{-22}<1/4$. This proves the claim. The [certificate transcript](results/certificate.txt) also checks that coverage of the first four sources explains every archived count at gain 8. The results for gain 1 are empirical. The inequalities apply to real evaluation of the stored dyadics. They do not certify the floating-point implementation of softmax or training.

## Rounded keys

We can move the multiplication by $A$ to the context side and store $v_k=A k$. This experiment changes only the 12 transformed matching coordinates. It preserves the address read, raw payload, offset and gain 8. For signed $p$-bit storage let $L=2^{p-1}-1$. A single scale per fit is

$$
s=\frac{\lceil 256\max_i\sum_j |A_{ij}|/L\rceil}{256}.
$$

The peak is exact over all bipolar keys by choosing the signs in a maximizing row. Store $\operatorname{round}(v_k/s)$, ties to even, and decode by multiplying by $s$. The displayed FP32 and FP16 alternatives round each exact coordinate directly to the corresponding binary format.

For each fixed key, [the checker](key_precision.py) now flips **query** bits. With $\hat v_k$ the reconstructed vector, it verifies $k_j\hat v_{k,j}>0$ and applies the same minimum-coordinate calculation. For FP32, FP16, INT8 and INT4 the equal scores all exceed 2 and the unequal scores are below $-2$. The previous proof applies since $1023^2e^{-16}<1/4$. This uses exact rational score extrema, including the unchanged intercept.

The same quantizer at INT3 and INT2 admits false positives in every fit. For example at INT3 in fit 0, take $t=4084$ and start with the distinct words $0,13$. The source 0 asks for 12, and key 13 has strictly positive logit. These two words form a negative instance. The checker extends it to length 12 by successively adding the smallest unused word that makes neither a match nor a self-complement. A single positive logit already makes the sum exceed 1. The [full results](results/key_precision.txt) include witnesses for every fit and numerical scans at both of these lower precisions.

This failure concerns calibration. Even at INT2 the signs of the stored coordinates still give the original bipolar key. If the reader uses these signs and the explicit score $q^\top k-11$, equality gives 1 and all other words score at most $-1$. Gain 16 suffices for the same decision guarantee. Thus one sign bit per coordinate can serve this task with a different readout. The observed failure cannot be used as a lower bound on storage.

## The complete coverage curve

For each fixed input let $a$ be the number of positions participating in at least one witness. With $r$ sources in a uniformly random order, the probability of missing all of them is exactly
$$
 \frac{\binom{n-a}{r}}{\binom nr}.
$$
The numerator counts size-$r$ subsets avoiding every endpoint. For a single positional witness this is $(n-r)(n-r-1)/(n(n-1))$. With repeated symbols, it is the number of **endpoint positions** that matters, even when there are many more pairs than endpoints.

At gain 8 the certificate turns this formula into a prediction for the late schedule. Its recall is one minus the miss probability, its specificity is one, and its expected balanced accuracy is one minus half the miss probability. At $n=48$ and $r=4$ the formula gives 16.13% recall, close to the observed 16.60%. With 24 slots the predicted recalls are 31.16% for the distinct split and 71.02% after averaging over endpoint counts on the repeated split.

[The complete table](results/coverage.csv) gives both the observed first-hit counts in the archived ordering and the exact permutation means rounded to nine decimal places. [The script](coverage.py) enumerates the endpoints and cross-checks the two recorded late schedules. The other budgets are deductions from the real-arithmetic certificate, without additional training or floating-point runs. Once $n-1$ sources have been queried any witness has necessarily been reached. The measured full scan nevertheless issues all $2n$ reads.
