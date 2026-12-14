# Match3 in two attention layers

A depth separation for modular triple matching with public positions

> **Main result.** Given $N$ numbers modulo $2N$, two layers of bidirectional dot-product softmax attention can answer Match3 at every position, for every input. The width, number of heads and bits per number each grow only logarithmically. In the same fixed-point model, one layer with those limits eventually fails.

### What a match means

Imagine a clock with ten marks. Starting from any number in the list, can you add two numbers from that list and land on zero? The same position can be used more than once. We ask the question for every starting number.

$$
\mathrm{Input}\quad (2,3,5,1,9)\qquad \mathrm{modulo}\ 10
$$

$$
\mathrm{Pair\ counts}\quad (3,2,2,0,2)\qquad \mathrm{Answers}\quad (1,1,1,0,1)
$$

Starting at 2, the ordered pairs $(3,5)$, $(5,3)$ and $(9,9)$ work. Starting at 1, no pair works. There is only one 9 in the list, so this example also tests the rule about reuse.

### How the second layer helps

The first layer gives each position a different question about the whole list. Each answer is a weighted sum called a Fourier coefficient. Squaring it locally accounts for all ordered pairs. The second layer combines the squares so that only pairs completing the requested triple contribute to the count.

The hard part is making real softmax heads do this accurately. The proof constructs the heads, accounts for their rounding errors and shows that the final count is always within half a unit of the right integer.

### What this settles

This contradicts the proposed lower bound in [Conjecture 19](https://proceedings.neurips.cc/paper_files/paper/2023/file/73bf692447f174984f30499ec9b20e04-Paper-Conference.pdf#page=23) under the paper’s public-position convention and the arithmetic specified here. The position-free interpretation and the much larger range $M=N^4$ need separate treatment. The result concerns what a network can represent. Its constants are too large to recommend this design for training.

---

## The claim and its boundaries

### The precise problem

For $N\geq 2$, write the input as $x_0,\ldots,x_{N-1}$ in the residues modulo $M$. The label $M$ in the paper’s one-based alphabet represents residue zero. Define

$$
c_i=\sum_{j,k=0}^{N-1}\mathbf{1}\{x_i+x_j+x_k=0\ \mathrm{mod}\ M\},\qquad y_i=\mathbf{1}\{c_i>0\}.
$$

The witnesses $j,k$ can coincide with each other or with $i$. All outputs are required simultaneously. No blank tokens, special end token or extra sequence positions are used.

### The model

Each row starts with its public index and its own token. Shared row functions act before, between and after the two attention layers. They can perform arbitrary local computations on finite-precision data, as in [Sanford, Hsu and Telgarsky, §2.1](https://proceedings.neurips.cc/paper_files/paper/2023/file/73bf692447f174984f30499ec9b20e04-Paper-Conference.pdf#page=5). All communication is through real softmax attention. The section “Why finite precision is enough” specifies our rounding rule. The matrices may depend on $N$ and $M$ and are fixed before the input arrives.

### Theorem 1

For $2\leq N<M$, put $C=\lceil M/N\rceil$, $L=\max(2,\lceil\log_2 M\rceil)$ and $R=2^L$. Two layers compute all the $y_i$ exactly. Rounding the real part of the readout to the nearest integer also recovers $c_i$. The following bounds suffice.

$$
D=2,\qquad H=2C(48L+1)+1,\qquad m\leq 300CL,\qquad p\leq 768L.
$$

Here $m$ bounds the row and projection widths, $H$ counts heads per layer and $p$ is a conservative bit budget including temporary arithmetic. Consequently $mpHD=O(C^2L^3)$. In particular, for every $N<M\leq 2N$ the product is $O(\log^3 N)$, below every positive power of $N$ for sufficiently large $N$.

> **Why the range matters.** When $M=2N$, each row stores two frequencies. When $M=N^4$, this same construction uses $N^3$ slots per row. It gives no small two-layer solution in that regime.

---

## Counting pairs without listing them

Let $\omega=\exp(2\pi\mathrm{i}/M)$. For a frequency $r$ between 0 and $M-1$, give token $x_j$ the complex weight $\omega^{r x_j}$. Two real coordinates store its real and imaginary parts.

$$
F_r=\sum_{j=0}^{N-1}\omega^{r x_j},\qquad F_r^2=\sum_{j,k=0}^{N-1}\omega^{r(x_j+x_k)}.
$$

Use the ordinary complex square. Taking the squared magnitude would instead measure differences. This algebraic step turns a sum over tokens into a sum over ordered pairs. Each row takes its own squares independently.

### Why the unwanted pairs cancel

For any integer $u$, the average of $\omega^{ru}$ over all $r$ equals one if $u$ is divisible by $M$. Otherwise the terms form a geometric sum with ratio different from one and numerator zero. This works for prime and composite $M$.

$$
\frac{1}{M}\sum_{r=0}^{M-1}\omega^{r x_i}F_r^2
=\sum_{j,k}\,\frac{1}{M}\sum_{r=0}^{M-1}\omega^{r(x_i+x_j+x_k)}=c_i.
$$

For the opening example, the triple $(2,3,5)$ contributes one at every frequency. For $(2,3,9)$ the ten weights cancel exactly. Both transforms have the same sign. The desired pair sum is $-x_i$, so this choice selects precisely the pairs that complete the triple.

### Where the coefficients live

Row $\ell$ stores frequencies $r=\ell+cN$ for $0\leq c<C$. Every integer from 0 through $M-1$ appears exactly once. Slots with $r\geq M$ send zero in the second layer. Nothing is appended to the sequence.

**Layer one.** Row $\ell$ queries each of its frequencies. Each source $j$ provides the address $x_j$ and value 1. The row forms the estimates of $F_r$, squares each one and keeps its original position and token.

**Layer two.** Row $i$ queries $x_i$. For each slot, source $\ell$ provides address $r$ and the square from layer one. It adds the slot outputs, divides by $M$ and tests the real part against $1/2$.

> The remaining problem is how to realize complex weights with positive, normalized softmax weights. The next two sections construct them.

---

## Turning a phase into real exponentials

For two residues $a,b$, let $\mathrm{bit}_t(a)$ be binary digit $t$ of $a$. Build a length-$L$ dot product and scale it.

$$
T=\sum_{t=0}^{L-1}\mathrm{bit}_t(a)\,((2^t b)\ \mathrm{mod}\ M),\qquad s=\frac{T}{4LM}.
$$

Each key coordinate is reduced separately. Thus $T=ab$ modulo $M$ and $0\leq T\leq LM$. The scale puts $s$ in $[0,1/4]$. With $w=8\pi\mathrm{i}L$, we have $\exp(ws)=\omega^{ab}$. Without reducing the doubles, $ab$ can be almost $M^2$. Reducing them keeps the interval short enough to use just $O(L)$ exponentials.

### A finite approximation

Set $K=48L$, $d_0=1$ and $d_{k+1}=d_k(k+w)/(k+1)$. Expanding by the binomial theorem gives

$$
P(s)=\sum_{k=0}^{K}d_k(1-e^{-s})^k=\sum_{h=0}^{K}\alpha_h e^{-hs},
\qquad \alpha_h=(-1)^h\sum_{k=h}^{K}\binom{k}{h}d_k.
$$

Each exponential on the right is the unnormalized weight of a real dot-product head. No complex exponential is evaluated in attention. All complex coefficients are fixed in advance. They are applied locally to pairs of real outputs.

### A uniform error bound

Since $|w|\leq 32L$, induction gives $|d_k|\leq\binom{32L+k}{k}\leq 2^{32L+k}$. Summing $2^k|d_k|$ bounds the sum of the absolute values of the $\alpha_h$ by $2^{128L+1}=2R^{128}$.

The recurrence cancels all but the last term when differentiating the following product.

$$
\frac{d}{ds}\left(e^{-ws}P(s)\right)
=-e^{-ws}(K+w)d_K(1-e^{-s})^K.
$$

At zero the product equals one. Its exponential factor has magnitude one. Using $1-e^{-s}\leq 1/4$ and integrating over an interval of length at most $1/4$ gives

$$
|P(s)-\omega^{ab}|\leq 20L\,2^{-16L}\leq R^{-10}.
$$

---

## Recovering a sum from softmax

Softmax divides by a sum that depends on the query. The row needs the unnormalized sum. To recover it, split the existing positions into two sets $A$ and $B$ of sizes $\lfloor N/2\rfloor$ and $\lceil N/2\rceil$. Write $b=|B|$. Both sets have at least $N/3$ elements.

### A reference coordinate

For a given $h$ and slot, an active source $j$ in $A$ has score $t_j=-hs_j$ and sends the three real numbers $(\mathrm{Re}\,v_j,\mathrm{Im}\,v_j,0)$. A reference source in $B$ has a zero key, hence score zero, and sends $(0,0,1)$. The head still attends to all $N$ positions.

$$
Z=b+\sum_{j\in A}e^{t_j},\qquad u=\frac{\sum_{j\in A}e^{t_j}v_j}{Z},\qquad d=\frac{b}{Z}.
$$

The first two output coordinates encode $u$. The last gives $d$. A row function recovers the partial sum by computing $bu/d$. Because all scores are nonpositive, $1/3\leq d\leq 1$. A second head swaps $A$ and $B$. Adding the two recovered sums incorporates every input, including those used as references.

### Real matrices for every head

The row encoder stores the query bits, the reduced doubles for each side with the other side zeroed, the three value coordinates for each side, and the four copy features $(1,i,i^2,x_i)$. A query projection selects the corresponding bits and multiplies each by the rounded slope $-h/(4LM)$. A key projection selects the matching side’s reduced doubles. A value projection writes to a dedicated block of three columns, so summing heads preserves every result.

An extra head keeps both the position and token in two of its output columns. Its score factors into just three real products.

$$
(-192Li^2,384Li,-192L)\cdot(1,j,j^2)=-192L(i-j)^2.
$$

On the grid defined next, the exponential of this score rounds to exactly one for $i=j$ and zero otherwise. The second layer can use the same matrices and ignore its copy output.

---

## Why finite precision is enough

Use grid spacing $\eta=R^{-192}$ and $q(z)=\eta\lfloor z/\eta\rfloor$, applied separately to each real coordinate. The proof treats the rounded exponential as a primitive. For one scalar output coordinate, the exact rule is

$$
e_j=q(\exp(t_j)),\qquad D=\sum_j e_j,\qquad
\mathrm{head}(t,v)=\sum_j q\left(q(e_j/D)\,v_j\right).
$$

Round slopes and fixed coefficients once, then round the recovered ratios, each weighted sum over heads, the complex squares and the final average. Sums of grid numbers are exact. Products inside the local weighted sum use twice the fractional bits before truncation. Each softmax denominator contains at least one reference or the copy head’s own row. The maximum score is zero, so subtracting it has no effect here.

### Error in one head

The rounded slope times the integer $T$ incurs at most $R^2\eta$ error because $T\leq LM\leq R^2$. The exponential has derivative at most one on the nonpositive half-line, so each mass differs from its ideal value by at most $R^3\eta$. Adding at most $R$ terms gives denominator error at most $R^4\eta$.

Both denominators are at least one. Subtract the two normalized fractions and allow one more rounding. This gives probability error at most $R^5\eta$. Summing the reference flags gives at most $R^6\eta$ error. For $|v_j|\leq 4R^2$, summing the weighted values gives at most $R^{10}\eta$ error per real coordinate.

The rounded reference is at least $1/6$. For $U=bu/d$, a perturbation of the numerator and reference therefore obeys

$$
\left|\frac{b u'}{d'}-U\right|\leq 6\left(b|u'-u|+|U|\,|d'-d|\right).
$$

Since $|U|\leq 4R^3$, the recovered coordinate, including its last rounding, has error at most $R^{13}\eta$. Even after adding both halves and both coordinates, the complex error is at most $R^{-170}$.

> The small error budget is deliberate. Some positive and negative coefficients are very large and almost cancel. Running this calculation in ordinary floating point can lose the answer.

---

## From rounding errors to exact answers

### One transform

The ideal exponential sum for any $h$ has magnitude at most $4R^3\leq R^5$. Each rounded coefficient has error at most $2\eta\leq R^{-190}$. There are $48L+1\leq R^5$ coefficients and their ideal absolute sum is at most $2R^{128}$. Applying the triangle inequality to the weighted sum gives the following bound, including the final rounding.

$$
2R^{128}R^{-170}+R^5 R^{-190}(R^5+R^{-170})+2\eta \leq 2R^{-24}.
$$

This compares the implemented row with the finite exponential approximation. We must also include its error relative to the exact Fourier phase.

### Two transforms and a square

The first transform uses $N$ unit values. Its error per frequency is at most $\epsilon=2R^{-24}+NR^{-10}\leq R^{-8}$. Because $|F_r|\leq N$, the rounded square has magnitude at most $4R^2$, as assumed in “Error in one head”. Its error is at most $R^{-8}+\epsilon(2N+\epsilon)$.

The second transform combines $C$ channels and then divides by $M$. As $C\leq M$, the errors from rounding and merging total at most $2R^{-23}$. Its phase error on the rounded squares is at most $4R^2 R^{-10}$. Their sum is at most $R^{-5}$. Averaging the errors in the squares adds at most the largest such error.

$$
|\widehat c_i-c_i|\leq R^{-5}+R^{-8}+R^{-8}(2N+R^{-8})<\frac{1}{2}.
$$

The last inequality uses $R\geq 4$ and $N\leq R$. The count is a nonnegative integer. Therefore the real part is strictly below one half for a zero count and strictly above one half for a positive count. This proves the decision rule for every position, including inputs with repeated values.

> **What Lean verifies.** The theorem `Certificate.two_layers` starts with the two matrix layers, proves bounds on their rounded masses, weighted terms and head outputs, then proves the count error and the exact Boolean decision.

---

## Counting every resource

### Heads and width

Each slot uses two heads for each of the $48L+1$ exponential terms. The extra head carries the token and position. Head outputs occupy disjoint triples of columns. The same input features are shared by every $h$. This sharing is why the width does not acquire a second factor of $L$.

$$
H=96CL+2C+1,\quad m_{\mathrm{in}}=3CL+6C+4,\quad
m_{\mathrm{dot}}=L+3,\quad m_{\mathrm{out}}=3H.
$$

Zero padding to the largest of these sizes realizes square projections as in the paper. All four sizes are at most $300CL$. The Lean matrices use the smaller rectangular sizes directly. Their entries are zeros, ones, rounded slopes or the three integer copy coefficients.

### Words and temporary storage

The grid has $192L$ fractional bits. Scores, position features, masses and value coordinates are polynomially bounded in $R$. For example, copy scores have magnitude at most $192LR^2$. The proof bounds each scaled mass, weighted term and resulting head coordinate by $2^{384L}$ in absolute value.

The largest risk comes from cancellation in the local weighted sum. The sum of rounded coefficient magnitudes is at most $R^{130}$. Each recovered complex moment has magnitude at most $R^6$. Every partial sum therefore has magnitude at most $R^{136}$. Even before truncating a product, the scaled numerator fits the bound

$$
R^{136}(R^{192})^2=R^{520}<2^{600L}.
$$

Individual real products and their partial sums obey the same estimate up to a factor of two. Ratio recovery uses the scaled numerator of $b u$ times one grid scale, divided by the integer representing $d$. Squaring and summing at most $C\leq R$ bounded outputs also fit. A signed budget of $768L$ bits covers this arithmetic. The proof treats rounded exponentials and precomputed constants as primitives. Lean checks the head bounds and the large accumulator bound. The remaining word accounting is the argument above.

> **Scale check.** With $N=1024$ and $M=2048$, $L=11$. The construction uses 2,117 heads per layer and 2,112 fractional bits. Dense attention still evaluates all pairs. Logarithmic growth can coexist with very large constants.

---

## Why one layer cannot do the same

### Theorem 2

Consider one layer with the intermediate rounding rule in “Why finite precision is enough” and $M=2N$, $N\geq 3$. Suppose the absolute integer tick counts of each rounded exponential and each weighted summand are at most $2^p$. Allow any position-dependent scores and values for the fixed target, and show every head separately to the decoder. Every exact solver must satisfy

$$
\left\lfloor\frac{N-1}{2}\right\rfloor
\leq 2H(m+1)\left(p+\lceil\log_2 N\rceil+2\right).
$$

### Embed a set-intersection problem

Fix the target at value 1. Alice and Bob each have a subset of $k=\lfloor(N-1)/2\rfloor$ tags numbered 2 through $k+1$. For tag $t$, Alice puts $t$ in its slot if present and 1 otherwise. Bob uses $2N-1-t$ if present and 1 otherwise. Any leftover slot holds 1.

For the target, a match needs a pair summing to $2N-1$ modulo $2N$. Two low tags are too small, two high tags are too large and adding the filler cannot work. A low and high pair works exactly when the two tags agree. This also rules out accidental matches that reuse a single index.

### Simulate the target’s heads

The target query is fixed. Each side can compute its own scores and values independently. For each head they first exchange partial sums of the rounded exponential masses. Both can now compute the denominator. They then exchange partial sums of the $m$ rounded weighted coordinates. This exactly recovers the target output. Each sum uses at most $p+\lceil\log_2 N\rceil+2$ bits, including sign.

On the $2^k$ disjoint input pairs $(S,\overline{S})$, all transcripts must differ. Otherwise exchanging the right sides of two equal transcripts preserves both rounds of messages. At least one crossed pair intersects, yet the decoder would still report disjointness. Thus the transcript has at least $k$ bits, proving the inequality.

> For $N\geq 2^{48}$ the bound rules out a single layer even with $m=600L$, $H=192L+5$ and $p=768L$ at $M=2N$. This threshold is sufficient. No claim of sharpness is needed.

---

## How this bears on the conjecture

### What the original paper proves

In [Representational Strengths and Limitations of Transformers](https://arxiv.org/abs/2306.02896) (NeurIPS 2023), Sanford, Hsu and Telgarsky’s [Theorem 7](https://proceedings.neurips.cc/paper_files/paper/2023/file/73bf692447f174984f30499ec9b20e04-Paper-Conference.pdf#page=9) gives a one-layer lower bound of order $N/\log\log N$ on $mpH$. Its argument can focus on a single fixed output. After one round, all the other rows have their own input-dependent summaries. A second round can collect them. Simulating one fixed query no longer simulates the whole computation.

[Conjecture 19](https://proceedings.neurips.cc/paper_files/paper/2023/file/73bf692447f174984f30499ec9b20e04-Paper-Conference.pdf#page=23) asks for a polynomial resource barrier across all $M\geq N+1$. The motivating distribution uses $M=N^4$. That is a different range from the small-alphabet family studied here. [Theorem 20](https://proceedings.neurips.cc/paper_files/paper/2023/file/73bf692447f174984f30499ec9b20e04-Paper-Conference.pdf#page=24) already permits solutions with much greater resources.

### Two readings of public positions

**Positions available.** [Section 2.1](https://proceedings.neurips.cc/paper_files/paper/2023/file/73bf692447f174984f30499ec9b20e04-Paper-Conference.pdf#page=6) explains how to include the index in each input. Theorem 20 also uses position-specific choices. Under that convention and the fixed-point model specified here, $M=2N$ is a counterexample to a lower bound that covers every permitted modulus. One infinite family is sufficient. The one-layer theorem remains intact.

**Only a scalar token.** The formal conjecture displays input dimension one. If this excludes an extra public index, our row input $(i,x_i)$ has dimension two. Identical scalar inputs would remain identical at every layer, so the prescribed frequency assignment would fail. This is a limitation of our proof. It does not imply an impossibility result for other position-free algorithms.

### If only a head’s output is rounded

The two-layer upper bound also holds if a head first computes the exact softmax average and only then truncates each output. The error estimates allow this since the intermediate errors disappear. For the copy head, the off-diagonal masses are at most $\eta$. The output differs from the desired integer by at most $(R^2+1)\eta<1/2$, so the row map recovers it by rounding to the nearest integer.

Lean checks this second version in `BoundaryTransformer.match3`. Our independent one-layer argument uses the intermediate grid rounding on the exponential masses and weighted terms. It does not transfer automatically to exact real internals.

### What follows for research

This is a representational result for one bidirectional network with unrestricted shared row functions. It gives no advantage theorem for two agents exchanging hidden states. It does not establish that gradient descent will find these matrices or that a fixed-size feed-forward block implements the local maps. The result is a research draft. Establishing priority and the intended reading of the original conjecture would require independent review.

---

## Variants and reproducibility

### A version without position labels

For arbitrary $M$, there is a slower position-free solution. Keep each token, a common pivot $y$ initially $-1$ and a match flag. In each round three heads run in parallel. The first selects the least input greater than $y$ using $M$ as a sentinel. The second copies the local state by matching the token value. Equal tokens have identical states by induction. For a valid pivot, the third tests whether $z=-x_i-y$ modulo $M$ occurs.

To test membership, score source $j$ by $-\lambda(z-x_j)^2$ and read the first two moments of $x_j$. The weighted squared distance is the second moment minus $2z$ times the first, plus $z^2$. Its nearest integer is zero precisely for a match. Use the same squared-distance score for copying and score candidates for the minimum by $-\lambda$ times their value.

With max-subtracted softmax, take $\lambda=32\lceil\log_2(NM+3)\rceil$ and that many fractional bits. Every losing exponential rounds to zero. Tied winners have the same squared distance. Rounding their uniform weights perturbs the test by at most $3NM^2 2^{-\lambda}<1/2$. The first round fetches a pivot. The next $N$ rounds suffice to test all distinct values. This argument and its simulator are separate from the two-layer Lean theorem.

### If all three indices must differ

Inclusion–exclusion removes the three ways two indices can coincide. A direct correction, with subscripts taken modulo $M$, is

$$
c_i^{\mathrm{distinct}}=\frac{1}{M}\sum_r\left[\omega^{rx_i}(F_r^2-F_{2r})-2\omega^{2rx_i}F_r\right]+2\mathbf{1}\{3x_i=0\}.
$$

Extra channels obtain $F_{2r}$ and the second weighted sum. For the opening example the counts become $(2,2,2,0,0)$. The nearest-rounding simulator tests this variant. The main formal theorem follows the paper’s reuse rule.

### How to check the proof

The companion archive includes all Lean sources, the pinned dependency manifest, the axiom report and three Python simulations. Start with `README.md`. The exact floor implementation agreed with a brute-force oracle on 563 inputs covering 2,005 outputs. The finite tests help check the implementation. Lean supplies the all-input result.
