# Count3 at every prefix in nearly square-root causal depth

For each fixed $\varepsilon>0$ there is a family of **causal softmax transformers** of width depending only on $\varepsilon$, logarithmic precision and depth $O_\varepsilon(N^{1/2+\varepsilon})$ computing
$$
 C_m=\#\{(i,j)\in[1,m]^2:x_i+x_j+x_m\equiv0\pmod m\}\pmod m
$$
at every position $m\le N$, on every input from the fixed vocabulary $0\le x_i<N$. One network for maximum length $N$ serves every shorter sequence, including ones with symbols larger than their prefix length. It uses neither generated tokens nor extra positions. The same result holds for $1\le x_i\le N$ by storing $x'_i=x_i-1$ and using $(-x'_m-3)\bmod m$ as the pair-sum target.

This is a constructive result about depth. The [short RAM counterexample](README.md) independently addresses the computational premise in [Ewer et al., Conjecture 6.1 and Lemma 6.2](https://openreview.net/pdf/6e2465ba26fb7c39999bc472f3fa366de1286376.pdf#page=7). The lemma there is conditional. The construction below rules out the suggested unconditional linear-depth conclusion in the following specified model.

**Model.** Each row starts with its symbol and its absolute index. The mask allows $j\le i$ at receiver $i$. A head uses a dot product, normalized softmax and a value vector. Either take the real mean or round it on a sufficiently fine inverse-polynomial grid. Integer recovery below is continuous on the real outputs with a quantitative safety margin. Between attention operations use constant-width ReLU maps with residual storage. Unused heads or sublayers can output zero. The weights and depth can depend on $N$ and on the layer. Logits may have polynomial magnitude. This statement imposes no layer normalization or weight tying. All stored coordinates and parameters can be represented with $O_\varepsilon(\log N)$ bits. Section 6 gives the numerical details. The bound concerns depth and puts no subquadratic bound on the total work of dense attention.

## 1. Splitting at a completed block

Fix an integer $d\ge2$ and put $U=\lceil N^{1/d}\rceil$. We will use $d$ base-$U$ digits, allowing leading zeros. Choose two different primes $B$ in $(\sqrt N,5\sqrt N]$. Applying Bertrand's postulate twice suffices for large $N$. Since their product exceeds $N$, every $m\le N$ is coprime to at least one of the two primes. Run both choices in sequence, resetting the phase and readout accumulators before each. Keep the answer from the first eligible prime in a separate register at each receiver. The finitely many small sizes can use direct scans.

Take a common block length $W=\Theta(\sqrt N\log N)$ large enough to hold the bands of Section 3 for either prime. Blocks start at positions $1,1+W,\ldots$. For receiver $m$ put
$$
 b=\lfloor(m-1)/W\rfloor,\qquad a=\max(0,(b-1)W).
$$
Call the first $a$ positions old. The tail $[a+1,m]$ contains at most $2W$ positions. If $a>0$, the block just before the receiver's block lies entirely after the old positions and before $m$. Use it to compute linear combinations of the old prefix's ordinary integer pair counts
$$
 P_a(s)=\#\{(i,j)\in[1,a]^2:x_i+x_j=s\}.
$$
Those workers know neither $m$ nor its symbol. At a given layer each block can do this work for its successor and read its own predecessor in separate registers.

Write $h_l(v)=\#\{i\le l:x_i\equiv v\bmod m\}$ and $s_0=(-x_m)\bmod m$, with residues taken in $[0,m)$. Before reduction modulo $m$ the desired count is exactly
$$
 \sum_{s\equiv s_0\bmod m}P_a(s)
 +\sum_{j=a+1}^{m}\big(h_m(s_0-x_j)+h_a(s_0-x_j)\big).       \tag{1}
$$
The second term partitions the remaining ordered pairs according to whether the second endpoint is in the tail or only the first is. It includes diagonal pairs. For $a=0$ only that term is needed.

## 2. A residue histogram in a small number of equality tests

Write $x_i=\sum_{j=0}^{d-1}U^j z_j(x_i)$ with $0\le z_j<U$. At receiver $m$ form $w_j=U^j\bmod m$. Then
$$
 x_i\equiv v\bmod m\iff
 \sum_j w_j z_j(x_i)=(v\bmod m)+\ell m
 \quad\text{for some }0\le\ell\le dU.
$$
The tests are disjoint, since the left side is an ordinary nonnegative integer less than $dUm$. A single test uses the negative square of an affine form in the sender digits. It is a dot product in $O(d^2)$ sender features, including digit products. Section 6 explains how to sum selected values by a true softmax head. The same test can impose equality of the block number by adding another negative square.

Thus $h_m$ uses $O_d(U)$ equality sums. When $a>0$, obtain $h_a$ by subtracting the counts in blocks $b-1$ and $b$ from $h_m$, using the mask for the incomplete current block. When $a=0$ use zero. Every receiver can read the successive symbols of its own tail by absolute-address equality, using position one as the dummy address for an inactive iteration and discarding its result. The whole second term of (1) costs $\widetilde O_d(WU)$ layers, where tildes suppress powers of $\log N$.

## 3. Streaming a convolution through the preceding block

Fix one prime $B$. Put $R=\lceil 2N/B\rceil$, $P=BR$ and $\omega=\exp(2\pi i/P)$. In this section arithmetic is exact over the complex numbers for clarity. There are $R$ successive phases, with $0\le r<R$. In each phase a preceding block computes the twisted histogram and its length-$B$ circular self-convolution
$$
 H_r(y)=\sum_{\substack{i\le a\\ x_i\bmod B=y}}\omega^{r x_i},\qquad
 G_r=H_r*_{\mathbb Z_B} H_r .
$$
Thus $G_r(y)=\sum_{s\bmod B=y}P_a(s)\omega^{rs}$. For any $0\le s<P$,
$$
 P_a(s)=R^{-1}\sum_{r=0}^{R-1}\omega^{-rs}G_r(s\bmod B).      \tag{2}
$$
Indeed every possible sum is less than $P$. Differences of competing sums in a bin are multiples of $B$, and the geometric sum over $r$ vanishes for every nonzero such difference.

Here is an explicit causal schedule. Choose $L$ the least power of two at least $2B$. Use bands of $L$ successive positions inside a block. The first band stores $H_r$ followed by zeros. Its $y$th worker queries all visible senders with residue $y$ modulo $B$ and subtracts those in its own block. This leaves exactly $[1,a]$ for a worker in the preceding block. The remaining bands do the following, one band for each step or stage.

1. Read the first band in bit-reversed order. Perform a length-$L$ radix-two Fourier transform in $\log_2 L$ stages. At each stage the two inputs of a butterfly are in the preceding band. Addresses and phases are computed locally from the worker index.
2. Square pointwise. Read the squared array in bit-reversed order in the next band and perform the inverse transform by the same schedule with conjugate phases and normalization by $L$.
3. This gives the ordinary linear convolution, since the support has length $B$ and $L\ge2B$. Read entries $y$ and $y+B$ from that band and add them for $0\le y<B$. This is $G_r(y)$. Use only positions $0\le y<B$ in the output band. Set a validity bit to zero and the payload to zero in every unused position. Store $F_r(y)=\omega^{-r y}G_r(y)$ for the subsequent reads.

One may take $W$ to be the maximum of $(2\log_2 L+6)L$ for the two primes. A band operation can span several layers, as long as its inputs remain stored. No worker ever reads a later band. A partial final block cannot be needed by a following receiver. Workers only need the current phase, so their storage is reused.

## 4. Reading all possible sums without a scan over wraps

Assume $a>0$ and $\gcd(B,m)=1$. Then $m>2W>R$. For each $0\le y<B$, at most one $s=y+B k$ with $0\le k<R$ can satisfy $s\equiv s_0\bmod m$. Its candidate index is
$$
 k(y)=\big(B^{-1}(s_0-y)\big)\bmod m.
$$
Let $\zeta=\exp(2\pi i/R)$. By (2) the old part of (1) is $R^{-1}$ times the sum over phases of
$$
 \sum_{y=0}^{B-1} F_r(y)\,\mathbf1[k(y)<R]\,\zeta^{-r k(y)}.    \tag{3}
$$
The workers only know $y,r$ and their own data. The indicator and complex phase depend on the later receiver. We show how this receiver gets (3) to inverse-polynomial error in $\widetilde O_d(U^6)$ layers per phase. Two decompositions are required, one for the interval and one for its weight.

### 4.1. The modular interval

Set $z_j=z_j(y)$ and compute at the receiver
$$
 A=(B^{-1}s_0)\bmod m,\qquad w_j=(-B^{-1}U^j)\bmod m,\qquad
 H(y)=A+\sum_j w_j z_j .
$$
Here $0\le H<(1+dU)m$ and $H\bmod m=k(y)$. Enumerate $0\le q\le dU$. On the interval
$$
 q m\le H(y)<qm+R                                                  \tag{4}
$$
one has $k(y)=H(y)-qm$. The intervals are disjoint. Within each interval we will use the **difference** of the two threshold sums at its endpoints, with the same weight formula extended to all $y$.

For any fixed integer $T$, a threshold $H\ge T$ can be expressed by $O_d(U^2\log N)$ disjoint intersections of two affine equalities on the digits. If $T\le A$ include every digit vector, otherwise put
$$
 H_l=A+2^l \sum_j\lfloor w_j/2^l\rfloor z_j .
$$
Starting with $2^l>N$, these values increase weakly from $A$ to $H$ as $l$ decreases to zero. There is a unique first crossing $H_{l+1}<T\le H_l$ if $H\ge T$. Set $D_l=\sum_j\operatorname{bit}_l(w_j)z_j$ and $J_l=\sum_j\lfloor w_j/2^l\rfloor z_j$. Then $H_l-H_{l+1}=2^l D_l$. Enumerate
$$
 1\le D\le dU,\qquad
 J=\lceil(T-A)/2^l\rceil+i,\quad 0\le i<D .
$$
The conditions $D_l=D$ and $J_l=J$ say exactly that the crossing occurs at this level with that increment and overshoot. Both are affine equalities. This avoids any assumption that the values of a halfspace on the worker labels have a margin at a prescribed real threshold.

### 4.2. The phase on one interval

Fix $q$ from (4) and let $Q=U^2$. For each digit compute
$$
 c_j=(r w_j)\bmod R,\qquad
 f_j=\left\lfloor Q c_j/R\right\rfloor,\qquad e_j=Q c_j-R f_j .
$$
Add the equality $\sum_j f_j z_j=p$ to the preceding tests, enumerating the $O_d(U^3)$ possible integers $p$. On its class the extended phase is
$$
 \zeta^{-r(H-qm)}
 =\exp\left(-2\pi i\left(\frac{r(A-qm)}R+\frac pQ\right)\right)
       \exp\left(-2\pi i\sum_j\frac{e_j z_j}{QR}\right).            \tag{5}
$$
The first factor is local to the receiver. In the second factor the sum is in $[0,d/U]$. Expand the exponential through degree $20d$. The uniform remainder is $O_d(U^{-20d-1})=O_d(N^{-20})$. For fixed $d$ there are only constantly many monomials. For each multi-index $\nu$ through this degree have the workers supply
$$
 F_r(y)\prod_j (z_j/U)^{\nu_j}.
$$
The receiver multiplies the sum of that payload on the selected class by the corresponding Taylor coefficient, namely $\prod_j(-2\pi i\, e_j U/(QR))^{\nu_j}/\nu_j!$, and by the first factor of (5). Monomials can be processed serially, so these constants affect depth without requiring a register for every monomial.

Use the intersection of at most three affine digit equalities plus the exact worker band, validity bit and block constraints at each read. Loop bounds are public upper bounds. An inactive test can have its contribution set to zero by a receiver-local flag. There are $O_d(U)$ possible quotients, $O_d(U^2\log N)$ threshold tests and $O_d(U^3)$ phase classes. This proves the claimed per-phase cost. The two threshold sums use identical polynomials for each $q$, so their difference cancels outside (4). For a single receiver and phase the absolute truncation error in (3) is at most $O_d(N^{-20})\sum_y|G_r(y)|\le O_d(N^{-18})$.

## 5. Depth and the final answer

Each receiver accumulates (3) over phases and divides by $R$. Round the real part to the nearest integer before adding the exact tail and reducing modulo $m$. For no-old receivers set the old result to zero. For $m=1$ the final reduction returns zero. The total depth is
$$
 \widetilde O_d\big(W U+R(\log N+U^6)\big)
 =\widetilde O_d\big(N^{1/2+6/d}\big).
$$
Take any fixed $d>6/\varepsilon$. The strict slack absorbs the powers of $\log N$. Precision, hidden width and constants in the running time can depend on this fixed choice. A more economical variant uses smaller digits for the readout alone, as described below.

## 6. Causal softmax, local arithmetic and precision

The following details implement the high-level operations without unbounded lookup tables, complex-valued attention or a special symbol at position zero.

**Arithmetic.** Use real and imaginary parts as separate signed coordinates. A register stores a polynomially bounded integer or a dyadic numerator at a specified polynomial scale. All local operations above can be done by constant-width, polylogarithmic-depth ReLU circuits for fixed $d$. On integer inputs $z$, $\operatorname{ReLU}(z+1)-\operatorname{ReLU}(z)$ is the bit $[z\ge0]$. For $0\le x\le L$ and a bit $b$, $\operatorname{ReLU}(x-L(1-b))$ is $bx$. Use positive and negative parts for signed quantities. Thus registers can be conditionally copied, added and shifted. To divide an integer by a positive integer, try shifted multiples of the divisor from high to low, subtracting when the remainder permits and recording the quotient bits. This includes bit extraction. Multiplication uses the same number of shift-and-add steps. All registers and intermediate products have $O_d(\log N)$ bits if the input operands do, with truncation back to the chosen precision after a fixed-point multiplication. These operations use a constant number of registers and $O_d(\log N)$ layers each. Modular inversion on the eligible positions uses extended Euclid, with $O(\log N)$ iterations since the larger remainder at least halves every two steps. The Bézout coefficients are bounded by the original moduli by the usual convergent recurrence. Inactive positions can use harmless fixed inputs for all divisions. A layer index can prescribe loop bounds and constants. Temporary registers are reused. The extended Euclidean algorithm and each Taylor phase evaluation below cost $O_d(\log^2 N)$ local layers.

Compute a phase $\exp(2\pi i a/b)$ by reducing the integer numerator modulo the positive integer denominator before evaluation. Negative numerators may be treated by taking the conjugate after evaluating the phase with the positive numerator. On this bounded interval use the degree-$O_C(\log N)$ Taylor series, with dyadic approximations to $2\pi$ and to reciprocals, to obtain any stipulated error $N^{-C}$. The running terms $t_j$ satisfy $t_{j+1}=t_j z/(j+1)$ with $|z|\le7$. All partial sums have magnitude at most $\exp(7)$. Propagation of an error in a term over subsequent multiplications is bounded in total by $\sum_{l\ge0}7^l/l!$, so an extra $O_C(\log N)$ fractional bits suffices. This also implements all butterfly phases and normalizations. This local computation is separate from the softmax exponential.

**Reading integer sums through real softmax.** Write even the complex-valued payloads as integer numerators at a common power-of-two scale for each component. The selected rows satisfy a fixed number of simultaneous integer affine equalities $L_j(y)=0$ in known sender features. Give each of these tests the score
$$
 -G\sum_j L_j(y)^2
$$
where $G$ is a sufficiently large integer multiple of $\lceil\log_2(2N)\rceil$. This is a dot product after adjoining the constant, linear and quadratic sender features. Block, band and validity flags can be among the features. Scores of selected rows are exactly zero. Every unselected row has score at most $-G$. All scores are nonpositive integers of polynomial magnitude.

Use **the first actual position** as a normalization reference. Override its key to give score zero, its first value to one and its payload to zero. On every other row the first value is zero. Consider a single integer payload bounded by $V$, with $V$ polynomial in $N$. Let $S$ be the sum over the selected nonreference rows, $A$ the payload mean and $Z$ the mean of the first value. Then
$$
 Z\ge 1/N,\qquad A=Z(S+e),\qquad |e|\le NV\exp(-G).
$$
Increase $G$ so $|e|\le1/16$. We can recover $S$ *exactly* with a continuous ReLU circuit. In particular, there is no need to apply a discontinuous floor to an arbitrary real number.

Choose a power of two $P_0>NV$. Starting with $D=A+P_0 Z$ and an integer accumulator $h=0$, try the powers $w=P_0,P_0/2,\ldots,1$. At each step test
$$
 D-(w-1/2)Z>0.
$$
On success increase $h$ by $w$ and subtract $w Z$ from $D$. In exact arithmetic the tested expression is $Z(S+P_0-h-w+1/2+e)$. Its sign is the decision for the next binary digit of $S+P_0$, with absolute value at least $7/(16N)$. At the end return $h-P_0$. Each test uses a continuous ramp equal to zero for arguments at most zero and one for arguments at least $1/(4N)$. For instance $\operatorname{ReLU}(4Nx)-\operatorname{ReLU}(4Nx-1)$ has this property. The conditional subtraction uses the bit gate described above with bound $L=2$ on the measured $\widehat Z$. This gives exactly $b\widehat Z$ for either bit $b$, even if rounding makes the measured mean slightly larger than one. This procedure uses $O(\log N)$ layers. The dynamic product $h Z$ never has to be evaluated by a local multiplication gate.

The same decisions hold with small numerical errors. If both means have absolute error at most $\eta$, their contribution to any test error on the correct preceding path is at most $(1+4P_0)\eta$. Additive errors from the $O(\log N)$ local operations contribute at most another polynomial factor. In particular, on a fine fixed-point grid, additions, dyadic shifts with one spare fractional bit, bit gates and the ramp on integer-scaled inputs can use exact arithmetic. For floating arithmetic with sufficiently many mantissa bits, the ramp may instead be written $\min(1,\max(0,4Nx))$ using an intermediate clamp $1-\operatorname{ReLU}(1-\operatorname{ReLU}(4Nx))$, which returns exactly zero or one outside its transition interval. Choose accuracy to make the total test error less than $1/(8N)$. Induction now gives the same integer result. The numerator size, the margin and the number of terms in a softmax sum are polynomially bounded. The denominator contains a term one. Rounding each exponential, sum, product and division to a sufficiently fine inverse-polynomial absolute accuracy therefore also suffices. Exponentials much smaller than this accuracy can be replaced by zero.

If position one should contribute, its raw symbol is available everywhere by an initial absolute-address lookup with logit zero there and $-G$ elsewhere. The resulting scalar is within $1/16$ of that integer for large enough $G$, so the same digit extraction with $Z=1$ works. Add the missing contribution once by a local test. In particular, for a first-band worker in a used block add $\omega^{r x_1}\mathbf 1[x_1\bmod B=y]$ in the agreed numerator representation to the old histogram. No transform output from block zero is used. A singleton address read also works with the ordinary sharply peaked head, including the reference position. All dummy reads use a valid address.

**Rounding bounds.** A sum head thus adds the *stored numerators* exactly. Only the local representation of a nonintegral payload and arithmetic on those representations need approximation. Use $O_{C,d}(\log N)$ bits to keep elementary errors below $N^{-C}$ for any fixed $C$. The logits, integer equality tests and loop indices are exact.

For clarity, the numerical errors in the remaining schedule have only polynomial amplification. A twisted histogram entry has magnitude at most $N$. In a Fourier stage the maximum norm of an error grows by at most a factor three plus $O(N^c)$ times the elementary error for some constant $c$, since a butterfly sums two entries and the approximate phase has norm below two. There are only $O(\log N)$ stages along a path and one squaring of polynomially bounded entries. The inverse transform and folding have the same kind of bound. Thus there is a fixed power $C_0$ such that elementary error $N^{-C}$ in these operations gives error $O(N^{C_0-C})$ in a stored $F_r(y)$. This estimate follows first for errors below one, and taking $C>C_0+2$ enforces that condition at every intermediate step. The readout multiplies by a bounded number, depending on $d$, of bounded factors and sums only polynomially many terms. Accumulators are never fed back through another transform or repeatedly multiplied by approximate quantities. Every phase recomputes its histogram from the original symbols. Hence increasing $C$ by another fixed amount makes the total arithmetic error less than $1/8$. Together with the truncation estimate this gives exact integer recovery for large $N$. Choosing a sufficiently large constant time and precision allowance covers the remaining bounded lengths.

All arithmetic steps use ReLU sublayers with attention turned off when communication is unnecessary. Conversely, registers needed across reads pass through residual coordinates. A fixed number of scalar heads suffices by serializing the different payloads. The key and state width can be taken $O(d^2)$ using the sequential monomial schedule. This proves the stated all-prefix result.

## 7. Width and depth tradeoffs

The preceding construction suffices for the theorem. Two changes reduce the number of layers at fixed width. One can then reach square-root depth up to logarithms with polylogarithmic width.

**Fixed width.** For a worker label use $U_*=\lceil(5\sqrt N)^{1/d}\rceil$ in place of $U$. All valid labels satisfy $0\le y<B\le U_*^d$. Use zero digits for invalid labels. For the tail keep the original $U$.

First, in the threshold test of Section 4.1 add one digit contribution at a time at each binary level. Process $j=0,\ldots,d-1$ at level $l$. The partial value after step $j$ is $A+2^lJ_{lj}$, with
$$
 J_{lj}=\sum_{h\le j}\lfloor w_h/2^l\rfloor z_h+
         2\sum_{h> j}\lfloor w_h/2^{l+1}\rfloor z_h .
$$
This step can cross only if bit $l$ of $w_j$ is one. In that case its increment is $2^lz_j$. Enumerate $0\le i<U_*$ and test
$$
 J_{lj}=\lceil(T-A)/2^l\rceil+i,\qquad [z_j>i]=1 .
$$
Here $j,i$ are public loop indices. The second flag is computed at the sender before the read. Each crossing is represented exactly once, by its overshoot. Thus $O(dU_*\log N)$ equality tests replace the quadratic count.

Second, take $Q=U_*$ in (5). The residual sum is at most $d$, and $p<dU_*^2$. For each fixed $d$ the degree-$O_d(\log N)$ Taylor approximation on this bounded interval gives error below $N^{-20}$, using only $(\log N)^{O(d)}$ monomials. The coefficients can be formed by the same recurrence as in Section 6, with total absolute weight bounded by $\exp(2\pi d)$. The number of serial operations remains polynomial, and each monomial uses only $O_d(\log N)$ sequential multiplications by bounded factors with the factorial denominators included. The readout now costs $\widetilde O_d(U_*^4)$ layers per phase, giving
$$
 \text{depth}\ \le\ \widetilde O_d\big(N^{1/2+2/d}\big),\qquad
 \text{width}\ \le\ O(d^2).
$$

The hidden factors here include $(\log N)^{d+O(1)}$. The exponent of the logarithm depends on the fixed width parameter.

**Polylogarithmic width.** Use binary digits and $d=\lceil\log_2(2N)\rceil$ everywhere, taking $N$ large enough that $5\sqrt N<2N$. The quotient and threshold loops are now polylogarithmic. The $O(\log^2 N)$ quadratic sender and query coordinates can be built one at a time from the digit and coefficient registers by the multiplication routine. This adds only a polylogarithmic cost in depth. Take $Q=16d$ in (5), so the number of phase classes is also polylogarithmic. The residual $\rho=\sum e_j z_j/(QR)$ belongs to $[0,1/16]$. Expanding into all multivariate monomials would be too expensive at this growing $d$. Instead put $x=\exp(-\rho)$ and write
$$
 \exp(-2\pi i\rho)=x^{2\pi i}
 =\sum_{h\ge0}(-1)^h \binom{2\pi i}{h}(1-x)^h .
$$
The coefficient magnitude is at most $\exp(2\pi\sum_{j=1}^h1/j)$ by the product formula and the triangle inequality. Since $0\le1-x\le1/16$, truncation after $D=O(\log N)$ terms gives error $N^{-20}$. On expanding into ordinary powers $\sum_{t=0}^D a_t x^t$ the sum of coefficient magnitudes is bounded by $2^D(D+1)^{O(1)}$, hence polynomial. These constants depend only on the layer and can be supplied as dyadics to inverse-polynomial accuracy.

It remains to read an unnormalized weighted sum over a class, with weight $x^t=\exp(-t\rho)$. Add $-t\rho$ to the class-selection logit, a linear form on the sender digits. This uses a bounded extra range $O(\log N)$. For this read give the reference position logit zero and payload zero, and all other positions an additional offset $-\ln P_1$, where $P_1$ is a sufficiently large polynomial power of two. Multiply the softmax mean by $P_1$. In exact arithmetic this gives
$$
 \frac{\sum_y \exp(-t\rho(y)-G\sum_j L_j(y)^2)\,F_r(y)}
      {1+P_1^{-1}\sum_y \exp(-t\rho(y)-G\sum_j L_j(y)^2)} .
$$
Here only the desired class has zero equality penalty, and the sums exclude the reference. No valid output worker is at position one. Each $F_r(y)$ has polynomial magnitude. The unwanted numerator terms have total magnitude $O(N\exp(-G)\max|F_r|)$, and the denominator is between one and $1+N/P_1$. For arbitrarily prescribed inverse-polynomial error choose $G=O(\log N)$ and $P_1$ large enough. Approximate $-\ln P_1$ and the coefficients of $-t\rho$ with enough dyadic bits to keep the logit perturbation below any required inverse polynomial. If the dot product is evaluated in floating point, the sum of the magnitudes of its individual terms is polynomial in $N$. An additional $O(\log N)$ mantissa bits therefore covers cancellation of large penalties down to the prescribed absolute accuracy. The mean can likewise be rounded, allowing for multiplication by $P_1$. No relative accuracy is required on exponentially suppressed terms.

These real-valued reads feed a linear accumulator. For a complex coefficient depending on the receiver, multiply by its dyadic numerator one bit at a time with a sign bit and bit gates on the bounded real readout. The weighted reads do not feed new transforms. All accumulated errors have only polynomial amplification. Use the continuous half-integer comparisons of Section 6 with $Z=1$ at the end, with the error of the linear accumulator below $1/8$ and additional extraction error below $1/8$ per test on the correct path. This proves **$\widetilde O(\sqrt N)$ depth with $O(\log^2 N)$ width**, still at $O(\log N)$-bit precision. This variant uses growing width. The fixed-dimension comparison with Lemma 6.2 uses the earlier construction.

These are existence bounds with large constants. They do not predict a crossover for trained networks or establish optimality.

## 8. Evidence and limits

[CountFourier.lean](CountFourier.lean) proves the bin and twist identity (2), the circular convolution formula and the receiver identity (3) over a field with the required root of unity. In particular `CountFourier.receiver_sum_pairCount` includes the no-aliasing, coprimality and phase-count hypotheses. [CountReadout.lean](CountReadout.lean) proves the continuous ReLU readout from real softmax, including the version `CountReadout.softmax_readoutReLUPerturbed_eq_selectedSum` with errors in both means and in the arithmetic. See the [30 axiom reports](../../verification/prefix-count.txt). These are certificates for components of the argument. The compilation into a network, the schedule, the precision budget for the whole computation and the asymptotic estimates are paper proofs.

[The finite checks](check_allprefix.py) test both cutoff decompositions, the signed readout on exact and perturbed means, the complex phase approximation using real exponentials, and reconstruction at all 918 positions of nine small prompts. Those small cases use shortened blocks to exercise many old-prefix contributions. The optional `--bands` run uses the actual block size for $N=65{,}536$, with a receiver divisible by the first prime. It implements the band transforms and sums the surviving classes directly, using equal input counts to accelerate the simulation. It checks one output against an independent count, without simulating every unused attention score or ReLU circuit. [Recorded output](allprefix.txt).

From the repository root with the [prepared Lean environment](../../docs/reproduce.md), run

```sh
python3 -B beyond/Count3/check_allprefix.py --bands
(cd work && lake env python3 -B ../tools/lean_replay.py prefix-count)
```

The constant-width result allows an arbitrarily small fixed exponent loss. It leaves open whether fixed width admits $\widetilde O(\sqrt N)$ depth, how much depth is necessary without a score bound, and how to reproduce the result with standard layer normalization or other specific arithmetic conventions.
