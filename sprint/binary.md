# Logarithmic dimensions with unrestricted scores on selected digits

Use Boolean Match3 modulo \(M=N^4\) under exactly the two-layer assumptions of [cross_rank.md](cross_rank.md), including its external grid and the sender-value range condition. The last layer is unrestricted subject to its one-target communication budget \(C\). Write \(r\) for the number of first-layer scalar reads, \(W_*=r+C\), and \(\ell=\ln(2N)\). Ordinary \(p\)-bit external-grid transformers have \(W_*\le O(mpHD\,\ell^2)\) under the hypotheses stated there. All estimates allow randomized embeddings, scores, values and local maps, arbitrary score spread, exact ties, and either convention on index reuse. The proof uses inputs with repeated symbols.

Write
\[
  l=\lfloor\log_2(M/100)\rfloor,\qquad L=2^l,\qquad
  A=4L+[0,L),\quad B=12L+[0,L).
\]
In each direction we inspect only the first-layer scores between these two alphabets. We identify a sender with the \(l\) bits of its offset in its alphabet. The other bits have constant values there.

## 1. A fixed set of free digits

Fix \(m_0\) of these \(l\) bit positions. On each side one may fix all other bits to any constants. Write \(y\) for the resulting \(m_0\)-bit sender. Suppose that on the resulting two cross blocks, for each tape, read and receiver \(x\), the score has a representation
\[
             S_{xy}=g_x(y_{I_x})+u_x(y),
             \qquad |I_x|\le s,\quad \deg u_x\le b,\quad
             \max_y u_x(y)-\min_y u_x(y)\le B_0 .                 \tag{1}
\]
All choices, including \(I_x\), may vary with the tape, direction, read and receiver. The first summand is an arbitrary real function on the indicated bits, with no bound on size or spread. The other summand is a real multilinear polynomial. Neither part has to be the restriction of a globally low-degree map. Even the value tables may be arbitrary within the range hypothesis.

Put \(T_m(j)=\sum_{i=0}^{\min(j,m)}\binom mi\), with nonnegative integer arguments. For an integer
\[
 t=O_a\!\left(1+B_0+\frac{\ell}{\ln(2+\ell/(1+B_0))}\right)
\]
chosen sufficiently large within this bound, let
\[
 R=T_{m_0}(s+bt),\qquad F=C+rR .
\]
Then for each fixed \(\eta>0\) the following inequalities are incompatible for sufficiently large \(N\).
\[
                  rF\le N^{1-\eta},\qquad F\le 2^{m_0}N^{-\eta}.          \tag{2}
\]

**Proof.** The restriction of any real function on \(s\) bits is a multilinear polynomial of degree at most \(s\), by expanding in indicators of single points. This applies also to \(e^{g_x}\). Approximate \(e^{u_x-\max u_x}\) on \([-B_0,0]\) by its degree-\(t\) Taylor polynomial. The relative error is at most
\[
       e^{B_0}\left(\frac{e B_0}{t+1}\right)^{t+1}\le N^{-40a-240}.
\]
For \(B_0=0\) this is exact. For \(B_0>0\) the claimed order follows by taking \(t+1\ge 2eB_0\) and \((t+1)\ln((t+1)/(eB_0))\ge B_0+(40a+240)\ell\). When \(\ell/(1+B_0)\) grows, the logarithm on the left is at least half the logarithm of that ratio for a sufficiently large constant multiplier. Multiply by \(e^{g_x+\max u_x}\) and reduce with \(y_i^2=y_i\). The degree is at most \(s+bt\) regardless of how the chosen bits vary. All rows use one common set of \(R\) monomials. Thus both the approximate weight rank and the exact score rank are at most \(R\), taking \(t\ge1\).

For the arithmetic embedding let \(c_A,c_B\) be the offsets with the free bits set to zero and \(D_0\) the sum of their place values, that is, \(D_0=\sum_{i\ {\rm free}}2^i\). Match each free vector on the left to its complement on the right. Every such pair sums to \(16L+c_A+c_B+D_0\). For a fixed left label its partner is the unique right label giving this sum. Carries from the fixed bits have no effect on uniqueness. The negative of this sum modulo \(M\) is the target. No other pair type works, since sums of two left labels lie in \([8L,10L)\), two right labels in \([24L,26L)\), and a pair involving the target cannot have the desired sum for \(M\ge100L\).

If (2) held, there would be room for \(3n\) matched pairs with \(n=\lceil c_0 F\ell^8\rceil\). Their aligned encoding and the two rank bounds now give the contradiction of [cross_rank.md, Sections 3–4](cross_rank.md), with no exceptional entries. \(\square\)

For \(m_0=\lceil c\log_2 N\rceil\), \(0<c<4\), \(s\le(\beta+o(1))m_0\), \(0\le\beta<1/2\), \(B_0=o(\log N)\) and \(b=O(1)\), one has \(t=o(\log N)\) and \(R\le N^{cH_2(\beta)+o(1)}\) by the binomial entropy bound. Here \(H_2\) denotes binary entropy in bits. Consequently
\[
         W_*\ \ge\ N^{\,\min\{(1-cH_2(\beta))/2,\ c(1-H_2(\beta))\}-o(1)} .    \tag{3}
\]
The two powers agree at \(c=1/(2-H_2(\beta))\). For \(c=1/2\), \(s=o(\log N)\), this gives the square-root exponent. Only the chosen half-logarithm of digits must obey (1) on one pair of subcubes. The remaining approximately \(3.5\log_2 N\) digits can interact arbitrarily, so long as the restriction has the stated form. For example, with literal bit keys and arbitrary queries in dimension \(\lceil\log_2 M\rceil\), all but \(o(\log N)\) of the coefficients on these free digits may have total absolute value \(o(\log N)\) while every other coefficient is unrestricted.

## 2. No common set of light digits

Suppose now that (1) holds on the **full** \(l\)-bit alphabets, with \(|I_x|\le p_0 l\) for a constant \(0<p_0<1/2\). The sets of unrestricted digits can range over all subsets of that size. Assume \(b=O(1)\) and \(B_0=o(\log N)\). For any \(p_0<\beta<1/2\) and \(0<c<4\),
\[
 W_*\ \ge\ N^{\,\min\{(1-cH_2(\beta))/2,\ c(1-H_2(\beta)),\
                                  cD_2(\beta\Vert p_0)\}-o(1)} ,          \tag{4}
\]
where \(D_2(u\Vert v)=u\log_2(u/v)+(1-u)\log_2((1-u)/(1-v))\).
In particular \(c=1/2\) gives a positive power for every fixed \(p_0<1/2\). If \(\sup_x |I_x|=o(\log N)\) uniformly in the tapes and reads, the exponent is \(1/2-o(1)\). For this last assertion first fix arbitrarily small \(\beta>0\), then choose a constant \(p_0>0\) small enough to make \(D_2(\beta\Vert p_0)\ge1\). Finally take the limit in the resulting exponent.

**Proof.** Assume a fixed power saving over (4), and take \(m_0=\lceil c\log_2 N\rceil\), \(s=\lfloor\beta m_0\rfloor\), and \(R,F,n\) from Section 1. We have both inequalities in (2) for some \(\eta>0\). Independently of the tape choose a uniform subset \(J\) of \(m_0\) positions. Choose the fixed bits outside \(J\) independently and uniformly on each side, then take a uniform ordered sample of \(3n\) distinct complementary pairs from the subcubes. Conditional on \(J\), each specified endpoint in the sample is uniform in its original full alphabet, because outside bits are uniform and inside bits are uniform as well. Thus for each specified receiver alternative and tape, conditional on its label \(x\), the subset \(J\) is still uniform. The target is excluded from this statement. Its first-layer reads are simulated directly in every case.

Fix representations of (1) before these choices. For finite tables, measurable choices can also be made by enumerating the possible sets and solving finite linear feasibility problems on the function values. A candidate receiver-read pair is exceptional if \(|J\cap I_x|>s\). The hypergeometric upper tail gives
\[
            \Pr[|J\cap I_x|>s]\le 2^{-m_0D_2(\beta\Vert p_0)} .
\]
Indeed the exponential moment of sampling without replacement is bounded by the corresponding power of the average of the positive exponentials, by the elementary symmetric mean inequality. Optimizing the positive Chernoff parameter yields the displayed bound. No independence across candidate receivers, heads or reads is used.

There are at most \(4nr\) receiver-read pairs for the private alternatives in the encoding. Fix the two subcubes and the ordered sample before the tape so that the expected exceptional count is at most \(4nr\, 2^{-m_0D_2(\beta\Vert p_0)}\). At each exception the parties simulate the single read by exact real comparisons with the polynomially many possible floor cuts. Binary search and the ranked comparison protocol in [piecewise.md, Section 4](piecewise.md) cost \(O_a(\ell^3)\) communication per read with inverse-polynomial error. They may do this for inactive receiver alternatives too, using actual senders. The expected total cost is \(o(n)\) under the third exponent in (4). Cap it with a small constant error allowance.

For every other private receiver-read pair (1) restricts to at most \(s\) unrestricted bits and a degree-\(b\) polynomial of the same or smaller oscillation. Use only these rows in the common basis of [cross_rank.md, Section 3](cross_rank.md). All sender columns, including senders that are themselves exceptional receivers, are retained. The two matrix ranks are at most \(R\). The exceptional-row choices are independent of the count variables. The identical repair and last-layer analysis proves (4). \(\square\)

## 3. Limits

The proof allows arbitrary magnitudes in \(g_x\), even if \(u_x\) is identically zero. A dense linear score on the sender bits with large coefficients on every bit need not admit these restrictions. A rank bound on logits alone does not yield (1). This argument also uses the placement of the first floor **after** the exact weighted mean. It provides no such conclusion for a head that floors each normalized weight separately.

