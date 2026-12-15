# Rounding a ratio with independent two-way choices

The following anti-concentration estimate allows different, completely unstructured pairs of real weights and values. It controls **all integer cuts together**, with at most one fixed exception. In particular, no common lattice or positive separation between the weights is required. The [application to distinct symbols](sets.md) supplies a separate estimate at the exceptional cut.

## 1. Statement

Let $N$ tend to infinity. Fix $u\ge 5$, put $M_0=N^u$ and let $U$ be an integer with $1\le U\le M_0$. Suppose $N^{1/40}\le n\le N$ and $X_i$ are independent fair bits. Consider
$$
 F_k(X)=A-Bk+\sum_{i=1}^n (e_i-k d_i)X_i,\qquad
 Z(X)=B+\sum_i d_iX_i\ge 1
$$
for all bit assignments, with $A,B,e_i,d_i$ arbitrary reals subject to
$$
     |e_i|\le M_0,\qquad 0<\mu\le d_i\le M_0.
$$
Even $\mu$ may depend on $N$ and be arbitrarily small. Set
$$
    J=\lceil2000u\rceil,\qquad
    \rho=M_0^{-40},\qquad
    \lambda=\mu \rho^{J+2}.
$$

**Lemma.** There is a set $\mathcal E$ of at most one integer in $[0,U]$, determined by the increments $(e_i,d_i)$ and the public bounds alone, such that
$$
 \Pr\big[\exists k\in[0,U]\cap\mathbb Z\setminus\mathcal E:
              |F_k(X)|\le\lambda\big]\le N^{-1/2000+o(1)}.            \tag{1}
$$
The count of such hits is at most one for each assignment since $Z\ge 1$ and $2\lambda<1$. In particular (1) also bounds their expected number. The exceptional set is independent of $A,B$ and the chosen lower bound $\mu$. All estimates are uniform in $A,B$. The constants in the exponents have been chosen for convenience. This is an asymptotic estimate. In particular, the activation probability in Section 3 can be as small as $2^{1-2^J}$.

There are two ingredients.

* **One cut.** If $m$ independent fair bits have absolute signed slopes greater than $2\lambda$, the probability of a hit at that fixed cut is $O(m^{-1/2})$. Condition on the other bits and complement bits to make the relevant slopes positive. Hitting assignments form an antichain. A uniformly random maximal chain meets it at most once and contains each set of size $j$ with probability $1/\binom mj$. The middle binomial coefficient gives the bound. For a list with $d_i>0$, at most one integer $k$ has $|e_i-kd_i|<d_i/2$ on strictly more than half of the list, since those inequalities are disjoint between two different integers for each $i$.
* **Integer lines.** On $|j|\le U,\ 0\le l\le N$, consider integer pairs satisfying
  $$
     |a_0+a_1 j+l(c-j)|\le M_0^{-8},\quad
     |c-j|\ge1/2,\quad |a_1-l|\ge 1/(2M_0).
  $$
  There are at most $N^{o(1)}$ of them. This follows from the [integer-line argument](README.md#5-why-only-a-small-number-of-comparisons-need-repair). The displayed bounds give uniqueness in both coordinates. If three are collinear the line has slope at least $1/(2U)$ in magnitude, contradicting the leading coefficient bound $3M_0^{-8}$. For four hits the integer determinant is at most $24UNM_0^{-8}<1$ in magnitude. The same cofactor and signed divisor argument applies also to negative $j$. The nonzero discriminant has absolute value at most $64U^3N^3$, with no bound needed on $a_0,a_1,c$. In Section 4 one only needs the number of different counts $l$, with $a_1=-z$ for $z\ge 0$. Count $l=0$ separately. On the remaining counts $|a_1-l|\ge 1$, so the [signed-box theorem](SwapLine.lean) applies directly.

## 2. A widely separated sequence of denominator increments

Partition $(0,M_0]$ into dyadic intervals. If each contains fewer than $N^{1/80}$ of the $d_i$, there are at least $N^{1/80}$ nonempty intervals. By taking one from every third occupied interval in increasing order, choose $\lceil(4u+4)\log_2 N\rceil$ increments growing at least by a factor of four. Denote their bits by $Y$ and all remaining bits by $X$. The denominator sums $D(Y)$ of the chosen increments are separated by at least $\mu/2$ by the largest differing term.

Exclude the possible exceptional integer of the one-cut observation for the $X$ increments. If the remaining hit probability is $p$, take two independent samples $X,X'$ with the same $Y$. The probability of two hits is at least $p^2$ by conditioning on $Y$. For hits at the same cut, conditioning on $X,Y$ locates the first cut, so the second hit costs probability $O(n^{-1/2})$ by the one-cut bound.

For hits at different cuts $k,k'$, condition first on $X,X'$. Subtracting the two signed sums cancels the entire numerator contribution of $Y$. For each pair of cuts this constrains $(k'-k)D(Y)$ to an interval of length $4\lambda$. Thus there is at most one assignment of $Y$ per pair, and the probability is at most $(U+1)^2 N^{-4u-4}$. This proves (1) in this case.

## 3. Producing smaller increments on disjoint supports

Otherwise retain at least $N^{1/80}$ increments with $D_0\le d_i<2D_0$ for some $D_0\ge\mu/2$ and $D_0\le M_0$. The unused bits may always be conditioned on. A constructed increment on a group of bits means a difference of the two vectors of total numerator and denominator for **two designated assignments** to that group. Initially these are the original bits. To subtract two increments on disjoint groups, take the two opposite combinations of the designated assignments. Always orient a constructed increment to have positive second coordinate. We will choose either original or constructed increments before seeing the bits.

Put $\tau=1/512$ and $m=\lceil N^{1/200}\rceil$. At stage $j\le J$ the list has size at least $N^{1/80-o(1)}$, on disjoint supports each of size at most $2^j$, and
$$
 |e_i|\le M_0 N^{-\tau j},\qquad D_j\le d_i<2D_j,\qquad
 D_0\rho^j\le D_j\le D_0N^{-\tau j}.
$$
If $j<J$ and an interval of length $\rho D_j$ contains $m$ denominator increments, go to Section 4 with those increments. Otherwise partition the numerator range into intervals of length $M_0N^{-\tau(j+1)}$ and the denominator range into intervals of length $D_j N^{-\tau}$. This gives $O(N^{2\tau})$ boxes. Inside each box, sort by denominator and pair the lower half with the upper half in order, discarding one item if necessary. Ignore boxes with fewer than $2m+2$ items. This costs $O(m N^{2\tau})$ items, since $1/200+2\tau<1/80$.

In each retained pair the denominator difference exceeds $\rho D_j$ since the paired interval contains at least $m$ items. The upper bounds on both differences follow from the box widths. Bucket the new positive denominator increments dyadically starting at $\rho D_j$ and retain a most populated interval. This loses at most a factor $O_u(\log N)$, preserving the stated size for the constant number of stages. This proves the induction.

For any chosen disjoint list, condition separately on whether each group realizes one of its two designated assignments. If it does not, reveal all its bits. If it does, call the group active and retain a fair choice between the two assignments. The active choices are independent. Before conditioning, the activation indicators are independent, with probabilities at least $2^{1-2^J}$, a positive constant depending only on $u$. Thus for any predetermined sublist of size $m'$ growing as a positive power of $N$, except with probability $\exp(-\Omega_u(m'))$ a constant fraction are active. This follows, for example, from the binomial lower-tail bound by coupling. We can also require this simultaneously for polynomially many predetermined sublists of that size.

If stage $J$ is reached, exclude the possible exceptional integer for the constructed list. For each other integer at least half of the constructed list has $|e_i-kd_i|\ge d_i/2>2\lambda$. With the stated high probability a constant fraction of each such sublist is active. Conditional on the activations and revealed bits, varying all active choices moves any signed sum by at most
$$
       N(M_0+2M_0^2)N^{-\tau J}<1/3 .
$$
There is at most one possible hitting integer across all orientations. Indeed, at a single fixed orientation every candidate cut would give absolute signed sum less than $1/2$, while its denominator is at least one. Apply the one-cut observation to that possible integer if it was not excluded. This gives (1).

## 4. Almost equal denominator increments

We have $m$ disjoint constructed increments with second coordinates in an interval of length $\rho D_j$. Let $b$ be their minimum. Condition on activations and inactive assignments as in Section 3. For every possible hitting assignment, divide the signed sum by $b$ and replace each active denominator increment by one in these new units. For active bits $Y_i$ and $x_i=e_i/b$ the resulting test is
$$
    \left|a+ \sum_i x_iY_i-k\left(z+\sum_iY_i\right)\right|
           \le \lambda/b+NU\rho\le M_0^{-30}.                     \tag{2}
$$
Here $b\ge(\mu/2)\rho^j$ and $b\le M_0$. The latter follows also because the difference of two positive denominator increments never exceeds the larger one. The modified denominator is at least $1/b-N\rho\ge1/(2M_0)$. Importantly, the $x_i$ may have unbounded magnitude.

Before exposing the activations, do the following deterministic case split. Use $h=\lfloor m/8\rfloor$.

**Case I.** There is a list of $h$ increments with all $x_i$ in an interval $[c,c+M_0^{-16}]$. Exclude the one possible integer with $|c-k|<1/2$. Condition on all other groups. With high probability $\Omega_u(h)$ of these $h$ increments are active. Replace their $x_i$ by $c$ in (2), increasing the right side by at most $NM_0^{-16}$. The resulting test on $k$ and the active count $l=\sum_iY_i$ has the form of the integer-line bound. There are only $N^{o(1)}$ possible counts, each with probability $O_u(h^{-1/2})$. This proves (1).

**Case II.** No such list exists. Reserve $h$ groups for a denominator count. From the rest take $h$ disjoint pairs by sorting the $x_i$ and pairing the smallest $h$ with the largest $h$ in order. In each pair the two $x_i$ differ by more than $M_0^{-16}$. Use the activation procedure. In each pair that has both groups active reveal the sum of the two bits. When this sum is one, retain a fair orientation. Reveal the remaining pair assignments completely. Independently in each pair the probability of retaining an orientation is at least $2^{2(1-2^J)}/2$. Except with probability $\exp(-\Omega_u(h))$ we have $\Omega_u(h)$ such orientations and $\Omega_u(h)$ active reserved groups. Condition on this information and on all other bits. The reserved bits stay independent of the orientations.

Write $Y$ for the active reserved bits, $l=\sum Y_i$, and $X$ for the orientations. The conditional test becomes
$$
      |a+E(Y)+R(X)-k(z+l)|\le M_0^{-30},\qquad z+l\ge 1/(2M_0),
$$
where all orientation slopes in $R$ have magnitude greater than $M_0^{-16}$. The denominator is independent of the orientations because each oriented pair contributes one in the modified units.

If the conditional probability of any hit is $p$, sample $X,X'$ independently with the same $Y$. As before, the joint probability is at least $p^2$. Equal-cut hits have probability $O_u(h^{-1/2})$ by conditioning on $X,Y$ and applying the one-cut observation to $X'$. For distinct cuts, condition on $X,X'$ first and subtract. Writing $j'=k-k'\ne0$, we need
$$
      |R(X)-R(X')-j'(z+l)|\le 2M_0^{-30}.
$$
This is exactly the integer-line bound at $(j',l)$ with $c=0$. Hence there are at most $N^{o(1)}$ possible counts $l$, giving probability $N^{o(1)}O_u(h^{-1/2})$. We obtain $p\le N^{-1/800+o(1)}$. No integer is excluded in this case. This finishes the proof. $\square$

The resampling step is useful precisely when the two numerator choices can be much farther apart than the common denominator increment. Rounding both coordinates to the same relative scale at the start would require a bound on that ratio.

## Finite statement and verification

[Switching.lean](Switching.lean) isolates the final two-sample argument without asymptotic notation. After conditioning in Case II, write $S,T$ for the two finite sets of orientations and reserved assignments. Suppose $H$ pairs $(x,y)\in S\times T$ hit, with one assigned integer cut per hit. Let $L$ bound the number of $x$ hitting any one cut at fixed $y$. Let $K$ bound the number of $y$ giving any fixed count. Choose $D\ge2$ bounding twice the divisor count of each positive integer at most $64U^3N^3$. Then
$$
                 H^2\le |T|\big(HL+|S|^2(D+1)K\big).
$$
Indeed Cauchy–Schwarz reduces the left side to counting pairs of hits sharing $y$. There are at most $HL$ ordered pairs at equal cuts. At unequal cuts, fix $x,x'$ and subtract the two tests. The unrestricted shared numerator disappears. The signed-box bound leaves at most $D$ positive counts, plus count zero. This proves the displayed inequality. Dividing by $(|S||T|)^2$ gives $p^2\le pL/|S|+(D+1)K/|T|$ for $p=H/(|S||T|)$.

The [Lean replay](../../verification/switching.txt) covers that inequality, signed subtraction and the integer count bound. Single-cut and single-count concentration, activation, the selection of groups and the full indexing theorem are paper arguments. The [finite examples](check_sets.py) also check distinctness, query isolation, positional bundles, and the preservation of strict inequalities and ties in point location.

From the repository root, in the prepared Lean 4.24 environment, run

```sh
python3 -B beyond/Indexing/check_sets.py
(cd work && lake env python3 -B ../tools/lean_replay.py switching)
```
