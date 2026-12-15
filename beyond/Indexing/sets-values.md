# Distinct labels with arbitrary value separation

This note removes the minimum spacing between distinct **sender values** from the [distinct-set theorem](sets.md). Keep the range bound and the affine grid for each output. The result also allows the [positional matrices](rank-bias.md) of rank $R\le N^{1/200}$. That version uses the bundle and row-basis arguments there and the [private-offset point location lemma](offsets.md). The main change is an additional selection per scalar coordinate in a head.

## Parameters and selection

Retain $u=a+4$, $A=10^6u^2$, $g_*=\log_2(256A)$ and $Hm\le\log_2 N/(3g_*)$. Require also
$$
           \sum_h\left(11d_h+6 + m_h\big(8(d_h+1)+5\big)\right)
                      \le \tfrac15\log_2 N.                         \tag{1}
$$
In particular fixed first dimensions and head count suffice. Write $\delta=N^{-40A}$ and $\nu=N^{-8A}$. As in the other proofs all geometric selections concern symbol weights, before multiplication by positional factors.

In each direction use the following operations on the current alphabets for each head of dimension $d$.

1. Select a disjoint upper family for the pins. Next select a disjoint upper family $U_0$ for the ordinary switches, retaining the lower family each time. Select a dominating reference $z$ on the latter senders and apply a threshold at $\ln W_z-40A\ln N$. Either $\delta W_z\le W_y\le W_z$ throughout the retained rectangle or $W_y\le\delta W_z$ throughout it. All members of $U_0$ have weight at least $W_z$.
2. In the near case proceed exactly as in [the ordinary near proof](sets.md#2-candidate-pairs-and-disjoint-groups), with the larger Taylor window specified below. In the far case, for each scalar coordinate fix a median value $v_0$ on $U_0$. A positive affine change of units preserves this choice. Restrict senders to the more numerous of the classes $v_y=v_0$ and $v_y\ne v_0$. In the former case no additional selection is needed.
3. In the latter case put $g_y=v_y-v_0$. Apply disjoint upper selection to the lifted scores
   $$
          \ln W_y+\ln|g_y|=\ln L_y,\qquad L_y=W_y|g_y|.
   $$
   Use raw units for the selection. This uses dimension $d+1$, since the extra coordinate is sender-only. Denote the upper family by $U_1$. On the lower side apply domination and one threshold at the dominating lifted score minus $8A\ln N$. With $L_1$ the resulting reference weight, either **lifted near** $\nu L_1\le L_y\le L_1$ or **lifted far** $L_y\le\nu L_1$ holds throughout. Every member of $U_1$ has $L_y\ge L_1$ and ordinary weight at most $\delta W_z$. All lifted weights, including $L_1$, pick up the same scaling factor on conversion to grid units.

The two ordinary upper selections and domination with a threshold cost at most $2(3d+2)+5d+1=11d+5$ in the sum of sender and receiver loss exponents. Each scalar costs at most $1+3(d+1)+2+5(d+1)+1=8(d+1)+4$ more. This fits (1) even allowing a constant-factor removal. Both directions leave a product divided by $L$ greater than $N^{3/2}$ at modulus $N^2$ or $N^4$. The packing argument therefore applies.

For each ordinary far scalar use two sets of $m_0=\lceil N^{1/32}\rceil$ fresh labels from $U_0$, one with values at least $v_0$ and one with values at most $v_0$. As each side contains at least half the original labels, the sets can be disjoint even at ties. Pair each high label with its own fresh low label from the final private alphabet, reserving both alternatives as before. In lifted far use an additional $m_0$ fresh labels from $U_1$, again each with its own low alternative. For lifted near add a batch of $m_0$ groups as in the basis construction below. The same bounds on reference counts, discarded pairs and public addresses apply. Every label assignment is made independently of the model tape. For positional matrices use the same random address rules as in [the rank extension](rank-bias.md).

## The ordinary near feature budget

For a window $40A\ln N$ the proof of [relative approximation](README.md#3-uniform-approximation-at-occupied-labels) uses $D=\lceil480A\ln N\rceil$. Use $5A$ in place of $A$ in that lemma only, giving accuracy at least as good as $\xi=N^{-4A}$. The unshifted monomials have count at most $N^{0.7}$ for large $N$. Indeed $D\le334 A\log_2 N$, so
$$
 \log_2\binom{D+d}{d}
 \le \frac{\log_2 N}{3g_*}\log_2\big(e(1+1002 A g_*)\big)
 <0.7\log_2 N .
$$
The final inequality follows from $A=2^{g_*}/256$ and $g_*>32$. A lifted coordinate adds at most a factor $D+1$ to the count. The earlier $N^{0.8}$ dimension allowance thus covers the monomials, the constant number of multipliers per space and the polylogarithmic logarithm spaces.

## All but one cut

Use grid units and $U=\lceil N^a\rceil+2$. In every ordinary far coordinate we can always drop all private bit terms with radius $N\delta W_z U$. Normalize private positional factors to at most one as before. Use the independent choices from $U_0$ to apply [the switch lemma](switches.md). The useful denominator increments are at least $W_z/(2RP')$ in pin units, even with the positional extension. Since $4RN\delta U<N^{-81000u^2}$, all but at most one fixed integer cut are covered. The exceptional cut depends only on the chosen increments. For the positional extension one may expose the placements first. With exponentially high probability there are enough useful placements in each of the two high sets and in each lifted-far set. This statement concerns only addresses, leaving all switch bits fair.

We give extra tests to use at any cut, and use their probability estimates only at this one exceptional cut. Write $b=v_0-k$ and $F_y=W_y(v_y-k)=W_y(g_y+b)$. For any cut, one whole set from $U_0$ has $|F_y|\ge W_z|b|$ by the median property.

**Constant private values.** When $g_y=0$ throughout, use drop radius $N\delta W_z|b|$. It is exact when $b=0$. Otherwise all choices from the useful side of the median have signed difference at least $(1-\delta)W_z|b|$ before positional scaling.

**Lifted far.** Write $M_1=\max(W_z|b|, L_1)$. The low terms have magnitude at most $(\nu+\delta)M_1$, so the drop radius is $N(\nu+\delta)M_1$. If $W_z|b|$ attains the maximum, use the ordinary high set above. Otherwise $|F_y|\ge L_y-W_y|b|\ge(1-\delta)M_1$ on $U_1$. In either case a whole set of switches has absolute signed difference at least $M_1/2$.

**Lifted near with $L_1\le N^{-A}W_z|b|$.** Use drop radius $N(N^{-A}+\delta)W_z|b|$. The selected side of the median again has signed differences at least $W_z|b|/2$ after subtracting the low alternative.

In each of these three cases the one-cut antichain estimate applies since a useful address loses a factor of at most $R$, much smaller than the slack in the radius. No incidence count over different cuts is needed here.

## Lifted near with $L_1>N^{-A}W_z|b|$

Here the actual signed sums must be approximated **relative to their variation**, which can be far smaller than $L_1$. This last estimate is the reason for the different raw and lifted windows.

For every nonempty candidate set $Y$ in the basis construction, let $M_Y=\max_Y L_y$ and $S=\operatorname{diam}_Y F$. Then
$$
 M_Y\ge N^{-8A}L_1,\qquad
 W_y|b|\le N^{-40A} W_z|b|\le N^{-31A}M_Y.                            \tag{2}
$$
There is a common feature space on $Y$ approximating $F$ within $\xi S$ for every such receiver and cut. Include constants, and use raw units for the formation of all sender functions.

* When $S\ge N^{-6A}M_Y$, drop $W_y b$ and approximate $W_y g_y$ by $L_1$ times the Taylor polynomial of $\exp$ in $\ln(L_y/L_1)$ with multiplier $\operatorname{sign}(g_y)$. Its error is at most $N^{-100A}L_1$. Together with (2) this is at most $\xi S$.
* When $S<N^{-6A}M_Y$, all $F_y$ have the same strict sign and magnitude at least $M_Y/2$ by (2) and the term attaining $M_Y$. Choose any base $y_0$ in $Y$ and write $C=F_{y_0}$. Also $L_y\ge M_Y/3$ and $|b/g_y|\le3N^{-31A}$. With $b_*=\min_Y|g_y|$, let $a_y=b_*/g_y$ and $t=-b/b_*$. Then $|t|\le3N^{-31A}$ and
  $$
    h_y=\ln(F_y/C)
       =\ln W_y+\ln|g_y|-\ln|C|+\ln(1-ta_y).
  $$
  The [logarithm lemma](log-family.md), with the constants, ordinary keys and $\ln|g_y|$ as initial generators and parameters $10A,10A$, approximates $h$ to $N^{-10A}\|h\|_\infty$. Indeed the distance of its last term to the initial span is at most $\|h\|_\infty$. We have $\|h\|_\infty\le2S/|C|$. The error of $C(1+h_y)$ is at most $S^2/|C|\le 2N^{-6A}S$. Adding the logarithm error gives the desired $\xi S$ bound, including $S=0$.

Take the sum of these feature spaces for the two cases. They are fixed before the cut, private bits and model coins. Apply the maximum-minor argument of [Section 2](sets.md#a-basis-that-witnesses-variation) to get the public groups with diameter at least $S_{\rm final}/(4N^{0.8})$. Here $S_{\rm final}$ is the diameter on the final private alternatives. For the summary on that final set transmit the weighted pivot coefficients for the sum of the private columns. To bound the coefficient rounding error, subtract $F_{y_0}$ before evaluating at the pivots and add back the known weighted mass times $F_{y_0}$. This keeps the per-pivot magnitude at most $S_{\rm final}$. The total error is at most $R\varepsilon S_{\rm final}$ with $\varepsilon=N^{-4A+4}$, since interpolation of one column has error at most $(K+1)\xi S_{\rm final}$ and $K\le N^{0.8}$.

An unresolved test thus has positive $S_{\rm final}$ and absolute signed sum at most $2R\varepsilon S_{\rm final}$. In the independent batch for this coordinate a constant fraction divided by $R$ of the groups supply fair orientations with absolute signed slope at least $S_{\rm final}/(4RN^{0.8})$, except with probability $\exp(-\Omega(m_0/R))$. These are the diameter pairs, and all choices in the batch were independent of the exceptional integer. The one-cut estimate gives the same repair probability as before. This completes the proof. $\square$
