# Signed decisions after arbitrary learned first-layer reads

This note gives a power lower bound for a **single additive threshold** with a query-specific address. It uses a variable number of copies of each input label. The margin can be polynomially small even after allowing all terms to cancel. The proof is insensitive to first-layer score rank, score magnitude, value magnitude, and the positions of the first-layer cuts.

There is an important restriction on what the query can see. For each candidate address, its second-layer decision can depend arbitrarily on that address and on worker records through a sum. Any first-layer records shared with all its terms must come from a **fixed list of read rules** across the candidate addresses. The list is charged. In particular an unrestricted target-specific first-layer lookup cannot be silently included. Section 8 gives a direct counterexample to that extension of the hard family.

## 1. The model and bound

Use position-free Boolean Match3 at \(M=N^4\) with repetitions, under either index convention. The model is deterministic and exact. For the specific family in Section 2 there are \(O(n)\) possible data and filler symbols. Each such symbol \(z\) has a record given by up to \(b\) scalar reads and an arbitrary local map. The read coefficients are fixed for this symbol across the possible target addresses. Each read is an exact normalized positive weighted mean over the input, with arbitrary real weights and values determined by the receiver and sender symbols, then a monotone quantizer with at most \(N^a\) outcomes. Here \(a\ge1\) is any fixed constant. A read may use any fixed affine rule for its numerator and denominator as in Section 3, provided the denominator is strictly positive on the actual input family. In particular, the queried target token may contribute arbitrary address-dependent offsets to every worker's reads. A record can include its symbol and multiplicity.

For the target address \(t\), allow the decision
\[
              G_t=\sum_{z\in\mathcal Z} f_{t,z}(Z_z,Z_*),
              \qquad |\mathcal Z|=O(n),                             \tag{1}
\]
where \(Z_*\) uses at most \(b\) additional scalar reads, from the same rules across all addresses. These extra rules can be different from every worker's. The summands can be arbitrary real functions of their arguments with \(|f_{t,z}|\le N^a\). Require \(G_t\ge1\) on YES and \(G_t\le-1\) on NO. A constant term is allowed. A positive scaling depending on \((t,Z_*)\) may be absorbed into the functions in (1) if the **resulting** magnitude and gap bounds hold. The constant term \(c_t\) has \(|c_t|\le|\mathcal Z|N^a-1\), since both answers occur at every address. The cost of the local maps, the bit complexity of the read coefficients, and the form of the functions in (1) are unrestricted. It suffices that the stated bounds hold on the actual inputs. A function on other records can be clipped or extended by zero.

**Theorem.** Set
\[
 K=\lceil6(a+2)\rceil,\qquad
 \beta=\min\{1/100,\ 0.45/K\}.
\]
For sufficiently large \(N\), no such model works for all inputs with \(b\le N^\beta\). In particular the exponent is \(1/100\) for \(1\le a\le5\).

For an application take exact first-layer means followed by arbitrary polynomial-size grids and row maps. The second layer may compare one dense normalized read against a cut, with the query and cut determined by the address and the common record \(Z_*\). Clear its positive denominator. A data term is the sender multiplicity times its weight times its value minus the cut times the same mass. Include the self term of the target itself only if it too has the form in (1). This includes masking it, prescribing it from \(t,Z_*\), or sending no target-dependent first-layer data from it. One must still check the magnitude bound in **cleared** units. For example, let \(D_t\) denote the denominator, \(\delta_t>0\) a lower bound on the absolute gap between mean and cut, \(m_z\) the multiplicity and \(w_{t,z}\) the positive weight. A sufficient condition on each nonempty fiber of \((t,Z_*)\) is
\[
 \frac{\sup_{\text{inputs in fiber},\,z}m_z w_{t,z}|v_{t,z}-\theta|}
 {\inf_{\text{inputs in fiber}}\delta_t D_t}\le N^a .
\]
Divide by the positive infimum on that fiber. A margin for the normalized mean by itself does not imply this hypothesis. The [audit](../AB/SmoothingAudit/REPORT.md) gives a constant-margin softmax decision list whose additive weights need exponential range in the list length. Integer summands of polynomial magnitude permit exact ties by doubling the sum and adding or subtracting one. Polynomial bounds in a different normalization give a possibly larger fixed \(a\).

## 2. A family with independent counts

Let \(T=\lfloor N^{0.03}\rfloor,\ n=\lfloor N/(4T)\rfloor,\ h=n^2\). Draw two independent lists of fair signs \(x_i,y_j\) for \(0\le i,j<n\). Independently give every index a count uniform on \(\{1,\ldots,T\}\). With \(X_i=(1+x_i)/2,\ Y_j=(1+y_j)/2\), put into the input these counts of
\[
       A_i=2h+i+hX_i,\qquad B_j=8h+nj-hY_j.
\]
Add one target \(t_{uv}=-10h-u-nv\bmod M\), and fill the remaining rows with \(30h\). There is ample room. These are the addresses of the [late-query family](../late-queries.md), with the counts, filler and timing changed. Any fixed data worker may already be affected by the target via its first-layer offsets.

At this target, a zero sum needs one label of each type. Two \(A\)'s are too small, two \(B\)'s too large, and neither the filler nor extra uses of the target can work. All signed sums under discussion have magnitude less than \(M\) for sufficiently large \(N\). The remaining equation is
\[
              i+nj-u-nv+h(X_i-Y_j)=0 .
\]
It forces \(i=u,\ j=v,\ X_i=Y_j\). Therefore
\[
                     \operatorname{sign}G_{uv}=x_u y_v              \tag{2}
\]
on **every** realization of the counts and signs. There are at most \(4n+1\) possible data and filler workers in the union over the family. If a label is absent its term can be set to zero by including its multiplicity. The identity also works for any constant number of separately charged terms per worker.

## 3. Two directions suffice to compress all cuts of one real read

On this probability space, list the \(2n\) independent indices from both sides as \(j\). Denote their signs by \(\sigma_j\) and counts by \(L_j\). A cut \(\theta\) of a fixed read amounts to testing the sign, including equality, of
\[
        c(t,\theta)+\sum_j L_j(u_{j,\sigma_j}-\theta v_{j,\sigma_j}). \tag{3}
\]
The coefficients are arbitrary reals. Subtracting each label's count times the filler contribution puts any exact mean comparison into this form. An external monotone quantizer need only be specified on attainable real values. It has at most \(N^a\) relevant cuts per address, with arbitrary endpoint conventions. Use both comparisons at a cut if necessary.

Fix \(B>0\). We show that a list of \(O_{a,B}(\log N)\) **integer linear sums**, with coefficients in \(\{-1,0,1\}\), is enough for this read on *all* \(n^2\) addresses outside a set of probability at most \(N^{-B}\). The same sums work at every address. Local decoding is unrestricted.

For a cut let \(w=(u_{j,\pm}-\theta v_{j,\pm})\), a vector of \(4n\) entries. Choose a minimal radius \(\rho_w\ge0\) for which some closed interval of radius \(\rho_w\) has probability at least \(N^{-D}\) under the sum in (3) without its offset. The law is finite, and \(D\) is a sufficiently large constant depending only on \(a,B\). At positive radius every interval of radius strictly smaller than \(\rho_w\) has probability less than \(N^{-D}\).

Choose a maximal list of entries of \(w\), with different underlying indices, all of whose subset sums are pairwise more than \(2\rho_w\) apart. Its length is \(O_D(\log N)\). Here is a proof allowing the two possible coefficients at the same index. Pair the allowed counts as \((1,2),(3,4),\dots\), leaving a singleton if needed. At each chosen index expose its sign and which pair or singleton is used. With probability at least \(1/3\) for \(T\ge2\) the chosen sign is used and a fair binary increment in that coefficient remains. These events are independent. If there are \(l\) remaining increments then any interval of radius \(\rho_w\) has conditional probability at most \(2^{-l}\), even after exposing every other variable. Averaging gives at most \((5/6)^{\text{length}}\). For indices outside the list, maximality expresses each coefficient to error at most \(2\rho_w\) as a signed sum of the chosen entries, with multipliers in \(\{-1,0,1\}\). For the selected indices append both signs' exact coefficients to the dictionary. This gives \(O_D(\log N)\) dictionary entries. Their signed integer sums recover all the variable part in that direction to error at most \(4nT\rho_w\), exactly at radius zero.

All the vectors \(w\) for this read lie in a space of dimension at most two. Divide those of positive radius by their radii. More explicitly, first take a basis among the zero-radius vectors. Pass to the quotient by that span and take a maximum-volume basis from the remaining scaled vectors. With the first basis lifted exactly, each unscaled vector \(w\) is a linear combination of the selected directions, with
\[
                   \sum_{w'} |c_{w'}|\rho_{w'}\le2\rho_w .
\]
Indeed a coefficient in the scaled quotient basis has absolute value at most one by determinant exchange. There are at most two selected directions in total, and the zero-dimensional cases require no special convention beyond the empty basis. This also works when offsets and cut lists vary across the addresses.

Reconstructing and comparing gives the exact result unless a positive-radius variable sum lies in an interval of radius \(8nT\rho_w\) around the relevant threshold. Cover this by \(O(1+nT)\) intervals of radius \(\rho_w/2\). Their total probability is \(O((1+nT)N^{-D})\). A union bound over the addresses and cuts proves the claim.

Combining the worker and common reads and the multiplicity, the information used by one summand in (1) can be replaced by one vector of sums
\[
     S=\sum_{i=1}^n L_i u_{i,x_i}+\sum_{j=1}^n L'_j v_{j,y_j}
        \ \in\mathbb Z^{d},\qquad
     u_{i,\pm},v_{j,\pm}\in\{-1,0,1\}^d,\quad d=O_{a,B}(1+b\log N). \tag{4}
\]
Here indices in (4) can equivalently start at zero. The coefficient table is fixed **before** choosing \(u,v\) in the target address. Clipping the decoder to \([-N^a,N^a]\) ensures a correlation error of at most \(2N^{a-B}\) per summand per entry. We use \(B=10(a+2)\) and absorb a union over the reads by increasing \(D\).

## 4. A common small space of signed measures

Consider just the \(x\)-part of (4). Use convolution of signed measures on \(\mathbb Z^d\), denoting convolution by multiplication, the unit mass at zero by \(1\), and the unit mass at \(w\) by \(t_w\). Write \(\|\cdot\|_1\) for total absolute mass. Put
\[
 \mu_i=\mathbb E[t_{L_i u_{i,x_i}}],\qquad
 \nu_i=\mathbb E[x_i\,t_{L_i u_{i,x_i}}],\qquad
 \mu=\prod_i\mu_i,\qquad \xi_i=\nu_i\prod_{j\ne i}\mu_j .
\]
Thus integrating a function of the Alice sum against \(\xi_i\) computes its correlation with \(x_i\).

**Lemma.** For each worker, all \(n\) signed measures \(\xi_i\) have approximations in the same real linear space of dimension
\[
          O(R s\log N)+\binom{s+K-1}{K-1},\qquad
          R=\lfloor N^{0.45}\rfloor,\qquad
          s=O((d+1)\log(2N)),                                      \tag{5}
\]
each with absolute mass error at most
\[
                         O_K\big((sT/\sqrt R)^K\big).              \tag{6}
\]
Here \(K\) is fixed, \(T\ge 4s\), and \(R\) is sufficiently large depending on \(K\). We also use \(s e^{-cR}=O_K(R^{-K/2})\) for the fixed positive constant \(c\) below. These size requirements hold under \(b\le N^\beta\). The Bob version has its own space with the same bounds. In particular the dimensions are \(N^{0.46+o(1)}\) at most. No target appears in this lemma.

### 4.1. Directions with many disjoint representations

Call a collection dissociated if all subset sums are distinct. Every dissociated collection of signed columns \(u_{i,\pm}\) has size at most \(s=\lceil (d+1)\log_2(4n+1)\rceil\), by bounding the number of integer subset sums. A maximal such collection represents every available vector as a combination with coefficients \(0,\pm1\). Here the possible columns are indexed with multiplicity, and at this step one may use both signs of one index.

Partition indices randomly and independently into \(R\) groups, then choose fair signs. For a group let its dictionary be a maximal dissociated collection of its realized columns. For a fixed candidate dictionary of at most \(s\) columns, suppose \(m\) potential signed columns across the entire list are not in its signed span. The probability the group sees none of them is at most \(\exp(-m/(2R))\), by independence over indices, counting two failures at one index as probability \(1/R\). There are at most \((2n+1)^s\) candidate dictionaries. By a union bound, the expected number outside the group's realized signed span is \(O(Rs\log(2N))\). For example use the tail past \(10Rs\log(2N)\) and the trivial cap \(2n\).

Fix a partition whose sum of these expectations over groups, now averaging signs alone, is \(O(R^2s\log(2N))\). Call an index exceptional if some one of its two columns has expected number of missing groups greater than \(R/8\). There are \(O(Rs\log(2N))\) such indices. For any other column the missing indicators are independent across groups. By the elementary exponential moment bound,
\[
       \Pr[\text{at least }R/2\text{ missing}]
       \le 2^{-R/2}\exp(R/8).
\]
Take a maximal dissociated collection \(a_1,\dots,a_p\), \(p\le s\), among all the nonexceptional signed columns. These deterministic vectors express both choices of every nonexceptional index. With failure probability \(O(s e^{-cR})\) each of them is available as a signed sum of at most \(s\) realized columns in at least \(R/2\) disjoint groups. This remains true with \(R/2-1\) groups if the group containing a specified index \(i\) is discarded. To analyze \(\prod_{j\ne i}\mu_j\), we may sample \(x_i\) independently and ignore its group altogether.

### 4.2. First and higher differences

Put \(D_j=t_{a_j}-1\). For either \(\xi=\mu\) or \(\xi=\prod_{h\ne i}\mu_h\), and for any fixed sequence of \(l\le K\) dictionary directions, with repetitions allowed,
\[
              \|D_{j_1}\cdots D_{j_l}\xi\|_1
                         \le C_K R^{-l/2}.                        \tag{7}
\]
To see this, condition on all the signs. On the preceding successful event allocate at least \(\lfloor R/(4K)\rfloor\) groups to each occurrence of its direction, greedily with no group used twice. For a group representing \(a_j\), the distribution of its count sum overlaps its translate by \(a_j\) in mass at least \((1-1/T)^s\ge3/4\): translate the independent uniform count box by the signed representation. Taking an image cannot decrease that overlap. A zero direction already gives zero difference.

Here is a short proof of the smoothing estimate from overlap. If a probability law \(\pi\) overlaps its translate by \(a\) in mass \(c'\), use the submeasure \(\lambda(z)=\min(\pi(z),\pi(z+a))\). Then \((\lambda+t_a\lambda)/2\le\pi\) pointwise and has mass \(c'\). Thus with probability \(c'\) one can sample from \(\pi\) by adding an independent fair \(0,a\) increment to a base draw. Across \(g\) independent groups of overlap at least \(3/4\), the probability fewer than \(g/4\) such increments appear is exponentially small, by the same exponential moment estimate applied to failures. Conditional on \(m\ge g/4\) increments, translating their sum by \(a\) changes the law in absolute mass by at most \(2\binom m{\lfloor m/2\rfloor}2^{-m}=O(1/\sqrt g)\), by unimodality. Apply this separately to the disjoint allocations, then use submultiplicativity of absolute mass under convolution. The bad sign event costs at most \(2^l O(s e^{-cR})\). This proves (7).

### 4.3. Expanding a marked term without dividing by a measure

Keep \(\xi_i\) itself as one basis vector for every exceptional index. For any other \(i\), use
\[
          \widetilde\xi_i=\nu_i \sum_{j=0}^{K-1}(1-\mu_i)^j\,\mu .
\]
Subtracting leaves \(\nu_i(1-\mu_i)^K\prod_{h\ne i}\mu_h\). Each \(1-\mu_i\) is an average of differences of translations by sums of at most \(sT\) signed dictionary vectors. Telescoping such a difference gives at most \(sT\) translates of \(\pm D_j\), since \(t_{-a}-1=-t_{-a}(t_a-1)\). Apply (7) with \(l=K\). The discarded term has norm \(O_K((sT/\sqrt R)^K)\).

The remaining convolution multiplier is a linear combination of translations by words of length at most \(KsT\) in the signed dictionary, with total absolute coefficients at most \(2^K\). Expand each word applied to \(\mu\) to degree less than \(K\) in the \(D_j\). For clarity, if a word has \(m\) letters, write \(T_i\) for each letter and \(d_i=T_i-1\). The exact telescoping expansion has low terms \(\prod_{i\in S} d_i\) for \(|S|<K\), and remainders \((\prod_{i\in S}d_i)\prod_{j>\max S} T_j\) for \(|S|=K\). These remainders are translates of products of \(K\) signed differences. One must still remove the negative-letter translates from the **low** terms. For a low term with \(l\) differences there are at most \(l\) negative translations, each expanded by
\[
        t_{-a}=\sum_{b=0}^{K-1}(-D_a)^b+(-D_a)^K t_{-a},
                    \qquad D_a=t_a-1 .
\]
In this identity one may instead stop as soon as total degree \(K\) is reached. With \(l<K\) there are only \(O_K(1)\) resulting pieces per low term. The errors are translates of \(K\) differences, with any extra factors bounded by constants depending on \(K\). Thus there are \(O_K((1+m)^K)\) remainders controlled by (7). Equivalently for \(m=0\) take the expansion to be exact. This proves (6). Every retained measure is in the span of
\[
                    D_1^{e_1}\cdots D_p^{e_p}\mu,\qquad
                    \sum e_j<K .
\]
Counting them proves (5). This construction uses the same full law \(\mu\) for all nonexceptional indices. \(\square\)

## 5. One subspace for all queries

For each worker let \(U_z\subseteq\mathbb R^n\) be the space spanned by the vectors, indexed by \(i\), of coefficients in these approximations for the Alice measures. Define \(V_z\) on the Bob side in the same way. A decoder \(f\) of the two sums, even given them separately, has a correlation matrix
\[
                H_{ij}=\mathbb E[x_i y_j f]
                     =\int f\,d(\xi_i\otimes \xi'_j).
\]
Replacing the measures by their approximations puts the matrix in \(U_z\otimes V_z\). With error (6) equal to \(\epsilon_0\le1\), every entry changes by at most \(3\epsilon_0 N^a\), by the triangle inequality and \(\|\xi_i\|_1,\|\xi'_j\|_1\le1\). The decoder may be extended by zero to any auxiliary points used by a signed measure.

Combining Section 3 and this estimate gives one subspace
\[
             \mathcal S=\sum_z U_z\otimes V_z,\qquad
             \dim\mathcal S\le O(n) N^{0.92+o(1)}=o(n^2/\log^2 N).
\]
For each address \((u,v)\), write
\[
          H^{uv}_{ij}=\mathbb E[x_i y_j G_{uv}].
\]
It is within Frobenius distance \(O(n^2 N^a(N^{-B}+\epsilon_0))=o(1)\) of \(\mathcal S\). Indeed \(s=N^{\beta+o(1)}\) is an upper bound, \(sT/\sqrt R\le N^{-0.185+o(1)}\), and \(0.185K>a+2\). We used \(n=N^{0.97+o(1)}\). It matters that **the entire subspace**, including the exceptional index sets and the dictionaries, is chosen independently of the queried address.

## 6. A sign constraint controls the total even with cancellation

By (2), \(H^{uv}_{uv}=\mathbb E|G_{uv}|=:m_{uv}\ge1\). Moreover
\[
                         \|H^{uv}\|_F\le C_a\log(2N)\,m_{uv}.       \tag{8}
\]
Here the size bound concerns the sum, and cancellation among the summands need not be controlled relative to \(m_{uv}\). To verify (8), for a matrix \(A\) of Frobenius norm one, the \(2l\)-norm of \(x^\top A y\) is at most \(2l\). Indeed expanding the even moment of a Rademacher linear form and pairing the indices gives \(\|\sum a_i x_i\|_{2l}\le\sqrt{2l}\|a\|_2\). Condition on \(y\), apply this, use the triangle inequality in \(L_l\) for the sum of squares of row forms, and apply it again to each row. Thus \(\Pr(|x^\top A y|>2el)\le e^{-2l}\). The form is at most \(n\) everywhere. With \(l=\lceil(a+4)\ln(2N)\rceil\) and \(|G|\le O(n)N^a\), the exceptional tail contributes \(o(1)\) to \(\mathbb E[G x^\top A y]\). The other part contributes at most \(2el\,m_{uv}\). Take the supremum over \(A\).

Pick an approximant \(H_*\in\mathcal S\) for each address. By the last two sections \((H_*)_{uv}\ge m_{uv}/2\) and \(\|H_*\|_F\le (C_a+1)\log(2N)m_{uv}\). Let \(e_{uv}\) be the matrix with one 1 at address \((u,v)\). Consequently
\[
    \|\operatorname{proj}_{\mathcal S} e_{uv}\|_F
                 \ge 1/(2(C_a+1)\log(2N)).
\]
Summing the squares over all \(n^2\) addresses gives \(\dim\mathcal S=\Omega_a(n^2/\log^2 N)\), contradicting Section 5. This proves the theorem.

## 7. What the proof uses

* Only actual scores and normalized means enter Section 3. Rounding each exponential, probability or product inside a first-layer sum can introduce a new denominator-dependent coefficient table. That primitive is outside the argument.
* One may use arbitrary first-layer logit dimension, unlimited score spread and arbitrarily close ties. A bound on the **number** of first-layer outcomes suffices. The polynomial ratio of summand size to decision gap is needed only at the final decision.
* For (1) one may include the data-dependent record of a shared filler, or a read rule whose variable part is fixed while its known offsets depend on the address. In a true layer two with one address-dependent threshold on a normalized mean, clearing the positive denominator yields (1) under both the receiver and self-term information restriction and the magnitude-to-gap requirement in Section 1. Arbitrary Boolean functions of multiple rounded means are not covered.
* A randomized variant follows if the probability of any wrong answer at the designated target on each input is at most \(N^{-a-5}\). First fix one tape with average error at most \(N^{-a-5}\) over the uniform addresses, counts and signs. At least half the addresses then have conditional error at most \(2N^{-a-5}\). In (8) and the preceding diagonal identity the lost contribution is at most \(O(n N^a)2N^{-a-5}=o(1)\). On each of these addresses there is at least one correctly classified input of each label, so the constant term has the same bound as in Section 1. Half the basis vectors still suffice for the contradiction. Magnitude and gap requirements are for every tape. Constant error alone is insufficient for this argument.

## 8. Why a fresh target record matters

On this family a first layer specifically tailored to the new target can solve its requested bit. For the candidate \(t_{uv}\), read whether \(A_u^+\) and \(B_v^+\) are present. The addresses are determined by the target. An exact membership read uses values \(1[y\text{ in the plus class}]\) and both alternatives at the selected index have the same routing score. For example, for the \(A\) query put key \(k(A_i^\pm)=i\), use a sentinel outside \([0,n)\) for other labels, and query \(u\). Scores \(-C(k-u)^2\) use three products. With \(C\ge 4\ln N\), the total mass outside the requested index is at most \(N e^{-C}\) and at least one wanted occurrence has mass one. The output is unambiguously on the correct side of \(1/2\). Use a second head for \(B\). A lookup embedding can give the target its two query indices, and local decoding tests equality. This counterexample concerns the designated output on this family. It does not give an unrestricted Match3 solver.


## 9. Quantitative variants

The quantizer and output exponents can be separated. Let the number of first-layer cut outcomes be polynomial of any fixed degree, and let the bound on a summand in units of the decision gap be \(N^a\) with \(a\ge0\). The former exponent changes the constant in the sketch size only. In particular, **\(b>N^{0.01}\) holds for \(a\le 9\)** by the following simpler retuning. Here and in the variants, the family used to test the information condition is the one with the newly specified \(n,T\).

Take \(T=\lfloor N^\tau\rfloor\), \(R=\lfloor N^\rho\rfloor\), \(n=\lfloor N/(4T)\rfloor\). Set \(A_0=1-\tau\), \(\gamma=\rho/2-\beta-\tau\). The two requirements in Sections 4 and 5 become
\[
 \tau>\beta,\qquad
 \max\{\rho+\beta,(K-1)\beta\}< A_0/2,\qquad
 K\gamma>a+2 A_0 .
\]
Indeed these bound \(s\), the exceptional dimension, the dictionary power count, and \(n^2N^a(sT/\sqrt R)^K\), respectively. At \(\beta=.01\), \(\tau=.0105\), \(\rho=.484\), \(K=50\), one has \(A_0/2=.49475\), \(\max\{.494,.49\}=.494\), \(K\gamma=11.075>9+1.979\). For \(a\le1\) take \(\beta=.028,\tau=.0285,\rho=.457,K=18\). The maximum is \(.485<.48575\), and \(K\gamma=3.096>1+1.943\). These are sufficient choices. The [audit](../AB/SmoothingAudit/REPORT.md) details stronger choices using a different count law and a sharper error estimate.

The [whole-layer sketch reduction](sketch.md) also permits several unrelated classes of target-dependent read rules under the coefficient-span condition there. The [finite checks](smoothing.py) exercise the tags, ties, signed expansions and projection inequalities.
