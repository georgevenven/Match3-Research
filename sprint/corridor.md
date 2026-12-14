# An absolute exponent at arbitrary depth for scalar grid attention

We sharpen [sector.md](sector.md) by allowing the region used for analytic continuation to narrow near finitely many exceptional radii. The number of exceptional radii affects the constants. It has no effect on the exponent.

**Theorem.** Under precisely the hypotheses of [sector.md](sector.md), for Boolean Match3 at \(M=N^4\),
\[
        C+N^{9/10}(\log(2N))^{O_a(1)}
                       \sum_\lambda 1\ \ge\ \Omega_a(N).             \tag{1}
\]
In particular, when all layers qualify the total number of scalar reads is at least \(\widetilde\Omega_a(N^{1/10})\), uniformly in depth. The arithmetic may be that of ordinary logarithmic-bit fixed-point operands with exact softmax followed by external rounding. The key span and the score spread may be any fixed powers of \(N\). The number of rational comparisons per receiver can be any polynomial allowed by the rational height condition. This result concerns scalar score products, or a sum of charges for a public list of scalar directions. The general vector case is open.

## 1. Parameters and interfaces

In the proof of [sector.md](sector.md) keep Section 1, including the reduction to total degree \(d_*=O_a(1)\). Write \(\ell=\ln(2N)\) and use
\[
 \begin{array}{lll}
 K=N^{79/100},&B=N^{69/100},& g=\lceil N^{1/5}\rceil,\\
 h=\lceil N^{14/25}\rceil,&u=\lceil N^{4/5}\ell^4\rceil,&L=u\ell^3,\qquad
 v=\lceil4\sqrt{2Nu}\rceil .
 \end{array}                                                       \tag{2}
\]
The block construction and the Wronskian proof in Sections 2–3 there remain unchanged. In fact \(u/g^4\to\infty\) and \(g^2\ell^{O_a(1)}=o(B)\). We continue to use \(b\in[K,3K]\) for the shifted cutoff. Both difference lists vanish on \([b-B,b+B]\), in the sense that all coefficients indexed by these frequencies are zero. The full sums \(U,V\), low parts \(U_0,V_0\), homogeneous polynomial \(P^h\) and functions \(G,G_0\) are as in Section 4 there.

We prove the replacement for (5) of that note,
\[
           \max_{|z|\le r}|G_0(z)|\le\exp(-N^{57/100}),
           \qquad r=N^{-11/50}.                                    \tag{3}
\]
Then the integer derivative proof in Section 5 there applies through order \(N^{113/200}\), since
\[
     h\ell^{O_a(1)}=o(N^{113/200}),\qquad
     N^{113/200}\ell=o(N^{57/100}),\qquad \log(1/r)=O(\ell).
\]
This proves the two moment identities. It suffices to verify the new analytic estimate and the final costs.

## 2. An elementary propagation estimate

In coordinates \((x,y)\) consider a long rectangle with a narrow strip about its central line \(y=0\) available everywhere. Suppose that outside at most \(m_0\) intervals in the \(x\)-axis, of bounded total length, we have the wider open strip \(|y|<\beta'\). Fix \(0<\beta<\beta'\). All these widths, lengths and \(m_0\) are constants. Allow a fixed margin at the two ends, or stay at least a fixed small distance from the ends. Suppose \(D\) is nonnegative superharmonic on this open region and \(D\ge E>0\) on a fixed small disk about \((x_s,0)\). Then on fixed sufficiently small disks centered at \((x,0)\), \(x\ge x_s\),
\[
                    D\ \ge\ c E\exp\bigl(-\pi(x-x_s)/(2\beta)\bigr). \tag{4}
\]
Here \(c>0\) can depend on all the fixed parameters, including the width of the narrow strip, and is independent of the length of the rectangle. A similar constant bound holds for movement a bounded distance to the left along the narrow strip. In this application \(D\) is a constant minus the log modulus of a holomorphic function. A function identically zero is handled directly.

**Proof.** Movement a bounded distance along a path with fixed clearance costs a fixed factor. Indeed for disks of radius \(\rho\), if the next center is within \(\rho/2\) of the current one, a disk of radius \(3\rho\) about any point in the next disk contains the preceding disk. The area supermean inequality retains at least \(1/9\) of the old lower bound. Use a sufficiently small fixed \(\rho\). This handles all short runs and all the narrow intervals, including a bounded transition length at either end of each.

On a wide run \([a,b]\) of length at least six, first propagate to the full transverse segment \(x=a+1,\ |y|\le\beta\) by this bounded-distance argument, using \(\beta'>\beta\). Write \(D\ge E'\) there. For \(\alpha=\pi/(2\beta)\), compare \(D\) on \([a+1,b-1]\times[-\beta,\beta]\) with the harmonic function
\[
 E'\cos(\alpha y)
     \frac{\sinh(\alpha(b-1-x))}{\sinh(\alpha(b-a-2))}.
\]
It is zero on three sides and at most \(E'\) on the initial side. Up to \(x=b-2\) the lower bound on small central disks is at least a fixed constant times \(E'\exp(-\alpha(x-a-1))\), with endpoint collars handled by the bounded-distance argument. Moving across the terminal collar again costs a fixed factor. Truncate the last interval at the desired point if needed. There are a bounded number of runs and the long lengths sum to at most \(x-x_s\), up to a bounded error. This proves (4).

## 3. Choosing the domain and a single branch

Use \(z=\exp(-x+i(\theta_*+y))\). The use of these coordinates preserves the subharmonic and superharmonic inequalities, since the change is conformal up to reflection. We choose \(|\theta_*|\le\pi/2000\) so that all nonzero roots of the leading coefficient and resultant in [sector.md, Section 2](sector.md) have arguments at angular distance at least \(20w\) from \(\theta_*\), for a sufficiently small constant \(w=w(a)>0\). This is possible by the fixed bound \(D_0\) on their number. Take \(w<10^{-5}\). For each such root \(\xi\) write \(x_\xi=-\ln|\xi|\). Distances in angle are circular.

Choose a starting \(x_0\ge20\) at distance at least \(20\) from all \(x_\xi\), with \(x_0=O_a(1)\). For instance only \(40D_0\) total interval length is excluded. Put \(x_1=\tfrac14\ln N\). Work within \(x_0-4\le x\le x_1+4\). For the regularity domain use the union of

* \(|y|\le 8w\) throughout this range, and
* \(|y|\le 0.97\pi\) wherever \(|x-x_\xi|\ge1\) for every nonzero forbidden root.

Use open neighborhoods of this region with slightly relaxed inequalities, preserving a positive radial or angular clearance in these coordinates. The neighborhood may be chosen simply connected, since each transverse section is an interval containing zero, and its angular width is less than \(2\pi\). Throughout, distances in the original plane to all forbidden roots, including a possible zero root, are at least \(c_a N^{-1/4}\). As in [sector.md, Section 4.1](sector.md), all branches \(\phi_j\) of \(P\) have single holomorphic labels on this domain, with
\[
     |\operatorname{lc}_y P(z)|^{-1},\quad |\phi_j(z)|
                           \ \le\ \exp(A),\qquad A=\ell^{O_a(1)}.
\]
Below \(A\) may be increased to dominate any fixed polylogarithmic log bound. No smallness is required of its coefficients.

Use the full-sum interpolation (6) of [sector.md](sector.md) on a fixed disk about \(z_s=\exp(-x_0-1+i\theta_*)\) of radius a sufficiently small fixed fraction of \(|z_s|\). This gives \(|G|\le\exp(-c_a u)\) there. By the area and submean argument of that note, a single full difference
\[
                         F=U-\phi V
\]
satisfies \(\log|F|\le-c'_a u\) on a smaller disk about the same point. We fix that branch on the whole domain.

## 4. A first propagation on the right

Throughout the right half of the domain \(\log|F|\le A\) by the nonnegative frequencies. Apply (4) to \(A-\log|F|\), using the full central strip \(|y|<7w\) and the wider strip \(|y|<0.497\pi\) outside \(|x-x_\xi|\le2\). These strips lie in the open right half-plane. Set \(\beta_F=0.495\pi\), so \(\alpha_F=100/99\). After the initial bounded shifts, on small central disks for \(x_0-2\le x\le x_1+2\) the deficit is at least
\[
                         c_a u\exp(-\alpha_F x).
\]
The bounded-distance argument extends this estimate to \(|y|\le 3w\) everywhere. At any \(x\in[x_0,x_1]\) with all \(|x-x_\xi|\ge 8\), it also extends throughout the rectangle of log radii within \(1/2\) of \(x\) and physical angles \(|\theta|\le\pi/4\), where \(\theta=\theta_*+y\). For the remaining right-hand angles use the harmonic comparison of [sector.md, equation (7)](sector.md) on that rectangle extended to \(\theta=\pm\pi/2\), using the central lower bound at \(\pm\pi/4\). Thus for such \(x\) and all \(|\theta|\le\pi/2\), and also for every \(x\) with \(|y|\le3w\), we have
\[
          \log|F(z)|\le A-c_a u\exp(-\alpha_F x)\cos\theta.         \tag{5}
\]
In the narrow strip this follows simply from \(\cos\theta\le1\). The inequality is effective even near the inner radius. Indeed
\[
    \min_{x_0\le x\le x_1}
       \frac{u\exp(-\alpha_F x)}{K\exp(-x)}
        \ \ge\ N^{1/100-1/396}\longrightarrow\infty .              \tag{6}
\]

## 5. A second propagation across the imaginary axis

Consider \(J(z)=\exp(bz)(U_0(z)-\phi(z)V_0(z))\). Its log modulus on the left is bounded by \(A-B|\Re z|\), by the gap in the low frequencies. On every right-hand point in (5), equation (6) and \(b\le3K\) imply the same bound after enlarging \(A\), since the high-frequency tail begins at \(b+B\).

Take the open region \(x_0<x<x_1\) consisting of the narrow strip \(|y|<2w\) and, at log radii with every \(|x-x_\xi|> 9\), the wider strip \(|y|<0.96\pi\). Every point of the boundary with \(x<x_1\) now satisfies \(\log|J|\le A\). In detail, the two wide outer edges are in the left half-plane. The narrow edges are in (5). Each transverse edge of a wide strip, including the initial one at \(x=x_0\), lies at a regular log radius with all distances at least eight, and so the right-hand parts are in (5) too. At the inner end \(x=x_1\) use the trivial estimate \(A+3K\exp(-x_1)\). By the maximum principle,
\[
                       D_J=A+3K\exp(-x_1)-\log|J|\ \ge\ 0
\]
throughout. The small disk at \(x_s=x_0+1\) has \(D_J\ge c_a B\) by (5), the gap bound and the positive real part bounded below there. Apply (4) with \(\beta_J=0.95\pi\), \(\alpha_J=10/19\). At \(x=(11/50)\ln N\) a small disk about the central line has
\[
             D_J\ \ge\ c'_a B N^{-(11/50)(10/19)}
                      =c'_a N^{69/100-11/95}.
\]
The exponent is approximately \(0.57421\), strictly larger than \(57/100\). This dominates the inner cost \(3KN^{-1/4}\) and \(Kr=N^{57/100}\) for \(r=N^{-11/50}\). On a disk of radius \(c_a r\) about \(r\exp(i\theta_*)\), \(G_0\) therefore has log modulus at most \(-c''_a N^{69/100-11/95}\), since the other factors cost only \(O_a(A+Kr)\). On the disk about the same point of radius \(4r\) it has log modulus at most \(O_a(A+Kr)\), using its entire polynomial expression. Three circles with intermediate radius \(2r\) give (3). The inner-bound coefficient in the three-circles inequality is a fixed positive constant depending only on the fixed disk fraction. No branch is needed in this last step.

## 6. Cost

With the parameters (2), the two homogeneous moment tests of [sector.md, Section 5](sector.md) apply, as checked after (3). Use its list and protocol argument, including the earlier single-cut theorem for horizontal components. The band cost \(NB/K=N^{9/10}\), the kernel charge \(N^2/h^2\le N^{22/25}\), the list charge \(N^2/(gv)\le N^{9/10}\), and the terminal charge \(g+L+v\le N^{9/10}\ell^{O(1)}\) prove (1). All logarithmic exponents and constants are independent of depth.

This argument uses the receiver's comparisons with a normalized real sum. It does not make the external floor interchangeable with the three floors in the internally quantized primitive.

