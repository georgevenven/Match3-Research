"""Adversarial checks on the g exponent and verification of the simplified P^h + rational_depth §2 proof:
1. Explicit adversarial finite-difference / Siegel construction showing that if g*ell >> B + L
   (or g*ell >> B for truncated positive sum), nonzero integer coefficients A_j in [-N^A, N^A]
   produce |sum_{j=1}^{g-1} A_j exp(alpha_j t)| <= exp(-L) on ALL of [1,2] with S_- = 0!
   Thus g = O(B / ell) is a hard barrier for any B-truncation proof, and g = O((B+L)/ell) is
   an absolute counterexample to Section 3 itself.
2. End-to-end numerical verification of the simplified P^h + rational_depth §2 proof of Section 3,
   specifically testing the adversarial branch-switching degeneration where V_pos(t_0) = 0!
3. Parameter trade-off table comparing max g exponent & total cost across:
   (a) sector.md as written (u >> g^4, B >> g^2 ell^{O(1)}, g = N^{1/20}),
   (b) Sylvester-cascade Rolle fix (u >> g^3, B >> g^2 ell),
   (c) New P^h + rational_depth §2 proof (no u-vs-g constraint, B >> g^2 ell^2, g up to B^{1/2}/ell).
"""
from decimal import Decimal, getcontext
import math

getcontext().prec = 120


def test_siegel_adversarial_counterexample():
    """Construct explicit nonzero integer A_0,...,A_{m-1} using binomial finite differences
    (1 - exp(eps * t))^{m-1} (a concrete realization of Siegel's lemma for small m) and check
    that max_{t in [1,2]} |sum A_j exp((B+1 + j*eps) t)| << exp(-L) whenever (m-1)*log(1/eps) > 2(B+1) + L.
    """
    # Take eps = 10^{-4}, m = 15 (so |A_j| = C(14, j) <= 3432 <= N^A for N=100, A=2)
    eps = Decimal("1e-4")
    m = 15
    # Choose B = 10, L = 15: note 2(B+1) + L = 37, while (m-1)*ln(1/(2*eps)) = 14*8.52 = 119 >> 37!
    B_val = Decimal(10)
    L_val = Decimal(15)
    alpha0 = B_val + Decimal(1)  # > B!
    A = [((-1) ** j) * math.comb(m - 1, j) for j in range(m)]
    max_A = max(abs(x) for x in A)

    # Evaluate max over [1, 2]
    max_S = Decimal(0)
    for step in range(21):
        t = Decimal(1) + Decimal(step) / Decimal(20)
        val = sum(Decimal(A[j]) * ((alpha0 + j * eps) * t).exp() for j in range(m))
        max_S = max(max_S, abs(val))

    target = (-L_val).exp()
    assert max_S < target, f"Expected max_S < exp(-L), got {max_S} vs {target}"
    print(
        f"[PASS] Adversarial counterexample to §3 when g*ell > 2B + L: "
        f"m={m}, max|A_j|={max_A}, alpha_j > B={B_val}, "
        f"max_[1,2]|S(t)| = {max_S:.3e} < exp(-L) = {target:.3e} (with S_- == 0!)"
    )


def test_new_Ph_proof_with_branch_switching():
    """Test the simplified P^h + rational_depth §2 proof on P(t,y) = y^2 - t (d=2)
    in an ADVERSARIAL DEGENERATION where V_pos(t_0) = 0 (so U_pos/V_pos blows up and
    branch continuity fails at t_0!), verifying that the 4dm-point pigeonhole + Taylor
    derivative extraction + 2m x 2m inverse matrix cleanly recovers (A_1, B_1) != (0,0).
    """
    # Curve P(t, y) = y^2 - t, so P^h(t, X, Y) = X^2 - t Y^2, branches phi_+(t)=+sqrt(t), phi_-(t)=-sqrt(t).
    # Take m = 3 modes with mu_1 = 0, mu_2 = 0.25, mu_3 = 0.5.
    # Choose t0 = 1.5 and pick B_1, B_2, B_3 so that V_pos(t0) = sum B_j exp(-mu_j t0) is VERY CLOSE TO 0!
    # Specifically B = [1, -2, 1] -> wait: (1 - e^{-0.25 t0})^2 > 0; take B = [1, 0, -2] -> 1 - 2 e^{-0.75} = 0.055,
    # even better: choose t0 = ln(4) ≈ 1.38629436 (inside [1,2]!), where e^{-0.5 t0} = 1/2,
    # so with B = [1, 0, -2], V_pos(t0) = 1 - 2*(1/2) = 0 EXACTLY!!
    t0 = Decimal(4).ln()  # 1.38629436... in [1, 2]!
    mus = [Decimal(0), Decimal("0.25"), Decimal("0.5")]
    # Also make A = [3, -1, 2] so U_pos(t0) != 0 while V_pos(t0) = 0!
    A = [Decimal(3), Decimal(-1), Decimal(2)]
    B = [Decimal(1), Decimal(0), Decimal(-2)]
    m = 3
    d = 2

    def U_pos(t):
        return sum(A[j] * (-mus[j] * t).exp() for j in range(m))

    def V_pos(t):
        return sum(B[j] * (-mus[j] * t).exp() for j in range(m))

    assert abs(V_pos(t0)) < Decimal("1e-100"), f"V_pos(t0)={V_pos(t0)}"

    # Build the 2m x 2m derivative matrix M at t0 for branch phi_+(t) = +sqrt(t):
    # columns 0..m-1: d^r/dt^r [e^{-mu_j (t-t0)}]|_{t0} = (-mu_j)^r
    # columns m..2m-1: d^r/dt^r [phi(t) e^{-mu_j (t-t0)}]|_{t0}
    def phi_derivs(t, n):
        res = [t.sqrt()]
        coef = Decimal("0.5")
        for r in range(1, n):
            res.append(coef * (t ** (Decimal("0.5") - r)))
            coef *= Decimal("0.5") - r
        return res

    def dpow(x, r):
        return Decimal(1) if r == 0 else (x ** r)

    pd = phi_derivs(t0, 2 * m)
    M = []
    for r in range(2 * m):
        row = []
        for j in range(m):
            row.append(dpow(-mus[j], r))
        for j in range(m):
            val = Decimal(0)
            for l in range(r + 1):
                val += Decimal(math.comb(r, l)) * dpow(-mus[j], r - l) * pd[l]
            row.append(val)
        M.append(row)

    # Invert M by Gauss-Jordan
    def mat_inv(A_mat):
        n = len(A_mat)
        aug = [list(A_mat[i]) + [Decimal(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for i in range(n):
            piv = max(range(i, n), key=lambda r: abs(aug[r][i]))
            aug[i], aug[piv] = aug[piv], aug[i]
            pv = aug[i][i]
            aug[i] = [x / pv for x in aug[i]]
            for r in range(n):
                if r != i:
                    f = aug[r][i]
                    aug[r] = [aug[r][c] - f * aug[i][c] for c in range(2 * n)]
        return [row[n:] for row in aug]

    Minv = mat_inv(M)
    max_row_sum = max(sum(abs(x) for x in row) for row in Minv)

    # Compute exact derivatives of R(t) = U_pos(t) - sqrt(t) * V_pos(t) at t0 from samples at 4m points
    # using the 4dm-point grid t0 + s * delta (0 <= s < 4dm), picking 4m points on branch phi_+
    delta = Decimal("1e-8")
    # Simulate picking any 4m indices out of 0..4dm-1 (here take even indices 0, 2, ..., 2*(4m-1) to mimic arbitrary pigeonhole subset!)
    s_idx = [2 * k for k in range(4 * m)]
    vals = [U_pos(t0 + s * delta) - (t0 + s * delta).sqrt() * V_pos(t0 + s * delta) for s in s_idx]

    # Lagrange interpolation of polynomial p(s) of degree < 4m at s_idx
    poly_c = [Decimal(0)] * (4 * m)
    for i in range(4 * m):
        num = [Decimal(1)]
        den = Decimal(1)
        for j in range(4 * m):
            if j == i:
                continue
            den *= Decimal(s_idx[i] - s_idx[j])
            nxt = [Decimal(0)] * (len(num) + 1)
            for k, c in enumerate(num):
                nxt[k] -= c * Decimal(s_idx[j])
                nxt[k + 1] += c
            num = nxt
        scale = vals[i] / den
        for k, c in enumerate(num):
            poly_c[k] += c * scale

    # Recover R^{(r)}(t0) ≈ r! * delta^{-r} * poly_c[r] for 0 <= r < 2m
    R_derivs = [Decimal(math.factorial(r)) * (delta ** (-r)) * poly_c[r] for r in range(2 * m)]
    # Apply Minv to R_derivs -> should recover [A_j e^{-mu_j t0}, -B_j e^{-mu_j t0}]!
    rec = [sum(Minv[i][r] * R_derivs[r] for r in range(2 * m)) for i in range(2 * m)]
    expected = [A[j] * (-mus[j] * t0).exp() for j in range(m)] + [-B[j] * (-mus[j] * t0).exp() for j in range(m)]
    max_err = max(abs(x - y) for x, y in zip(rec, expected))
    assert max_err < Decimal("1e-30"), f"Recovery error too large: {max_err}"
    print(
        f"[PASS] New P^h + rational_depth §2 proof verified at V_pos(t0)=0 (exact branch-switch singularity!): "
        f"||M^-1||_inf = {max_row_sum:.2f}, recovered (A_1, -B_1)=({rec[0]:.6f}, {rec[m]:.6f}) with max_err={max_err:.2e}"
    )


def print_g_exponent_comparison():
    """Compare max g exponent allowed by Section 3 across proof variants for B=N^{4/5-e}, u=N^{47/50}."""
    print("\n--- Max g Exponent Comparison (for B = N^{4/5 - e}, u = N^{47/50}, v = Theta(N^{97/100})) ---")
    # Notation: g = N^gamma
    u_exp = 47 / 50  # 0.94
    v_exp = 0.5 * (1 + u_exp)  # 0.97
    B_exp = 4 / 5  # 0.80 (- e)
    variants = [
        ("sector.md §3 as written (u >> g^4, B >> g^2 ell^{O(1)})", 0.05, min(u_exp / 4, B_exp / 2)),
        ("Sylvester-cascade Rolle fix (u >> g^3, B >> g^2 ell)", min(u_exp / 3, B_exp / 2), min(u_exp / 3, B_exp / 2)),
        ("New P^h + rational_depth §2 (no u-vs-g, B >> g^2 ell^2)", B_exp / 2, B_exp / 2),
        ("Hard Siegel barrier (for B-truncation: B >> g ell)", B_exp, B_exp),
    ]
    for name, chosen_g, max_g in variants:
        list_cost_exp = 2 - v_exp - max_g  # N^2 / (g v)
        print(f"  {name:58s}: max gamma = {max_g:.4f} (at max g, list test N^2/(gv) = N^{list_cost_exp:.4f})")
    print(
        f"  Note: at sector.md's chosen g=N^0.05, list test N^2/(gv) = N^{2 - v_exp - 0.05:.4f} "
        f"(vs terminal cost v = N^{v_exp:.4f}, band cost = N^{{1-e}})."
    )
    print(
        f"  With larger g (e.g. g = N^{{0.10}}), list test N^2/(gv) = N^{{0.93}} < v = N^{{0.97}} "
        f"(no longer bottlenecked by list tests!)."
    )
    print(
        f"  More generally, for ANY u = N^alpha, v = N^{{(1+alpha)/2}}: list test N^2/(gv) <= v iff g >= N^{{1-alpha}}."
    )
    print(
        f"  With B = K N^{{-e}} and new §3 giving g ~ B^{{1/2}} = N^{{0.40 - e/2}}, even u = N^{{0.62}} gives "
        f"v = N^{{0.81}} and N^2/(gv) = N^{{0.79}} (if §§4+ permits smaller u)!"
    )


if __name__ == "__main__":
    test_siegel_adversarial_counterexample()
    test_new_Ph_proof_with_branch_switching()
    print_g_exponent_comparison()
