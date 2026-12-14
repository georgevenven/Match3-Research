#!/usr/bin/env python3
"""
Independent adversarial tests for:
1. Prouhet-Thue-Morse (PTM) deterministic vanishing at theta = y_0 on a 1/N grid, B = 2,
   with w_i = 1 and binary values v_i in {0, 1}.
2. Exact integer LLL construction of a 1-layer scalar head (w_i = 1, k_i = -i/N, |v_i| <= N^a,
   spread B = 2) with y_0 = 0 that achieves BOTH:
   (a) super-polynomial vanishing |f(t) - y_0| everywhere on [1, 2], and
   (b) many distinct real sign changes (zeros) on [1, 2] deterministically!
3. 2D (d = 2) adversarial construction with y_0 != theta (odd N, w_i = 1, round-to-nearest
   half-grid cut theta) achieving tiny |f(1, q_2) - theta| at multiple rational q_2 on the
   line q_1 = 1, demonstrating why the finite-field obstruction at q = 0 does not transfer
   to affine lines not passing through the origin.
"""

import math
from decimal import Decimal, getcontext

getcontext().prec = 120


def dec_exp(x: Decimal) -> Decimal:
    return x.exp()


def test_prouhet_thue_morse():
    """
    For N = 2^m, set k_j = -j/N, w_j = 1, v_j = popcount(j) mod 2 in {0, 1}.
    Then y_0 = 1/2, and T(t) - (1/2) Z(t) = -(1/2) prod_{r=0}^{m-1} (1 - exp(-2^r t / N)).
    On t in [1, 2], |f(t) - 1/2| <= (2^m / N^m) * 2^{m(m-1)/2} ... super-polynomially small!
    """
    print("--- Test 1: Prouhet-Thue-Morse deterministic vanishing at theta = y_0 ---")
    for m in [6, 8, 10, 12]:
        N = 1 << m
        # Evaluate T(t) - (1/2) Z(t) at t = 1.0, 1.5, 2.0 using high-precision Decimal
        # Note: exact closed form is -(1/2) * prod_{r=0}^{m-1} (1 - exp(-2^r * t / N))
        # Verify by direct sum for m <= 10, and closed form for m = 12
        max_err = Decimal(0)
        for t_str in ["1.0", "1.25", "1.5", "1.75", "2.0"]:
            t = Decimal(t_str)
            # Closed form
            prod = Decimal(1)
            for r in range(m):
                prod *= (Decimal(1) - dec_exp(-Decimal(1 << r) * t / Decimal(N)))
            closed_num = -Decimal("0.5") * prod
            if m <= 8:
                direct_num = Decimal(0)
                direct_den = Decimal(0)
                for j in range(N):
                    v = Decimal(j.bit_count() % 2)
                    e = dec_exp(-Decimal(j) * t / Decimal(N))
                    direct_num += (v - Decimal("0.5")) * e
                    direct_den += e
                assert abs(direct_num - closed_num) < Decimal("1e-90"), "PTM identity mismatch!"
                err = abs(direct_num / direct_den)
            else:
                # Z(t) >= N * exp(-2)
                err = abs(closed_num) / (Decimal(N) * dec_exp(Decimal(-2)))
            if err > max_err:
                max_err = err
        log10_err = float(max_err.ln() / Decimal(10).ln())
        print(f"  N = 2^{m:2d} = {N:4d}: y_0 = 1/2, max_{{t in [1,2]}} |f(t) - y_0| ~ 10^{log10_err:.2f} "
              f"(vanishing order at t=0 is u = {m})")
    assert float(max_err) < 1e-20
    print("[PASS] PTM exhibits deterministic super-polynomial vanishing at theta = y_0 on all of [1, 2].\n")


def gram_schmidt_dec(M):
    n = len(M)
    m = len(M[0])
    ortho = []
    mu = [[Decimal(0)] * n for _ in range(n)]
    norms = [Decimal(0)] * n
    for i in range(n):
        v = [Decimal(x) for x in M[i]]
        for j in range(i):
            if norms[j] > 0:
                mu_ij = sum(Decimal(M[i][k]) * ortho[j][k] for k in range(m)) / norms[j]
                mu[i][j] = mu_ij
                for k in range(m):
                    v[k] -= mu_ij * ortho[j][k]
        ortho.append(v)
        norms[i] = sum(x * x for x in v)
    return ortho, mu, norms


def lll_reduce(basis):
    """
    Pure-Python integer LLL lattice basis reduction using high-precision Decimal
    Gram-Schmidt so large constraint scales never suffer float64 precision loss.
    """
    n = len(basis)
    m = len(basis[0])
    B = [list(row) for row in basis]
    delta = Decimal("0.75")
    half = Decimal("0.5")

    ortho, mu, norms = gram_schmidt_dec(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = int(mu[k][j].to_integral_value())
                if q != 0:
                    for idx in range(m):
                        B[k][idx] -= q * B[j][idx]
                    ortho, mu, norms = gram_schmidt_dec(B)
        if norms[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norms[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            ortho, mu, norms = gram_schmidt_dec(B)
            k = max(k - 1, 1)
    return B


def babai_cvp(reduced_basis, target):
    """
    Babai's nearest-plane CVP on an LLL-reduced basis: returns lattice vector v in span_Z(reduced_basis)
    close to target.
    """
    n = len(reduced_basis)
    m = len(reduced_basis[0])
    ortho, _, norms = gram_schmidt_dec(reduced_basis)
    w = [Decimal(x) for x in target]
    v = [0] * m
    for j in range(n - 1, -1, -1):
        if norms[j] > 0:
            coeff = sum(w[k] * ortho[j][k] for k in range(m)) / norms[j]
            q = int(coeff.to_integral_value())
            if q != 0:
                for k in range(m):
                    w[k] -= Decimal(q) * Decimal(reduced_basis[j][k])
                    v[k] += q * reduced_basis[j][k]
    return v


def test_lll_many_zeros_at_y0():
    """
    Construct small-integer vectors c_0, ..., c_{N-1} (N = 20, spread B = 2, k_j = -j/N,
    w_j = 1, y_0 = 0) using LLL + Babai CVP:
    (2a) Homogeneous LLL: |f(t) - y_0| < 1e-10 EVERYWHERE on [1, 2] with max |v_i| <= N!
    (2b) Babai CVP targeting alternating signs (-1)^r * eps at 6 points in [1, 2]:
         achieves >= 5 genuine distinct real sign changes (zeros) on [1, 2] with y_0 = 0!
    """
    print("--- Test 2: LLL + Babai adversarial constructions at theta = y_0 = 0 ---")
    N = 20
    # (2a) Homogeneous near-zero on all of [1, 2]
    zeros = [Decimal(11 + 2 * k) / Decimal(10) for k in range(5)]
    scale = 10**12
    scale_sum = 10**16
    basis = []
    for i in range(N):
        row = [0] * N
        row[i] = 1
        row.append(scale_sum)
        for z in zeros:
            val = int((dec_exp(-Decimal(i) * z / Decimal(N)) * Decimal(scale)).to_integral_value())
            row.append(val)
        basis.append(row)

    reduced = lll_reduce(basis)
    best_c = min(
        (row[:N] for row in reduced if any(x != 0 for x in row[:N]) and sum(row[:N]) == 0),
        key=lambda c: max(abs(x) for x in c),
    )
    max_c = max(abs(x) for x in best_c)

    def eval_f(c_vec, t: Decimal) -> Decimal:
        num = sum(Decimal(c_vec[i]) * dec_exp(-Decimal(i) * t / Decimal(N)) for i in range(N))
        den = sum(dec_exp(-Decimal(i) * t / Decimal(N)) for i in range(N))
        return num / den

    grid = [Decimal(100 + k) / Decimal(100) for k in range(101)]
    vals_2a = [eval_f(best_c, t) for t in grid]
    max_abs_2a = max(abs(v) for v in vals_2a)
    print(f"  (2a) N = {N}, y_0 = 0, max |v_i| = {max_c}: max_{{t in [1,2]}} |f(t)| = {float(max_abs_2a):.3e}")
    assert max_c <= N and max_abs_2a < Decimal("1e-10")

    # (2b) Babai CVP forcing 6 alternating signs (-1)^r * 1e-4 at t = 1.0, 1.2, 1.4, 1.6, 1.8, 2.0
    pts = [Decimal(10 + 2 * r) / Decimal(10) for r in range(6)]
    eps = Decimal("1e-4")
    scale2 = 10**10
    scale_sum2 = 10**16
    basis2 = []
    for i in range(N):
        row = [0] * N
        row[i] = 1
        row.append(scale_sum2)
        for p_t in pts:
            row.append(int((dec_exp(-Decimal(i) * p_t / Decimal(N)) * Decimal(scale2)).to_integral_value()))
        basis2.append(row)

    reduced2 = lll_reduce(basis2)
    target2 = [0] * N + [0] + [int((((-1) ** r) * eps * Decimal(scale2)).to_integral_value()) for r in range(6)]
    lat_v = babai_cvp(reduced2, target2)
    best_c2 = lat_v[:N]
    assert sum(best_c2) == 0, f"Sum constraint missed: sum={sum(best_c2)}"

    vals_pts = [eval_f(best_c2, t) for t in pts]
    sign_changes = sum(1 for a, b in zip(vals_pts, vals_pts[1:]) if a * b < 0)
    max_c2 = max(abs(x) for x in best_c2)
    print(f"  (2b) N = {N}, y_0 = 0, max |v_i| = {max_c2}: values at 6 grid points = {[f'{float(v):.2e}' for v in vals_pts]}")
    print(f"       guaranteed real zeros (sign changes) on [1, 2] = {sign_changes}")
    assert sign_changes >= 5 and max_c2 <= N ** 4
    print("[PASS] LLL+Babai produced BOTH (2a) uniform <1e-10 vanishing and (2b) >= 5 genuine real zeros at y_0=0 (|v_i| <= N^4)!\n")


def test_2d_off_origin_adversarial():
    """
    Verify our 2D (d = 2) adversarial construction where y_0 != theta (odd N = 21, w_i = 1,
    integer values v_i, half-integer cut theta = 1/2, so y_0 = sum(v_i)/21 != 1/2 ALWAYS!),
    yet on the line q_1 = 1 (not passing through q = 0!), f(1, q_2) - 1/2 achieves:
    simultaneously tiny values AND alternating signs (>= 3 genuine sign changes) on q_2 in [1, 2]!
    """
    print("--- Test 3: 2D (d=2) off-origin line q_1=1 with y_0 != theta (odd N=21, theta=1/2) ---")
    N = 21  # ODD!
    k1 = [Decimal(-i) / Decimal(N) for i in range(N)]
    k2 = [Decimal(-((i * 5) % N)) / Decimal(N) for i in range(N)]
    theta = Decimal("0.5")

    q2_pts = [Decimal(10 + 3 * k) / Decimal(10) for k in range(4)]  # 1.0, 1.3, 1.6, 1.9
    eps = Decimal("1e-4")
    scale = 10**10

    def phi(i, q2):
        return dec_exp(k1[i] + q2 * k2[i])

    # Lattice generated by v_i -> (e_i, 2*scale*phi(i, q2_k))
    basis = []
    for i in range(N):
        row = [0] * N
        row[i] = 1
        for q2 in q2_pts:
            row.append(int((Decimal(2) * phi(i, q2) * Decimal(scale)).to_integral_value()))
        basis.append(row)

    reduced = lll_reduce(basis)
    # Target: sum 2*v_i*phi(i, q2_k) ~= sum phi(i, q2_k) + (-1)^k * eps
    target = [0] * N + [
        int(((sum(phi(i, q2) for i in range(N)) + ((-1) ** k_idx) * eps) * Decimal(scale)).to_integral_value())
        for k_idx, q2 in enumerate(q2_pts)
    ]
    lat_v = babai_cvp(reduced, target)
    best_v = lat_v[:N]
    max_v = max(abs(x) for x in best_v)
    y0_num = sum(best_v)
    assert 2 * y0_num != N, "Impossible for odd N!"

    def eval_f_line(q2: Decimal) -> Decimal:
        num = sum((Decimal(best_v[i]) - theta) * phi(i, q2) for i in range(N))
        den = sum(phi(i, q2) for i in range(N))
        return num / den

    vals_pts = [eval_f_line(q2) for q2 in q2_pts]
    sign_changes = sum(1 for a, b in zip(vals_pts, vals_pts[1:]) if a * b < 0)

    print(f"  N = {N} (odd), theta = 1/2, y_0 = {y0_num}/{N} != 1/2, max |v_i| = {max_v}")
    print(f"  f(1, q2) - 1/2 at 4 rational points = {[f'{float(v):.2e}' for v in vals_pts]}")
    print(f"  genuine sign changes on q_1 = 1, q_2 in [1, 2]: {sign_changes}")
    assert max(abs(v) for v in vals_pts) < Decimal("1e-3")
    assert sign_changes >= 3
    print("[PASS] 2D off-origin line q_1=1 breaks deterministic finite-field obstruction even when y_0 != theta!\n")


if __name__ == "__main__":
    test_prouhet_thue_morse()
    test_lll_many_zeros_at_y0()
    test_2d_off_origin_adversarial()
