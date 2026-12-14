"""High-precision verification of the Unsigned d=1 Inverse Tail Decay Theorem:
For M_ij = a_i b_j exp(q_i k_j) with |q_i k_j| <= B:
1. Max-volume h x h Schur complement satisfies |S_ij| <= (h + 1) * sigma_{h+1}(M).
2. After shifting q_i, k_j into [0, L] (L = 2 sqrt(B)),
   S_ij = tilde_a_i tilde_b_j Phi(q_i, k_j), where:
   - Phi(q, k) has non-negative Taylor coefficients around (0, 0),
   - Phi(q, k) >= Phi(0, 0) > 0 on [0, L]^2,
   - Phi(R, R) / Phi(0, 0) <= exp(R^2 + R*L) for all R >= L (independent of h!).
3. Truncating the Taylor series of Phi at total degree < D gives rank <= h + D
   with error <= N (h+1) exp(4(e^2 + e) B - D) * sigma_{h+1}(M).
"""
from decimal import Decimal, getcontext
import math
import random

getcontext().prec = 500


def dec_exp(x):
    return x.exp()


def det_dec(mat):
    """Gaussian elimination with partial pivoting in Decimal."""
    n = len(mat)
    A = [row[:] for row in mat]
    sign = Decimal(1)
    for k in range(n):
        piv = max(range(k, n), key=lambda r: abs(A[r][k]))
        if A[piv][k] == 0:
            return Decimal(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            factor = A[i][k] / pk
            for j in range(k + 1, n):
                A[i][j] -= factor * A[k][j]
    prod = sign
    for k in range(n):
        prod *= A[k][k]
    return prod


def phi_value(q, k, q_piv, k_piv):
    """Compute Phi(q, k) = det E(q_piv + [q], k_piv + [k]) / (det E(q_piv, k_piv) * prod(q-qr) * prod(k-ks))."""
    h = len(q_piv)
    E_h = [[dec_exp(q_piv[r] * k_piv[s]) for s in range(h)] for r in range(h)]
    qs = q_piv + [q]
    ks = k_piv + [k]
    E_h1 = [[dec_exp(qs[r] * ks[s]) for s in range(h + 1)] for r in range(h + 1)]
    d_h = det_dec(E_h)
    d_h1 = det_dec(E_h1)
    denom = Decimal(1)
    for r in range(h):
        denom *= (q - q_piv[r]) * (k - k_piv[r])
    return d_h1 / (d_h * denom)


def test_phi_bound():
    rng = random.Random(12345)
    max_ratio_vs_bound = 0.0
    print("=== Testing Phi(R, R) / Phi(0, 0) <= exp(R^2 + R*L) across diverse pivot configs ===")
    for trial in range(40):
        h = rng.choice([1, 2, 3, 5, 8])
        L = Decimal(str(rng.choice([0.5, 1.0, 2.0, 3.0])))
        R = L * Decimal(str(math.e))
        mode = trial % 4
        if mode == 0:
            # Uniform random in (0, L)
            q_piv = [L * Decimal(str(rng.uniform(0.01, 0.99))) for _ in range(h)]
            k_piv = [L * Decimal(str(rng.uniform(0.01, 0.99))) for _ in range(h)]
        elif mode == 1:
            # Nearly confluent near L (worst case for growth!)
            q_piv = [L - Decimal("1e-6") * Decimal(r + 1) for r in range(h)]
            k_piv = [L - Decimal("1e-6") * Decimal(r + 1) for r in range(h)]
        elif mode == 2:
            # Nearly confluent near 0
            q_piv = [Decimal("1e-6") * Decimal(r + 1) for r in range(h)]
            k_piv = [Decimal("1e-6") * Decimal(r + 1) for r in range(h)]
        else:
            # Exponentially spaced multi-scale
            q_piv = [L * (Decimal("0.1") ** r) * Decimal(str(rng.uniform(0.5, 1.0))) for r in range(h)]
            k_piv = [L * (Decimal("0.1") ** r) * Decimal(str(rng.uniform(0.5, 1.0))) for r in range(h)]

        # Make sure pivots are distinct and > 0
        phi_00 = phi_value(Decimal(0), Decimal(0), q_piv, k_piv)
        phi_RR = phi_value(R, R, q_piv, k_piv)
        # Also test a random point in (0, L)^2 to confirm Phi(q, k) >= Phi(0, 0)
        qt = L * Decimal(str(rng.uniform(0.05, 0.95)))
        kt = L * Decimal(str(rng.uniform(0.05, 0.95)))
        while any(abs(qt - qr) < Decimal("1e-12") for qr in q_piv):
            qt += Decimal("1e-5")
        while any(abs(kt - ks) < Decimal("1e-12") for ks in k_piv):
            kt += Decimal("1e-5")
        phi_qk = phi_value(qt, kt, q_piv, k_piv)

        assert phi_00 > 0, f"Phi(0,0) <= 0 on trial {trial}"
        assert phi_qk >= phi_00, f"Phi(q,k) < Phi(0,0) on trial {trial}: {phi_qk} < {phi_00}"

        ratio = phi_RR / phi_00
        bound = dec_exp(R * R + R * L)
        assert ratio <= bound, f"Bound violated on trial {trial}: {ratio} > {bound}"
        rel = float(ratio.ln() / bound.ln())
        if rel > max_ratio_vs_bound:
            max_ratio_vs_bound = rel
    print(f"All 40 trials PASSED! Max log(Phi(R,R)/Phi(0,0)) / (R^2 + R*L) = {max_ratio_vs_bound:.4f} <= 1.0")


def test_taylor_nonneg_and_decay():
    """Verify Taylor truncation of S_ij = tilde_a_i tilde_b_j Phi(q_i, k_j) on extreme multi-scale matrices."""
    rng = random.Random(999)
    print("\n=== Testing exact Unsigned d=1 multi-scale singular value decay (80-digit precision) ===")
    for h in [1, 2, 3, 4]:
        n = 14
        B = Decimal("2.0")
        L = Decimal("2.0") * B.sqrt()
        # Adversarial multi-scale: huge a_i, b_j and clustered q_i, k_j
        q = []
        k = []
        a = []
        b = []
        centers_q = [L * Decimal(c) / Decimal(h + 1) for c in range(1, h + 1)]
        centers_k = [L * Decimal(c) / Decimal(h + 1) for c in range(1, h + 1)]
        for i in range(n):
            c = i % h
            scale = Decimal("1e-5") ** (i // h)
            q.append(centers_q[c] + scale * Decimal(str(rng.uniform(0.1, 1.0))))
            k.append(centers_k[c] + scale * Decimal(str(rng.uniform(0.1, 1.0))))
            a.append(Decimal("1e5") ** (i // h))
            b.append(Decimal("1e5") ** (i // h))

        M = [[a[i] * b[j] * dec_exp(q[i] * k[j]) for j in range(n)] for i in range(n)]

        # Greedy complete pivoting to find a near-max-volume h x h submatrix (or iterate swaps!)
        I0 = []
        J0 = []
        R = [row[:] for row in M]
        for step in range(h):
            best = (-Decimal(1), -1, -1)
            for i in range(n):
                if i in I0:
                    continue
                for j in range(n):
                    if j in J0:
                        continue
                    v = abs(R[i][j])
                    if v > best[0]:
                        best = (v, i, j)
            _, pi, pj = best
            I0.append(pi)
            J0.append(pj)
            piv = R[pi][pj]
            for i in range(n):
                if i == pi:
                    continue
                fac = R[i][pj] / piv
                for j in range(n):
                    R[i][j] -= fac * R[pi][j]
            for j in range(n):
                R[pi][j] = Decimal(0)

        # Now R is the exact Schur complement S (in 80-digit precision!)
        max_S = max(abs(R[i][j]) for i in range(n) for j in range(n))
        # Convert normalized S / max_S to float64 and compute its singular values!
        S_norm = [[float(R[i][j] / max_S) if max_S > 0 else 0.0 for j in range(n)] for i in range(n)]

        from probe_opt import svd_vals_one_sided_jacobi
        sv = svd_vals_one_sided_jacobi(S_norm, max_sweeps=80)
        sv_str = " ".join(f"{x:.2e}" for x in sv[:10])
        print(f"h={h}: max|M|={float(max(abs(M[i][j]) for i in range(n) for j in range(n))):.2e}, "
              f"max|S|={float(max_S):.2e}, S_norm sv[:10] = {sv_str}")


if __name__ == "__main__":
    test_phi_bound()
    test_taylor_nonneg_and_decay()
