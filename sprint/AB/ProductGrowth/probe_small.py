r"""Small numerical alternating-projection probe for M_t = E_{a,b} \otimes I_k = S_t + L_t.
Pure Python 3 (no external packages). Small tests only.
"""
import math
import random
import time


def jacobi_eigh(A, max_sweeps=50, tol=1e-12):
    """Symmetric eigendecomposition of n x n matrix A (list of lists).
    Returns (eigenvalues, eigenvectors_as_columns) sorted descending by eigenvalue.
    """
    n = len(A)
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                val = abs(M[p][q])
                if val > max_off:
                    max_off = val
                if val > tol:
                    app = M[p][p]
                    aqq = M[q][q]
                    apq = M[p][q]
                    tau = (aqq - app) / (2.0 * apq)
                    t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                    c = 1.0 / math.sqrt(1.0 + t * t)
                    s = t * c
                    # Update M
                    M[p][p] = app - t * apq
                    M[q][q] = aqq + t * apq
                    M[p][q] = 0.0
                    M[q][p] = 0.0
                    for i in range(n):
                        if i != p and i != q:
                            mip = M[i][p]
                            miq = M[i][q]
                            M[i][p] = c * mip - s * miq
                            M[p][i] = M[i][p]
                            M[i][q] = s * mip + c * miq
                            M[q][i] = M[i][q]
                    # Update V
                    for i in range(n):
                        vip = V[i][p]
                        viq = V[i][q]
                        V[i][p] = c * vip - s * viq
                        V[i][q] = s * vip + c * viq
        if max_off <= tol:
            break
    evals = [M[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: evals[i], reverse=True)
    evals = [evals[i] for i in order]
    V_sorted = [[V[row][col] for col in order] for row in range(n)]
    return evals, V_sorted


def project_rank_rows(A, rank_k):
    """Project m x n matrix A (with m <= n) to best rank <= rank_k approximation."""
    m = len(A)
    n = len(A[0])
    if rank_k >= m:
        return [row[:] for row in A]
    if rank_k <= 0:
        return [[0.0] * n for _ in range(m)]
    # Compute G = A A^T (m x m)
    G = [[0.0] * m for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        for j in range(i, m):
            Aj = A[j]
            s = sum(x * y for x, y in zip(Ai, Aj))
            G[i][j] = s
            G[j][i] = s
    evals, V = jacobi_eigh(G)
    # Top rank_k eigenvectors u_1,...,u_k (columns of V)
    # P = U U^T A
    # First compute C = U^T A (rank_k x n)
    C = [[0.0] * n for _ in range(rank_k)]
    for t in range(rank_k):
        if evals[t] <= 1e-18:
            continue
        for i in range(m):
            u = V[i][t]
            if u != 0.0:
                Ai = A[i]
                Ct = C[t]
                for j in range(n):
                    Ct[j] += u * Ai[j]
    # Then Out = U C (m x n)
    Out = [[0.0] * n for _ in range(m)]
    for i in range(m):
        Oi = Out[i]
        for t in range(rank_k):
            u = V[i][t]
            if u != 0.0:
                Ct = C[t]
                for j in range(n):
                    Oi[j] += u * Ct[j]
    return Out


def build_M(g, k):
    r"""Build M as g^2 x (gk)^2 matrix where row t=(a,b) is vec(E_{a,b} \otimes I_k)."""
    N = g * k
    T = g * g
    M = [[0.0] * (N * N) for _ in range(T)]
    for a in range(g):
        for b in range(g):
            t = a * g + b
            for l in range(k):
                row_idx = a * k + l
                col_idx = b * k + l
                M[t][row_idx * N + col_idx] = 1.0
    return M


def alt_proj(g, k, r, D, iters=200, seed=0):
    rng = random.Random(seed)
    N = g * k
    T = g * g
    M = build_M(g, k)
    # Initialize S randomly
    S = [[rng.gauss(0.0, 0.3) for _ in range(N * N)] for _ in range(T)]
    S = project_rank_rows(S, D)

    best_err = float("inf")
    for it in range(iters):
        # L_t = proj_rank_r(M_t - S_t)
        L = []
        for t in range(T):
            diff = [M[t][j] - S[t][j] for j in range(N * N)]
            mat = [diff[i * N:(i + 1) * N] for i in range(N)]
            mat_r = project_rank_rows(mat, r)
            L.append([val for row in mat_r for val in row])
        # S = proj_rank_D(M - L)
        M_minus_L = [[M[t][j] - L[t][j] for j in range(N * N)] for t in range(T)]
        S_new = project_rank_rows(M_minus_L, D)
        err = 0.0
        for t in range(T):
            for j in range(N * N):
                d = M_minus_L[t][j] - S_new[t][j]
                err += d * d
        err = math.sqrt(err)
        S = S_new
        if err < best_err:
            best_err = err
        if err < 1e-6:
            return err, it + 1
    return best_err, iters


if __name__ == "__main__":
    t0 = time.time()
    cases = [
        # (g, k, r, D_list)
        (2, 2, 1, [1, 2, 3]),
        (2, 3, 1, [1, 2, 3]),
        (2, 4, 1, [2, 3]),
        (2, 3, 2, [1, 2, 3]),
        (2, 4, 2, [1, 2, 3]),
        (2, 5, 2, [2, 3]),
        (3, 2, 1, [4, 5, 6, 7, 8]),
        (3, 3, 1, [5, 6, 7, 8]),
        (3, 5, 2, [5, 6, 7, 8]),
    ]
    for g, k, r, D_list in cases:
        print(f"=== g={g}, k={k}, r={r} (g^2={g*g}) ===")
        for D in D_list:
            errs = []
            for seed in range(2):
                err, it = alt_proj(g, k, r, D, iters=120, seed=seed)
                errs.append((err, it))
            best = min(errs, key=lambda x: x[0])
            print(f"  D={D}: best_err={best[0]:.6e} (iters={best[1]})")
    print(f"Elapsed: {time.time() - t0:.2f}s")
