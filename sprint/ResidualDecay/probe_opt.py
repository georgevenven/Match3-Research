"""Exploratory numerical search for counterexamples / extremal singular value ratios
of A_ij = a_i b_j exp(q_i . k_j) (v_j - t_i) (and unsigned M_ij = a_i b_j exp(q_i . k_j)).
Pure Python 3.14, no external dependencies.
"""
import math
import random


def matmul_AtA(A):
    """Compute symmetric n x n matrix A^T A."""
    m = len(A)
    n = len(A[0])
    G = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            s = 0.0
            for r in range(m):
                s += A[r][i] * A[r][j]
            G[i][j] = s
            G[j][i] = s
    return G


def jacobi_eigs_sym(G, max_sweeps=60, tol=1e-15):
    """Compute eigenvalues of a real symmetric matrix using cyclic Jacobi."""
    n = len(G)
    A = [row[:] for row in G]
    for sweep in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = abs(A[p][q])
                if apq > max_off:
                    max_off = apq
        if max_off <= tol * max(1.0, max(abs(A[i][i]) for i in range(n))):
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) <= tol * math.sqrt(max(1e-300, abs(A[p][p] * A[q][q]))):
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.hypot(1.0, tau))
                else:
                    t = -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        nrp = c * arp - s * arq
                        nrq = s * arp + c * arq
                        A[r][p] = nrp
                        A[p][r] = nrp
                        A[r][q] = nrq
                        A[q][r] = nrq
    eigs = sorted([A[i][i] for i in range(n)], reverse=True)
    return eigs


def svd_vals_one_sided_jacobi(A, max_sweeps=60, tol=1e-14):
    """Compute singular values accurately via one-sided Jacobi (avoids squaring condition number!)."""
    m = len(A)
    n = len(A[0])
    # Work on columns
    cols = [[A[r][c] for r in range(m)] for c in range(n)]
    for sweep in range(max_sweeps):
        converged = True
        for p in range(n):
            for q in range(p + 1, n):
                cp = cols[p]
                cq = cols[q]
                app = sum(x * x for x in cp)
                aqq = sum(x * x for x in cq)
                apq = sum(x * y for x, y in zip(cp, cq))
                if app == 0.0 or aqq == 0.0:
                    continue
                if abs(apq) <= tol * math.sqrt(app * aqq):
                    continue
                converged = False
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.hypot(1.0, tau))
                else:
                    t = -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                for r in range(m):
                    x = cp[r]
                    y = cq[r]
                    cp[r] = c * x - s * y
                    cq[r] = s * x + c * y
        if converged:
            break
    svals = sorted([math.sqrt(sum(x * x for x in col)) for col in cols], reverse=True)
    return svals


def build_matrix(a, b, Q, K, v=None, t=None, B_cap=2.0):
    """Build A_ij = a_i b_j exp(q_i . k_j) (v_j - t_i), rescaling Q,K so max |q_i.k_j| <= B_cap."""
    n = len(a)
    d = len(Q[0])
    dots = [[sum(Q[i][c] * K[j][c] for c in range(d)) for j in range(n)] for i in range(n)]
    max_dot = max(abs(dots[i][j]) for i in range(n) for j in range(n))
    scale = 1.0 if max_dot <= B_cap or max_dot == 0 else B_cap / max_dot
    A = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            e = math.exp(dots[i][j] * scale)
            val = a[i] * b[j] * e
            if v is not None and t is not None:
                val *= (v[j] - t[i])
            A[i][j] = val
    return A


def search_max_ratio(n=12, d=1, h=2, r=8, B=2.0, signed=True, steps=400, seed=0):
    """Random search + coordinate hill-climbing to maximize sigma_r / sigma_{h+1}."""
    rng = random.Random(seed)
    best_ratio = 0.0
    best_state = None
    best_svals = None

    for restart in range(15):
        # Diverse initializations: moderate, extreme scalings, clustered, geometric
        mode = restart % 5
        if mode == 0:
            la = [rng.uniform(-10, 10) for _ in range(n)]
            lb = [rng.uniform(-10, 10) for _ in range(n)]
            Q = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
            K = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
            v = [rng.uniform(-5, 5) for _ in range(n)]
            t = [rng.uniform(-5, 5) for _ in range(n)]
        elif mode == 1:
            # Exponentially clustered near 0 with huge scalings
            la = [i * 2.0 for i in range(n)]
            lb = [j * 2.0 for j in range(n)]
            Q = [[(0.3 ** i) * (1 if c == 0 else rng.uniform(-1, 1)) for c in range(d)] for i in range(n)]
            K = [[(0.3 ** j) * (1 if c == 0 else rng.uniform(-1, 1)) for c in range(d)] for j in range(n)]
            v = [rng.uniform(-1, 1) for _ in range(n)]
            t = [v[i] + rng.uniform(-0.01, 0.01) for i in range(n)]
        elif mode == 2:
            # Interleaved v, t with staircase a, b
            la = [-i * 1.5 for i in range(n)]
            lb = [j * 1.5 for j in range(n)]
            Q = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
            K = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
            v = [float(j) for j in range(n)]
            t = [float(i) + 0.5 for i in range(n)]
        elif mode == 3:
            # Clustered into h clusters
            la = [rng.uniform(-15, 15) for _ in range(n)]
            lb = [rng.uniform(-15, 15) for _ in range(n)]
            centers_q = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(max(1, h))]
            centers_k = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(max(1, h))]
            Q = [[centers_q[i % h][c] + rng.uniform(-1e-3, 1e-3) for c in range(d)] for i in range(n)]
            K = [[centers_k[j % h][c] + rng.uniform(-1e-3, 1e-3) for c in range(d)] for j in range(n)]
            v = [rng.uniform(-10, 10) for _ in range(n)]
            t = [rng.uniform(-10, 10) for _ in range(n)]
        else:
            # v_j = t_i on blocks, huge scalings
            la = [rng.uniform(-20, 20) for _ in range(n)]
            lb = [rng.uniform(-20, 20) for _ in range(n)]
            Q = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
            K = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
            vals = [rng.uniform(-10, 10) for _ in range(3)]
            v = [vals[j % 3] + rng.uniform(-1e-5, 1e-5) for j in range(n)]
            t = [vals[i % 3] + rng.uniform(-1e-5, 1e-5) for i in range(n)]

        def eval_state(la, lb, Q, K, v, t):
            a = [math.exp(max(-40.0, min(40.0, x))) for x in la]
            b = [math.exp(max(-40.0, min(40.0, x))) for x in lb]
            A = build_matrix(a, b, Q, K, v if signed else None, t if signed else None, B_cap=B)
            sv = svd_vals_one_sided_jacobi(A, max_sweeps=40)
            if sv[h] <= 1e-300:
                return 0.0, sv
            return sv[r - 1] / sv[h], sv

        cur_val, cur_sv = eval_state(la, lb, Q, K, v, t)
        for step in range(steps):
            scale = 2.0 * (0.985 ** step)
            which = rng.randrange(6 if signed else 4)
            nla, nlb = la[:], lb[:]
            nQ = [row[:] for row in Q]
            nK = [row[:] for row in K]
            nv, nt = v[:], t[:]
            idx = rng.randrange(n)
            if which == 0:
                nla[idx] += rng.gauss(0, scale * 3.0)
            elif which == 1:
                nlb[idx] += rng.gauss(0, scale * 3.0)
            elif which == 2:
                c = rng.randrange(d)
                nQ[idx][c] += rng.gauss(0, scale * 0.5)
            elif which == 3:
                c = rng.randrange(d)
                nK[idx][c] += rng.gauss(0, scale * 0.5)
            elif which == 4:
                nv[idx] += rng.gauss(0, scale * 2.0)
            else:
                nt[idx] += rng.gauss(0, scale * 2.0)
            val, sv = eval_state(nla, nlb, nQ, nK, nv, nt)
            if val > cur_val:
                cur_val, cur_sv = val, sv
                la, lb, Q, K, v, t = nla, nlb, nQ, nK, nv, nt
        if cur_val > best_ratio:
            best_ratio = cur_val
            best_state = (la, lb, Q, K, v, t)
            best_svals = cur_sv
    return best_ratio, best_svals, best_state


if __name__ == "__main__":
    print("=== Testing sigma_r / sigma_{h+1} (note: 1-indexed, sv[h] = sigma_{h+1}, sv[r-1] = sigma_r) ===")
    for signed in [False, True]:
        for d in [1, 2]:
            for h in [1, 2, 3]:
                r = 8 if d == 1 else 10
                n = 12
                B = 2.0
                ratio, sv, _ = search_max_ratio(n=n, d=d, h=h, r=r, B=B, signed=signed, steps=120, seed=42 + h + 10*d)
                sv_str = " ".join(f"{x:.2e}" for x in sv[:min(n, 10)])
                print(f"signed={str(signed):5s} d={d} h={h} r={r} B={B}: max sigma_r/sigma_(h+1) = {ratio:.3e} | sv[:10] = {sv_str}")
