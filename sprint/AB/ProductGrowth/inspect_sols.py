"""Inspect the exact structure of solutions found for (g=2,k=2,r=1,D=2) and (g=3,k=2,r=1,D=5)."""
import math
import random
from probe_small import build_M, project_rank_rows, jacobi_eigh


def solve_and_inspect(g, k, r, D, iters=600, seed=0):
    rng = random.Random(seed)
    N = g * k
    T = g * g
    M = build_M(g, k)
    S = [[rng.gauss(0.0, 0.3) for _ in range(N * N)] for _ in range(T)]
    S = project_rank_rows(S, D)
    for it in range(iters):
        L = []
        for t in range(T):
            diff = [M[t][j] - S[t][j] for j in range(N * N)]
            mat = [diff[i * N:(i + 1) * N] for i in range(N)]
            mat_r = project_rank_rows(mat, r)
            L.append([val for row in mat_r for val in row])
        M_minus_L = [[M[t][j] - L[t][j] for j in range(N * N)] for t in range(T)]
        S_new = project_rank_rows(M_minus_L, D)
        err = math.sqrt(sum((M_minus_L[t][j] - S_new[t][j]) ** 2 for t in range(T) for j in range(N * N)))
        S = S_new
        if err < 1e-10:
            break
    print(f"=== g={g}, k={k}, r={r}, D={D}: err={err:.3e} (iters={it+1}) ===")
    # Compute left nullspace N of S (basis of Lambda matrices)
    G = [[sum(S[i][j] * S[t][j] for j in range(N * N)) for t in range(T)] for i in range(T)]
    evals, V = jacobi_eigh(G)
    print("Singular values^2 of S:", [round(e, 6) for e in evals])
    print("Left nullspace basis (Lambda as g x g matrices):")
    for idx in range(D, T):
        vec = [V[t][idx] for t in range(T)]
        mat = [[round(vec[a * g + b], 4) for b in range(g)] for a in range(g)]
        print(f"  Lambda_{idx - D}:")
        for row in mat:
            print("   ", row)
    # Also inspect U_l and V_m subspaces for r=1!
    if r == 1:
        # For each t, extract top left/right singular vectors of L_t
        U = [[[] for _ in range(g)] for _ in range(k)]  # U[l][a] is vector in R^T
        V_vecs = [[[] for _ in range(g)] for _ in range(k)]
        for t in range(T):
            mat = [L[t][i * N:(i + 1) * N] for i in range(N)]
            # Power iteration / jacobi on mat @ mat^T
            G_t = [[sum(mat[i][c] * mat[j][c] for c in range(N)) for j in range(N)] for i in range(N)]
            ev, evc = jacobi_eigh(G_t)
            u = [evc[i][0] * math.sqrt(max(ev[0], 0.0)) for i in range(N)]
            # v = mat^T u / ev[0]
            if ev[0] > 1e-12:
                v = [sum(mat[i][c] * u[i] for i in range(N)) / ev[0] for c in range(N)]
            else:
                v = [0.0] * N
            for l in range(k):
                for a in range(g):
                    U[l][a].append(u[a * k + l])
                    V_vecs[l][a].append(v[a * k + l])
        # Compute ranks of U_l, V_m, and U_l * V_m
        def sub_rank(vecs):
            m = len(vecs)
            Gr = [[sum(vecs[i][t] * vecs[j][t] for t in range(T)) for j in range(m)] for i in range(m)]
            ev, _ = jacobi_eigh(Gr)
            return sum(1 for e in ev if e > 1e-6)
        for l in range(k):
            print(f"  dim(U_{l})={sub_rank(U[l])}, dim(V_{l})={sub_rank(V_vecs[l])}")
        for l in range(k):
            for m in range(k):
                prods = [[U[l][a][t] * V_vecs[m][b][t] for t in range(T)] for a in range(g) for b in range(g)]
                print(f"  dim(U_{l}*V_{m})={sub_rank(prods)}", end="")
            print()


if __name__ == "__main__":
    solve_and_inspect(2, 2, 1, 2, iters=500, seed=0)
    solve_and_inspect(3, 2, 1, 5, iters=600, seed=0)
    solve_and_inspect(3, 3, 1, 6, iters=600, seed=0)
    solve_and_inspect(3, 3, 1, 7, iters=600, seed=0)
