import numpy as np
from scipy.optimize import minimize

def match3_tensor(M):
    T = np.zeros((M, M, M), dtype=np.float64)
    for x in range(M):
        for y in range(M):
            T[x, y, (-x - y) % M] = 1.0
    return T

def fit_star(T, R, restarts=3, maxiter=400, seed=0):
    M = T.shape[0]
    rng = np.random.default_rng(seed)
    npar = 6 * M * M * R
    
    def loss_and_grad(p):
        A, B, C, D, E, F = p.reshape(6, M, M, R)
        pred = (np.einsum('xyl,xzl->xyz', A, B) +
                np.einsum('yxl,yzl->xyz', C, D) +
                np.einsum('zxl,zyl->xyz', E, F))
        diff = pred - T
        loss = 0.5 * np.sum(diff * diff)
        gA = np.einsum('xyz,xzl->xyl', diff, B)
        gB = np.einsum('xyz,xyl->xzl', diff, A)
        gC = np.einsum('xyz,yzl->yxl', diff, D)
        gD = np.einsum('xyz,yxl->yzl', diff, C)
        gE = np.einsum('xyz,zyl->zxl', diff, F)
        gF = np.einsum('xyz,zxl->zyl', diff, E)
        return loss, np.stack([gA, gB, gC, gD, gE, gF]).ravel()

    best = float('inf')
    best_p = None
    for _ in range(restarts):
        p0 = rng.normal(0, 0.5, size=npar)
        res = minimize(loss_and_grad, p0, jac=True, method='L-BFGS-B',
                       options={'maxiter': maxiter, 'ftol': 1e-15, 'gtol': 1e-11})
        if res.fun < best:
            best = res.fun
            best_p = res.x
        if best < 1e-12:
            break
    return best, best_p

def jacobian_rank(M, R, seed=0):
    rng = np.random.default_rng(seed)
    p = rng.normal(0, 1.0, size=6 * M * M * R)
    A, B, C, D, E, F = p.reshape(6, M, M, R)
    # Build Jacobian (M^3 x 6*M^2*R)
    cols = []
    # d/dA[x,y,l]: affects (x,y,:) with B[x,:,l]
    J = np.zeros((M**3, 6 * M * M * R), dtype=np.float64)
    col = 0
    for x in range(M):
        for y in range(M):
            for l in range(R):
                t = np.zeros((M, M, M))
                t[x, y, :] = B[x, :, l]
                J[:, col] = t.ravel(); col += 1
    for x in range(M):
        for z in range(M):
            for l in range(R):
                t = np.zeros((M, M, M))
                t[x, :, z] = A[x, :, l]
                J[:, col] = t.ravel(); col += 1
    for y in range(M):
        for x in range(M):
            for l in range(R):
                t = np.zeros((M, M, M))
                t[x, y, :] = D[y, :, l]
                J[:, col] = t.ravel(); col += 1
    for y in range(M):
        for z in range(M):
            for l in range(R):
                t = np.zeros((M, M, M))
                t[:, y, z] = C[y, :, l]
                J[:, col] = t.ravel(); col += 1
    for z in range(M):
        for x in range(M):
            for l in range(R):
                t = np.zeros((M, M, M))
                t[x, :, z] = F[z, :, l]
                J[:, col] = t.ravel(); col += 1
    for z in range(M):
        for y in range(M):
            for l in range(R):
                t = np.zeros((M, M, M))
                t[:, y, z] = E[z, :, l]
                J[:, col] = t.ravel(); col += 1
    s = np.linalg.svd(J, compute_uv=False)
    rank = int(np.sum(s > 1e-8))
    return rank

def main():
    print("--- Jacobian ranks vs M^3 and expected dof = 3M(2MR-R^2) ---")
    for M, R in [(4,1), (5,1), (6,1), (6,2), (7,1), (7,2), (8,1), (8,2)]:
        rk = jacobian_rank(M, R)
        dof = 3 * M * (2 * M * R - R * R)
        print(f"M={M}, R={R}: jac_rank={rk}, M^3={M**3}, dof={dof}, min(M^3,dof)={min(M**3, dof)}", flush=True)
    
    print("\n--- Compare Match3 vs Random Gaussian tensor (scaled to same Frob norm) ---")
    rng = np.random.default_rng(123)
    for M, R in [(5,1), (6,1), (7,1), (10,2), (11,2), (12,2)]:
        T = match3_tensor(M)
        G = rng.normal(0, 1.0, size=(M, M, M))
        G = G * (np.linalg.norm(T) / np.linalg.norm(G))
        bT, _ = fit_star(T, R, restarts=3, maxiter=400, seed=1)
        bG, _ = fit_star(G, R, restarts=3, maxiter=400, seed=2)
        print(f"M={M}, R={R} (dof={3*M*(2*M*R-R*R)}, M^3={M**3}): Match3={bT:.3e}, Random={bG:.3e}", flush=True)

if __name__ == '__main__':
    main()
