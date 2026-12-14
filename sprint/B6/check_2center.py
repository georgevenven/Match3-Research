import numpy as np
from scipy.optimize import minimize

def match3_tensor(M):
    T = np.zeros((M, M, M), dtype=np.float64)
    for x in range(M):
        for y in range(M):
            T[x, y, (-x - y) % M] = 1.0
    return T

def fit_2center(T, R1, R2, restarts=5, maxiter=600, seed=0):
    M = T.shape[0]
    rng = np.random.default_rng(seed)
    sz = [M*M*R1, M*M*R1, M*M*R2, M*M*R2]
    idx = np.cumsum([0] + sz)
    def loss_and_grad(p):
        A = p[idx[0]:idx[1]].reshape(M, M, R1)
        B = p[idx[1]:idx[2]].reshape(M, M, R1)
        C = p[idx[2]:idx[3]].reshape(M, M, R2)
        D = p[idx[3]:idx[4]].reshape(M, M, R2)
        pred = np.einsum('xyl,xzl->xyz', A, B) + np.einsum('yxl,yzl->xyz', C, D)
        diff = pred - T
        loss = 0.5 * np.sum(diff * diff)
        gA = np.einsum('xyz,xzl->xyl', diff, B)
        gB = np.einsum('xyz,xyl->xzl', diff, A)
        gC = np.einsum('xyz,yzl->yxl', diff, D)
        gD = np.einsum('xyz,yxl->yzl', diff, C)
        return loss, np.concatenate([gA.ravel(), gB.ravel(), gC.ravel(), gD.ravel()])
    best = float('inf')
    for _ in range(restarts):
        p0 = rng.normal(0, 0.5, size=idx[-1])
        res = minimize(loss_and_grad, p0, jac=True, method='L-BFGS-B',
                       options={'maxiter': maxiter, 'ftol': 1e-15, 'gtol': 1e-11})
        if res.fun < best:
            best = res.fun
        if best < 1e-12:
            break
    return best

for M in [3, 4, 5, 6, 7, 8]:
    T = match3_tensor(M)
    print(f"=== 2-center M={M} (M^3={M**3}) ===", flush=True)
    for R in range(1, M):
        dof = 2 * M * (2 * M * R - R * R)
        best = fit_2center(T, R, R, restarts=5, maxiter=600, seed=10*M+R)
        print(f"  R1=R2={R} (dof={dof}): loss={best:.3e}", flush=True)
        if best < 1e-10:
            break
