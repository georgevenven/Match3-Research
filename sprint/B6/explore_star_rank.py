import numpy as np
from scipy.optimize import minimize

def match3_tensor(M):
    T = np.zeros((M, M, M), dtype=np.float64)
    for x in range(M):
        for y in range(M):
            z = (-x - y) % M
            T[x, y, z] = 1.0
    return T

def fit_star_rank(T, R1, R2, R3, restarts=4, maxiter=500, seed=0):
    M = T.shape[0]
    rng = np.random.default_rng(seed)
    sz = [M*M*R1, M*M*R1, M*M*R2, M*M*R2, M*M*R3, M*M*R3]
    idx = np.cumsum([0] + sz)
    
    def unpack(p):
        A = p[idx[0]:idx[1]].reshape(M, M, R1)
        B = p[idx[1]:idx[2]].reshape(M, M, R1)
        C = p[idx[2]:idx[3]].reshape(M, M, R2)
        D = p[idx[3]:idx[4]].reshape(M, M, R2)
        E = p[idx[4]:idx[5]].reshape(M, M, R3)
        F = p[idx[5]:idx[6]].reshape(M, M, R3)
        return A, B, C, D, E, F
    
    def loss_and_grad(p):
        A, B, C, D, E, F = unpack(p)
        pred = np.zeros_like(T)
        if R1 > 0:
            pred += np.einsum('xyl,xzl->xyz', A, B)
        if R2 > 0:
            pred += np.einsum('yxl,yzl->xyz', C, D)
        if R3 > 0:
            pred += np.einsum('zxl,zyl->xyz', E, F)
        diff = pred - T
        loss = 0.5 * np.sum(diff * diff)
        
        gA = np.einsum('xyz,xzl->xyl', diff, B) if R1 > 0 else np.empty((M, M, 0))
        gB = np.einsum('xyz,xyl->xzl', diff, A) if R1 > 0 else np.empty((M, M, 0))
        gC = np.einsum('xyz,yzl->yxl', diff, D) if R2 > 0 else np.empty((M, M, 0))
        gD = np.einsum('xyz,yxl->yzl', diff, C) if R2 > 0 else np.empty((M, M, 0))
        gE = np.einsum('xyz,zyl->zxl', diff, F) if R3 > 0 else np.empty((M, M, 0))
        gF = np.einsum('xyz,zxl->zyl', diff, E) if R3 > 0 else np.empty((M, M, 0))
        
        grad = np.concatenate([gA.ravel(), gB.ravel(), gC.ravel(), gD.ravel(), gE.ravel(), gF.ravel()])
        return loss, grad
    
    best = float('inf')
    best_p = None
    for r in range(restarts):
        p0 = rng.normal(0, 0.5, size=idx[-1])
        res = minimize(loss_and_grad, p0, jac=True, method='L-BFGS-B', options={'maxiter': maxiter, 'ftol': 1e-15, 'gtol': 1e-10})
        if res.fun < best:
            best = res.fun
            best_p = res.x
        if best < 1e-11:
            break
    return best, best_p

def main():
    for M in [4, 5, 6, 7, 8, 9, 10, 12]:
        T = match3_tensor(M)
        print(f"=== M={M} (M^3={M**3}, ||T||_F^2={M**2}) ===", flush=True)
        for R in range(1, M):
            dof = 3 * M * (2 * M * R - R * R)
            best, _ = fit_star_rank(T, R, R, R, restarts=4, maxiter=500, seed=42+M*10+R)
            print(f"  R={R} (dof={dof}): best 0.5||res||_F^2 = {best:.3e}", flush=True)
            if best < 1e-9:
                break

if __name__ == '__main__':
    main()
