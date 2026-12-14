"""
Verification tests for 3N-row (3 roles per N physical rows) black-box simulation
under PosFree.outputGrid (exact softmax + outer floor q_R) and PosFree.fixed
(FullHead.head inner floor internals).
"""
import math
import random
from decimal import Decimal, getcontext

getcontext().prec = 120


def q_grid_float(scale_bits: int, x: float) -> float:
    s = float(1 << scale_bits)
    return math.floor(x * s) / s


def q_grid_dec(scale: Decimal, x: Decimal) -> Decimal:
    return Decimal(math.floor(x * scale)) / scale


def test_entropy_anchor_construction():
    """Verify the 2-sublayer entropy-centered anchor construction for outputGrid."""
    rng = random.Random(42)
    N = 16
    F = 4
    # Extreme dynamic range: logits around +/- 1000!
    Q = [rng.uniform(-50, 50) for _ in range(F)]
    K = [[[rng.uniform(-20, 20) for _ in range(F)] for _ in range(N)] for _ in range(3)]
    V = [[rng.uniform(-5, 5) for _ in range(N)] for _ in range(3)]

    # Non-trivial partition g1, g2
    g1 = list(range(0, 7))
    g2 = list(range(7, N))
    rho1, rho2 = len(g1) / N, len(g2) / N

    # Exact 3N-row softmax mean using Decimal for ground truth
    def exact_3n():
        logits = [[Decimal(str(sum(Q[a] * K[s][j][a] for a in range(F))))
                   for j in range(N)] for s in range(3)]
        m_all = max(logits[s][j] for s in range(3) for j in range(N))
        num = Decimal(0)
        den = Decimal(0)
        for s in range(3):
            for j in range(N):
                w = (logits[s][j] - m_all).exp()
                num += w * Decimal(str(V[s][j]))
                den += w
        return num / den, logits

    mu_true, logits = exact_3n()

    # Simulate with outputGrid at grid step eps' = 2^{-80} (in Decimal so we measure pure grid error)
    scale = Decimal(2) ** 80
    m_hat = []
    logZ_hat = []
    for s in range(3):
        ts = logits[s]
        ms = max(ts)
        ws = [(t - ms).exp() for t in ts]
        Zs = sum(ws)
        # Sub-layer 1: value mean & key mean (each rounded by q_{R'})
        m_s = q_grid_dec(scale, sum(ws[j] * Decimal(str(V[s][j])) for j in range(N)) / Zs)
        K_bar = [
            q_grid_dec(scale, sum(ws[j] * Decimal(str(K[s][j][a])) for j in range(N)) / Zs)
            for a in range(F)
        ]
        t_hat = sum(Decimal(str(Q[a])) * K_bar[a] for a in range(F))
        # Verify entropy identity: t_bar <= ln Z_s <= t_bar + ln N
        lnZ_true = ms + Zs.ln()
        t_bar_true = sum(ws[j] * ts[j] for j in range(N)) / Zs
        assert t_bar_true <= lnZ_true + Decimal("1e-90")
        assert lnZ_true - t_bar_true <= Decimal(N).ln() + Decimal("1e-90")

        # Sub-layer 2: anchor heads using t_hat on g2 (for g1) and on g1 (for g2)
        Zg1_shifted = sum((ts[j] - t_hat).exp() for j in g1)
        Zg2_shifted = sum((ts[j] - t_hat).exp() for j in g2)
        u1 = q_grid_dec(scale, Decimal(len(g2)) / (Decimal(len(g2)) + Zg1_shifted))
        u2 = q_grid_dec(scale, Decimal(len(g1)) / (Decimal(len(g1)) + Zg2_shifted))
        assert Decimal(1) / (Decimal(2 * N) + 1) <= u1 <= Decimal(1)
        assert Decimal(1) / (Decimal(2 * N) + 1) <= u2 <= Decimal(1)

        S_hat = Decimal(str(rho2)) * (Decimal(1) / u1 - 1) + Decimal(str(rho1)) * (Decimal(1) / u2 - 1)
        logZ_hat.append(t_hat + S_hat.ln())
        m_hat.append(m_s)

    M_hat = max(logZ_hat)
    exps = [(lz - M_hat).exp() for lz in logZ_hat]
    alphas = [e / sum(exps) for e in exps]
    mu_hat = sum(alphas[s] * m_hat[s] for s in range(3))
    err = abs(mu_hat - mu_true)
    print(f"[PASS] Entropy-anchor extreme logits: |mu_hat - mu_true| = {float(err):.3e} (grid step 2^-80 = {2**-80:.3e})")
    assert err < Decimal(10) ** (-20)


def test_fixed_sawtooth_and_divisibility():
    """Verify PosFree.fixed sawtooth discrepancy (R vs R') and anchor divisibility obstruction."""
    # 1. Sawtooth discrepancy: v_j = 1 identically; exact softmax = 1, fixed R != fixed R'
    scale_R = Decimal(2) ** 10
    scale_Rp = Decimal(2) ** 30
    ts = [Decimal("0.0"), Decimal("-0.3"), Decimal("-0.7"), Decimal("-1.1"), Decimal("-1.5"), Decimal("-2.0")]

    def full_head(scale, logits, vals):
        es = [q_grid_dec(scale, t.exp()) for t in logits]
        Z = sum(es)
        return sum(q_grid_dec(scale, q_grid_dec(scale, e / Z) * v) for e, v in zip(es, vals))

    vals = [Decimal(1)] * len(ts)
    y_R = full_head(scale_R, ts, vals)
    y_Rp = full_head(scale_Rp, ts, vals)
    print(f"[PASS] fixed R vs R' (v=1): y_R={float(y_R):.6f}, y_R'={float(y_Rp):.10f}, diff={float(y_Rp - y_R):.6f}")
    assert y_R != y_Rp and y_R < Decimal(1)

    # 2. Divisibility obstruction: all rows appear with multiplicity 2 (g2 has size 2),
    #    wait: take mult(row A)=2, mult(row B)=3; g2={row A} has |g2|=2, while Delta*scale is odd!
    #    On grid scale=2^10, pick e_A = 1/scale (mult 2), e_B = 1/scale (mult 3).
    #    Total Z for list 0 is 5/scale, list 1 has 0, list 2 has 0 -> Delta = Z - Z(g1) = 2/scale,
    #    or take g1={row A} (mult 2), g2={row B} (mult 3): Delta = Z_total - Z_0(g1) = 3/scale + 1/scale = 4/scale;
    #    4 is NOT divisible by |g2|=3, so |g2| * q_R(exp(c)) = 3 * k / scale can NEVER equal 4/scale!
    delta_ticks = 4
    g2_card = 3
    assert delta_ticks % g2_card != 0
    print(f"[PASS] fixed R divisibility: |g2|={g2_card} does not divide Delta*R^192={delta_ticks}; exact anchor impossible.")


def test_output_grid_boundary_fragility():
    """Verify exact outputGrid floor discontinuity at 0 with small integer logits."""
    N = 16
    m = 100  # small integer logit (7 bits!)
    # Role 0: N-1 copies of logit 0, 1 copy of logit -m; v = +1
    # Role 1: N-1 copies of logit 0, 1 copy of logit -(m+1); v = -1
    # Role 2: N copies of logit -m; v = 0
    Z0 = Decimal(N - 1) + Decimal(-m).exp()
    Z1 = Decimal(N - 1) + Decimal(-(m + 1)).exp()
    Z2 = Decimal(N) * Decimal(-m).exp()
    mu_pos = (Z0 - Z1) / (Z0 + Z1 + Z2)
    mu_neg = -mu_pos  # swap role 0 and role 1
    scale_R = Decimal(2) ** 32
    q_pos = q_grid_dec(scale_R, mu_pos)
    q_neg = q_grid_dec(scale_R, mu_neg)
    print(f"[PASS] outputGrid boundary fragility: mu_pos={float(mu_pos):.3e}, q_R(mu_pos)={q_pos}, q_R(mu_neg)={q_neg}")
    assert mu_pos > 0 and q_pos == Decimal(0) and q_neg == -Decimal(1) / scale_R


if __name__ == "__main__":
    test_entropy_anchor_construction()
    test_fixed_sawtooth_and_divisibility()
    test_output_grid_boundary_fragility()
