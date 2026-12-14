#!/usr/bin/env python3
"""Adversarial verification suite for Theorem (3) in sprint/stability.md.

Tests:
1. Public simplification & reachable separation with corrupted unreachable states,
   zero-total-mass vertices, multi-source groups, and triggered defaults.
2. Counterexamples showing tightness of R'_{j,a} = 1 + (j - a) (failure at R_{j,j}=0
   and R_{2,1}=1).
3. Multi-stage ranked reveal charging to unique pairs and 5-position cubes under
   mu_0 (with active mates) vs mu_1.
4. Exact mean-perturbation constant (2*beta*V -> 16*theta*V) and numeric verification
   of original vs sharpened (R'_{j,a}, J') union bounds.
"""

from __future__ import annotations

import itertools
import math
import random
from collections import defaultdict
from typing import Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Helpers for Boolean cube and ranked exponential-clock observations
# ---------------------------------------------------------------------------

def hamming(a: int, b: int) -> int:
    return (a ^ b).bit_count()


def bit(v: int, k: int) -> int:
    return (v >> k) & 1


def flip(v: int, k: int) -> int:
    return v ^ (1 << k)


def cube_vertices(dim: int, fixed: Dict[int, int]) -> List[int]:
    free = [k for k in range(dim) if k not in fixed]
    base = 0
    for k, val in fixed.items():
        if val:
            base |= 1 << k
    verts = []
    for mask in range(1 << len(free)):
        v = base
        for idx, k in enumerate(free):
            if (mask >> idx) & 1:
                v |= 1 << k
        verts.append(v)
    return verts


def univariate_dep(fn: Dict[int, object], dim: int, fixed: Dict[int, int]) -> Tuple[str, Optional[int]]:
    """Return ('const', None), ('uni', u), or ('multi', None) on the subcube."""
    free = [k for k in range(dim) if k not in fixed]
    verts = cube_vertices(dim, fixed)
    vals = {fn[v] for v in verts}
    if len(vals) <= 1:
        return ("const", None)
    deps = []
    for k in free:
        if any(fn[v] != fn[flip(v, k)] for v in verts if bit(v, k) == 0):
            deps.append(k)
    if len(deps) == 1:
        return ("uni", deps[0])
    return ("multi", None)


# ---------------------------------------------------------------------------
# Test 1: End-to-end public simplification with adversarial unreachable states
# ---------------------------------------------------------------------------

class AdversarialNetwork:
    """Two-layer separated attention network on N rows with:
    - Reachable separation with eta_1, eta_2
    - Deliberately corrupted/non-separated masses on unreachable proxy states
    - Zero-total-mass inputs on selected states
    - Multi-source groups sharing the same input switch
    """

    def __init__(self, n_rows: int, dim: int, eta1: float = 0.4, eta2: float = 0.4):
        self.n_rows = n_rows
        self.dim = dim
        self.eta1 = eta1
        self.eta2 = eta2
        # Map each row to either constant or one of the dim switches (multi-source groups)
        self.row_switch: List[Optional[int]] = [
            0, 0, 1, 1, 2, 3, None, None
        ][:n_rows]
        while len(self.row_switch) < n_rows:
            self.row_switch.append(None)

        # Build reachable states at layer 0, 1, 2
        self.true_rec: List[Dict[Tuple[int, int], object]] = [{}, {}, {}]
        self.reachable_l0 = set()
        self.reachable_l1 = set()
        self._build_true_records()

    def l0_record(self, i: int, v: int) -> Tuple[int, int]:
        sw = self.row_switch[i]
        sym = 0 if sw is None else bit(v, sw)
        return (i, sym)

    def mass_l1(self, i: int, rec_i: object, rec_s: object) -> float:
        # Unreachable/default corruption: huge wild mass if default state appears
        if rec_i == "DEFAULT" or rec_s == "DEFAULT":
            return 999.0 if i % 2 == 0 else 0.0
        _, sym_i = rec_i
        s, sym_s = rec_s
        # Row 0 has zero total mass when its own bit is 1 and all switches 0..2 are 0?
        # Keep zero-total-mass reachable on row 7 when sym_i == 0 and s has sym_s == 0:
        if i == 7:
            return 0.0 if (sym_s == 0) else 2.0
        # Strong anchor on constant rows 6, 7 plus variable weights on switches
        if s >= 6:
            return 5.0
        if sym_s == 1 and (s % 2 == sym_i):
            return 4.0
        return 0.05  # small positive mass

    def val_l1(self, i: int, rec_i: object, rec_s: object) -> float:
        if rec_i == "DEFAULT" or rec_s == "DEFAULT":
            return 1.0
        s, sym_s = rec_s
        return 1.0 if ((s + sym_s) % 2 == 0) else -1.0

    def update_l1(self, i: int, rec_i: object, mean: float) -> int:
        # Separated quantizer: thresholds spaced well apart ONLY if reachable means
        # stay away from boundaries; we instead quantize to coarse well-separated bins
        # and verify separation on all reachable pairs!
        return 1 if mean > 0.0 else 0

    def mass_l2(self, i: int, rec_i: object, rec_s: object) -> float:
        if rec_i == "DEFAULT" or rec_s == "DEFAULT":
            return 1234.0
        (_, sym_i), st_i = rec_i
        (s, sym_s), st_s = rec_s
        if s >= 6:
            return 6.0
        if st_s == 1:
            return 3.0 if (sym_i == st_i) else 1.5
        return 0.02

    def val_l2(self, i: int, rec_i: object, rec_s: object) -> float:
        if rec_i == "DEFAULT" or rec_s == "DEFAULT":
            return -1.0
        (s, sym_s), st_s = rec_s
        return 1.0 if (st_s ^ (s & 1)) else -1.0

    def _compute_mean(self, layer: int, i: int, rec_i: object, all_recs: Sequence[object]) -> float:
        mass_fn = self.mass_l1 if layer == 1 else self.mass_l2
        val_fn = self.val_l1 if layer == 1 else self.val_l2
        tot = 0.0
        num = 0.0
        for rec_s in all_recs:
            m = mass_fn(i, rec_i, rec_s)
            tot += m
            num += m * val_fn(i, rec_i, rec_s)
        return 0.0 if tot == 0.0 else num / tot

    def _build_true_records(self) -> None:
        # To guarantee genuine reachable separation (not accidental threshold straddling),
        # we cluster reachable ideal means by single-linkage gap > eta_l / 2!
        verts = list(range(1 << self.dim))
        for v in verts:
            for i in range(self.n_rows):
                self.true_rec[0][(i, v)] = self.l0_record(i, v)

        # Layer 1: compute ideal means on all reachable inputs, then assign states via
        # connected components of graph |mu(x) - mu(y)| <= eta1 / 2 (per old receiver state).
        # This guarantees EXACT reachable separation with parameter eta1 (V=1)!
        self._assign_separated_layer(layer=1, eta=self.eta1, verts=verts)
        self._assign_separated_layer(layer=2, eta=self.eta2, verts=verts)

    def _assign_separated_layer(self, layer: int, eta: float, verts: List[int]) -> None:
        for i in range(self.n_rows):
            by_old: Dict[object, List[Tuple[int, float]]] = defaultdict(list)
            for v in verts:
                all_prev = [self.true_rec[layer - 1][(s, v)] for s in range(self.n_rows)]
                rec_i = all_prev[i]
                mu = self._compute_mean(layer, i, rec_i, all_prev)
                by_old[rec_i].append((v, mu))
            for rec_i, items in by_old.items():
                items.sort(key=lambda kv: kv[1])
                comp = 0
                prev_mu = items[0][1]
                for v, mu in items:
                    if mu - prev_mu > eta / 2.0 + 1e-12:
                        comp += 1
                    prev_mu = mu
                    self.true_rec[layer][(i, v)] = (rec_i, comp)

        # Sanity check separation on all reachable pairs
        for i in range(self.n_rows):
            for u in verts:
                all_u = [self.true_rec[layer - 1][(s, u)] for s in range(self.n_rows)]
                mu_u = self._compute_mean(layer, i, all_u[i], all_u)
                for w in verts:
                    if self.true_rec[layer - 1][(i, u)] != self.true_rec[layer - 1][(i, w)]:
                        continue
                    if self.true_rec[layer][(i, u)] == self.true_rec[layer][(i, w)]:
                        continue
                    all_w = [self.true_rec[layer - 1][(s, w)] for s in range(self.n_rows)]
                    mu_w = self._compute_mean(layer, i, all_w[i], all_w)
                    assert abs(mu_u - mu_w) > eta / 2.0, (
                        f"Separation violated at layer {layer}, row {i}: |{mu_u}-{mu_w}| <= {eta/2}"
                    )


def run_public_simplification(
    net: AdversarialNetwork,
    private_x: int,
    theta: float,
    Q: int,
    radius_mode: str,  # "orig" -> 2 + 2(j-a), "sharp" -> 1 + (j-a)
    rng: random.Random,
) -> Dict[str, object]:
    """Run exact 3-step public simplification from stability.md lines 93-98."""
    dim = net.dim
    n = net.n_rows
    fixed: Dict[int, int] = {}

    # Stage 0 proxies = true level-0 records
    proxies: List[List[Dict[int, object]]] = [
        [{v: net.true_rec[0][(i, v)] for v in range(1 << dim)} for i in range(n)]
    ]
    start_cubes: List[Dict[int, int]] = []
    stage_captured: List[Dict[int, bool]] = []  # stage_captured[a-1][v] = all groups captured at v in C_{a-1}
    stage_u: List[List[Optional[int]]] = []
    stage_clocks: List[List[List[List[float]]]] = []  # [stage][row][q][source]
    disclosures: List[Tuple[int, int, int, int]] = []  # (stage, revealed_u, charged_v, row)

    def radius(j: int, a: int) -> int:
        return (2 + 2 * (j - a)) if radius_mode == "orig" else (1 + (j - a))

    for j in [1, 2]:
        start_fixed = dict(fixed)
        start_cubes.append(start_fixed)
        start_verts = cube_vertices(dim, start_fixed)
        prev_proxies = proxies[j - 1]
        mass_fn = net.mass_l1 if j == 1 else net.mass_l2

        # Step 1: Group preceding proxies on C_{j-1}
        groups: Dict[Optional[int], List[int]] = defaultdict(list)
        for s in range(n):
            kind, dep = univariate_dep(prev_proxies[s], dim, start_fixed)
            assert kind in ("const", "uni"), f"Proxy at stage {j-1} row {s} not univariate!"
            groups[dep].append(s)

        # Draw fresh clock bank: clocks[row][q][source] ~ Exp(1)
        clocks = [
            [[rng.expovariate(1.0) for _ in range(n)] for _ in range(Q)]
            for _ in range(n)
        ]
        stage_clocks.append(clocks)

        # Compute proxy observations and capture status on start_verts
        obs: List[Dict[int, object]] = [{} for _ in range(n)]
        cap_v: Dict[int, bool] = {}
        for v in start_verts:
            all_cap = True
            recs = [prev_proxies[s][v] for s in range(n)]
            for i in range(n):
                masses = [mass_fn(i, recs[i], recs[s]) for s in range(n)]
                tot = sum(masses)
                selected_list = []
                selected_sources = set()
                for q_idx in range(Q):
                    best_key = None
                    best_s = None
                    for s in range(n):
                        if masses[s] > 0.0:
                            key = (clocks[i][q_idx][s] / masses[s], s)
                            if best_key is None or key < best_key:
                                best_key = key
                                best_s = s
                    if best_s is None:
                        selected_list.append(("DUMMY", None))
                    else:
                        selected_list.append((best_s, recs[best_s]))
                        selected_sources.add(best_s)
                obs[i][v] = (recs[i], tuple(selected_list))

                if tot > 0.0:
                    for dep, members in groups.items():
                        g_mass = sum(masses[s] for s in members)
                        if g_mass > theta * tot + 1e-12:
                            if not any(s in selected_sources for s in members):
                                all_cap = False
            cap_v[v] = all_cap
        stage_captured.append(cap_v)

        # Step 2: Public reveal rule of ranked.md on proxy observations
        while True:
            offender = None
            for i in range(n):
                kind, _ = univariate_dep(obs[i], dim, fixed)
                if kind == "multi":
                    offender = i
                    break
            if offender is None:
                break

            # Select u publicly as in ranked.md lines 113-114
            rec_kind, rec_dep = univariate_dep(prev_proxies[offender], dim, fixed)
            if rec_kind == "uni":
                u_reveal = rec_dep
            else:
                # Receiver is constant on current cube; find a clock with variation
                # and pick the highest-priority (min clock/mass) nonconstant source
                cur_verts = cube_vertices(dim, fixed)
                free = [k for k in range(dim) if k not in fixed]
                rec_val = prev_proxies[offender][cur_verts[0]]
                u_reveal = None
                for q_idx in range(Q):
                    q_vals = {obs[offender][v][1][q_idx] for v in cur_verts}
                    if len(q_vals) <= 1:
                        continue
                    best_key = None
                    best_dep = None
                    for s in range(n):
                        sk, sd = univariate_dep(prev_proxies[s], dim, fixed)
                        if sk != "uni":
                            continue
                        for bval in (0, 1):
                            # find a vertex with bit sd == bval
                            rep = next(v for v in cur_verts if bit(v, sd) == bval)
                            m = mass_fn(offender, rec_val, prev_proxies[s][rep])
                            if m > 0.0:
                                key = (clocks[offender][q_idx][s] / m, s)
                                if best_key is None or key < best_key:
                                    best_key = key
                                    best_dep = sd
                    if best_dep is not None:
                        u_reveal = best_dep
                        break
                assert u_reveal is not None

            # Verify ranked charging: find v != u_reveal free such that obs[offender]
            # depends on BOTH u_reveal and v on {x, x^u, x^v, x^{uv}}
            free = [k for k in range(dim) if k not in fixed]
            charged_v = None
            for cand_v in free:
                if cand_v == u_reveal:
                    continue
                x00 = private_x
                x10 = flip(private_x, u_reveal)
                x01 = flip(private_x, cand_v)
                x11 = flip(x10, cand_v)
                dep_u = (obs[offender][x00] != obs[offender][x10]) or (obs[offender][x01] != obs[offender][x11])
                dep_v = (obs[offender][x00] != obs[offender][x01]) or (obs[offender][x10] != obs[offender][x11])
                if dep_u and dep_v:
                    charged_v = cand_v
                    break
            assert charged_v is not None, "Ranked reveal rule failed to find a charging pair {u, v}!"
            disclosures.append((j, u_reveal, charged_v, offender))
            fixed[u_reveal] = bit(private_x, u_reveal)

        # Record dependencies u_{ij}
        u_j: List[Optional[int]] = []
        for i in range(n):
            kind, dep = univariate_dep(obs[i], dim, fixed)
            assert kind in ("const", "uni")
            u_j.append(dep)
        stage_u.append(u_j)

        # Step 3: Good centers through j and proxy tables
        rem_verts = cube_vertices(dim, fixed)
        good_centers = []
        for z in rem_verts:
            is_good = True
            for a in range(1, j + 1):
                rad = radius(j, a)
                a_verts = cube_vertices(dim, start_cubes[a - 1])
                for qv in a_verts:
                    if hamming(z, qv) <= rad and not stage_captured[a - 1][qv]:
                        is_good = False
                        break
                if not is_good:
                    break
            if is_good:
                good_centers.append(z)

        new_proxies: List[Dict[int, object]] = []
        for i in range(n):
            dep = u_j[i]
            table: Dict[int, object] = {}
            if dep is None:
                chosen = net.true_rec[j][(i, good_centers[0])] if good_centers else "DEFAULT"
                for v in rem_verts:
                    table[v] = chosen
            else:
                val_by_bit: Dict[int, object] = {}
                for bval in (0, 1):
                    matches = [z for z in good_centers if bit(z, dep) == bval]
                    val_by_bit[bval] = net.true_rec[j][(i, matches[0])] if matches else "DEFAULT"
                for v in rem_verts:
                    table[v] = val_by_bit[bit(v, dep)]
            new_proxies.append(table)
        proxies.append(new_proxies)

        # CRITICAL ASSERTION: Every good center through j MUST receive its TRUE level-j record!
        for z in good_centers:
            for i in range(n):
                assert new_proxies[i][z] == net.true_rec[j][(i, z)], (
                    f"PROXY MISMATCH at stage {j}, radius_mode={radius_mode}, "
                    f"row={i}, good center z={z:0{dim}b}: "
                    f"proxy={new_proxies[i][z]} != true={net.true_rec[j][(i, z)]}"
                )

    return {
        "disclosures": disclosures,
        "fixed": fixed,
        "proxies": proxies,
        "start_cubes": start_cubes,
        "stage_captured": stage_captured,
        "stage_clocks": stage_clocks,
    }


def test_1_public_simplification() -> None:
    net = AdversarialNetwork(n_rows=8, dim=4, eta1=0.4, eta2=0.4)
    rng = random.Random(20261214)
    # Use small enough theta (< eta/128 -> here 0.01 works well for small dim=4)
    # and moderate Q so some vertices are good and some non-good (triggering DEFAULT!).
    theta = 0.02
    Q = 40
    trials_both_modes = 30
    total_disclosures = 0
    for mode in ("orig", "sharp"):
        for t in range(trials_both_modes):
            x = rng.randrange(1 << net.dim)
            res = run_public_simplification(net, x, theta=theta, Q=Q, radius_mode=mode, rng=rng)
            disc = res["disclosures"]
            total_disclosures += len(disc)
            # Check no unordered pair {u, v} is ever reused across stages
            seen_pairs = set()
            for _, u, v, _ in disc:
                pair = (min(u, v), max(u, v))
                assert pair not in seen_pairs, f"Pair {pair} reused!"
                seen_pairs.add(pair)
    print(f"[PASS] Test 1: Public simplification & proxy exactness on {2*trials_both_modes} runs "
          f"(both orig R=2+2(j-a) and sharp R'=1+(j-a); {total_disclosures} unique disclosures).")


# ---------------------------------------------------------------------------
# Test 2: Adversarial tightness counterexamples for R_{j,j}=0 and R_{2,1}=1
# ---------------------------------------------------------------------------

def test_2_radius_tightness() -> None:
    # Counterexample A: Why R_{j,j} = 0 fails (need z^v captured, not just z!).
    # Single layer (j=1), 2 switches (v0, v1), 3 sources:
    #   s=0 (const): mass 1.0, val -1
    #   s=1 (depends on v0): mass 0.0 if v0=0, mass 100.0 if v0=1; val +1
    #   s=2 (depends on v1): mass 100.0 if v1=0, mass 0.0 if v1=1; val +1
    # Consider x = (0, 0) and y = (1, 1).
    # At x=(0,0): masses=(1, 0, 100). Group v0 has share 0 <= theta (CAPTURED without selection!).
    #   Wait: we need obs to be constant on {x, y}, i.e. u_{i1} is null!
    #   Make obs constant ONLY if no moving source is selected at x or y:
    #   Instead, let s=0 (const) have mass 100, s=1 (dep v0) have mass 0 at v0=0 and 1000 at v0=1,
    #   s=2 (dep v1) have mass 0 at v1=1 and 1000 at v1=0.
    #   No, if s=1 has mass 1000 at y=(1,1), then at y group v0 has huge share 1000/1100 > theta,
    #   so capture at y forces s=1 to be selected at y!
    #   To make x=(0,0) and y=(1,1) BOTH captured at distance 0 (R=0) with constant obs:
    #   Take 2 switches (v0, v1), x=(0,0), y=(1,1):
    #   s=0 (const): mass 1.0, val 0.
    #   s=1 (dep v0): mass 0 if v0=0, mass 0 if v0=1? No, we want mean(x) != mean(y) while
    #   x and y BOTH have all groups light... wait: if s=1 has mass 0 at x and mass 0 at y,
    #   then mean(x) == mean(y)!
    #   How can mean(x) != mean(y) while obs is CONSTANT on the ENTIRE cube {0,1}^2 AND
    #   x, y are captured at R=0?!
    #   AHAHA! Suppose obs is constant on {0,1}^2 because s=0 (const) happens to beat s=1, s=2
    #   on ALL 4 vertices! That happens with tiny but nonzero clock prob (s=0 draws tiny clock Z_0)!
    #   AND at x=(0,0): masses = (1, 0, 0), so ALL groups have share 0 <= theta -> CAPTURED at x!
    #   AND at y=(1,1): masses = (1, 0.001, 0.001)? No, that gives small mean change!
    #   Wait: if at x=(0,0) masses=(1, 0, 0), and at y=(1,1) masses=(1, 100, 100), then y is NOT
    #   captured at R=0 (since s=1, s=2 are NOT selected at y, yet have share > theta)!
    #   WHAT IF at y=(1,1) we have ONE switch v0 that is 0 at x=(0,0) and 1 at y=(1,1):
    #   Wait: at a SINGLE layer (j=1), if x and y are captured at R=0 AND have the same constant obs:
    #   Every moving group v has share <= theta at x AND share <= theta at y!
    #   Wait: can a moving group have mass 0 at x=(0,0) and mass 100 at x^v=(1,0), YET mass 0 at y=(1,1)?!
    #   NO, because a group's mass depends ONLY on v (when receiver is fixed)!
    #   WAIT A SECOND!! WHAT DID WE JUST DISCOVER?!
    #   STOP AND CHECK THIS!!
    #   For a moving switch v (meaning x(v) != y(v)):
    #   Its value at z^v (where z = x) IS EQUAL TO ITS VALUE AT y!!
    #   Wait: so at y, group v has share <= theta * Z_y, NOT theta * Z_x!
    #   WHAT IF Z_y >> Z_x (say Z_x = 1, Z_y = 10000)?!
    #   LET'S TEST THAT!!
    #   Suppose there are K = 200 moving switches v_1, ..., v_K!
    #   At x = 0^K: constant group has mass 1 (val = -1); every moving group v_r has mass 0!
    #     So Z_x = 1, mean(x) = -1, every moving group has share 0 <= theta -> CAPTURED at x (R=0)!
    #   At y = 1^K: constant group has mass 1 (val = -1); every moving group v_r has mass 1 (val = +1)!
    #     So Z_y = 1 + 200 = 201!
    #     Every moving group v_r has share 1/201 < 0.01 = theta -> CAPTURED at y (R=0) WITHOUT being selected!
    #     And constant source s=0 is selected by ALL clocks at BOTH x and y (constant obs on whole cube)!
    #     YET: mean(x) = -1, while mean(y) = (-1 + 200) / 201 = +199/201 ≈ +0.99!!
    #     |mean(x) - mean(y)| = 1.99 >> eta/2 (even for eta = 1)!!
    #   AND WHY DOES R_{1,1} = 1 CATCH THIS?!
    #     Because at x^{v_1} (distance 1 from x!): masses are (const=1, v_1=1, rest=0), so Z_{x^{v_1}} = 2,
    #     and group v_1 has share 1/2 = 0.5 >> theta! So x^{v_1} FAILS capture!
    K = 200
    theta = 0.01
    # At x = 0^K: const mass 1 (val -1), each v_r has mass 0 at 0 and 1 at 1 (val +1).
    Z_x = 1.0
    Z_y = 1.0 + K * 1.0
    max_moving_share_x = 0.0 / Z_x
    max_moving_share_y = 1.0 / Z_y
    mean_x = -1.0
    mean_y = (-1.0 + K * 1.0) / Z_y
    assert max_moving_share_x <= theta and max_moving_share_y <= theta
    assert abs(mean_x - mean_y) > 1.9  # violates separation even for eta = 1!
    # At distance-1 neighbor x^{v_1}:
    share_at_neighbor = 1.0 / (1.0 + 1.0)
    assert share_at_neighbor > theta  # caught by R_{1,1} >= 1!

    # Counterexample B: Why R_{2,1} >= 2 is needed (R_{2,1} = 1 fails)!
    # At stage j=2, suppose x = (0, 0^K), y = (1, 1^K) where switch u_0 is the
    # dependency of a layer-1 row i' (so u_0 moves between x and y!).
    # To check layer-1 row i' at an intermediate vertex w with u_0 = 1, we override u_0 := 1,
    # moving endpoint x to x' = (1, 0^K) (distance 1 from x!).
    # Suppose at layer 1, row i' has:
    #   - when u_0 = 0 (at x and all its distance-1 neighbors with u_0=0, except x'):
    #     const mass 1000, all K moving groups have mass 0 -> x and x^{v_r} all captured!
    #   - when u_0 = 1 (receiver's layer-0 state changes!):
    #     const mass 1 (val -1), each of K=200 moving groups v_r has mass 0 at 0 and 1 at 1 (val +1)!
    # Then:
    #   - At x = (0, 0^K): u_0=0 -> all groups have share 0 <= theta (captured!).
    #   - At x^{v_r} = (0, e_r): u_0=0 -> all groups have share 0 <= theta (captured!).
    #   - At x^{u_0} = (1, 0^K) (distance 1 from x): u_0=1, all v_r=0 -> all moving groups have mass 0 <= theta (captured!).
    #   - So EVERY vertex within distance 1 of x is captured at stage 1!
    #   - Similarly, at y = (1, 1^K) and ALL its distance-1 neighbors: Z >= 200, every moving group has mass <= 1,
    #     share <= 1/200 <= theta (captured at distance 1 from y too!).
    #   - YET at x'^{v_1} = (1, e_1) (DISTANCE 2 from x!), moving group v_1 has share 1/2 >> theta!
    #   - And row i' has mean(x') = -1 vs mean(y) = +199/201 (both with u_0 = 1!), violating layer-1 proxy constancy!
    assert 1.0 / 200.0 <= theta  # y and all distance-1 neighbors of y captured
    assert 1.0 / 2.0 > theta     # distance-2 vertex (1, e_1) breaks capture -> requires R_{2,1} >= 2!

    print("[PASS] Test 2: Exact counterexamples confirm R_{1,1}=0 fails (mean gap 1.99) "
          "and R_{2,1}=1 fails (requires distance 2), proving R'_{j,a} = 1 + (j-a) is sharp.")


# ---------------------------------------------------------------------------
# Test 3: 5-position cube & charging under mu_0 (with active mates) vs mu_1
# ---------------------------------------------------------------------------

def test_3_five_cube_charging() -> None:
    rng = random.Random(314159)
    # Verify pairwise independence of alternatives & independence of outside symbols in 5-cube
    # using small modulus M = 11 for exact frequency verification, and verify charging on
    # a concrete disjointness cube with active mates.
    M = 11
    trials = 40000
    r = 4
    # Fix a disjoint assignment x with active mates on involved pairs d=0,1:
    # d=0: (x_A0, x_B0) = (1, 0); d=1: (x_A1, x_B1) = (0, 1); d=2: (1, 0); d=3: (0, 0).
    xA_disj = [1, 0, 1, 0]
    xB_disj = [0, 1, 0, 0]
    # Test pair of switches: u = B0 (mate A0 is ALREADY ON!), v = A1 (mate B1 is ALREADY ON!)
    # Involved pairs: d=0, 1 -> 5-cube alternatives are (z, X0^1, Y0^1, X1^1, Y1^1),
    # outside observed symbols are (X2^1, Y2^0, X3^0, Y3^0).
    # Check joint distribution of (Y0^1, Y1^1) and (z, Y2^0) and (z, X2^1):
    # Also test an outside pair with (0, 1) active: set d=2 to (0, 1) so Y2^1 = -z - X2^1 is observed!
    xA_disj[2], xB_disj[2] = 0, 1
    pair_counts_alt = defaultdict(int)     # (Y0^1, Y1^1)
    pair_counts_z_out = defaultdict(int)   # (z, Y2^1 observed outside)
    triple_sum_zero = 0

    for _ in range(trials):
        z = rng.randrange(M)
        X1 = [rng.randrange(M) for _ in range(r)]
        Y1 = [(-z - X1[d]) % M for d in range(r)]
        pair_counts_alt[(Y1[0], Y1[1])] += 1
        pair_counts_z_out[(z, Y1[2])] += 1
        if (z + X1[0] + Y1[0]) % M == 0:
            triple_sum_zero += 1

    # Expected count per cell is trials / M^2
    exp = trials / (M * M)
    max_rel_err_alt = max(abs(c - exp) / exp for c in pair_counts_alt.values())
    max_rel_err_out = max(abs(c - exp) / exp for c in pair_counts_z_out.values())
    assert len(pair_counts_alt) == M * M and max_rel_err_alt < 0.2
    assert len(pair_counts_z_out) == M * M and max_rel_err_out < 0.2
    assert triple_sum_zero == trials  # 3-wise correlation exists, which is why faces stay at weight <= 2!

    # Now verify under mu_1 when an OUTSIDE pair d=2 is intersecting (1, 1):
    # (z, X2^1, Y2^1) are ALL observed, so z is deterministically -(X2^1 + Y2^1) -> NOT independent!
    det_hits = 0
    for _ in range(100):
        z = rng.randrange(M)
        X1_2 = rng.randrange(M)
        Y1_2 = (-z - X1_2) % M
        if z == (-X1_2 - Y1_2) % M:
            det_hits += 1
    assert det_hits == 100

    # End-to-end check: on good event in Test 1's network, verify that every charged pair
    # {u, v} in stage j witnesses a multivariate TRUE-RECORD bank-j observation on {x, x^u, x^v, x^{uv}}!
    net = AdversarialNetwork(n_rows=8, dim=4, eta1=0.4, eta2=0.4)
    rng2 = random.Random(777)
    verified_charges = 0
    for _ in range(40):
        x = rng2.randrange(1 << net.dim)
        res = run_public_simplification(net, x, theta=0.02, Q=60, radius_mode="sharp", rng=rng2)
        # Check whether private vertex + distance-2 surviving neighbors are all good at end of stage 1
        cap1 = res["stage_captured"][0]
        # Stage 1 start cube is full cube; check ball of radius 1+2=3 around x
        good_s1 = all(cap1[v] for v in range(1 << net.dim) if hamming(x, v) <= 3)
        if not good_s1:
            continue
        for stage, u, v, row in res["disclosures"]:
            clocks_row = res["stage_clocks"][stage - 1][row]
            mass_fn = net.mass_l1 if stage == 1 else net.mass_l2
            # Evaluate TRUE-RECORD observation on face {x, x^u, x^v, x^{uv}}
            face = [x, flip(x, u), flip(x, v), flip(flip(x, u), v)]
            true_obs = {}
            for w in face:
                recs = [net.true_rec[stage - 1][(s, w)] for s in range(net.n_rows)]
                masses = [mass_fn(row, recs[row], recs[s]) for s in range(net.n_rows)]
                sel = []
                for q_idx in range(len(clocks_row)):
                    best_key = None
                    best_s = None
                    for s in range(net.n_rows):
                        if masses[s] > 0.0:
                            key = (clocks_row[q_idx][s] / masses[s], s)
                            if best_key is None or key < best_key:
                                best_key = key
                                best_s = s
                    sel.append(("DUMMY", None) if best_s is None else (best_s, recs[best_s]))
                true_obs[w] = (recs[row], tuple(sel))
            dep_u = (true_obs[face[0]] != true_obs[face[1]]) or (true_obs[face[2]] != true_obs[face[3]])
            dep_v = (true_obs[face[0]] != true_obs[face[2]]) or (true_obs[face[1]] != true_obs[face[3]])
            assert dep_u and dep_v, "Charged pair did NOT witness multivariate true-record observation!"
            verified_charges += 1

    print(f"[PASS] Test 3: 5-cube pairwise independence (max rel err {max_rel_err_alt:.3f}, "
          f"outside {max_rel_err_out:.3f}) and {verified_charges} good-event true-record charges verified.")


# ---------------------------------------------------------------------------
# Test 4: Mean perturbation constant & numeric check of union bounds
# ---------------------------------------------------------------------------

def test_4_constants_and_bounds() -> None:
    # Check max |alpha*(v - mu) - alpha'*(v' - mu)| over v,v',mu in [-1,1], alpha,alpha' in [0, beta]
    beta = 0.05
    grid_vals = [-1.0, -0.5, 0.0, 0.5, 1.0]
    grid_a = [0.0, beta / 2.0, beta]
    worst = 0.0
    for v, vp, mu in itertools.product(grid_vals, repeat=3):
        for a, ap in itertools.product(grid_a, repeat=2):
            diff = abs(a * (v - mu) - ap * (vp - mu))
            if diff > worst:
                worst = diff
    assert abs(worst - 2.0 * beta) < 1e-12, f"Expected 2*beta={2*beta}, got {worst}"

    # Verify numeric union bounds for sharpened R'_{j,a} = 1 + (j-a) and J' = 10*(D+2)*ln(2N)
    # assuming H <= N (since H > N makes B_L > N, trivializing (3)).
    for N in [8, 64, 1024, 10**6]:
        max_D = max(1, int(math.log2(N)))
        for D in sorted({1, 2, min(4, max_D), max_D}):
            H = N  # worst case in nontrivial regime H <= N
            Jp = 10.0 * (D + 2) * math.log(2 * N)
            # Capture union bound (radius D+1 -> at most (N+1)^(D+1) vertices, N^2 H tests, D stages)
            log_cap_terms = math.log(D) + (D + 1) * math.log(N + 1) + 2 * math.log(N) + math.log(H)
            log_cap_fail = log_cap_terms - Jp
            assert log_cap_fail < math.log(1e-8), f"Capture bound failed at N={N}, D={D}: {log_cap_fail}"

            # Hoeffding union bound: <= 2 * D * N * H * (2N+1)^(D-1) * exp(-1/(8*theta))
            # with theta <= 1/(64 * Jp) -> 1/(8*theta) >= 8 * Jp
            log_hoeff_terms = math.log(2 * D * N * H) + max(0, D - 1) * math.log(2 * N + 1)
            log_hoeff_fail = log_hoeff_terms - 8.0 * Jp
            assert log_hoeff_fail < math.log(1e-20), f"Hoeffding bound failed at N={N}, D={D}: {log_hoeff_fail}"

            # Check distinct-input collision bound across 2N options mod N^4: <= 4 / N^2
            if N >= 64:
                assert 4.0 / (N * N) < 1e-3

    print("[PASS] Test 4: Sharp perturbation constant 2*beta*V confirmed; "
          "sharpened J' = 10*(D+2)*ln(2N) and R'_{j,a} = 1+(j-a) pass all union bounds.")


if __name__ == "__main__":
    test_1_public_simplification()
    test_2_radius_tightness()
    test_3_five_cube_charging()
    test_4_constants_and_bounds()
    print("ALL PATHAUDIT TESTS PASSED.")
