"""Stdlib-only Label Leakage Audit Suite for CacheControl.

Quantitatively probes three classes of label leakage in late 3SUM/Match3 data:
  1. Target-only statistics (mod-2/4/12 residues, quantile histogram, low Fourier).
  2. Single-row context-only statistics (distinct count, max multiplicity,
     even-fraction, mean/std/min/max, modular sum).
  3. Joint (X, t) low-order and unary shortcuts (Cauchy-Schwarz parity
     convolution interaction, t in X, -t in X, 2x + t == 0, 3x == t, nearest
     circular distance, and a combined out-of-fold logistic regression probe).

All predictive probes use 5-fold cross-validation grouped by ``pair_id`` so
matched pairs are never split across train and test folds. Also reports exact
structural invariants (residue TV distances, single-witness rate, witness
position uniformity, and witness-vs-background multiplicity ratio).
"""

from __future__ import annotations

import math
from collections import Counter, defaultdict
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

from .dataset import (
    BenchmarkConfig,
    BenchmarkExample,
    generate_matched_split,
    generate_naive_leaky_split,
)


@dataclass(frozen=True)
class ProbeResult:
    """Out-of-fold accuracy and matched-pair accuracy of a single leakage probe."""

    name: str
    category: str  # 'target_only' | 'single_row' | 'joint_unary'
    bal_acc: float
    pair_exact_acc: float
    advantage_over_chance: float  # bal_acc - 0.5


@dataclass(frozen=True)
class LeakageAuditReport:
    """Complete leakage audit summary for a dataset of BenchmarkExamples."""

    dataset_name: str
    num_examples: int
    num_pairs: int
    probes: Tuple[ProbeResult, ...]
    max_probe_bal_acc: float
    max_probe_name: str
    max_pair_exact_acc: float
    residue_tv_mod2: float
    residue_tv_mod4: float
    residue_tv_mod12: float
    matched_context_rate: float
    exact_single_witness_rate: float
    witness_pos_chi2_reduced: float  # chi2 / (n - 1); ~1.0 under uniform positions
    witness_mult_vs_bg_ratio: float  # ~1.0 under multiplicity-independent planting


# ---------------------------------------------------------------------------
# Pure-stdlib grouped CV helpers and L2-regularized logistic regression
# ---------------------------------------------------------------------------


def _circular_min_dist(val: int, seq: Sequence[int], modulus: int) -> float:
    """Normalized minimum circular distance min_i d_{Z_M}(val, x_i) / (M / 2)."""
    half = modulus / 2.0
    best = modulus
    v = val % modulus
    for x in seq:
        diff = abs(v - (x % modulus))
        cd = diff if diff <= modulus - diff else (modulus - diff)
        if cd < best:
            best = cd
            if best == 0:
                break
    return float(best) / max(1.0, half)


def _extract_feature_dict(ex: BenchmarkExample) -> Dict[str, float]:
    """Extract target-only, single-row, and joint/unary scalar features."""
    x = ex.context
    n = len(x)
    m = ex.modulus
    mf = float(m)
    t = ex.target % m
    neg_t = (-t) % m

    counts = Counter(v % m for v in x)
    uniq = list(counts.keys())
    uniq_set = set(uniq)
    d = len(uniq)
    max_mult = max(counts.values()) if counts else 0

    even_cnt = sum(1 for v in x if (v & 1) == 0)
    even_frac = even_cnt / float(n)
    mean_norm = sum(v / mf for v in x) / float(n)
    var_norm = sum(((v / mf) - mean_norm) ** 2 for v in x) / float(n)
    std_norm = math.sqrt(var_norm)
    mod_sum_norm = (sum(x) % m) / mf
    min_norm = min(x) / mf
    max_norm = max(x) / mf

    t_norm = t / mf
    t_mod2 = float(t % 2)
    t_is_even = 1.0 if (t % 2 == 0) else -1.0
    # Cauchy-Schwarz parity convolution signal:
    # Pr[x_a + x_b even] = 0.5 + 2*(even_frac - 0.5)^2 >= 0.5.
    cs_even_excess = (2.0 * (even_frac - 0.5)) ** 2
    cs_interaction = cs_even_excess * t_is_even

    t_in_x = 1.0 if t in uniq_set else 0.0
    neg_t_in_x = 1.0 if neg_t in uniq_set else 0.0
    has_self2 = 1.0 if any((2 * u + t) % m == 0 for u in uniq) else 0.0
    has_self3 = (
        1.0
        if (ex.task == "sum3_target" and any((3 * u) % m == t for u in uniq))
        else 0.0
    )

    d_t = _circular_min_dist(t, uniq, m)
    d_neg_t = _circular_min_dist(neg_t, uniq, m)

    feats: Dict[str, float] = {
        # Target-only
        "t_norm": t_norm,
        "t_mod2": t_mod2,
        "t_mod3": float(t % 3) / 2.0,
        "t_mod4": float(t % 4) / 3.0,
        # Single-row context-only
        "row_d": float(d) / float(n),
        "row_max_mult": float(max_mult) / float(n),
        "row_even_frac": even_frac,
        "row_mean": mean_norm,
        "row_std": std_norm,
        "row_mod_sum": mod_sum_norm,
        "row_min": min_norm,
        "row_max": max_norm,
        # Joint / unary
        "cs_interaction": cs_interaction,
        "unary_t_in_x": t_in_x,
        "unary_neg_t_in_x": neg_t_in_x,
        "unary_self2": has_self2,
        "unary_self3": has_self3,
        "dist_t": d_t,
        "dist_neg_t": d_neg_t,
    }
    for k in (1, 2, 3, 4):
        ang = 2.0 * math.pi * float((t * k) % m) / mf
        feats[f"t_cos_{k}"] = math.cos(ang)
        feats[f"t_sin_{k}"] = math.sin(ang)
    return feats


def _sigmoid(z: float) -> float:
    if z >= 0.0:
        ez = math.exp(-min(z, 60.0))
        return 1.0 / (1.0 + ez)
    ez = math.exp(max(z, -60.0))
    return ez / (1.0 + ez)


def _fit_logistic_l2(
    xs: Sequence[Sequence[float]],
    ys: Sequence[int],
    l2: float = 1e-2,
    steps: int = 80,
    lr: float = 0.5,
) -> Tuple[List[float], float, List[float], List[float]]:
    """Standardize features and fit L2-regularized logistic regression via GD."""
    n = len(xs)
    d = len(xs[0])
    means = [0.0] * d
    stds = [1.0] * d
    for j in range(d):
        mu = sum(row[j] for row in xs) / float(n)
        means[j] = mu
        var = sum((row[j] - mu) ** 2 for row in xs) / float(n)
        s = math.sqrt(var)
        stds[j] = s if s > 1e-12 else 1.0

    z_rows = [[(row[j] - means[j]) / stds[j] for j in range(d)] for row in xs]
    w = [0.0] * d
    b = 0.0
    inv_n = 1.0 / float(n)

    for _ in range(steps):
        gw = [l2 * wj for wj in w]
        gb = 0.0
        for row, y in zip(z_rows, ys):
            dot = b
            for j in range(d):
                dot += w[j] * row[j]
            err = _sigmoid(dot) - float(y)
            gb += err
            for j in range(d):
                gw[j] += err * row[j]
        for j in range(d):
            w[j] -= lr * (gw[j] * inv_n)
        b -= lr * (gb * inv_n)

    return w, b, means, stds


def _predict_logistic(
    xs: Sequence[Sequence[float]],
    w: Sequence[float],
    b: float,
    means: Sequence[float],
    stds: Sequence[float],
) -> List[int]:
    preds: List[int] = []
    d = len(w)
    for row in xs:
        dot = b
        for j in range(d):
            dot += w[j] * ((row[j] - means[j]) / stds[j])
        preds.append(1 if dot >= 0.0 else 0)
    return preds


def _eval_predictions(
    examples: Sequence[BenchmarkExample],
    preds: Sequence[int],
) -> Tuple[float, float]:
    """Compute (balanced_accuracy, matched_pair_exact_accuracy)."""
    tp = tn = fp = fn = 0
    by_pair: Dict[int, List[bool]] = defaultdict(list)
    for ex, pred in zip(examples, preds):
        y = 1 if ex.label else 0
        ok = pred == y
        by_pair[ex.pair_id].append(ok)
        if y == 1:
            if pred == 1:
                tp += 1
            else:
                fn += 1
        else:
            if pred == 0:
                tn += 1
            else:
                fp += 1
    pos_rec = tp / float(tp + fn) if (tp + fn) > 0 else 0.5
    neg_rec = tn / float(tn + fp) if (tn + fp) > 0 else 0.5
    bal_acc = 0.5 * (pos_rec + neg_rec)
    valid_pairs = [flags for flags in by_pair.values() if len(flags) == 2]
    pair_acc = (
        sum(1 for flags in valid_pairs if all(flags)) / float(len(valid_pairs))
        if valid_pairs
        else 0.0
    )
    return bal_acc, pair_acc


def _group_folds(
    examples: Sequence[BenchmarkExample], num_folds: int = 5
) -> List[int]:
    """Assign each example to a fold index purely by pair_id (never splits a pair)."""
    unique_pids = sorted({ex.pair_id for ex in examples})
    pid_to_fold = {pid: idx % num_folds for idx, pid in enumerate(unique_pids)}
    return [pid_to_fold[ex.pair_id] for ex in examples]


def _cv_discrete_bayes(
    examples: Sequence[BenchmarkExample],
    keys: Sequence[Tuple[int, ...]],
    folds: Sequence[int],
    num_folds: int = 5,
) -> Tuple[float, float]:
    """Out-of-fold empirical Bayes classifier on a discrete key tuple."""
    n = len(examples)
    oof_preds = [0] * n
    for f in range(num_folds):
        pos_cnt: Counter[Tuple[int, ...]] = Counter()
        tot_cnt: Counter[Tuple[int, ...]] = Counter()
        for i in range(n):
            if folds[i] == f:
                continue
            k = keys[i]
            tot_cnt[k] += 1
            if examples[i].label:
                pos_cnt[k] += 1
        for i in range(n):
            if folds[i] != f:
                continue
            k = keys[i]
            tc = tot_cnt[k]
            if tc == 0:
                oof_preds[i] = 0
            else:
                # Strict > 0.5 tie-break to 0 (no artificial positive bias).
                oof_preds[i] = 1 if (2 * pos_cnt[k] > tc) else 0
    return _eval_predictions(examples, oof_preds)


def _cv_logistic_probe(
    examples: Sequence[BenchmarkExample],
    feat_dicts: Sequence[Dict[str, float]],
    feat_names: Sequence[str],
    folds: Sequence[int],
    num_folds: int = 5,
) -> Tuple[float, float]:
    """Out-of-fold L2 logistic regression probe on selected feature names."""
    n = len(examples)
    oof_preds = [0] * n
    for f in range(num_folds):
        x_tr: List[List[float]] = []
        y_tr: List[int] = []
        x_va: List[List[float]] = []
        va_idx: List[int] = []
        for i in range(n):
            row = [feat_dicts[i][fn] for fn in feat_names]
            if folds[i] == f:
                x_va.append(row)
                va_idx.append(i)
            else:
                x_tr.append(row)
                y_tr.append(1 if examples[i].label else 0)
        if not x_va or not x_tr:
            continue
        w, b, mu, sd = _fit_logistic_l2(x_tr, y_tr)
        preds_va = _predict_logistic(x_va, w, b, mu, sd)
        for idx_i, p in zip(va_idx, preds_va):
            oof_preds[idx_i] = p
    return _eval_predictions(examples, oof_preds)


def _residue_tv(examples: Sequence[BenchmarkExample], g: int) -> float:
    """Exact total variation distance between P(t mod g | y=1) and P(t mod g | y=0)."""
    c_pos: Counter[int] = Counter()
    c_neg: Counter[int] = Counter()
    n_pos = n_neg = 0
    for ex in examples:
        r = (ex.target % ex.modulus) % g
        if ex.label:
            c_pos[r] += 1
            n_pos += 1
        else:
            c_neg[r] += 1
            n_neg += 1
    if n_pos == 0 or n_neg == 0:
        return 0.0
    tv = 0.0
    for r in range(g):
        tv += abs(c_pos[r] / float(n_pos) - c_neg[r] / float(n_neg))
    return 0.5 * tv


def audit_split_leakage(
    examples: Sequence[BenchmarkExample],
    dataset_name: str = "split",
    num_folds: int = 5,
) -> LeakageAuditReport:
    """Run the full target-only, single-row, joint, and structural leakage audit."""
    if not examples:
        raise ValueError("Cannot audit an empty dataset")

    folds = _group_folds(examples, num_folds=num_folds)
    feat_dicts = [_extract_feature_dict(ex) for ex in examples]
    probes: List[ProbeResult] = []

    def add_probe(name: str, category: str, ba: float, pa: float) -> None:
        probes.append(
            ProbeResult(
                name=name,
                category=category,
                bal_acc=ba,
                pair_exact_acc=pa,
                advantage_over_chance=ba - 0.5,
            )
        )

    # 1. Target-only probes
    for g in (2, 4, 12):
        keys = [((ex.target % ex.modulus) % g,) for ex in examples]
        ba, pa = _cv_discrete_bayes(examples, keys, folds, num_folds)
        add_probe(f"target_mod{g}", "target_only", ba, pa)

    q_keys = [(min(15, int(16 * (ex.target % ex.modulus) / ex.modulus)),) for ex in examples]
    ba, pa = _cv_discrete_bayes(examples, q_keys, folds, num_folds)
    add_probe("target_quantile_16", "target_only", ba, pa)

    fourier_cols = [
        f"t_{fn}_{k}" for k in (1, 2, 3, 4) for fn in ("cos", "sin")
    ]
    ba, pa = _cv_logistic_probe(examples, feat_dicts, fourier_cols, folds, num_folds)
    add_probe("target_fourier_low", "target_only", ba, pa)

    # 2. Single-row (context-only) probes
    for col, pname in (
        ("row_d", "row_distinct_count"),
        ("row_max_mult", "row_max_mult"),
        ("row_even_frac", "row_even_frac"),
    ):
        ba, pa = _cv_logistic_probe(examples, feat_dicts, [col], folds, num_folds)
        add_probe(pname, "single_row", ba, pa)

    row_all_cols = [
        "row_d",
        "row_max_mult",
        "row_even_frac",
        "row_mean",
        "row_std",
        "row_mod_sum",
        "row_min",
        "row_max",
    ]
    ba, pa = _cv_logistic_probe(examples, feat_dicts, row_all_cols, folds, num_folds)
    add_probe("row_summary_all", "single_row", ba, pa)

    # 3. Joint (X, t) and unary shortcut probes
    ba, pa = _cv_logistic_probe(
        examples, feat_dicts, ["t_mod2", "row_even_frac", "cs_interaction"], folds, num_folds
    )
    add_probe("joint_parity_convolution", "joint_unary", ba, pa)

    for col, pname in (
        ("unary_t_in_x", "unary_t_in_x"),
        ("unary_neg_t_in_x", "unary_neg_t_in_x"),
        ("unary_self2", "unary_self_complement_2x"),
    ):
        keys = [(int(fd[col]),) for fd in feat_dicts]
        ba, pa = _cv_discrete_bayes(examples, keys, folds, num_folds)
        add_probe(pname, "joint_unary", ba, pa)

    ba, pa = _cv_logistic_probe(
        examples, feat_dicts, ["dist_t", "dist_neg_t"], folds, num_folds
    )
    add_probe("joint_nearest_circular_dist", "joint_unary", ba, pa)

    all_cols = sorted(feat_dicts[0].keys())
    ba, pa = _cv_logistic_probe(examples, feat_dicts, all_cols, folds, num_folds)
    add_probe("joint_logistic_all", "joint_unary", ba, pa)

    # 4. Structural invariants
    by_pair: Dict[int, List[BenchmarkExample]] = defaultdict(list)
    for ex in examples:
        by_pair[ex.pair_id].append(ex)
    paired_entries = [lst for lst in by_pair.values() if len(lst) == 2]
    matched_ctx = (
        sum(1 for lst in paired_entries if lst[0].context == lst[1].context)
        / float(len(paired_entries))
        if paired_entries
        else 0.0
    )

    pos_exs = [ex for ex in examples if ex.label]
    single_wit_rate = (
        sum(1 for ex in pos_exs if ex.witness_count == 1) / float(len(pos_exs))
        if pos_exs
        else 0.0
    )

    # Witness position uniformity (chi2 / (n - 1)) and witness-vs-background multiplicity.
    n_len = len(examples[0].context)
    pos_hits = [0] * n_len
    total_pos_hits = 0
    wit_mult_sum = 0.0
    wit_mult_cnt = 0
    bg_mult_sum = 0.0
    bg_mult_cnt = 0

    for ex in pos_exs:
        if len(ex.context) != n_len or not ex.witnesses:
            continue
        wit = ex.witnesses[0]
        wit_set = set(wit)
        cnts = Counter(ex.context)
        for v_uniq, c_uniq in cnts.items():
            bg_mult_sum += float(c_uniq)
            bg_mult_cnt += 1
        for wv in wit_set:
            wit_mult_sum += float(cnts[wv])
            wit_mult_cnt += 1
        for idx, val in enumerate(ex.context):
            if val in wit_set:
                pos_hits[idx] += 1
                total_pos_hits += 1

    if total_pos_hits > 0 and n_len > 1:
        expected = total_pos_hits / float(n_len)
        chi2 = sum(((obs - expected) ** 2) / expected for obs in pos_hits)
        chi2_red = chi2 / float(n_len - 1)
    else:
        chi2_red = 0.0

    wit_mean = wit_mult_sum / float(wit_mult_cnt) if wit_mult_cnt > 0 else 1.0
    bg_mean = bg_mult_sum / float(bg_mult_cnt) if bg_mult_cnt > 0 else 1.0
    mult_ratio = wit_mean / bg_mean if bg_mean > 0.0 else 1.0

    worst_probe = max(probes, key=lambda p: p.bal_acc)
    max_pair_acc = max(p.pair_exact_acc for p in probes)

    return LeakageAuditReport(
        dataset_name=dataset_name,
        num_examples=len(examples),
        num_pairs=len(paired_entries),
        probes=tuple(probes),
        max_probe_bal_acc=worst_probe.bal_acc,
        max_probe_name=worst_probe.name,
        max_pair_exact_acc=max_pair_acc,
        residue_tv_mod2=_residue_tv(examples, 2),
        residue_tv_mod4=_residue_tv(examples, 4),
        residue_tv_mod12=_residue_tv(examples, 12),
        matched_context_rate=matched_ctx,
        exact_single_witness_rate=single_wit_rate,
        witness_pos_chi2_reduced=chi2_red,
        witness_mult_vs_bg_ratio=mult_ratio,
    )


def compare_naive_vs_hardened(
    n: int = 32,
    num_pairs: int = 240,
    seed: int = 701,
) -> Dict[str, LeakageAuditReport]:
    """Run controlled leakage audit comparing naive baselines vs hardened splits.

    Returns a dict with three audited datasets:
      1. ``naive_paired_unmatched_target`` (dyadic_large, dup_sqrt)
      2. ``naive_unpaired_planted`` (dyadic_large, dup_sqrt)
      3. ``hardened_dyadic_large`` (dyadic_large, dup_sqrt, full countermeasures)
      4. ``hardened_prime_large`` (prime_large, dup_sqrt, prime modulus + countermeasures)
    """
    naive_paired = generate_naive_leaky_split(
        n=n,
        task="match3_query",
        arithmetic="dyadic_large",
        duplicates="dup_sqrt",
        grid_bits=20,
        num_pairs=num_pairs,
        seed=seed,
        leak_mode="paired_unmatched_target",
    )
    naive_unpaired = generate_naive_leaky_split(
        n=n,
        task="match3_query",
        arithmetic="dyadic_large",
        duplicates="dup_sqrt",
        grid_bits=20,
        num_pairs=num_pairs,
        seed=seed + 1,
        leak_mode="unpaired_planted",
    )
    hard_dyadic = generate_matched_split(
        BenchmarkConfig(
            n=n,
            task="match3_query",
            arithmetic="dyadic_large",
            duplicates="dup_sqrt",
            grid_bits=20,
            distinct_indices=True,
            num_pairs=num_pairs,
            seed=seed + 2,
        ),
        name="hardened_dyadic_large",
    )
    hard_prime = generate_matched_split(
        BenchmarkConfig(
            n=n,
            task="match3_query",
            arithmetic="prime_large",
            duplicates="dup_sqrt",
            grid_bits=20,
            distinct_indices=True,
            num_pairs=num_pairs,
            seed=seed + 3,
        ),
        name="hardened_prime_large",
    )
    return {
        "naive_paired_unmatched_target": audit_split_leakage(
            naive_paired, "naive_paired_unmatched_target"
        ),
        "naive_unpaired_planted": audit_split_leakage(
            naive_unpaired, "naive_unpaired_planted"
        ),
        "hardened_dyadic_large": audit_split_leakage(
            hard_dyadic.examples, "hardened_dyadic_large"
        ),
        "hardened_prime_large": audit_split_leakage(
            hard_prime.examples, "hardened_prime_large"
        ),
    }
