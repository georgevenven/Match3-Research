"""Optional CPU replay of one completed trial, in a new temporary directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import tempfile

from summary import rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("row", type=int, choices=range(192), metavar="ROW",
                    help="zero-based data row of two_layer.csv (0 to 191)")
    args = ap.parse_args()
    for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        os.environ[var] = "1"
    import numpy as np
    import torch
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    from fit import fit_one
    row = rows()[args.row]
    config = {k: int(row[k]) for k in ("n", "width", "steps", "seed", "split_seed",
                                      "updates", "batch", "train_size", "test_size", "vocab")}
    config.update(kind="two", family=row["family"], positional=row["positional"] == "True",
                  eval_steps=[config["steps"]], lr=float(row["lr"]), precision=row["precision"])
    with tempfile.TemporaryDirectory(prefix="match3-trial-") as d:
        result = fit_one(config, "cpu", Path(d))
        with np.load(Path(d) / "predictions.npz", allow_pickle=False) as arr:
            inputs = hashlib.sha256(arr["x"].astype("<i8").tobytes()).hexdigest()
            logits = hashlib.sha256(arr["logits"][0].astype("<f4").tobytes()).hexdigest()
        if inputs != row["inputs_sha256"]:
            raise ValueError("The new test split differs from the archived inputs")
        print("Input digest matches. Exact logit digest match =", logits == row["logits_sha256"])
    metrics = result["eval"][0]
    assert metrics["logits_finite"] and result["config"] == config
    print(json.dumps({k: {"archived": float(row[k]), "fresh": metrics[k]}
                      for k in ("balanced_accuracy", "accuracy", "exact", "bce")}, indent=2))


if __name__ == "__main__":
    main()
