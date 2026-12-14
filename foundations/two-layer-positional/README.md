# Match3 in two attention layers (original positional package)

This folder preserves the unique exposition, PDF, and numerical checkers from the original two-layer positional Match3 release covering `N < M <= 2N` with public row positions.

## Included files

- `PROOF.md` and `pdf/Match3-in-two-layers.pdf` present the original self-contained proof exposition for two-layer positional Match3, the one-layer fixed-grid separation, and the separate position-free `N + 1`-round sweep construction.
- `match3_oracle.py`, `match3_fixed.py`, `check_fixed.py`, `check_floor.py`, `certify_constants.py`, and `sweep.py` provide the active Python implementations and finite cross-checks. `match3_fixed.py` implements an alternative nearest-rounding variant with an exponential recurrence, a Hamming-distance copy head, and a distinct-index mode. `sweep.py` implements the separate three-head position-free sweep algorithm.
- `fixed_results.txt`, `floor_results.txt`, `constants_results.txt`, and `verification.txt` store the archived numerical outputs and the original 36-theorem Lean axiom record.
- `verify.py` and `requirements-checks.txt` run the Python test suites and record the `python-flint` dependency for interval-arithmetic checks.

## De-duplicated Lean modules

All 44 modular Lean files from this release (`Balanced.lean` through `WireCount.lean` and `Verify.lean`) and `Match3Single.lean` are already incorporated into `../../work/`. Forty-two modules match byte for byte, `BoundaryTransformer.lean` updates one comment line, and all 36 axiom checks in `verification.txt` appear among the 972 axiom checks in `../../work/Verify.lean`. To rebuild or audit the Lean proof, use `../additive-matching-i-v/verify.py` and `../../work/`.

## Running the Python checkers

Run the standard-library quick suite from this directory.

```sh
python3 -B verify.py quick
```

Run the full numerical suite in an environment with `requirements-checks.txt` installed.

```sh
python3 -B verify.py numeric
```

## Scope note

The two-layer Lean theorem assumes public row positions, bounded-precision shared local functions, and explicit rounding rules. The nearest-rounding code in `match3_fixed.py`, the distinct-index check mode, and the `N + 1`-round position-free sweep in `sweep.py` are finite numerical cross-checks outside the formal two-layer Lean theorem.
