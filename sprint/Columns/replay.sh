#!/usr/bin/env bash
# No network setup. Mathlib and its compiled imports must already exist.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
if [ "$#" -gt 0 ]; then mathlib="$(cd "$1" && pwd)"; fi
cd "$here"
for suite in check logarithmic approximate smoothing products winner adaptive shared; do
    python3 -B -I "$suite.py" >"$out/$suite.txt"
    diff -u "$suite.txt" "$out/$suite.txt"
    echo "Verified $suite.py"
done
if [ "$#" -eq 0 ]; then exit 0; fi
cd "$mathlib"
compiler="$(lake env which lean)"
paths="$(lake env printenv LEAN_PATH)"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$paths"
"$compiler" --version
run_module() {
  echo "Checking $2"
  "$compiler" -j 1 --root="$1" -o "$out/$2.olean" "$1/$2.lean"
}
for name in RepeatRank SparsePivot TwoReferences Hinge HingeCover JointCells; do run_module "$here" "$name"; done
checks=(RepeatRank.rank_bound RepeatRank.rank_le_twice SparsePivot.few_overflows
        TwoReferences.one_head TwoReferences.reciprocal TwoReferences.log_cost TwoReferences.all_heads)
printf 'import SparsePivot\nimport TwoReferences\n' >"$out/Check.lean"
if [ "$#" -gt 1 ]; then
  test "$2" = "clone"
  for name in Grid ExpGrid Match3 PhaseBounds BinaryPhase PhaseApprox PhaseKernel HeadError SoftmaxSums \
              Transforms FixedScores Coord Margins TwoRound Packing Packed Balanced FixedHeads FixedRow \
              FixedMatch FullHead Network SparseLayer RealHead PosFree; do
     run_module "$here/../../work" "$name"
  done
  run_module "$here/../AB/B8" CloneRows
  run_module "$here" CloneRank
  echo 'import CloneRank' >>"$out/Check.lean"
  checks+=(RepeatRank.clone_rank RepeatRank.fixed_sum RepeatRank.exp_rank)
fi
printf '#print axioms %s\n' "${checks[@]}" >>"$out/Check.lean"
"$compiler" -j 1 --root="$out" "$out/Check.lean"
