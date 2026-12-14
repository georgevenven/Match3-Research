#!/usr/bin/env bash
# Recheck only our modules, against an existing OAI checkout and compiled imports.
# Usage: ./replay.sh /path/to/math/lean [conditional|full]
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
up="$(cd "$1" && pwd)"
mode="${2:-conditional}"
case "$mode" in conditional|full) ;; *) echo 'Expected conditional or full' >&2; exit 2;; esac
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cd "$up"
compiler="$(lake env which lean)"
paths="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$out:$paths" LEAN_NUM_THREADS=1
"$compiler" --version
compile_local() {
  echo "Checking $1"
  "$compiler" --root="$src" -j 1 -DautoImplicit=false -o "$out/$1.olean" "$src/$1.lean"
}
for m in Incidence Fiber Star Sandwich Gadget Ternary Spectrum Comparison Records \
         Tags Attention FaceSum FaceMix Face Normalized Certificate Planar Bound Tails Explicit Sharpened; do
  compile_local "$m"
done
if [ "$mode" = full ]; then
  compile_local Main
else
  echo "The upstream spectral-plane theorem remains an explicit parameter"
  python3 -I -B "$src/interface.py" "$up/OAI/LinearAlgebra/SpectralBooks/EveryField.lean" >"$out/ParamMain.lean"
  "$compiler" --root="$out" -j 1 -DautoImplicit=false "$out/ParamMain.lean"
fi
