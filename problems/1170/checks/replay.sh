#!/usr/bin/env bash
# Run from the repository root, with the same toolchain as the #1170 archive.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$src/../proof" && pwd -P)
cd "$root"
mkdir -p .cache/zfc1170
run=$(mktemp -d "$root/.cache/zfc1170/run.XXXXXXXX")
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" ELAN_TOOLCHAIN=leanprover/lean4:v4.32.0
export HOME=$root/.cache/leanhome XDG_CACHE_HOME=$root/.cache/leanhome/.cache
export TMPDIR=$root/.cache/leanhome/tmp MATHLIB_CACHE_DIR=$root/.cache/mathlib-ltar
unset LEAN_PATH
bash lean/replay.sh | tee "$run/build.txt"
work=$(sed -n 's/^Fresh output at //p' "$run/build.txt")
test -f "$work/Ordinals1170.olean"
cd "$root/.cache/mathlib"
if ! test -f .lake/build/lib/lean/Mathlib/SetTheory/ZFC/Ordinal.olean; then
  lake exe cache get Mathlib/SetTheory/ZFC/Ordinal.lean
fi
lib=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$run:$work:$lib"
cd "$src"
for module in CheckQuestion SetBridge InternalOrder; do
  lean --trust=0 -DwarningAsError=true -o "$run/$module.olean" "$module.lean"
done
"$(lean --print-prefix)/bin/leanchecker" -v CheckQuestion SetBridge InternalOrder
