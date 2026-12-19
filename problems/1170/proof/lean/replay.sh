#!/usr/bin/env bash
# Independent build of the local modules, axiom audit and kernel replay.
# Requires bash, git and the elan toolchain leanprover/lean4:v4.32.0.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
if [[ -f "$src/../../../SCORES.csv" && -d "$src/../../../research/1170/lean" ]]; then
  project=$(cd "$src/../../.." && pwd -P)
else
  project=$(cd "$src/.." && pwd -P)
fi
cache="$project/.cache"
lib="$cache/mathlib"
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.32.0
export HOME="$cache/leanhome" XDG_CACHE_HOME="$cache/leanhome/.cache"
export MATHLIB_CACHE_DIR="$cache/mathlib-ltar" TMPDIR="$cache/leanhome/tmp"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
mkdir -p "$cache/1170" "$TMPDIR" "$MATHLIB_CACHE_DIR" "$XDG_CACHE_HOME"
work=$(mktemp -d "$cache/1170/replay.XXXXXXXX")
echo "Fresh output at $work"
cd "$project"
unset LEAN_PATH
elan toolchain list | grep -F "$ELAN_TOOLCHAIN" >/dev/null
lean --version
if [[ ! -d "$lib" ]]; then
  git -c advice.detachedHead=false clone --depth 1 --branch v4.32.0 \
    https://github.com/leanprover-community/mathlib4.git "$lib"
fi
cd "$lib"
rev=$(git rev-parse HEAD)
echo "mathlib $rev"
test "$rev" = 81a5d257c8e410db227a6665ed08f64fea08e997
test -z "$(git status --short --untracked-files=no)"
files=()
missing=0
while IFS= read -r module; do
  files+=("$module.lean")
  if [[ ! -f ".lake/build/lib/lean/$module.olean" ]]; then missing=1; fi
done < <(sed -n 's/^import \(Mathlib[^ ]*\)$/\1/p' "$src"/*.lean | sort -u | tr . /)
if [[ $missing -eq 1 ]]; then lake exe cache get "${files[@]}"; fi
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$mathlib_path"
cd "$src"
modules=(Basics1170 Interfaces1170 Scheme1170 Words1170 Colour1170 Order1170 Erdos1170 Graph1170 Ordinals1170 Square1170 Rectangles1170)
for name in "${modules[@]}"; do
  echo "Compiling $name"
  lean --trust=0 -DwarningAsError=true -o "$work/$name.olean" "$name.lean"
done
lean --trust=0 -DwarningAsError=true -o "$work/Audit1170.olean" Audit1170.lean | tee "$work/axioms.txt"
cmp "$work/axioms.txt" expected-axioms.txt
checker="$(lean --print-prefix)/bin/leanchecker"
"$checker" -v "${modules[@]}" Audit1170
if [[ "${1-}" = "--fresh" ]]; then
  "$checker" --fresh -v Audit1170
fi
echo "Proof and axiom checks passed."
