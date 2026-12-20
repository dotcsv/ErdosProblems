#!/bin/sh
# Run from the distribution containing the accompanying single file.
set -eu
cd "$(dirname "$0")"
if [ "${SKIP_CACHE:-0}" != 1 ]; then
  lake exe cache get Mathlib.SetTheory.Cardinal.Regular Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Order.OrderIsoNat
fi
lake build CharTheorem CharAudit
lake env lean --trust=0 -DwarningAsError=true CharTheorem.lean
lake env lean --trust=0 -DwarningAsError=true CharAudit.lean
python3 bundle.py | cmp - ../FilterCharacter.lean
lake env lean --trust=0 -DwarningAsError=true ../FilterCharacter.lean
lake env leanchecker --fresh -v CharAudit
if [ "${CHECK_KERNELS:-0}" = 1 ]; then
  file=.lake/build/filtercharacter.ndjson
  lake env leanexport CharAudit -- FilterCharacter.lower_bound \
    FilterCharacter.stable_partition FilterCharacter.exact_of_almost \
    FilterCharacter.character_eq_almostCharacter FilterCharacter.raw_replacement \
    FilterCharacter.raw_equality FilterCharacter.Ideals.dichotomy > "$file"
  python3 check_export.py
  if [ "${TRUST_LOCAL_EXPORT:-0}" = 1 ]; then
    lake check --paranoid --json --from-export="$file" --inadvisably-no-sandbox
  else
    lake check --paranoid --json --from-export="$file"
  fi
fi
