#!/bin/sh
# Run from the distribution containing the accompanying single file.
set -eu
cd "$(dirname "$0")"
if [ "${SKIP_CACHE:-0}" != 1 ]; then
  lake exe cache get Mathlib.SetTheory.Cardinal.Cofinality.Club \
    Mathlib.SetTheory.Cardinal.Continuum Mathlib.SetTheory.Cardinal.Regular \
    Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Data.Sym.Sym2 Mathlib.Order.OrderIsoNat
fi
lake build Criterion1168 Audit1168
lake env lean --trust=0 -DwarningAsError=true Criterion1168.lean
lake env lean --trust=0 -DwarningAsError=true Audit1168.lean
python3 bundle.py | cmp - ../Erdos1168.lean
lake env lean --trust=0 -DwarningAsError=true ../Erdos1168.lean
lake env lean --trust=0 -DwarningAsError=true ../checks/Compare1168.lean
lake env leanchecker --fresh -v Audit1168
if [ "${CHECK_KERNELS:-0}" = 1 ]; then
  file=.lake/build/1168.ndjson
  lake env leanexport Audit1168 -- Erdos1168.erdos_1168_of_low_character \
    Erdos1168.conditional_1168 Erdos1168.symmetric_witness Erdos1168.cover_of_lowCharacter \
    Erdos1168.dom_of_regular Erdos1168.covers_of_power Erdos1168.covers_of_irregular \
    Erdos1168.power_of_smallDom Erdos1168.negative_of_cover \
    Erdos1168.ground_power_of_smallDom Erdos1168.countable_patterns > "$file"
  python3 check_export.py
  if [ "${TRUST_LOCAL_EXPORT:-0}" = 1 ]; then
    lake check --paranoid --json --from-export="$file" --inadvisably-no-sandbox
  else
    lake check --paranoid --json --from-export="$file"
  fi
fi
