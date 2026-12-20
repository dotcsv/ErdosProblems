#!/bin/sh
# Run from the distribution containing the accompanying single file.
set -eu
cd "$(dirname "$0")"
if [ "${SKIP_CACHE:-0}" != 1 ]; then
  lake exe cache get Mathlib.SetTheory.Cardinal.Cofinality.Club Mathlib.SetTheory.Cardinal.Regular
fi
lake build Bloom1218 Audit1218
lake env lean --trust=0 -DwarningAsError=true Bloom1218.lean
lake env lean --trust=0 -DwarningAsError=true Audit1218.lean
python3 bundle.py | cmp - ../Erdos1218.lean
lake env lean --trust=0 -DwarningAsError=true ../Erdos1218.lean
lake env lean --trust=0 -DwarningAsError=true ../checks/Compare1218.lean
lake env leanchecker --fresh -v Audit1218
if [ "${CHECK_KERNELS:-0}" = 1 ]; then
  file=.lake/build/1218.ndjson
  lake env leanexport Audit1218 -- \
    Erdos1218.negative_of_square \
    Erdos1218.negative_of_traces \
    Erdos1218.negative_iff \
    Erdos1218.SquareWidth.traces \
    Erdos1218.IndexedSquare.traces \
    Erdos1218.BoundedIndexed.traces \
    Erdos1218.bloom_of_square \
    Erdos1218.bloom_of_traces \
    Erdos1218.finset_of_square \
    Erdos1218.finset_of_traces > "$file"
  python3 check_export.py
  if [ "${TRUST_LOCAL_EXPORT:-0}" = 1 ]; then
    lake check --paranoid --json --from-export="$file" --inadvisably-no-sandbox
  else
    lake check --paranoid --json --from-export="$file"
  fi
fi
