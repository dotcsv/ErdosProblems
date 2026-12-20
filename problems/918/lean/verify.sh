#!/bin/sh
# Run on the accompanying project sources with the pinned Lean toolchain.
set -eu
cd "$(dirname "$0")"
if [ "${SKIP_CACHE:-0}" != 1 ]; then
  lake exe cache get Mathlib.SetTheory.Cardinal.Cofinality.Club \
    Mathlib.SetTheory.Cardinal.Continuum Mathlib.SetTheory.Cardinal.Regular \
    Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex Mathlib.Combinatorics.SimpleGraph.Subgraph
fi
lake build Solution Audit918
lake env lean --trust=0 -DwarningAsError=true Solution.lean
lake env lean --trust=0 -DwarningAsError=true Audit918.lean
lake env leanchecker --fresh -v Audit918
if [ "${CHECK_KERNELS:-0}" = 1 ]; then
  file=.lake/build/918.ndjson
  lake env leanexport Audit918 -- Erdos918.erdos_918.parts.ii \
    Erdos918.erdos_918.variants.all_subgraphs.parts.ii \
    Erdos918.result \
    Erdos918.direct \
    Erdos918.small_case \
    Erdos918.large_case \
    Erdos918.erdos_918.variants.eq_aleph_0.parts.ii \
    Erdos918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii > "$file"
  python3 check_export.py
  if [ "${TRUST_LOCAL_EXPORT:-0}" = 1 ]; then
    lake check --paranoid --json --from-export="$file" --inadvisably-no-sandbox
  else
    lake check --paranoid --json --from-export="$file"
  fi
fi
