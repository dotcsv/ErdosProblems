#!/bin/sh
# Run inside a trusted copy of this project. Requires the pinned Lean toolchain.
set -eu
cd "$(dirname "$0")"
if [ "${SKIP_CACHE:-0}" != 1 ]; then
  lake exe cache get Mathlib.SetTheory.Cardinal.Cofinality.Club \
    Mathlib.SetTheory.Cardinal.Continuum Mathlib.SetTheory.Cardinal.Regular \
    Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex Mathlib.Combinatorics.SimpleGraph.Subgraph
fi
lake build Solution All919
lake env lean --trust=0 -DwarningAsError=true Audit919.lean
lake env lean --trust=0 -DwarningAsError=true Original919.lean
lake env lean --trust=0 -DwarningAsError=true EH919.lean
lake env lean --trust=0 -DwarningAsError=true First919.lean
if [ "${CHECK_KERNELS:-0}" = 1 ]; then
  file=.lake/build/919.ndjson
  lake env leanexport All919 -- Erdos919.erdos_919.variants.aleph_1 \
    Erdos919.cardinal_result Erdos919.all_subgraphs Erdos919.EH_small \
    Erdos919.EH_witness Erdos919.erdos_919.variants.iff_erdos_918_i > "$file"
  if [ "${TRUST_LOCAL_EXPORT:-0}" = 1 ]; then
    lake check --paranoid --json --from-export="$file" --inadvisably-no-sandbox
  else
    lake check --paranoid --json --from-export="$file"
  fi
fi
