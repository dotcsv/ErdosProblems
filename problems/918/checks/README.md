# Verification records for Erdős 918(ii)

These are local runs on 20 December 2026. Both formats were checked with Lean 4.37.1, with the same pinned Mathlib dependencies. [Reproduction instructions](../lean/README.md) and [proof as a single file](../Erdos918.lean).

| Input | Build, theorem names and axiom list | Kernel report | SHA-256 of the checked export |
|---|---|---|---|
| 21 modules | [build.txt](build.txt) | [modules.json](modules.json) | `e3df121800872b6841ed2fc29beda2b52bca9c7069ff883685bb321137650df0` |
| Single file | [bundle.txt](bundle.txt) | [single.json](single.json) | `a44919e0aa669d8ffcd5f4e4ba47a818518e6ee82a18e642fe36eb85bf22af6e` |

The first run started with compiled dependencies and no local proof objects. `leanchecker --fresh -v Audit918` exited successfully. We also compiled the one-file proof at trust level zero, exported the same eight target declarations from it and checked the transitive dependencies in that export. For each run, all six checkers in `lake check --paranoid` accepted the terms. They were Lean default, Lean paranoid, lean4lean, con-ron, con-leche and nanoda. Only `propext`, `Classical.choice` and `Quot.sound` occur in the axiom reports. Export digests identify these exact runs. A different build can produce a different byte ordering.

The reports show `sandboxed: false` because the inputs were our own local exports checked on macOS. Compilation and dependency resolution are marked as skipped in the JSON because the command took a prebuilt export. The [inventory script](../lean/check_export.py) checks the names, axioms, digest and unsafe flags. The kernel checks verify the proof terms.

[Raw.lean](Raw.lean) is an additional check using a symmetric irreflexive relation, an explicit palette of size ℵ₁ and quantification over all smaller subsets. It imports the modular development. We checked it separately at trust level zero with warnings as errors. It is outside the eight exported targets.

These checks test the formal mathematics. The interpretation of the historical question and priority require separate scrutiny. The reports are not endorsements by the tool authors or a human referee.

## Comparing with the source statements

We ran the [comparison script](../lean/COMPARE.md) against the four statements extracted from the pinned Formal Conjectures revision. Both sides were elaborated with Lean 4.37.1. The export includes Lean primitives requested by the comparator, so its digest differs from the eight-target check above. The proof under review contains no placeholders. The reference declarations are used only as specifications.

- [Comparison](comparison.json) and [export digests](comparison.txt) show a successful match for each of the four declarations. All six checkers accepted the solution.
- Two deliberate changes to the specification were rejected as expected. One [changed the cardinality](changed-count.json) of the subsets to ℵ₁. The other [changed the chromatic cardinal definition](changed-definition.json) to allow every palette. Each report names the mismatch. These negative controls used the unchanged solution export.

## Original chromatic cardinal module on Lean 4.34.1

The [compatibility version](compat-4.34.1/) imports the original Formal Conjectures module defining the chromatic cardinal and uses the pinned versions of Lean and Mathlib. All four target declarations match the upstream signatures. The proof and the four applications also passed compilation at trust level zero and a fresh replay. The [direct run](compat-4.34.1/direct.txt) and [Lake run](compat-4.34.1/lake.txt) document these additional checks.
