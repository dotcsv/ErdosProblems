# Local verification on 20 December 2026

The [reproduction script](../lean/verify.sh) built all 13 project modules with Lean 4.37.1 from the supplied sources. The build started with prebuilt dependencies and no local proof objects. We checked the separate formulations with trust level zero and warnings treated as errors. A fresh replay with `lake env leanchecker --fresh -v All919` also exited successfully.

- [Build and axiom output](build.txt) lists the main theorem, its cardinal version, the transfer, the arbitrary-subgraph formulation, both results about EH and the known graph equivalence for the first question.
- [Main theorem alone](check-paranoid-macos.json) records a kernel check of the export from `Solution`. Its SHA-256 was `b263f6b8ab8c1b451db5d084b63f292a076ca0ea8af8e2b56876d9cb258eaf4c`.
- [Combined report](all-macos.json) covers the six targets in [check_export.py](../lean/check_export.py) and their transitive dependencies, including the transfer. The SHA-256 of the export was `fa07c200745e52293fa5042a533311512136251937c05268574f05e2145d4343`. This records the local run. Byte order in a different export may vary.

In each report `lake check --paranoid` accepted the export with Lean default, Lean paranoid, lean4lean, con-ron, con-leche and nanoda. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. Dependency resolution and compilation appear as skipped in the JSON because the checks used `--from-export` after compiling separately. The reports say `sandboxed: false` because we checked our own local export on macOS with the sandbox disabled. Neither report is a third-party certification.

The six checks apply to proof terms in Lean. They cannot decide whether the formal target matches a historical question, establish novelty or replace human review.
