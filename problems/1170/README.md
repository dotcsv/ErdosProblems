# #1170 · Two colours and infinite orders

[All problems](../../README.md) · [Español](README.es.md) · [Original question](https://www.erdosproblems.com/1170) · [EPAD](https://erdosproblemaday.com/problem/1170)

Imagine an ordered line of points. Colour the link between each pair red or blue. Can the usual axioms of set theory allow a line of type ω₂ where every colouring leaves a single-colour group of every smaller order type? Here the order matters. Two infinite lists can have the same size even when only one has a last element.

## Where we stand

Proposed full negative answer. Lean checks the colouring argument. Specialist review is pending.

On 21 December 2026, [Erdős Problems](https://www.erdosproblems.com/1170) linked the [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000132&version=1) record under recent developments. The link carries no endorsement from the catalogue.

### Attempts and reviews

| Reviewed | Submission | EPAD verdict |
|---|---|---|
| 2026-12-19 | A negative partition relation at the second uncountable cardinal | 🟢 [VERIFIED · czza6n](https://erdosproblemaday.com/submission/czza6n) |
| 2026-12-19 | Finite tails in ordinal partition relations at a successor | 🟡 [PARTIAL · junksm](https://erdosproblemaday.com/submission/junksm) |

[Colour guide](../../README.md#how-to-read-the-colours) · Each verdict covers the linked submission.

## Evidence and scope

A two-colouring of unordered pairs below ω₂ avoids every homogeneous copy of ω₁² + ω². This one order type is strictly below ω₂, so it suffices to rule out the simultaneous assertion.

[English paper](proof/solution/paper.pdf) · [Resumen en español](proof/solution/RESUMEN.md) · [Lean statement](proof/lean/Erdos1170.lean) · [Proof map](proof/lean/README.md)

The local Lean check covers the combinatorial obstruction. The manuscript explains why the construction works in ZFC. A formal derivation in the first-order proof calculus of ZFC is outside this package. The separate finite-tails note is conditional. The site's two AI readers reviewed the written argument. Specialist review and priority confirmation remain pending.

### Reproduce the proof

From the repository root with Git, Bash and elan installed, run

```sh
cd problems/1170/proof
shasum -a 256 -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.32.0
bash lean/replay.sh --fresh
```

The first run downloads pinned dependencies and needs several GB of disk space. The script compiles 12 modules, checks 21 axiom reports and runs Lean's kernel replay. The final message should be `Proof and axiom checks passed.`

## Additional checks

[Boolean formulation](checks/CheckQuestion.lean) · [Set coding](checks/SetBridge.lean) · [Abstract order argument](checks/InternalOrder.lean)

Run `bash problems/1170/checks/replay.sh` from the repository root with the same toolchain. These extensions are separate from the original proof package. The Boolean formulation reuses the main theorem. The set coding uses the ambient ω₂. A model of ZFC may have a different ω₂ and may omit the external colouring. The order argument is conditional on explicit closure assumptions. Neither extension proves a syntactic inconsistency result for ZFC plus the positive assertion.
