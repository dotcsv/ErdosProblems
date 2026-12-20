# Exact and almost character of uniform ultrafilters

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Summary in Spanish](RESUMEN.md) · [Lean, one file](FilterCharacter.lean) · [Modular proof](lean/) · [Verification report](checks/kernels.json)

For each uniform ultrafilter on an infinite set S, the least size of a base is unchanged when errors of size strictly less than |S| are allowed. At a singular cardinal these errors may be unbounded. The statement addresses [Gitik, Question 4](https://www.math.tau.ac.il/~gitik/str-spectrum2.pdf#page=6), in the sense of equality of characters. An individual almost base need not be an exact base. The result also gives the full small-error range of [Marton and Repický, Proposition 6.4](https://arxiv.org/pdf/2502.08506#page=15), for maximal proper ideals containing the finite sets.

The accompanying proof is self-contained in ZFC. The result is a byproduct of work on [Erdős 1168](https://www.erdosproblems.com/1168). It identifies two definitions of the small-character hypothesis. It does not imply that the hypothesis is universally true. The manuscript is for independent review.

## Checking the files

From this directory, `shasum -a 256 -c checks/SHA256SUMS` checks the listed files. To rebuild the manuscript, run Tectonic on `paper.tex`, or run XeLaTeX twice. The bibliography is included.

Use Lean 4.37.1, Lake and Python 3. The Mathlib revision is [58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). From the `lean` directory run `./verify.sh` for the modular build, standalone file and a fresh replay. The first build needs access to the pinned dependencies. If the three Mathlib imports are available locally, set `SKIP_CACHE=1`. Set `CHECK_KERNELS=1` to additionally run a declaration inventory and Lake's extra checkers. Lake uses Linux namespaces for sandboxing. The macOS [run](checks/build.txt) used `TRUST_LOCAL_EXPORT=1` for an export built solely from the accompanying local proof. This option disables the sandbox.

The [standalone proof](FilterCharacter.lean) can be checked in a project with the same Mathlib version using `lake env lean --trust=0 -DwarningAsError=true FilterCharacter.lean`. The modular sources and the standalone version define the same declarations, so load them separately.

| Module | Content |
|---|---|
| [CharBase](lean/CharBase.lean) | Definitions of uniformity, bases, the two minima and the indexing conventions |
| [CharLower](lean/CharLower.lean) | The Garti–Shelah lower bound by splitting |
| [CharPartition](lean/CharPartition.lean) | A small partition stabilized against partial colorings. The absent value is the default piece |
| [CharTrim](lean/CharTrim.lean) | Well-orders in each cell and simultaneous removal of small sets |
| [CharTheorem](lean/CharTheorem.lean) | Base replacement and equality of the two characters |
| [CharIdeals](lean/CharIdeals.lean) | Relative cofinality for maximal ideals, including restriction to a least positive set |
| [CharAudit](lean/CharAudit.lean) | Fully expanded statements and axiom queries |

The Lean files use only `propext`, `Classical.choice` and `Quot.sound` as axioms of the exported proofs. These checks concern the mathematical implications. They cannot establish bibliographic priority or replace specialist review.
