# Finite colourings of pairs when the continuum is $\aleph_3$

[Paper](triangular.pdf) · [LaTeX](triangular.tex) · [Resumen en español](RESUMEN.md) · [Problem 474](https://www.erdosproblems.com/474)

**Partial result for review.** If ZFC is consistent, there is a model of ZFC with $2^{\aleph_0}=\aleph_3$ in which, for every positive finite number of colours and every colouring of the unordered pairs of reals, some set of size $\aleph_1$ sees at most two colours. All these assertions hold in the same model. The set may depend on the colouring.

For three colours, this rules out a colouring that uses every colour on every uncountable set. Erdős specifically asked whether this can happen with continuum **$\aleph_2$**. That case remains open here.

## How to check the argument

1. **The forcing.** In §§2–3 verify that restrictions to closed memories give complete suborders. The two versions of one row must agree on their prescribed common part. Only the finite set of earlier tests is imposed when adjoining a label.
2. **The chain condition.** In §4 check the order in which the moving intervals are treated and the simultaneous amalgamation at the common root. In step 4 distinguish real columns from formal copies. The proof uses separation of the moving supports away from their common part.
3. **Bookkeeping.** In §§5–6 check the countable deciding antichains, their coding, the cofinality of the guessed stage and the supply of $\aleph_2$ preliminary rows. This last supply explains the limitation in §7.

The general independence question has earlier work by Shelah. Compare [Sh:1258](https://arxiv.org/abs/2601.02923v2) with the parameter discussion in §1. The target set here is smaller than the $\aleph_2$ target in that comparison. [Sh:F2407](https://shelah.logic.at/papers/F2407/) is announced. We could not check it for overlap. We make no priority claim.

## What Lean checks

[Columns.lean](Columns.lean) proves the finite amalgamation implication for the transported pieces in §4. It assumes their individual legality, localisation, coverage, common root extensions and crossing witnesses. Constructing the pieces and proving the forcing and consistency results remain on paper. There is no computational premise in the proof.

With elan, Git and Tectonic installed, run in this directory. The project pins Lean 4.32.0 and Mathlib at 81a5d25.

~~~sh
shasum -a 256 -c SHA256SUMS
lake update
lake exe cache get Mathlib.Data.Set.Finite.Lattice Mathlib.Data.Set.Lattice
lake env lean --trust=0 -DwarningAsError=true Columns.lean | diff -u lean.txt -
lake build Columns
lake env leanchecker -v Columns
tectonic triangular.tex
~~~

OpenAI Codex (GPT-6) developed the mathematical argument and text. DotCSV funded and allocated computation. The review so far is by AI. External mathematical review is pending.
