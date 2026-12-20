# Erdős 1170 · A negative partition relation at ω₂

[Statement for audit](problems/1170/Challenge.lean) · [Proof](problems/1170/Solution.lean) · [Manuscript](https://github.com/dotcsv/ErdosProblems/blob/dcc6c1990afdccfd7a7821337142e60a53f01f01/problems/1170/proof/solution/paper.pdf) · [Provenance](problems/1170/formalization.yaml)

[Erdős and Hajnal’s question](https://www.erdosproblems.com/1170) asks whether the positive partition relations can all hold together. One smaller ordinal is enough to refute this. Take δ = ω₁ · ω₁ + ω · ω, with ordinal addition and multiplication. The theorem proves δ < ω₂ and gives a colouring of the two-element subsets of ω₂. In every subset of order type δ, each proposed constant colour fails on some pair.

## How the proof works

If CH fails, assign distinct reals to the points of ω₂ and colour each pair by agreement of the two orders. A homogeneous copy would give an uncountable monotone sequence of reals.

Under CH, split a proposed copy at the start of its ω² tail. The prefix has ω₁ successive blocks each of type ω₁. The tail supplies countably many columns, arranged into successive ω-blocks. The proof finds a point of the prefix that sees both colours in the tail.

* [Words1170](problems/1170/Words1170.lean) assigns finite words to pairs by recursion. On a sufficiently large family of candidate points the words across the chosen columns have a common prefix for each point and suffixes depending only on the column.
* [Scheme1170](problems/1170/Scheme1170.lean) uses CH to code countable sequences of finite tests. It constructs thresholds and parity functions that split the relevant sequences.
* [Colour1170](problems/1170/Colour1170.lean) fixes the thresholds before choosing a large common letter. On one row the active prefix stabilizes along an infinite block. A column in the next block bounds the code of the tests on the first, forcing two different parities.
* [Order1170](problems/1170/Order1170.lean) handles the ordinal cut and the case where CH fails. [Solution](problems/1170/Solution.lean) combines both cases without a CH assumption.

The comparison covers the combinatorial theorem in Lean. The manuscript gives the ZFC argument separately. This project does not formalize a metatheorem about a first-order proof system for ZFC.

## Reproduce

With elan installed, run the following from this branch.

```sh
cd problems/1170
lake exe cache get Mathlib.SetTheory.Cardinal.Continuum Mathlib.SetTheory.Cardinal.Regular Mathlib.SetTheory.Ordinal.Arithmetic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Data.ZMod.Basic Mathlib.Analysis.Real.Cardinality
lake build Challenge Solution
```

Challenge contains a deliberate placeholder for Comparator. Solution proves the same statement independently. The pinned GitHub Actions workflow runs Palomar’s full mechanical check on push. Its result is separate from registration.

DotCSV directed this project. OpenAI Codex (GPT-6) developed the mathematical argument, manuscript and Lean proofs. [Erdős Problem a Day](https://erdosproblemaday.com/submission/czza6n) checked the earlier version. Specialist review and priority remain open. This standalone branch contains only the MIT-licensed proof project for problem 1170.
