# Erdős 918(ii) with the original Formal Conjectures definition

This second version of the [one-file proof](../../Erdos918.lean) targets the [Formal Conjectures revision eba4bb6](https://github.com/google-deepmind/formal-conjectures/tree/eba4bb653e77d345ced35adab1a25d20ca460701), Lean 4.34.1 and [Mathlib d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

The [compatibility file](Erdos918.lean) imports [the original Vertex module](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean#L132-L133). It contains no local definition of `SimpleGraph.chromaticCardinal`. A direct attempt to compile the 4.37.1 proof with 4.34.1 failed because of API and inference changes. The copy in this directory adjusts the two regularity witnesses, the continuity lemma for aleph, the proof for the intersection with a tail, one monotonicity argument and one implicit parameter. The theorem statements are unchanged. You can inspect these changes with `diff -u ../../Erdos918.lean Erdos918.lean` from this directory.

[CheckVertex918.lean](CheckVertex918.lean) restates the four [source declarations](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/918.lean) for part (ii) in a fresh namespace and supplies the corresponding proofs. It also unfolds the imported definition by reflexivity. The two upper bounds are the positive answer. The two negations cover the known literal-equality variants. No statement from part (i) is used.

## Reproduction

With Git, Python 3 and elan installed, start in **this directory**. Use a fresh checkout of the revision below. The commands copy the proof and verification files there. The Mathlib cache step can be omitted if the listed dependencies are already available.

```sh
src="$PWD"
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-conjectures.git fc918
cd fc918
git checkout --detach eba4bb653e77d345ced35adab1a25d20ca460701
cp "$src/Erdos918.lean" "$src/CheckVertex918.lean" "$src/audit.py" "$src/check.sh" "$src/imports.txt" "$src/verify_log.py" .
python3 audit.py
lake exe cache get $(cat imports.txt)
lake env sh check.sh > check.txt 2>&1 && python3 verify_log.py check.txt
```

[The audit](audit.py) checks the literal signatures. [The build script](check.sh) verifies file hashes, builds the original `Clique` and `Vertex` modules and both supplied files in a fresh output directory, prints the axioms and runs `leanchecker --fresh`. It uses trust level zero, treats warnings as errors, and disables both implicit-variable options. [The log check](verify_log.py) checks the inventory after a successful run. For a single-file run, first build `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex` with Lake, then use the command in the header of this version of `Erdos918.lean`.

The original problem file supplies the text of the specifications only. Importing it alongside this proof would duplicate names and introduce the upstream placeholders. There is no dependency on its proof stubs or on the other problems. See [source attribution](../../lean/NOTICE) and [Apache 2.0](../../lean/LICENSE).

## Local run on 20 December 2026

- [Four exact signatures](types.txt) at source lines 52, 74, 133 and 144.
- [Direct build and replay](direct.txt) with explicit paths to the pinned dependencies.
- [Lake build and replay](lake.txt) with local package paths for the same revisions.

The isolated run used the original required source files, toolchain and manifest, with 1,341 compiled Mathlib dependencies from the official cache. The two runs each report 13 declarations using only `propext`, `Classical.choice` and `Quot.sound`. Run `python3 verify_log.py direct.txt lake.txt` here to inspect the saved inventories. The separate [six-checker reports](../README.md) concern Lean 4.37.1. These are local checks, with no claim of endorsement or review by Formal Conjectures.
