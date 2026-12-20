# Reproducing the conditional proof for #1218

The [proof guide](WALKS.md) maps the combinatorial argument to Lean. The [combined source](../Erdos1218.lean) uses only mathlib. The separate [comparison](../checks/Compare1218.lean) identifies its conclusion with the finite-subset predicate of Formal Conjectures.

## Running the checks

From this directory, with Lean 4.37.1 via elan, git and Python 3 installed, run

```sh
./verify.sh
```

The first run needs network access for dependencies. [lake-manifest.json](lake-manifest.json) pins mathlib to [58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Use `SKIP_CACHE=1` if you already have the compiled mathlib dependencies.

The script builds the modules, checks [Audit1218.lean](Audit1218.lean) and [Bloom1218.lean](Bloom1218.lean) with zero trust level and warnings as errors, reconstructs the single-file proof byte for byte and checks it and the catalogue comparison with the same settings. It replays `Audit1218` with `leanchecker --fresh`.

To export the ten named theorems, check the declarations and axioms in that export, and run the verifiers available through Lake, use

```sh
CHECK_KERNELS=1 ./verify.sh
```

This step requires the corresponding checker binaries. Leave the default sandbox enabled when checking untrusted code. The recorded run used locally built proof terms on macOS with `SKIP_CACHE=1 CHECK_KERNELS=1 TRUST_LOCAL_EXPORT=1`. The last flag disables the Lake sandbox for the kernel report. The [build log](../checks/build.txt) and [kernel report](../checks/kernels.json) give the local results. The single file and the upstream comparison are checked by Lean separately from the kernel export. Export hashes and timings may vary.

## Comparing with Formal Conjectures

At [revision 1888ddd](https://github.com/google-deepmind/formal-conjectures/blob/1888ddd409b7063999cf825847611f92f786f481/FormalConjectures/ErdosProblems/1218.lean), the main question has a zero target strictly below the vertex cardinal. The file [Compare1218.lean](../checks/Compare1218.lean) extracts [cardinalPartitionRel](https://github.com/google-deepmind/formal-conjectures/blob/1888ddd409b7063999cf825847611f92f786f481/FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean), [GCH](https://github.com/google-deepmind/formal-conjectures/blob/1888ddd409b7063999cf825847611f92f786f481/FormalConjecturesForMathlib/SetTheory/Cardinal/ContinuumHypothesis.lean) and `targets` under the [Apache 2.0 license](../checks/LICENSE). No conjecture is imported. To compare the excerpts and both occurrences of the target proposition with a checkout of this revision, run

```sh
python3 ../checks/compare_source.py /path/to/formal-conjectures
```

The Lean theorem `Erdos1218.negative_iff` in [Convention1218.lean](Convention1218.lean) proves the equivalence of the set and finite-subset formulations for a nonempty palette. In the comparison, `Erdos1218.erdos_1218_of_square` and `Erdos1218.erdos_1218_of_traces` retain a separate, explicit additional premise before the original GCH implication.

## Limits of the check

The proof terms depend on `propext`, `Classical.choice` and `Quot.sound`. No extra axiom postulates square or the existence of a coloring. Theorems 1 and 5 are implications. Theorem 6, the consistency argument and the inner-model consequence are on paper. This formalization makes no claim of independence, priority or human refereeing.
