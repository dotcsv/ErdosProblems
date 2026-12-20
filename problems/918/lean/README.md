# Erdős 918(ii) in Lean 4

[Solution.lean](Solution.lean) proves the existence of a graph on ℵ_{ω+1} vertices with chromatic number ℵ₁ such that **every** subgraph on at most ℵ_ω vertices admits a colouring by natural numbers. There is no extra hypothesis on cardinal arithmetic. This is the second question on [Bloom’s page](https://www.erdosproblems.com/918).

The two target types agree with the [induced](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/918.lean#L46-L55) and [arbitrary-subgraph](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/918.lean#L71-L77) formulations in Formal Conjectures. This is a standalone Mathlib development. We compared the statements and the definition of the chromatic cardinal with the linked revision. That repository pins a different Lean version. See [NOTICE](NOTICE) for attribution.

## Reproduce the proof

Use Lean 4.37.1 with [Mathlib at 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). With Git and elan available, run the following from this directory.

```sh
./verify.sh
```

The first run downloads packages and cached Mathlib objects. If those dependencies are available, use `SKIP_CACHE=1 ./verify.sh`. The script builds the modules, checks the final declarations at trust level zero, prints the axioms and calls `leanchecker --fresh`. To check the main result alone, run `lake build Solution`.

For all six kernel checks, use `CHECK_KERNELS=1 ./verify.sh` on a system supported by the Lake sandbox. This also needs Python 3 for the inventory in [check_export.py](check_export.py). The optional `TRUST_LOCAL_EXPORT=1` setting disables the sandbox. Only use it for a locally generated and trusted export. See the [verification records](../checks/README.md).

## One file

The [single-file proof](../Erdos918.lean) requires only the five Mathlib imports at its top. In an existing project with the same Mathlib version, place the file in the project directory and run `lake env lean --trust=0 -DwarningAsError=true Erdos918.lean`. It is an alternative to the modules. Loading both versions together would duplicate declarations.

To check the copy provided here, run these commands from this directory after installing the dependencies.

```sh
python3 bundle.py | cmp - ../Erdos918.lean
lake env lean --trust=0 -DwarningAsError=true ../Erdos918.lean
lake env lean --trust=0 -DwarningAsError=true ../checks/Raw.lean
```

The last check additionally requires the modular build. It spells out symmetry, irreflexivity and the three colour conditions without mentioning a graph library in the theorem statement.

## Reading guide

| Part | Main modules |
|---|---|
| Cardinalities, colours and the dichotomy | [Chromatic918](Chromatic918.lean), [Basics918](Basics918.lean), [Scale918](Scale918.lean), [Tags918](Tags918.lean) |
| No small cofinal family | [LargeFamily918](LargeFamily918.lean), [Large918](Large918.lean) |
| Rows, finite tests and local colouring | [Data918](Data918.lean), [Graph918](Graph918.lean), [Local918](Local918.lean) |
| Unbounded fibres and the global obstruction | [Fibre918](Fibre918.lean), [Cross918](Cross918.lean), [Global918](Global918.lean) |
| An increasing sequence inside any normal range | [GuessSpec918](GuessSpec918.lean), [Guess918](Guess918.lean), [RowsNormal918](RowsNormal918.lean) |
| Choosing a small family of rows | [RowsBounds918](RowsBounds918.lean), [RowsHigh918](RowsHigh918.lean), [Rows918](Rows918.lean) |
| Main theorem, reading of the historical wording and explicit palettes | [Solution](Solution.lean), [Variants918](Variants918.lean), [Audit918](Audit918.lean) |

The index `n` starts at zero. `Level n` is the initial ordinal of size ℵ_{n+1}. `Ix` has size ℵ_{ω+1}. A row in the finite-test graph has one sequence of entries for each level. The closure lemma says that a single row defeats every finite test on its own entries for a prescribed system of bounds. Negating the existence of a small cofinal family leads to a different graph.

The known negative variants in [Variants918](Variants918.lean) address the printed local equality in 1969. They are separate from the affirmative results for an upper bound. The first question, with global chromatic number ℵ₂, is outside the scope of this project.

## Source comparison

The [optional comparison](COMPARE.md) extracts four declarations and the chromatic cardinal definition directly from the pinned Formal Conjectures sources. The reference is used as a specification, in a separate module. The solution is checked against it. The test includes two intentionally changed specifications that must fail. See the [reports](../checks/README.md#comparing-with-the-source-statements).

For a different check, the [Lean 4.34.1 compatibility version](../checks/compat-4.34.1/) uses the original Formal Conjectures module for the chromatic cardinal. It targets the Lean and Mathlib revisions of that project.
