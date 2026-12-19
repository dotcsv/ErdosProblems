# A negative partition relation at the second uncountable cardinal

This directory contains the Lean 4 formalization accompanying the [manuscript](../solution/paper.pdf) on [Erdős problem 1170](https://www.erdosproblems.com/1170). It was developed for DotCSV with OpenAI Codex. The statements of Theorem 1 and Proposition 6 are proved without hypotheses other than those in the paper. There is no numerical search or certificate supplied as an axiom.

## Reproduce the checks

The pinned versions are Lean **4.32.0** and [Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997). The build requires Bash, Git, standard Unix tools and elan with this Lean toolchain installed. In a new environment, install the toolchain with `elan toolchain install leanprover/lean4:v4.32.0`. A first build needs network access for Mathlib and its dependencies, several GB of free space and a writable project directory. No installation of ErdosLab is required.

From **this directory** run

```sh
shasum -a 256 -c SHA256SUMS
bash replay.sh --fresh
```

On Linux, `sha256sum -c SHA256SUMS` also works. From the full ErdosLab checkout the equivalent build command is `bash research/1170/lean/replay.sh --fresh`. In the standalone archive it is `bash lean/replay.sh --fresh`.

The script writes to the local `.cache` directory. It uses a pinned Mathlib checkout and a new directory for the compiled project files on every run. It compiles with `--trust=0 -DwarningAsError=true`, compares 21 axiom reports byte for byte with [expected-axioms.txt](expected-axioms.txt), and invokes Lean's `leanchecker` on each local module. With `--fresh` it also replays the environment of the combined audit module from an empty environment. Expect the final message `Proof and axiom checks passed.` An example run is preserved in [verified.txt](verified.txt) with the local root replaced by `<project>`. Each of the 21 declarations uses only `propext`, `Classical.choice` and `Quot.sound`. The supplied replay is an additional check by Lean's own kernel. It is not an independently implemented proof assistant.

## Statements to inspect first

All names below are in namespace `Erdos1170`. The primary files can be read without running the build.

| Name | Meaning |
|---|---|
| [witness_1170](Erdos1170.lean) | Explicitly quantifies over all two-element subsets of the initial ordinal ω₂, colours in Fin 2 and all subsets of order type δ = ω₁·ω₁ + ω·ω. Also proves δ < ω₂. |
| [erdos_1170](Erdos1170.lean) | Negates the assertion that the positive partition relations hold simultaneously at all α < ω₂. |
| [articleCH](Rectangles1170.lean) | For H below T of types ω₁² and ω² there is a row in H seeing both colours in T, under CH. |
| [no_mono_copy](Ordinals1170.lean) | Symmetric colouring on ordinals below ω₂ tested on strictly increasing maps from ordinals below δ. The same file checks nonvacuity and ω₁² + 1 < δ. |
| [graph_negative_expanded1170](Graph1170.lean) | Complementary simple graph version corresponding to [Formal Conjectures PR 4215](https://github.com/google-deepmind/formal-conjectures/pull/4215). The equivalence is proved for every target. |
| [no_binary_square_ch](Rectangles1170.lean) | The two-colour consequence for products of two sets of type at least δ under CH. |
| [no_countable_square_zfc](Square1170.lean) | Proposition 6 on the failure of the countable-colour square assertion. This has no CH hypothesis. |

## Proof structure

- [Basics1170](Basics1170.lean) and [Interfaces1170](Interfaces1170.lean) define the two ordinals, the finite sets and tests, the word system, the small sets and the rectangle assertion. The structures are interfaces for intermediate lemmas. Their inhabitants are constructed in the development.
- [Words1170](Words1170.lean) constructs the finite words by recursion. Besides the tower case used in the colour proof, `terminal_partition` gives a partition by the fibres of a monotone map with countable range, and `joint_countable` proves joint comparison for every nonempty countable family of columns.
- [Scheme1170](Scheme1170.lean) constructs the parity tests and thresholds under CH. The same function serves as threshold and label. [Colour1170](Colour1170.lean) uses a fixed extra tag of zero for the finite sets and proves the stronger conclusion about a single row in a block.
- [Order1170](Order1170.lean) supplies the ordinal cut and the comparison of reals under failure of CH. [Erdos1170](Erdos1170.lean) combines the two cases. The extra formulations above provide checks on the intended statement.
- [Audit1170](Audit1170.lean) imports all modules and lists the declarations audited.

## Scope

Lean checks the combinatorial negation in the ambient mathematical universe. The accompanying set-theoretic proof carries out the constructions in ZFC. Hence ZFC proves the negation of the simultaneous assertion, answering the consistency question. The archive does not encode a syntactic provability predicate or construct a model of ZFC inside Lean. Scientific priority and external review are separate questions.
