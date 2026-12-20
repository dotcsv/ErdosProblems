# Erdős 919 in Lean 4

The main result is [the second question](Solution.lean) of [Erdős problem 919](https://www.erdosproblems.com/919). It is unconditional. The syntax of the ordinal square, the chromatic cardinal, the quantifier over all vertex sets and the comparison of order types agree with [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/919.lean#L75-L80). No file from that project is imported. See [NOTICE](NOTICE) for the source of the statements and definition.

## Run the checks

From this directory, with Git and elan available, run

```sh
./verify.sh
```

This uses Lean 4.37.1 and the pinned [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The first run needs network access for the toolchain, packages and Mathlib cache. Set `SKIP_CACHE=1` if the dependencies have already been built. To check just the main result, run `lake build Solution`. Both `lake build` and the script include all the supplements.

For an additional kernel check on a supported sandboxed system, run

```sh
CHECK_KERNELS=1 ./verify.sh
python3 check_export.py
```

The second command is an optional inventory of the theorem names and axioms in the export. The kernel check is performed by the first command. The local macOS run used `TRUST_LOCAL_EXPORT=1` as well, which disables the sandbox for the check of a freshly generated, locally trusted export. Leave this unset for unfamiliar material. See [the verification record](../checks/README.md).

## Follow the proof

| File | Contents |
|---|---|
| [Chromatic919](Chromatic919.lean) | The palette infimum and its equivalence to ordinary colouring statements |
| [Basics919](Basics919.lean) | Regularity, bounds on small subsets, injections and binary labels |
| [Graph919](Graph919.lean) | Closed countable sets, stationarily many good heights, edges and the upper bound |
| [Local919](Local919.lean) | A proper countable colouring on any set of at most ℵ₁ vertices |
| [Thinning919](Thinning919.lean) | Stationary thinning of heights and rows using Fodor's lemma |
| [Global919](Global919.lean) | A monochromatic edge in any countable colouring and theorem `Erdos919.cardinal_result` |
| [Transfer919](Transfer919.lean) | The known passage to the ordinal square, with separate palettes for heavy and light rows |
| [Solution](Solution.lean) | Theorem `Erdos919.erdos_919.variants.aleph_1` |
| [Audit919](Audit919.lean) | The target with the infimum unfolded, plus axiom reports |
| [Original919](Original919.lean) | The original question with explicit functions, ordinal multiplication and arbitrary subgraphs |
| [EH919](EH919.lean) | Minimum size of an uncountably chromatic subgraph of the eventual-disagreement graph |
| [First919](First919.lean) | Known equivalence between the ℵ₂ question and Erdős 918(i) |
| [All919](All919.lean) | All declarations for the joint export |

The first question has a relative independence result in the literature. This project formalizes its graph equivalence. It does not formalize forcing, consistency of ZFC, historical attribution or priority.
