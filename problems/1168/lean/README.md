# A conditional result for Erdős problem 1168 in Lean 4

[Criterion1168.lean](Criterion1168.lean) proves the requested negative partition relation **provided** there is a uniform ultrafilter on ℵω with a base of cardinality at most ℵ_{ω+1} modulo differences of cardinality less than ℵω. The existence of such a filter is an explicit hypothesis. The [unconditional problem](https://www.erdosproblems.com/1168) remains outside the scope of this theorem.

The proof uses Lean 4.37.1 with [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The base condition is in universe zero. The conclusion in `conditional_1168` is universe-polymorphic. In [Audit1168.lean](Audit1168.lean), `symmetric_witness` spells out the hypothesis, the existence of a nonzero pair in every set of the specified cardinality and the exclusion of every monochromatic triangle of positive color. Diagonal pairs are irrelevant.

## Verification

With Lean, Lake and Python 3 installed, run the following from this directory. The first run requires access to the dependencies and their build cache.

```sh
./verify.sh
```

Set `SKIP_CACHE=1` if the listed Mathlib imports are already built. Set `CHECK_KERNELS=1` to export the named theorems, inspect the axioms and use the additional checkers provided by Lake. The sandbox uses Linux namespaces. Only for a trusted export you have just built locally, `TRUST_LOCAL_EXPORT=1` switches off this sandbox. See the [check records](../checks/README.md).

The [single file](../Erdos1168.lean) can also be checked in a project with the same Mathlib by running `lake env lean --trust=0 -DwarningAsError=true Erdos1168.lean`. It duplicates the modular declarations, so use the two forms separately. The script compares it byte for byte with the result of `python3 bundle.py`.

## Structure

| Modules | Content |
|---|---|
| [Base1168](Base1168.lean), [Pairs1168](Pairs1168.lean) | Predicates, cardinal arithmetic, increasing families, reduction to triangle-free pieces and the case of large continuum |
| [Triples1168](Triples1168.lean) | Passage from simultaneous domination on infinitely many levels to the coloring |
| [Projection1168](Projection1168.lean) | Nonregular ultrafilters, descent, projection to closure points and extraction of a covering family |
| [Growth1168](Growth1168.lean) | Countable lists and the bound on countable powers from a small dominating family |
| [Floors1168](Floors1168.lean), [Heavy1168](Heavy1168.lean) | Domination on one regular level, obtained from projections with large fibers |
| [Split1168](Split1168.lean) | A common set of levels and splitting the base using a regularizing family |
| [Criterion1168](Criterion1168.lean), [Audit1168](Audit1168.lean) | Main conditional theorem and explicit symmetric witness |

The type `Ix` has cardinality ℵ_{ω+1}. The type `Ground` has cardinality ℵω. The first level is ℵ₁, with `Level n` of cardinality ℵ_{n+1}. Every branch is proved from the displayed hypotheses. External results on forcing and the strength of consistency are not used in these Lean proofs.

## Specification

The upstream [predicate](https://github.com/google-deepmind/formal-conjectures/blob/e93ae72c224b7bcab07254724846a14fb5a1ee9e/FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean#L103-L112) and [target](https://github.com/google-deepmind/formal-conjectures/blob/e93ae72c224b7bcab07254724846a14fb5a1ee9e/FormalConjectures/ErdosProblems/1168.lean#L46) are from Formal Conjectures. See [NOTICE](NOTICE). The generated [comparison](../checks/Compare1168.lean) uses only the definition and conclusion from the source files. It checks definitional equality and then supplies the conditional theorem as a term of the requested type **with the additional assumption**. No proof or conjecture declaration is imported from the source repository.

With copies of the two unmodified files from that revision, regenerate the comparison with the following command.

```sh
python3 compare_fc.py /path/to/PartitionRelation.lean /path/to/1168.lean | cmp - ../checks/Compare1168.lean
```
