# Walks and the conditional partition relation

Formalization by OpenAI Codex in Lean 4.37.1 with mathlib.

The ten modules ending in [Bloom1218.lean](Bloom1218.lean) prove Theorems 1 and 5 of *Walks and a partition problem at singular cardinals*. **The question under GCH alone remains open in this work.** The results about weak square, forcing and inner models are outside this chain of proofs.

## Statements

All names below belong to the namespace `Erdos1218`. Write κ = μ⁺ and θ = cf μ.

| Declaration | Assumptions | Conclusion |
| --- | --- | --- |
| [`negative_of_traces`](Triples1218.lean) | μ and λ singular, cf λ = κ, $2^\mu=\kappa$, `TraceCondition mu lam` | $\lambda^+\nrightarrow(\lambda,(4)_\theta)^3$ |
| [`negative_of_square`](Square1218.lean) | Same cardinal hypotheses, with either `SquareWidth lam mu` or `IndexedSquare lam mu` in place of the trace condition | $\lambda^+\nrightarrow(\lambda,(4)_\theta)^3$ |
| [`bloom_of_traces`](Bloom1218.lean) | GCH and the trace condition at the parameters of problem 1218 | The relation above with θ = ℵ₀ |
| [`bloom_of_square`](Bloom1218.lean) | GCH and either square hypothesis at those parameters | The same countable-color relation |

The first two statements are universe-polymorphic. The last two specialize to $\mu=\aleph_\omega$, $\kappa=\aleph_{\omega+1}$ and $\lambda=\aleph_{\omega_{\omega+1}}$ in universe 0. They use only the instance of GCH at μ. Lean proves both singularity claims and both cofinality identities.

[`Negative lam theta`](Triples1218.lean) gives a function on subsets of the initial ordinal of λ⁺ with values in the initial ordinal of θ. Its requirements concern **unordered triples**. For every color p and every H of at least the target size there must be a three-element subset of H whose color differs from p. The target for ordinal index 0 is λ. Every other target is 4. Values on sets of any other size are immaterial.

## The trace hypothesis

[`TraceCondition`](Triples1218.lean) fixes a point of ordinal index λ, a cofinal sequence of infinite cardinal bounds indexed by κ, and θ ladder systems. [`Diagonal`](Diagonal1218.lean) quantifies over each strict upper endpoint ξ above that point with cf ξ = κ. A system and a continuous strictly increasing cofinal map to ξ may be chosen separately for each ξ. Stationarily many nonzero limit indices α must satisfy the trace bound for this system at the corresponding cut δ.

[`Ladder.Few`](Trace1218.lean) uses a family of at most μ representatives. Each relevant trace must agree with some representative on an interval (b, δ) with b < δ. Only vertices t with δ < t < ξ enter the bound. The trace at δ must be cofinal in δ and have size at most the supremum of the cardinal bounds before α. No bound is imposed on the number of distinct initial segments below b.

The proof allows nondecreasing cardinal bounds and arbitrary permitted clubs at successor vertices, including the predecessor singletons in the manuscript. The normal map may start below the point of index λ. Its values eventually exceed that point. These choices allow the hypotheses used in the paper.

## Proof guide

The modules appear here in dependency order.

1. [Walk1218.lean](Walk1218.lean) defines the next step as the least club element at least as large as the destination. Strict descent justifies the recursion defining `Ladder.q`. The proof of `Ladder.column_small` bounds the possible first steps by mᵢ⁺ and applies induction to the remaining walk.
2. [Trace1218.lean](Trace1218.lean) proves `Ladder.decompose`, `trace_bound`, `from_trace`, `encode` and `stabilize`. A column is determined on a tail below δ by a lower row index, a constant contribution to the maximum and an optional trace representative. The absent representative covers walks reaching δ. Both numerical indices are below α. At most μ such descriptions occur, so one holds on cofinally many columns. This fixes the entire rank function on a common final interval.
3. [Rows1218.lean](Rows1218.lean) derives the order type of a hypothetical large zero set, builds separated rows by recursion and rules out a repeated vector on μ of those rows. The column sequence need only lie eventually above each earlier point. The two tests and the separated-row argument follow Svyable, *Separated-list transversal compactness*.
4. [Diagonal1218.lean](Diagonal1218.lean) aligns the row cut with the normal map. To ensure that every final segment of α contains at least μ indices, the proof closes α under a function assigning to each earlier i an upper bound for μ indices above i. The theorem `Diagonal.hits` concludes that some test succeeds.
5. [Transversal1218.lean](Transversal1218.lean) proves the free transversal lemma by disjoint sampling and greedy coloring of stages.
6. [Pairs1218.lean](Pairs1218.lean) proves the positive pair relations have the hitting property and are triangle-free. This uses the construction of Erdős, Hajnal and Rado in its transversal formulation following Svyable and Ian Qvist. The relations may overlap. Selection of a single witness takes place at the triple stage.
7. [Triples1218.lean](Triples1218.lean) tags a successful test with its ladder and pair color. Three suitable faces of any putative positive monochromatic four-set would give a triangle of that pair color. The proof transports the construction from the interval above λ, passes to unordered triples and maps the empty tag to ordinal index zero.
8. [Club1218.lean](Club1218.lean) constructs normal cofinal maps and the cardinal bounds and proves the diagonal condition from a uniform local estimate.
9. [Square1218.lean](Square1218.lean) derives the estimate for Schimmerling's width bound and for Cummings–Foreman–Magidor indexed square. The definitions follow Lambie-Hanson, *Aronszajn trees, square principles, and stationary reflection*, Definitions 1.3 and 2.1. The intermediate result `BoundedIndexed.traces` needs only the common order-type bound λ in place of the indexed regular bounds. The map α ↦ ω · (α + 1) supplies λ many nonzero limits below λ for the counting argument.
10. [Bloom1218.lean](Bloom1218.lean) computes the cardinals in problem 1218 and applies the general theorems.

The ranks come from taking cardinalities of the ordinal positions in Todorčević’s minimal walk and applying the level map. For the underlying walk function see Inamdar and Rinot, *Walks on uncountable ordinals and non-structure theorems for higher Aronszajn lines*, Definition 4.11. The ten modules import only each other and mathlib. After building them, the following Lean commands report the dependencies of the main declarations.

```lean
import Bloom1218

#print axioms Erdos1218.negative_of_traces
#print axioms Erdos1218.negative_of_square
#print axioms Erdos1218.bloom_of_traces
#print axioms Erdos1218.bloom_of_square
```

For each declaration Lean reported only `propext`, `Classical.choice` and `Quot.sound`.
