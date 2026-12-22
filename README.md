# Countable colourings below the ordinal square ω₂ · ω₂ for Erdős 919

[Question](https://www.erdosproblems.com/919) · [Statement for comparison](problems/919/Challenge.lean) · [Proof of `Erdos919.all_subgraphs`](problems/919/Original919.lean) · [Manuscript](https://github.com/dotcsv/ErdosProblems/blob/efd355bab72e615d15f28cb6af85d55805de9467/problems/919/paper.pdf)

There is a graph on the ordinal ω₂ · ω₂ with chromatic number exactly ℵ₁ such that every subgraph whose vertex set has smaller inherited order type admits a proper colouring by natural numbers. This answers the ℵ₁ question in Erdős problem 919. A graph on exactly ℵ₂ vertices with the corresponding local cardinal bound is first constructed without assuming CH. The proof then applies the known ordinal-square transfer of Manan Gupta.

## Proof and scope

The graph must resist every colouring by natural numbers. A subgraph can have equally many vertices as the entire graph and still have smaller order type. The proof handles that distinction in two stages.

First, binary labels on countable sets of ordinals give a graph on exactly ℵ₂ vertices. On a small set, thresholds and finite prefixes of the labels provide a countable colouring. Globally, pressing down on heights and rows forces a repeated colour on adjacent vertices. Next, [Manan Gupta's transfer](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000003) replaces each vertex by a row of length ω₂. A subset of smaller order type keeps at most ℵ₁ full-sized rows.

This addresses the second question, with global chromatic number ℵ₁. The ℵ₂ question is separate. [Honzík, Remark 3.16](https://arxiv.org/pdf/2510.27618v5#page=20) already states a failure of chromatic compactness at ω₂. See [the manuscript, §6](https://github.com/dotcsv/ErdosProblems/blob/efd355bab72e615d15f28cb6af85d55805de9467/problems/919/paper.pdf) on exact size and the relevant literature. We make no claim of priority for the cardinal example or the ordinal transfer.

The compared statement spells out proper colourings. A proper colouring by ω₁ supplies the upper bound, and a monochromatic edge in every assignment of natural numbers supplies the lower bound. Lean checks the graph theorem in its ambient universe. The paper presents the set-theoretic argument in ZFC.

## Verification

With elan installed, run from this branch's root

```sh
cd problems/919
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex Mathlib.Combinatorics.SimpleGraph.Subgraph Mathlib.SetTheory.Cardinal.Cofinality.Club Mathlib.SetTheory.Cardinal.Continuum Mathlib.SetTheory.Cardinal.Regular
lake build
```

Only Challenge has a deliberate placeholder. The proof imports no Challenge. The GitHub Actions workflow runs Palomar's full mechanical check for this exact revision. See [metadata](problems/919/formalization.yaml) and [attributions](NOTICE).

DotCSV directed the work and maintains the project. OpenAI Codex (GPT-6) developed the argument, manuscript and Lean proof. [Erdős Problem a Day](https://erdosproblemaday.com/submission/jhvjxb) independently rebuilt the original proof. EPAD checked the ℵ₁ statement in Lean and reviewed the written argument. The reviews were automated. Specialist review and priority remain open.
