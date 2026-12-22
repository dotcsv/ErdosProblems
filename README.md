# Countable chromatic incompactness at ℵ_{ω+1} for Erdős 918(ii)

[Question](https://www.erdosproblems.com/918) · [Statement for comparison](problems/918/Challenge.lean) · [Proof of `Erdos918.direct`](problems/918/Audit918.lean) · [Manuscript](https://github.com/dotcsv/ErdosProblems/blob/3d3216044062fe0742f8fcecfd168dfe74287e15/problems/918/paper.pdf)

There is a graph on exactly ℵ_{ω+1} vertices with chromatic number exactly ℵ₁ such that every subgraph on at most ℵ_ω vertices admits a proper colouring by natural numbers. This answers the second question of Erdős problem 918 with the local upper bound. The proof splits according to the existence of a small eventually dominating family in a product of regular cardinals. It requires no extra cardinal arithmetic assumption.

## Proof and scope

Why can every smaller subgraph be countably coloured when the full graph cannot? The construction splits into two cases. Without a small eventually dominating family, locally separating prefixes allow a countable colouring on each small set. In the other case, finite tests on levels of a row separate adjacent vertices locally. A guessing argument selects rows before any colouring is specified. Repeated colours on different binary labels then force a monochromatic edge globally.

The quantifier over subgraphs includes arbitrary deletions of edges. The bound on local colourings is an inequality. Requiring equality even on edgeless subgraphs would give a different problem. The first question of #918 is outside the comparison.

The [manuscript, §10](https://github.com/dotcsv/ErdosProblems/blob/3d3216044062fe0742f8fcecfd168dfe74287e15/problems/918/paper.pdf) discusses earlier work, including results under additional hypotheses, the earlier announcement and revision by Shelah, and the connection with Eisworth's observation. The proof here uses neither GCH nor a scale hypothesis.

The compared statement spells out proper colourings. A proper colouring by ω₁ supplies the upper bound, and a monochromatic edge in every assignment of natural numbers supplies the lower bound. Lean checks the graph theorem in its ambient universe. The paper presents the set-theoretic argument in ZFC.

## Verification

With elan installed, run from this branch's root

```sh
cd problems/918
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex Mathlib.Combinatorics.SimpleGraph.Subgraph Mathlib.SetTheory.Cardinal.Cofinality.Club Mathlib.SetTheory.Cardinal.Continuum Mathlib.SetTheory.Cardinal.Regular
lake build
```

Only Challenge has a deliberate placeholder. The proof imports no Challenge. The GitHub Actions workflow runs Palomar's full mechanical check for this exact revision. See [metadata](problems/918/formalization.yaml) and [attributions](NOTICE).

DotCSV directed the work and maintains the project. OpenAI Codex (GPT-6) developed the argument, manuscript and Lean proof. [Erdős Problem a Day](https://erdosproblemaday.com/submission/w7bjbd) independently rebuilt the original proof. EPAD checked the two part (ii) formulations in Lean and read portions of the manuscript. The reviews were automated. Specialist review and priority remain open.
