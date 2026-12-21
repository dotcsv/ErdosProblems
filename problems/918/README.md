# Erdős 918(ii) · When an infinite palette runs out

[Español](README.es.md) · [Paper](paper.pdf) · [LaTeX](paper.tex) · [One-file Lean proof](Erdos918.lean) · [Verification](checks/) · [Original question](https://www.erdosproblems.com/918)

Give each vertex of a network a number so neighbours always receive different numbers. Suppose you can do this on **every part of smaller cardinality**. Can the network as a whole still run out of numbers? Erdős and Hajnal asked what happens at a particular size, just above the first limit of the infinite cardinals.

**Yes, in ZFC.** Our graph has exactly $\aleph_{\omega+1}$ vertices and needs exactly $\aleph_1$ colours. Every subgraph on at most $\aleph_\omega$ vertices admits a colouring by natural numbers. The construction requires no generalized continuum hypothesis (GCH).

## What this settles

| Question | Result | Evidence |
|---|---|---|
| **918(ii)** · the second question, [1968 Problem 1](https://users.renyi.hu/~p_erdos/1968-04.pdf#page=4) and [1971 Problem 41(A)](https://users.renyi.hu/~p_erdos/1971-28.pdf#page=20) | Full affirmative answer, including arbitrary subgraphs. [Erdős in 1975](https://users.renyi.hu/~p_erdos/1975-32.pdf#page=13) specified the exact global number. | [Theorem 1](paper.pdf#page=1) · [Lean](lean/Solution.lean) |
| 918(i) · both size and chromatic number $\aleph_2$ | Previously known relative independence, even with GCH. | [Baumgartner](https://doi.org/10.2307/2274106) · [Foreman and Laver](https://doi.org/10.1016/0001-8708%2888%2990041-2) |
| Literal local equality in [1969](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=2) for (ii) | Impossible even for induced subgraphs. One colour class contains a large independent set. | [Earlier formalization by Linmiao Xu](https://github.com/linrock/math-proofs/blob/82c9238052cac467baaf930d5dbe8ae6191a574c/erdos-918/Solution.lean) · [Our check](lean/Variants918.lean) |

## Why this size is difficult

The graph uses rows of vertices labelled by infinite binary sequences. In each row, any proposed colouring by natural numbers repeats a colour on two labels differing at some bit. Edges are chosen so two rows must turn one such repetition into a conflict. A local colouring can remember a finite prefix of the label and avoid the conflict.

There might be too many possible rows. The proof splits into two cases based on whether a small family of sequences eventually dominates every sequence in a particular product. In one case we construct rows with locally separating prefixes. In the other, we test finitely many levels at a time and select a small family of rows before seeing the colouring. This keeps the graph at exactly the required size.

The construction rules out extending [Shelah's Theorem 5.2](https://shelah.logic.at/files/94995/347.pdf#page=6) to countable palettes, the case left open in [Lambie-Hanson and Rinot, footnote 3](https://arxiv.org/pdf/1708.06929#page=6). In the model of that theorem the bound at the next palette size is attained.

## Review and priority

**20 December 2026 · Checked locally in Lean · Specialist review and priority pending.**

[The main project](lean/) and [single file](Erdos918.lean) use Lean 4.37.1. Six local kernel checkers accepted both exports. A separate [Lean 4.34.1 version](checks/compat-4.34.1/) imports the original Formal Conjectures definition and verifies four part (ii) declarations. See the [explicit relation and palettes](checks/Raw.lean) and [check reports](checks/). The set-theoretic argument is in ZFC. Lean uses its own foundations.

[Rinot](https://papers.assafrinot.com/rinot12.pdf#page=15) obtained the requested parameters under additional assumptions. [Shelah's February 2013 abstract](https://arxiv.org/abs/1302.3431v2) announced a result that would suffice under GCH. [His August revision](https://shelah.logic.at/files/178189/1018.pdf#page=2) acknowledges an earlier error and uses extra hypotheses. We found no prior proof settling these parameters in ZFC. [Section 10](paper.pdf#page=9) discusses the antecedents and the limits of this search.

[Erdős Problem a Day](https://erdosproblemaday.com/problem/918) confirmed receipt of the [proof for part (ii)](https://github.com/dotcsv/ErdosProblems/tree/3d3216044062fe0742f8fcecfd168dfe74287e15/problems/918) on 20 December 2026. The AI review on 21 December marked it [VERIFIED](https://erdosproblemaday.com/submission/w7bjbd) after checking both formal statements of part (ii) in Lean. Its earlier [working report](https://erdosproblemaday.com/report/918) covers a separate conditional result.

DotCSV initiated the project and provided the computing resources. OpenAI Codex developed the proof, wrote the manuscript and formalized the result. Separate AI reviews examined the argument. No human referee has approved this manuscript.
