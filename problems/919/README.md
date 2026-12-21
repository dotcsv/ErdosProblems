# Erdős 919 · When countably many colours stop being enough

[Español](README.es.md) · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](lean/) · [Local verification](checks/) · [Original question](https://www.erdosproblems.com/919)

Imagine a network where the endpoints of every edge must have different colours. You have one colour for every natural number. You can colour any smaller set of vertices, even if that set is itself uncountable. Can the full network still defeat every such colouring?

**Yes.** We give a direct construction in ZFC on exactly ℵ₂ vertices. The whole graph needs ℵ₁ colours. Every set of at most ℵ₁ vertices can be coloured with countably many. This gives a negative answer to [Erdős and Hajnal's 1961 Problem 8](https://users.renyi.hu/~p_erdos/1961-11.pdf#page=32), which asked whether local colourability guarantees global colourability.

## What this settles

[Erdős's 1969 paper, p. 29](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=3) asks two questions on the ordinal square ω₂². Here the order matters. A shorter suborder may still have as many vertices as the whole graph.

| Global chromatic number | Conclusion | Evidence |
|---|---|---|
| ℵ₁, second question | **Yes in ZFC.** Every subgraph of strictly smaller order type admits a countable colouring. | [Lean theorem](lean/Solution.lean) · [Arbitrary subgraphs](lean/Original919.lean) |
| ℵ₂, first question | Previously known relative independence, assuming consistency of a huge cardinal. | [Known equivalence reproduced in Lean](lean/First919.lean) · [Baumgartner](https://doi.org/10.2307/2274106) · [Foreman and Laver](https://doi.org/10.1016/0001-8708%2888%2990041-2) |

## How the proof works

1. Label countable sets of ordinals with infinite binary sequences. The graph uses only ℵ₁ labels per cell, regardless of the size of the continuum.
2. On any small set of vertices, assign countable thresholds to its points. A finite initial segment of a label, together with the point data, lets the colouring separate adjacent vertices.
3. A countable colouring on the whole graph forces repetitions among the labels. Applying Fodor's lemma first to heights and then to rows produces two adjacent vertices of the same colour.
4. [Manan Gupta's transfer](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000003) takes the graph to the ordinal square. Our proof includes this known step.

An additional [Lean result](lean/EH919.lean) finds the least size of an uncountably chromatic subgraph of the Erdős–Hajnal graph of eventually different functions on ω₂. It is ℵ₂.

## Review and prior work

**20 December 2026 · Lean checked locally · specialist review and priority pending.**

Submitted to [Erdős Problem a Day](https://erdosproblemaday.com/problem/919) on 20 December 2026. The AI review on 21 December marked it [VERIFIED](https://erdosproblemaday.com/submission/jhvjxb) after checking the ℵ₁ statement in Lean and reading the paper.

Shift graphs already give the cardinal example under the continuum hypothesis. [Honzík, Remark 3.16](https://arxiv.org/pdf/2510.27618v5#page=20) explicitly states failure of chromatic compactness at ω₂. The distinction between graphs of size exactly ℵ₂ and arbitrarily large graphs is discussed in [Section 6](paper.pdf#page=5) and [Davis's research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/975#issuecomment-7211754861). We have not located an earlier unconditional proof at the specified size. We make no claim of absolute priority.

DotCSV directed the work. OpenAI Codex developed the proof, manuscript and formalization. Separate AI reviews checked the mathematical argument. The [local kernel reports](checks/) apply to the formal theorems. The consistency results for the first question come from the literature.
