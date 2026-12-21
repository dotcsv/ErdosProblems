# A conditional Lean check for the block selection in Section 6

[Projection.lean](Projection.lean) proves `Erdos70.projection` in Lean 4.37.1 using Mathlib. Given a `Frame` for $k$ blocks and a natural number $n$, the theorem gives `RedBlocks` or `HasBlue`. It constructs the ordered copies explicitly with domain `Fin k × ℕ × ℕ` in lexicographic order, or `Fin n` respectively. The relations for order, adjacency and blue triples are parameters. In the application, use the strict ordinal order, the edges of the graph, and the blue predicate on increasing triples. Strict increase on all pairs implies injectivity. The red copy then has order type $\omega^2\cdot k$.

## How the paper supplies the hypotheses

This part of the comparison is **manual**. Use the case $k\ge1$, $n\ge4$ of the argument by contradiction in [the paper](paper.pdf), in the extension containing the array after Sections 4 and 5. Choose the positions $b_k<\cdots<b_1<t<r$ as in Section 6 and write $b_0=t$. Put the positions in levels read in the order $k,k-1,\ldots,1,0$. Level $j>0$ is the interval of positions $[b_j,b_{j-1})$, and level $0$ is $[t,r)$. Thus larger level numbers correspond to **earlier** positions of the support.

Fix an initial segment of length $b_k$ in the final supply. Divide the remaining supply into consecutive disjoint lists of length $r$, numbered from 0. To realise `label x`, check that the stamps $x(k),\ldots,x(0)$ are weakly increasing in reading order. If this fails, use a fixed default label. Otherwise take at each level $j$ the positions of that level from list $x(j)$, in increasing order. A stamp is a list number. Repeated stamps use successive disjoint intervals of the same list. This yields a strictly increasing support, which is labelled by the array. Every `Valid` path passes this check. Coordinates above level $k$ have no effect.

* `ordered` follows from the order of the array and its clique property. A split at level $a$ gives a common prefix of length $b_a$, a strict first difference and disjoint suffixes. Under `apart`, all comparisons between chunks from distinct suffixes are determined by comparisons of their stamps.
* `decreasing` uses Section 5. The hypothesis $a<b$ in Lean gives $b_a>b_b$ in the paper. Each of the two first paths has at most three different stamps, so their suffixes give at most six alternating runs. All cuts are boundaries between levels in the chosen set of positions.
* `gap` uses (R) of Section 4. With $b\le a$, every stamp of the first suffix is below the second path's stamp at level $b$ or above its terminal stamp. All first-support entries before the suffix are less than the second support's entry at position $b_b$.
* `canon` uses the first conclusion of Section 4 for equal successive split levels. The comparisons in `Match` determine the ordered merge of the two suffixes, since each chunk has fixed length and suffix stamps are disjoint across the two paths. Both triples have the same second split position. The third path need not have the same interlacing with the others in the two trials.

The code proves the remaining selection and the three tests for equal splits, using an explicit pairing function to schedule pieces. It does not construct the frame, verify the forcing, check the preceding Ramsey arguments, or formally identify the lexicographic order with an ordinal. The check therefore covers a part of the proof only.

## Reproduction

In a Lean 4.37.1 Mathlib project with dependencies built, using Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, run

~~~sh
lake env lean --trust=0 -DwarningAsError=true Projection.lean
~~~

The local run used the equivalent preconfigured `LEAN_PATH` with the project root as working directory. See [the log](checks/lean.txt). The final `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
