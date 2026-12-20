# Two adjacent scales and the strength of an Erdős–Hajnal partition relation

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Spanish overview](../RESUMEN.md) · [Problem 1168](../)

## What the result measures

[Garti, Hayut and Shelah, Question 2.9, second part](https://arxiv.org/pdf/2502.16625v2#page=19) asks for the consistency strength of a colouring on $\aleph_{\omega+1}$ in a model where $\mu=\aleph_\omega$ is strong limit and $2^\mu>\mu^+$. Theorem 1 gives equiconsistency over ZFC with a measurable cardinal $\rho$ of Mitchell order $\rho^{++}$. Gitik's lower bound already follows from the failure of the singular cardinal hypothesis. For the upper bound we obtain $2^\mu=\mu^{++}$ and GCH at every other infinite cardinal.

Theorem 2 computes two true cofinalities in a single model. Partition the positive integers into consecutive finite blocks, each of length at least three, using any sequence of lengths from the ground model. The product of the finite alephs at the second positions has true cofinality $\mu^{++}$. The complementary product has true cofinality $\mu^+$. In each case the order is eventual strict inequality. The last position of each block and the first of the next supply the two adjacent scales used to colour the graph.

## Antecedents and scope

* [Gitik 1991](https://doi.org/10.1016/0168-0072(91)90016-F) gives the lower bound. The upper bound uses the preparation discussed by [Friedman and Honzík](https://www1.cuni.cz/~honzikr/papers/optimal-Easton-revised.pdf#page=5). Section 3 specifies the correctness required of the embedding.
* Section 9 credits Sharon via [Gitik's account](https://www.math.tau.ac.il/~gitik/hbg1.07.pdf#page=54), Garti–Hayut–Shelah and [Svyable](https://github.com/Svyable/erdos-1168/pull/17). It explains a separate deduction using scales asserted in [Garti, Gitik and Shelah, Lemma 2.5](https://doi.org/10.1007/s10474-019-00971-0). We make no priority claim for the consistency conclusion.
* [Gitik 2019, p. 2](https://www.math.tau.ac.il/~gitik/str-spectrum2.pdf#page=2) describes a related periodic division. There $\kappa_n$ is retained, $\kappa_n^+$ is collapsed and GCH fails at $\kappa_n^{+3}$, the first of the two low positions across a block boundary. Lemma 3 here uses local GCH at that first position. Our construction proves the needed scales directly.
* The simultaneous question in part 3 and the ZFC question in [Erdős #1168](https://www.erdosproblems.com/1168) remain outside the conclusion. The forcing and consistency arguments have undergone AI review and await expert review. They have not been formalized in Lean.
