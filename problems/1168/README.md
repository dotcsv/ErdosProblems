# Erdős #1168 · Avoiding triangles with countably many colours

[Original problem, p. 21](https://users.renyi.hu/~p_erdos/1971-28.pdf#page=5) · [Catalogue](https://www.erdosproblems.com/1168) · [Summary in Spanish](RESUMEN.md) · [Erdős Problem a Day](https://erdosproblemaday.com/problem/1168)

**Partial progress, 20 December 2026.** Draw an edge between every two vertices. We want every set as large as the original graph to have at least one edge whose colour is different from zero. At the same time, each positive colour must avoid triangles. We may use countably many colours. Can we do this on $\aleph_{\omega+1}$ vertices in ZFC?

Write $\mu=\aleph_\omega$ and $\kappa=\mu^+$. The target is $\kappa\nrightarrow(\kappa,(3)_\omega)^2$. The classical construction works when $2^\mu=\kappa$. Our first paper gives two sufficient hypotheses. The other papers address related questions raised in the literature. **The general question in ZFC remains open in this work.**

| Result | Files | Verification |
|---|---|---|
| Theorem 1. A uniform ultrafilter on $\mu$ with an almost base of size at most $\kappa$ suffices, with no strong limit assumption. | [Paper](paper.pdf) · [TeX](paper.tex) · [Lean](Erdos1168.lean) | [Six local checkers](checks/kernels.json) and [comparison with the catalogue formalization](checks/Compare1168.lean) including the extra hypothesis |
| Theorem 2. An unsplittable family of at most $\kappa$ strong sets suffices. Each set has a full section at infinitely many finite aleph levels. | [Paper, §6](paper.pdf#page=5) | Written proof |
| The exact and almost characters agree for each uniform ultrafilter on an infinite set, including singular sizes. This answers [Gitik's Question 4](https://www.math.tau.ac.il/~gitik/str-spectrum2.pdf#page=6) in the sense of character. | [Companion paper](character/paper.pdf) · [TeX](character/paper.tex) · [Lean](character/FilterCharacter.lean) | [Six local checkers](character/checks/kernels.json), including a corollary for maximal ideals |
| The consistency strength of the target together with $\mu$ strong limit and $2^\mu>\mu^+$ is that of a measurable cardinal $\rho$ with $o(\rho)=\rho^{++}$. This addresses [Garti, Hayut and Shelah, Question 2.9, part 2](https://arxiv.org/pdf/2502.16625v2#page=19). | [Companion paper](forcing/paper.pdf) · [TeX](forcing/paper.tex) · [Antecedents and scope](forcing/) | Written forcing proof, including a variable block construction |

Erdős Problem a Day acknowledged the [partial submission](https://github.com/dotcsv/ErdosProblems/tree/e55e35675b7fb6daad933ed3481658705c70502a/problems/1168) on 20 December 2026 under reference **6dts3p**. The AI review on 21 December marked it [PARTIAL](https://erdosproblemaday.com/submission/6dts3p). It checked Theorem 1 in Lean. Theorem 2 and the two companion papers were outside its scope.

## How the parts fit together

The first paper turns bounds on functions into a colouring using the graph of Erdős and Rado and an approach of [Svyable](https://github.com/Svyable/erdos-1168/pull/17). The argument on ultrafilters uses ideas of [Wu](https://arxiv.org/abs/2611.17643). The [character paper](character/) identifies two ways of measuring how small a base can be. It does not supply an ultrafilter of the required character in every model. The [consistency paper](forcing/) gives a direct construction in a particular model. Its proof is independent of the first two papers. Section 9 explains how earlier assertions on scales, combined with an existing reduction, also lead to the consistency conclusion.

## Reproduction and limits

* [Build instructions](lean/) and [verification notes](checks/) cover the proof of Theorem 1 with Lean 4.37.1 and pinned Mathlib. The scope check uses the [Formal Conjectures formula](https://github.com/google-deepmind/formal-conjectures/blob/e93ae72c224b7bcab07254724846a14fb5a1ee9e/FormalConjectures/ErdosProblems/1168.lean#L46). The Lean result has an extra premise named `LowCharacter`.
* [Separate instructions](character/) cover the character identity and the ideal corollary. The two formalizations use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
* Run `shasum -a 256 -c checks/SHA256SUMS` from this directory. The character paper has a separate manifest in its directory. The three papers can be built with Tectonic or two runs of XeLaTeX in their respective directories.
* DotCSV initiated the project and provided the computing resources. OpenAI Codex developed the arguments, wrote the papers and formalized the indicated results. These manuscripts have undergone AI review. Expert peer review is pending. No claim of exclusive priority is made.
