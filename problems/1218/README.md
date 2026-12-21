# Erdős #1218 · Walks and a partition problem at singular cardinals

[The question](https://www.erdosproblems.com/1218) · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean proof](Erdos1218.lean) · [Reproduce](lean/) · [Resumen en español](RESUMEN.md)

**Partial result, 20 December 2026.** We obtain the requested coloring assuming GCH and either of two square principles. Whether GCH alone suffices remains open here.

On 21 December 2026, Erdős Problem a Day marked this submission [PARTIAL](https://erdosproblemaday.com/submission/wzv9xk). Its AI review checked the two conditional implications in Lean. Theorem 6 and Corollaries 7 and 8 were outside its scope.

## Why four points matter

Color all triples of a very large set with the nonnegative integers. Every four points determine four triples. If those four triples have the same color, it must be zero. At the same time, every subset of a specified infinite size must contain a triple of positive color. Can both requirements be met?

In [Erdős, Hajnal and Rado, Problem 2](https://users.renyi.hu/`p_erdos/1965-14.pdf#page=39), the first unresolved parameters lead to $\mu=\aleph_\omega$, $\kappa=\mu^+$ and $\lambda=\aleph_{\omega_{\omega+1}}$. There are $\lambda^+$ points and the zero target is $\lambda$. Requiring the zero set to have size $\lambda^+$ instead gives a weaker statement with a [known proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000069).

## What the proof establishes

For singular $\mu$ and $\lambda$ with $\theta=\operatorname{cf}\mu$ and $2^\mu=\mu^+=\operatorname{cf}\lambda$, the target is

$$
\lambda^+\nrightarrow(\lambda,(4)_\theta)^3.
$$

| Result | Hypothesis or scope | Verification |
|---|---|---|
| Theorem 1 gives the coloring | Either $\square_{\lambda,\mu}$ or $\square^{\mathrm{ind}}_{\lambda,\mu^+}$ as in [Lambie-Hanson](https://arxiv.org/abs/1605.05489) | [Lean](lean/Square1218.lean) |
| Theorem 5 gives the same conclusion | A local bound (T) on the number of different club traces at certain cuts | [Lean](lean/Triples1218.lean) |
| The two specializations to #1218 | GCH and the corresponding extra premise | [Lean comparison with Formal Conjectures](checks/Compare1218.lean) |
| Theorem 6 and Corollary 7 describe a limit of this method | At a strong limit, (T) implies weak square. Relative to GCH and a supercompact, GCH can hold while (T) fails at the exact parameters of #1218 | [Written proof](paper.pdf#page=5) using [Shelah and Väisänen](https://shelah.logic.at/files/95393/787.pdf#page=25) |
| Corollary 8 bounds the strength of a possible counterexample | A counterexample under GCH would imply the existence of a non-tame mouse | [Written deduction](paper.pdf#page=7) using [Sargsyan, Theorem 0.1](https://sites.math.rutgers.edu/`gs481/square.pdf#page=2) |

The failure of (T) leaves the coloring question undecided in that model. No independence result for #1218 is claimed.

## How the proof works

[Svyable's two tests](https://github.com/Svyable/erdos-1218-palomar/blob/5c9206a6beba3cfcb5aa749a6cde6359222a909f/research/SEPARATED-LIST-COMPACTNESS.md) turn an all-zero set into a matrix in which certain patterns cannot repeat arbitrarily far out. The pair coloring behind the tests goes back to Erdős, Hajnal and Rado. The transversal argument follows [Svyable and Ian Qvist](https://github.com/Svyable/erdos-1168/blob/19215ff4855a5f19d3471f49394da6b198b1f026/Erdos1218/EHR1168.lean).

Here the matrix records ranks of minimal walks on ordinals. Near a suitable cut, many walks have a common final part in the precise sense of equation (6). Their earlier steps contribute a single bounded parameter. Fixing it forces the repetition forbidden by the tests.

## Verification and credits

The [proof guide](lean/WALKS.md) describes the modules. The [build log](checks/build.txt) and [six kernel reports](checks/kernels.json) cover the scope detailed in the [reproduction instructions](lean/README.md). The formalization proves implications with explicit hypotheses. It uses only `propext`, `Classical.choice` and `Quot.sound`. [File hashes](checks/SHA256SUMS) are relative to this directory.

DotCSV initiated the project and provided the computing resources. OpenAI Codex developed the mathematics, wrote the manuscript and formalized the conditional argument. Separate AI reviews checked the proof and its scope. Specialist peer review and priority remain to be established.
