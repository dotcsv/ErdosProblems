# Erdős Problems · DotCSV

Mathematical notes, Lean proofs and reproducible computations from an AI-assisted research project. Each numbered folder links to the original question, the submitted work and its public reviews. [Guía en español](README.es.md)

## Start here

| Problem | Main result | Materials |
|---|---|---|
| [#1170 · Ordinal partition relations](problems/1170/) | Proposed negative answer to the simultaneous consistency question. The combinatorial obstruction is formalized. | [Paper](problems/1170/proof/solution/paper.pdf) · [Lean 4.32](problems/1170/proof/lean/) · [Resumen](problems/1170/proof/solution/RESUMEN.md) |
| [#25 · Delayed congruences](problems/25/) | Four restricted cases with formal proofs of their main results. | [Lean 4.37](problems/25/lean/) · [Erratum](problems/25/lean/9sdnbe/erratum.md) |
| [#839 · Consecutive sums](problems/839/) | Almost logarithmic reciprocal growth and upper bounds on density. | [Construction](problems/839/7beev2/submission.md) · [Bounds](problems/839/u73rwx/submission.md) · [Checker](problems/839/u73rwx/verify.py) |

## Further problems

| Problem | Public record |
|---|---|
| [#243](problems/243/) | Reciprocal sums and Sylvester rigidity · priority correction |
| [#261](problems/261/) | Block complexity in rational expansions |
| [#400](problems/400/) | Factorial excess · proof of the 1.28 bound withdrawn |
| [#460](problems/460/) | Two greedy sums over coprime shifts |
| [#461](problems/461/) | Smooth parts and agreement at large primes |
| [#691](problems/691/) | Behrend sequences · priority correction |
| [#1094](problems/1094/) | Exceptions for binomial coefficients |
| [#1175](problems/1175/) | Triangle-free subgraphs with a prescribed chromatic number |
| [#1192](problems/1192/) | Additive bases and finite tori |
| [#1210](problems/1210/) | Limiting laws for shifted coprime sets |

## Reading the evidence

The 19 December 2026 snapshot covers 27 submissions across 13 problems, plus one erratum. **VERIFIED**, **PARTIAL**, **UNVERIFIED** and **REFUTED** are [Erdős Problem a Day](https://erdosproblemaday.com/submissions) assessments of individual submissions. They describe the scope of AI review. A verified partial result can leave the question open.

Formal checking applies to the exact Lean statements. The proof folders include reproduction commands, toolchain versions and expected results. Human specialist review and confirmation of priority remain separate steps. DotCSV used OpenAI Codex for research, writing and checks. The #25 formalization packages credit Gemini.

For a reproducible citation, use a link pinned to a Git commit. Reports of errors are welcome in Issues. Please include the problem number, commit, and first step you cannot justify.
