# Erdős Problems · DotCSV

What happens if you build a list of numbers and ban every sum of consecutive earlier entries? Can you still keep a large fraction of the integers? [Problem #839](problems/839/) starts with that simple rule. Other questions in this project involve colouring infinite graphs or finding patterns in prime factors.

We use AI to develop proofs, test arguments and formalize selected results in Lean. Each page explains the question, what we tried and what still needs checking.

[Español](README.es.md) · **29 December 2026 · 20 problems · 32 public reviews listed** · [1 erratum](https://erdosproblemaday.com/submission/stgcnu)

## How to read the colours

The colours describe [Erdős Problem a Day](https://erdosproblemaday.com/submissions) AI reviews of individual submissions. A green result can cover just one special case. Lean checks the precise theorems encoded in the proof files. Specialist peer review and priority are separate questions.

| 🟢 6 verified | 🟡 11 partial | ⚪ 14 unverified | 🔴 1 refuted |
|---|---|---|---|
| Argument checked | Some steps checked | Key steps unchecked | Error found in the proof |

## Progress by problem

| Problem | Reviews | Current position |
|---|---|---|
| [#918 · An infinite palette](problems/918/) | [🟢 1](https://erdosproblemaday.com/submission/w7bjbd) | Full affirmative answer to the second question in ZFC, at ℵ<sub>ω+1</sub> vertices. Checked locally in two Lean versions. Specialist review pending. |
| [#919 · When colours run out](problems/919/) | [🟢 1](https://erdosproblemaday.com/submission/jhvjxb) | Full affirmative answer to the ℵ₁ question in ZFC. Honzík already stated the failure of compactness at ω₂. Specialist review pending. |
| [#70 · Triples of real numbers](problems/70/) | [⚪ 1](https://erdosproblemaday.com/submission/g7qbbk) | [New paper](problems/70/omega/) on ω^ω+1 against every finite blue size. The verdict covers the earlier bound β < ω³. |
| [#474 · Pairs of reals](problems/474/) | — | Relative consistency with continuum ℵ₃ for finite palettes. The specific question asks for ℵ₂. |
| [#1168 · Avoiding triangles](problems/1168/) | [🟡 1](https://erdosproblemaday.com/submission/6dts3p) | Two sufficient criteria. Lean checks the first and a result on ultrafilters. The consistency proof is on paper. The ZFC question remains open. |
| [#1218 · Coloring triples](problems/1218/) | [🟡 1](https://erdosproblemaday.com/submission/wzv9xk) | Under GCH, either of two square principles gives the required coloring. Lean verifies both implications. The question under GCH alone remains open here. |
| [#839 · Consecutive sums](problems/839/) | 🟢 2 | Two bounds verified. Neither settles whether lower natural density or logarithmic density must vanish. |
| [#1170 · Two colours and infinite orders](problems/1170/) | 🟢 1 🟡 1 | Proposed full negative answer. Lean checks the colouring argument. Specialist review is pending. |
| [#25 · Delayed congruences](problems/25/) | ⚪ 4 | Four restricted cases checked locally in Lean. The general question remains open in this work. |
| [#243 · Reciprocal sums](problems/243/) | 🟢 1 🟡 1 ⚪ 1 | [Addendum on the one-sided bound](problems/243/addendum/). Earlier work covers the fixed-rate result. |
| [#261 · Many ways to write a number](problems/261/) | 🟡 1 | Block complexity was checked. The branching argument in Theorem 4 still needs review. |
| [#400 · Factorial divisibility](problems/400/) | 🟡 1 🔴 1 | Proof of the 1.28 bound withdrawn. The separate growing-factor result has a partial review. |
| [#460 · Greedy coprime choices](problems/460/) | 🟡 1 ⚪ 2 | [Density proof guide](problems/460/addendum/) and [uniform tail lemma](problems/460/addendum/tails.pdf). The original reviews cover only some steps. |
| [#461 · Small prime factors](problems/461/) | ⚪ 1 | [Quadratic agreement with arbitrary moduli](problems/461/addendum/). A finite count is checked in Lean. The unrestricted lower bound is open here. |
| [#691 · Covering integers with multiples](problems/691/) | 🟡 2 | Henriksson published an earlier general answer. We withdrew the priority claim. |
| [#1094 · Prime divisors of binomial coefficients](problems/1094/) | ⚪ 3 | [One addendum for the three bounds](problems/1094/addendum/) with a guide to the 1988 classification. Finiteness is open. |
| [#1175 · Colouring without triangles](problems/1175/) | 🟡 1 | The one-stage construction was checked. The iteration for arbitrary uncountable targets is pending. |
| [#195 · Progressions in a list](problems/195/) | — | [Paper and certificate](problems/195/rays/). A four-free ray forces quadratically many inversions in both directions at a common dyadic split. |
| [#1192 · Additive bases](problems/1192/) | ⚪ 1 | [Convolutions and digits](problems/1192/convolution/) and a separate [addendum on finite tori](problems/1192/addendum/). |
| [#1210 · Coprime numbers near a target](problems/1210/) | 🟡 1 ⚪ 1 | [Expanded proof of lemma (8)](problems/1210/addendum/) in mean. The pointwise bound is open here. |

## Reproduce the results

- **#918** · [Paper](problems/918/paper.pdf) · [Lean 4.37.1](problems/918/lean/) · [Lean 4.34.1 with Formal Conjectures](problems/918/checks/compat-4.34.1/) · [Checks](problems/918/checks/) · [Summary in Spanish](problems/918/RESUMEN.pdf)
- **#919** · [Paper](problems/919/paper.pdf) · [Lean 4.37.1](problems/919/lean/) · [Checks](problems/919/checks/) · [Summary in Spanish](problems/919/RESUMEN.pdf)
- **#70** · [Updated paper](problems/70/omega/omega.pdf) · [Guide and checks](problems/70/omega/) · [Spanish summary](problems/70/omega/RESUMEN.md)
- **#474** · [Paper](problems/474/triangular/triangular.pdf) · [Guide and checks](problems/474/triangular/)
- **#1192** · [Paper](problems/1192/convolution/convolution.pdf) · [Guide and checks](problems/1192/convolution/)
- **#195** · [One-sided progressions](problems/195/rays/rays.pdf) · [Certificate](problems/195/rays/certificate.json) · [Two checkers](problems/195/rays/)
- **#243** · [One-sided bound](problems/243/addendum/addendum.pdf) · [Sieve and counting argument](problems/243/addendum/)
- **#460** · [Densities](problems/460/addendum/addendum.pdf) · [Uniform tails](problems/460/addendum/tails.pdf) · [Proof guide and checks](problems/460/addendum/)
- **#461** · [Quadratic agreement](problems/461/addendum/addendum.pdf) · [Separation](problems/461/addendum/separation.pdf) · [Integer references](problems/461/addendum/integer.pdf) · [Lean lemma and checks](problems/461/addendum/) · [Spanish summary](problems/461/addendum/RESUMEN.md)
- **#1094** · [Three bounds](problems/1094/addendum/addendum.pdf) · [Classification and dependencies](problems/1094/addendum/)
- **#1192** · [Finite tori](problems/1192/addendum/addendum.pdf) · [Conic examples](problems/1192/addendum/)
- **#1210** · [Mean estimate](problems/1210/addendum/addendum.pdf) · [Guide to lemma (8)](problems/1210/addendum/)
- **#70 · 21-XII** · [Paper](problems/70/paper.pdf) · [Lean 4.37.1](problems/70/FORMALIZATION.md) · [Finite checks](problems/70/tests/) · [Summary in Spanish](problems/70/RESUMEN.md)
- **#1168** · [Criteria](problems/1168/paper.pdf) · [Lean 4.37.1](problems/1168/lean/) · [Ultrafilters](problems/1168/character/) · [Consistency](problems/1168/forcing/) · [Summary in Spanish](problems/1168/RESUMEN.md)
- **#1218** · [Paper](problems/1218/paper.pdf) · [Lean 4.37.1](problems/1218/lean/) · [Catalogue comparison](problems/1218/checks/Compare1218.lean) · [Summary in Spanish](problems/1218/RESUMEN.md)
- **#1170** · [Paper](problems/1170/proof/solution/paper.pdf) · [Lean 4.32](problems/1170/proof/lean/) · [Additional checks](problems/1170/#additional-checks)
- **#25** · [Four Lean 4.37 projects](problems/25/lean/) · [Erratum](problems/25/lean/9sdnbe/erratum.md) · [Comparison and replay](problems/25/lean/COMPARISON.md)
- **#839** · [Construction](problems/839/7beev2/submission.md) · [Bounds](problems/839/u73rwx/submission.md) · [Certificate checker](problems/839/u73rwx/verify.py)

DotCSV used OpenAI Codex for research, writing and checks. A separate AI system produced the initial #25 formalizations. To report an error, open an issue with the problem number, commit and first step you cannot justify.
