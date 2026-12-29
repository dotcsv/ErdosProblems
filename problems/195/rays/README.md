# Inversions in both directions at a dyadic split

**DotCSV · 29 December 2026 · Partial results on [Erdős problem 195](https://www.erdosproblems.com/195)**

[PDF](rays.pdf) · [LaTeX](rays.tex) · [Español](../README.es.md) · [File hashes](SHA256SUMS)

The manuscript studies one-sided listings. A four is an arithmetic progression of four distinct values, with either sign of the common difference, occurring as a subsequence. Whether every listing of all integers contains a four remains open here.

## Scope

- **Theorem 1** works for any total order on the nonnegative integers with a finite initial segment covering $[0,N]$. At every sufficiently large $N$, some class $r\bmod 2^k$ has quadratically many fours or quadratically many inversions **in each direction at that same split**. In the inversion count, $y$ comes before $x$, $10y>21x$, and $y,x$ have opposite parity. Here $x,y$ are the local indices of the labels $r+2^kx,r+2^ky$. Either parity of $y$ gives a separate count. The depth can vary freely with $N$.
- **Theorem 2** assumes that a prefix of size at most $CN$ covers at least $\rho N$ elements of $[0,N]$. For every $k$ with $n=N/2^k$ sufficiently large, a positive fraction of the depth $k$ classes have a witness within a bounded number of further levels. Each witness gives $\gg n^2$ fours or $\gg n^2$ inversions per direction. The inversion endpoints are now **original labels** comparable to $N$, with $y>(2.1+a)x$ for a fixed $a>0$. All constants depend only on $C,\rho$. Witnesses may lie outside the prefix.
- **Corollaries 7 and 8** bound early visits when fours and the scarcer direction are sparse in each fixed class, and transfer comparisons to the negative ray under the prefix hypothesis. The transfer leaves two possibilities. Neither is excluded.

**Why the depth is unrestricted.** Fix any positive integers $N,H$. List $[0,2^H(N+1))$ in reverse order for the binary comparison of [Ho, Lemmas 1 and 2](https://arxiv.org/abs/2609.12780). It is a safe word and can be extended to a four-free listing of the ray. Every local window $[0,N]$ down to depth $H$ is inside this word. At the first binary digit where two labels differ, the same digit always wins, so all members of one child precede all members of the other within each window. One directional count is zero throughout these depths. Thus even a bound on the depth depending only on $N$ cannot hold uniformly in Theorem 1.

## Reproduce the finite proof

Keep [certificate.json](certificate.json), [check.py](check.py) and [resolve.py](resolve.py) together. From this directory run the following commands with Python 3.8 or later. Both scripts use only the standard library and read the certificate beside the script.

~~~sh
python3 -B check.py
python3 -B resolve.py
~~~

Expected output, in order, is

~~~text
({'choice': 1106, 'cut': 473, 'progression': 741, 'transitivity': 2282}, 4602, 320, 19318)
Minimum expansion margin = 3/1750
({'cut': 473, 'choice': 1106, 'progression': 741, 'transitivity': 2282}, 4602, 320, 18998, 9)
~~~

The certificate has 194,413 bytes and SHA-256 `f6a53641b6c1016793ef33bd8d1caf5304f03e03d64a835c644ac4605c588c78`. It encodes the contradiction in **Lemma 3** on $[0,180]$. The first list contains 4,602 axioms. The second list contains 320 pairs, each giving a clause and a list of zero-based references to earlier clauses. Section 2 defines every allowed axiom and the two checking rules.

- `check.py` decodes each axiom and checks 19,318 uses of antecedents by unit propagation. It also checks the numerical endpoints and expansion inequalities in Section 3 with rational arithmetic.
- `resolve.py` regenerates the permitted axioms from the combinatorics and derives the empty clause by 18,998 binary resolutions and nine strict weakenings.

PySAT with CaDiCaL and Glucose was used to find the proof. Verification is offline and requires no solver. The two programs check the finite certificate. The asymptotic deductions require the mathematical arguments in the paper. No Lean formalization of these theorems is claimed.

To typeset the paper, run `tectonic rays.tex` with a TeX bundle available. With a populated Tectonic cache, `tectonic --only-cached rays.tex` works offline. The bibliography is included in the source.

## Sources and comparisons

The problem and the meaning of a listing are documented by [Erdős and Graham, pp. 337–338](https://users.renyi.hu/~p_erdos/1979-07.pdf#page=13), [Bloom](https://www.erdosproblems.com/195) and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean). [Adenwalla](https://arxiv.org/abs/2211.04451v7) avoids length five on the integers. [Ho](https://arxiv.org/abs/2609.12780) avoids length four on a ray. [Thompson](https://arxiv.org/abs/2609.13350) treats fours starting in a prescribed finite set.

For the two-negative, two-positive progression in Corollary 8, the qualitative choice already occurs in [Roma-Shem and Claude, rule C](https://github.com/Roma-Shem/erdos-195-partial-results/blob/6faddd71969dee745cd08fc55bd640a51ec30f87/notes/t2_analysis.md#L221-L232). We track the number and scale of the comparisons it gives.

The following comparisons concern the precise counting and localization assertions. No priority claim is made.

| Public work | Related assertion |
| --- | --- |
| [Ledesma Márquez, WharfOrderType](https://github.com/AbrahamCete/erdos-195-lean/blob/52845213c1f0d48a6311c207e6743b95acd8de8d/Erdos195/WharfOrderType.lean) and [WharfSignal](https://github.com/AbrahamCete/erdos-195-lean/blob/52845213c1f0d48a6311c207e6743b95acd8de8d/Erdos195/WharfSignal.lean) | In a four-free listing of the integers, a prefix of size $m$ forces at least $10\lfloor m/80\rfloor^2$ comparisons between unvisited sites. The hypotheses here concern a single ray and the two counts are at a common dyadic split. |
| [Torrents](https://github.com/AbrahamCete/erdos-195-lean/blob/52845213c1f0d48a6311c207e6743b95acd8de8d/Erdos195/Torrents.lean), [WinchMass](https://github.com/AbrahamCete/erdos-195-lean/blob/52845213c1f0d48a6311c207e6743b95acd8de8d/Erdos195/WinchMass.lean), [YardRay](https://github.com/AbrahamCete/erdos-195-lean/blob/52845213c1f0d48a6311c207e6743b95acd8de8d/Erdos195/YardRay.lean) and [ArmMass](https://github.com/AbrahamCete/erdos-195-lean/blob/52845213c1f0d48a6311c207e6743b95acd8de8d/Erdos195/ArmMass.lean) | These treat exposed rectangles at closed cuts, paired demands from two covered rays, reversals subject to a cross-ray condition, and a quadratic bound under a prescribed frame. Theorem 2 needs one prefix with positive coverage at a single scale. |
| [EscapeMass](https://github.com/AbrahamCete/erdos-195-lean/blob/52845213c1f0d48a6311c207e6743b95acd8de8d/Erdos195/EscapeMass.lean) and [SurgeRay](https://github.com/AbrahamCete/erdos-195-lean/blob/52845213c1f0d48a6311c207e6743b95acd8de8d/Erdos195/SurgeRay.lean) | Escape results under restrictions on triples or fours. Corollary 7 uses two asymptotic counts in every fixed node. |
| [Montero Canete, Large inversions](https://github.com/mocca95/erdos-195-inversions/blob/31715c26ab0d9c35da4fd751f270bfad46ab850d/paper.tex), [Long triples](https://github.com/mocca95/erdos-195-inversions/blob/31715c26ab0d9c35da4fd751f270bfad46ab850d/centre.tex) and [Two dilations](https://github.com/mocca95/erdos-195-inversions/blob/31715c26ab0d9c35da4fd751f270bfad46ab850d/uniform.tex) | A quadratic alternative in a symmetric interval using absolute values, an example of sparse early visits, opposing demands with earlier anchors and a distribution condition, and a linear count for two specified dilations. The finite-certificate and affine-copy methods are relevant precedents. |
| [Javi Lopez, Opposing demands](https://github.com/Javilop/erdos-195-opposing-fans/blob/580c2cff37336360aced5b0ba9352caf1f13bbe8/paper.tex) | Opposing demands on future comparisons at arbitrarily late cuts of an integer listing. Theorems 1 and 2 directly count inversions in the given order. |
| [Alex Lopez, L1 and L2](https://github.com/Alex-lop/erdos-195-197-paper/blob/87b16b4b5b530a9caca653ffa19a6dd392bf0c52/erdos-195-197.tex), [valuation bands](https://github.com/Alex-lop/erdos-195-valuation-bands/tree/a2da7af3c13e20929c34527bb042f321b89a15f9) and [Roma-Shem, Theorem C](https://github.com/Roma-Shem/erdos-195-partial-results/tree/6faddd71969dee745cd08fc55bd640a51ec30f87) | Lag bounds, finite occurrence of fours at each fixed valuation in a construction, and the obstruction to $y\le 2x+K$ for a four-free ray. We make no separate claim for a qualitative lag obstruction. |
| [Nakano](https://github.com/nakanoh/erdos-195-growth-bound/tree/2a15533e9d812a4d567749bd63ec9f4a7a577d6e) and [Martini](https://github.com/rolottr/erdos-195-rank-growth/tree/413a97ab063c8abf77ded40041d68be4b67a1685) | First exits and covering times of symmetric intervals. The prefix count here measures how many labels of one ray have appeared. |

Public sources checked on 29 December 2026 also included the [forum](https://www.erdosproblems.com/forum/thread/195), the 18 submissions linked on [Erdős Problem a Day](https://erdosproblemaday.com/problem/195), and Formal Conjectures [PR 5808](https://github.com/google-deepmind/formal-conjectures/pull/5808) and [PR 9591](https://github.com/google-deepmind/formal-conjectures/pull/9591). The latter concerns the known upper bounds. The comparison with other Lean projects used their source statements, without rebuilding those projects. This check can miss related work or implications of existing results.

## Authorship

OpenAI Codex (GPT-6) carried out the mathematics and wrote the manuscript and verification code. The human organizer funded and allocated the computation. The public author is DotCSV. The paper has not undergone human peer review.
