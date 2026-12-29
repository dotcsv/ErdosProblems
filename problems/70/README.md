# Erdős #70 · Triple colourings of the real line

**December 28 update.** [New partial result and review guide](omega/) for $\omega^\omega+1$ and every finite blue size, with longer finite tails against four on the real line. The paper below and its [UNVERIFIED verdict](https://erdosproblemaday.com/submission/g7qbbk) concern the earlier bound.

[Problem](https://www.erdosproblems.com/70) · [Original question, p. 223](https://www.renyi.hu/~p_erdos/1987-28.pdf#page=1) · [Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Español](RESUMEN.md) · [Lean guide](FORMALIZATION.md)

**Partial result, 21 December 2026.** Colour every three-element subset of an uncountable set of real numbers red or blue. If we cannot find five points with all ten triples blue, how far can we go in prescribing the order of an all-red set?

The argument works for every finite blue target $n\ge2$. We may prescribe any finite number of successive red blocks of type $\omega^2$. Each block has infinitely many rows, each row itself an increasing infinite sequence. Triples crossing rows and blocks are red too. No regularity assumption is made on the colouring.

## Statement and scope

For every ordinal $\beta<\omega^3$ and integer $2\le n<\omega$, the manuscript proves in ZFC

$$
\omega_1\longrightarrow(\beta,n)^3,\qquad
L\longrightarrow(\beta,n)^3
\quad\text{for every uncountable }L\subseteq\mathbb R.
$$

This includes the usual real order in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/70.lean). The statement for the initial ordinal of cardinality continuum follows by restriction to its first $\omega_1$ points. The first uncovered red target is **$\omega^3$** for $n\ge4$. The number of chosen first-difference positions grows with the number of blocks. The finite constructions need not agree with one another.

| Step | Method | Check |
|---|---|---|
| Sections 2–3 | Proper forcing, finite sets of neighbours and induction on the blue size | Written proof |
| Sections 4–5 | A tree of labels, control of the last point of a triple, and a finite Ramsey argument | Written proof and finite pattern tests |
| Section 6 | Selecting the ordered red blocks | Written proof and [conditional Lean theorem](Projection.lean) |
| Final transfer | Increasing pairs among $\omega_1$ distinct points of $L$ | Written proof |

## Earlier results

[Jones (2018)](https://doi.org/10.1090/proc/13503) obtains $\omega\cdot2+1$ on $\omega_1$ for all finite blue sizes. For blue size four, [Komjáth (2025), end of 10/A](https://doi.org/10.1017/bsl.2025.1), attributes $\omega^2+1$ on $\omega_1$ to unpublished work of Schipperus. [Rusakiewicz](https://github.com/AshSparkSoftware/erdos70-real-orders/blob/7f1e9c0db633709e5520cd13e87d6015d86d6027/proof.md) gives the Jones bound on uncountable sets of reals and a result for all countable red targets under regularity hypotheses. The manuscript gives the comparison and references in Section 1.

## Reproduction

The proof does not depend on computation. To rebuild the paper, run `tectonic paper.tex` or run XeLaTeX twice. The independent finite checks use the Python standard library. Run the following commands from this directory without Python optimisation.

~~~sh
(python3 -B tests/checkcube.py && python3 -B tests/domain.py) > cube.out
diff -u tests/cube.txt cube.out
python3 -B tests/independently.py > independent.out
diff -u tests/independently.txt independent.out
~~~

The second implementation exercises 23 run schemes, 131,450 triples from the block construction and 815,774 eligible triples of finite supports. The [Lean guide](FORMALIZATION.md) describes each hypothesis and gives the command for checking the final selection. The [hashes](checks/SHA256SUMS) use paths relative to this directory.

DotCSV initiated the project and provided the computing resources. OpenAI Codex developed the mathematical argument, wrote the paper and formalized the final selection. Separate AI reviews examined the proof. Specialist peer review and priority remain to be established.
