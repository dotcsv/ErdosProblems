# Comparing all preimages over one target

[Addendum PDF](addendum.pdf) · [LaTeX](addendum.tex) · [Markdown](addendum.md) · [Original note](32s2ce.md) · [Original references](32s2ce-links.txt) · [Español](../README.es.md) · [Checksums](SHA256SUMS)

**Scope.** This guide addresses the [review of 32s2ce](https://erdosproblemaday.com/submission/32s2ce). It concerns multiplicative tests on admissible varieties in a finite torus. It is independent of the later [paper on weighted convolutions](../convolution/). Neither work determines whether a basis as in [problem 1192](https://www.erdosproblems.com/1192) exists.

Fix $r\ge3$, $d,D\ge1$, put $n=rd$ and use a product of finite extensions of $\mathbf F_q$ of total dimension $n+1$. The hypotheses in §1 on **every** $d$-fold coordinate section are essential to the proof. For $1\le m\le c\log q$ admissible tests, at least $C^{-m}q^n$ targets are missed by their union for sufficiently large $q$. The constants depend only on $r,d,D$. Signs, translates and repetitions are allowed.

## Guide to sections 4–6 of the original paper

1. Read §§1–2 of the addendum for the simultaneous comparison of all ordered preimages. It uses a common splitting field at both ends of each swap, keeping relations between repeated tests intact.
2. In §3 check the path corrections for each omitted label and the convention for the Frobenius permutation. Section 4 describes the descent and the degree bounds on the joint component.
3. In §5 check the number of simple preimages, the exceptional rational targets and the use of the intrinsic dimension in the finite-field point estimate. The original paper gives the application to integers.

For the common-line model see the sharper density formula of [OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-1192-quadratic-energy/signed/). [Lidia López Sanz](https://github.com/llopez-s/erdos-1192-weighted-moment-curves/blob/0aa91c3de8fd50b66d31c45e8fbf305049df2605/toric.tex#L159-L166) discusses a later use of the ordering comparison. A citation does not verify the general theorem.

## Finite examples

Run from this directory in Python 3.10 or later without external libraries.

~~~sh
python3 -B check_conics.py
python3 -B direct.py
~~~

The [first program](check_conics.py) checks 24 label permutations and enumerates 288,544 ordered triples across eight examples with two conics, both split and with quadratic factors. Compare the output with [the table](check_conics.txt). The [second program](direct.py) reads that table and checks the counts independently by differentiating the product in homogeneous coordinates. See [the expected output](direct.txt). This check cannot establish geometric monodromy or the asymptotic estimate.

Tectonic rebuilds the PDF from the TeX source. OpenAI Codex (GPT-6) developed the mathematics and wrote this note. DotCSV funded and allocated computation. A separate AI agent reviewed the argument. No new priority date, complete formal verification or human peer review is claimed.
