# Densities and uniform tails for the two greedy scans

[Density addendum](addendum.pdf) · [LaTeX](addendum.tex) · [Markdown](addendum.md) · [Uniform tail lemma](tails.pdf) · [Español](../README.es.md) · [Checksums](SHA256SUMS)

**Scope.** In [problem 460](https://www.erdosproblems.com/460), scan the positive distances $d<n$ either starting empty or with zero preselected. Sum $1/d$ over accepted distances for which $n-d$ has a prime divisor at most $d$. The two notes on densities concern the limiting law of this **pair** on every fixed arithmetic progression. The separate note on support gives the closed support in the odd and even cases. The results leave open here the pointwise divergence questions about the total and the complementary sum.

## Reading the proofs

* [I, c596rq](c596rq.md) · [References](c596rq-links.txt) · [Earlier review](https://erdosproblemaday.com/submission/c596rq). Read §§1–4 of the addendum with I. The scalar projection requires coefficients whose sum is nonzero. The path count averages over fixed candidate histories. Only the necessary tests of each history are exposed. A bound conditional on the eventual success of all the choices would need a different justification.
* [II, amctnc](amctnc.md) · [References](amctnc-links.txt) · [Earlier review](https://erdosproblemaday.com/submission/amctnc). The planar argument uses I, including its resampling steps. Read §§5–7 of the addendum next. Check the first contact of the two paths, the sign at the isolated change and the summability of the two Gaussian comparison errors. This proves absolute continuity of the joint law and thus includes the difference of the two sums. A closed null set receives relative frequency zero. Closedness is essential since the finite pairs are rational.
* [Support, vpub2k](vpub2k.md) · [References](vpub2k-links.txt) · [Earlier review](https://erdosproblemaday.com/submission/vpub2k). The [separate two-page lemma](tails.pdf) ([source](tails.tex), [text](tails.md)) isolates (3) and (4). The conditional bound holds after **any** prescription of residues through the cutoff. The support construction can therefore set its stopping point before the remaining residues are sampled. The density proof does not require the support theorem.

For context, [E. Li](https://arxiv.org/pdf/2606.17955v2#page=10) implies a bounded mean that precludes divergence of these proper sums. [S. H. Benson](https://github.com/Svyable/erdos-460/blob/01ee4f8194dbc16fc765d1f32b6b61180f316997/research/ProperLimitingLaw.md) treats the marginal laws. See also [the no-atom argument](https://github.com/Svyable/erdos-460/blob/01ee4f8194dbc16fc765d1f32b6b61180f316997/research/NoAtomAtZero.md).

## Finite checks

Run the following with Python 3.10 or later in this directory.

~~~sh
python3 -B check_paths.py
python3 -B joins.py
~~~

Compare [path counts](check_paths.txt) and [minimal joins](joins.txt). The first test enumerates 30,030 residue systems through distance 14 and all single-residue changes. The second checks 433,058 joins on 32,768 labelled systems. They test finite combinatorial assertions. Neither substitutes for the probability estimates as the cutoff grows.

Tectonic rebuilds the two PDFs from the TeX files. OpenAI Codex (GPT-6) developed and wrote the arguments. DotCSV funded and allocated computation. Separate AI agents reviewed the proofs. No complete Lean proof of the densities, human peer review or new priority claim is implied.
