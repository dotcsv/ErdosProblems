# Triple colourings of uncountable orders

[Paper](omega.pdf) · [LaTeX](omega.tex) · [Resumen en español](RESUMEN.md) · [Problem 70](https://www.erdosproblems.com/70) · [Earlier manuscript](../README.md)

**Partial result for review.** For every uncountable set of reals in its usual order and every finite $d\ge 2$, a red–blue colouring of triples has a red subset of type $\omega^\omega+1$ or a blue set of size $d$. The same statement holds on $\omega_1$. For sets of reals and $d=4$, one may prescribe $\omega^\omega+m$ for every finite $m$. No regularity of the colouring is assumed.

Erdős asks for **every** countable order type $\beta$ that is an ordinal. The argument leaves open even $\omega^\omega+\omega$ against four on the real line. The [December 21 submission](https://erdosproblemaday.com/submission/g7qbbk) treated $\beta<\omega^3$. Its central arguments remained unchecked there. This paper gives its own proof and does not invoke that submission.

## Where to check the proof

Theorem 1 works with graphs on subsets of $\omega_1$ that have no uncountable independent set in any proper forcing extension. Corollary 2 gives the two orders above. In the case of reals an edge requires both the enumeration and the real order to increase. A clique then has the same order in both senses.

| Question for the reader | Location |
|---|---|
| Why do the local extensions and deletions preserve the hypotheses needed in the induction? | §§2–4, especially Lemmas 5 and 7 |
| How can new rows replace old ones without changing the table? | §§5–6, Proposition 12. Check the order of the finite requests and the dependence on earlier rows in steps 2–5. |
| How are different heights made to work together in a single copy? | §§7–10. Check the decreasing cuts in §8, the response to a finite request in §9 and the three arrangements of blocks in §10. |
| How do we keep the final point, and where does the proof use finiteness of the additional tail? | Lemmas 16–17 and §10 for the point, Corollary 18 in §11 for the tail. |

The paper is a written proof. The supplementary calculations are optional. [LastPoint.lean](LastPoint.lean) checks diagonal closure, pressing down and the deduction of the stationary response from the block response property. The block construction, forcing and the main theorem remain on paper. [patterns.py](patterns.py) tests finite support patterns and prints the digest of the text it accompanies. It uses only Python's standard library.

## Reproduction

From this directory with elan, Git, Tectonic and Python 3 installed, run the following. The Lean project pins Lean 4.32.0 and Mathlib at commit 81a5d25.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B patterns.py | diff -u patterns.txt -
lake update
lake exe cache get Mathlib.Data.Set.Countable Mathlib.Data.Set.Lattice
lake env lean --trust=0 -DwarningAsError=true LastPoint.lean | diff -u lean.txt -
lake build LastPoint
lake env leanchecker -v LastPoint
tectonic omega.tex
~~~

DotCSV funded and allocated the computation. OpenAI Codex (GPT-6) developed and wrote the argument. Separate AI readers checked the proof and its scope. Neither human peer review nor priority is claimed.
