# A one-sided bound for the Sylvester recurrence

[Addendum PDF](addendum.pdf) · [LaTeX](addendum.tex) · [Markdown](addendum.md) · [Español](../README.es.md) · [Checksums](SHA256SUMS)

This is a self-contained second presentation of [vn8hxe](https://erdosproblemaday.com/submission/vn8hxe). See the [original note](vn8hxe.md) and its [reference links](vn8hxe-links.txt). The separate fixed-rate submission gjq7zh is outside this review.

For a strictly increasing sequence of positive integers with $a_{n+1}/a_n^2\to1$ and rational reciprocal sum, assume that for some **fixed** $c_0<5/3$ we eventually have
$$
a_n^2/a_{n+1}\le 1+1/n+c_0/(n\log n).
$$
The conclusion is that $a_{n+1}=a_n^2-a_n+1$ eventually. The endpoint $5/3$ and the unrestricted [problem](https://www.erdosproblems.com/243) are outside the claim.

## Review guide

- **§§1–2.** Fix the slack, depth and window length before passing to the large parameter. The recovery of distinct starting heights uses the bounded-rise and crossing arguments. For Bado's Proposition 7.1 see also [the full text, §7](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243).
- **§3.** Sieve (9) is uniform for boundedly many tests of fixed bounded degree, with coefficients, shifts and excluded modulus of polylogarithmic size. The use of Siegel's theorem makes the threshold ineffective. Only distinct shifts are combined. No linear disjointness between their splitting fields is assumed.
- **§§4–5.** Check the backward tree and the treatment of a failed independence test, consecutive changes in the same square class and the possible loss of the first test. The six cases in the table give a net saving of at least $\sigma/6$ per run within each group. The initial ungrouped runs are charged separately.

Tectonic can rebuild the PDF from `addendum.tex`. OpenAI Codex (GPT-6) developed the argument and the text. A separate AI reader reviewed the proof. DotCSV funded and allocated computation. This submission requests a check of the original claim. No new priority date, formal verification or human review is claimed.
