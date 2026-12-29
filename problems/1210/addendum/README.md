# The mean short-interval estimate in problem 1210

[Addendum PDF](addendum.pdf) · [LaTeX](addendum.tex) · [Markdown](addendum.md) · [Español](../README.es.md) · [Checksums](SHA256SUMS)

**Scope.** This is a replacement for §4 of the [18 December manuscript](h9kzg4.md) on the limiting law of the full coprime optimum. It addresses the questions left open by the [review of h9kzg4](https://erdosproblemaday.com/submission/h9kzg4). The estimates are in mean. The pointwise upper bound of [problem 1210](https://www.erdosproblems.com/1210) is still open here.

## How to check the replacement

1. Read the statement of (8) with $D,H,y$ fixed throughout the average over $n$. The implied constant is uniform in these parameters. The supremum over endpoints in the original §5 uses a grid after this estimate.
2. In §2 count distinct prime divisors in the dyadic block of the least prime. Each extra count can be charged to a pair. The case with cofactor one needs separate treatment. The resulting excess in (9) is nonnegative, so it bounds the excess on every prefix in §3.
3. For (10)–(11) check the centering against a continuous measure, the factor $x^2$ after changing variables, and the possible extra integer in the window. In §4 the translated mean square remains uniform because $P/H\le2$.
4. In §5 split the integral at $(\log N)^{9/20},(\log N)^{10},N^2$. The third range is bounded in norm before squaring. Together the four ranges give $O((\log N)^{-9/4})$ for the integral, hence $O((\log N)^{-9/8})$ for (8).

The [original references](h9kzg4-links.txt) and article are included for context. The addendum takes precedence for §4. Tectonic can rebuild the PDF from `addendum.tex`. OpenAI Codex (GPT-6) developed and wrote the proof, with a separate AI review. DotCSV funded and allocated computation. No human peer review, full Lean check or new priority claim is implied.
