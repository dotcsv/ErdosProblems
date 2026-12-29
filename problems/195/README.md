# #195 · Progressions in a list of integers

[All problems](../../README.md) · [Español](README.es.md) · [Original question](https://www.erdosproblems.com/195) · [EPAD](https://erdosproblemaday.com/problem/195)

Write down every integer exactly once, starting at a first position. Can you avoid every four-term arithmetic progression in increasing order of positions? The values may increase or decrease. The four positions need not be consecutive.

## Partial result

[Read the paper](rays/rays.pdf) · [LaTeX and two certificate checkers](rays/)

Look only at the nonnegative integers. Split them into even and odd, then split each of those classes by the next binary digit, and continue. If the list avoids all four-term progressions, at some split it must contain many pairs in which a large number comes before a much smaller one. **Both directions across the same split are frequent.** Each side supplies quadratically many of the larger entries when counted as pairs. The first theorem uses indices within a class. A second theorem relates the actual sizes and the depth of the split to the number of early visits to a given interval.

This gives necessary conditions on a hypothetical listing avoiding all fours. The question on all the integers remains open here.

The certificate is for Lemma 3 on 181 labels. Each [verification program](rays/#reproduce-the-finite-proof) uses only standard Python. The passage to arbitrarily large lists is a proof in the paper. We make no claim of human review or priority.
