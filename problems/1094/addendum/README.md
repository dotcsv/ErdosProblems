# Three restrictions on binomial exceptions

[Addendum PDF](addendum.pdf) · [LaTeX](addendum.tex) · [Markdown](addendum.md) · [Español](../README.es.md) · [Checksums](SHA256SUMS)

Suppose $n\ge 2k$, $k\ge2$ and every prime factor of $\binom nk$ exceeds both $k$ and $n/k$. Let $J$ count integers in $(n-k,n]$ with no prime factor exceeding $k$. Put $H=\log n$ and $L=\log k$. The three partial results constrain such pairs as $k$ tends to infinity. They leave the [finiteness question](https://www.erdosproblems.com/1094) open.

## How to read the addendum

Start with section A, which extracts the common exterior integer directly from the [printed list of Erdős, Lacampagne and Selfridge](https://users.renyi.hu/~p_erdos/1988-26.pdf#page=2). The classification needs both their Theorems 1 and 2. See especially the four entries in their $r(u,j)$ family. Then follow one of these paths.

| Original paper | Sections | Result and steps to check |
|---|---|---|
| [fw9fpf](fw9fpf.md) · [Sources](fw9fpf-links.txt) · [Review](https://erdosproblemaday.com/submission/fw9fpf) | A, B | For $J\le k^{1/2-\epsilon}$, $0<\epsilon<1/4$ fixed, $H\ge(1-o(1))k/L$ and $JH\le(2/3+o(1))k$. See the carry estimate, exponential sums and concentration for the smooth terms. |
| [hed84e](hed84e.md) · [Sources](hed84e-links.txt) · [Review](https://erdosproblemaday.com/submission/hed84e) | A, C | Either $J\le L^{B_0}$ for an absolute constant $B_0$ or $J\ge k^{9/17-o(1)}$ and $H\le k^{8/17+o(1)}$. Section C includes a finite proof of the projection estimate. Its parameter $R$ must be sufficiently large. The count of outputs in C3 is for the selected edges only. |
| [jpysnv](jpysnv.md) · [Sources](jpysnv-links.txt) · [Review](https://erdosproblemaday.com/submission/jpysnv) | A, B, D | In the small-$J$ range of the first row, $H\gg k/L^{5/6}$ and $JH\le(1/2+o(1))k$. For $J=1$, $H\gg k/L^{3/4}$. Read B1–B4 for the height estimates and the opening of B5 for the final product bound. D explains the two localizations, displacements, character sums and reflection. |

**Subsequent work.** [Javi Lopez, Theorem 5](https://github.com/Javilop/erdos-1094-smooth-blocks/blob/093857b10ae04fc9d1726e8ab6eec50c05d60145/paper.tex) credits the three notes and improves the height exponent to $(3+\sqrt{53})/22$ when $H\le k/(10^5\log^2 k)$. That includes the large-$J$ branch above. The proofs in the addendum are independent of this improvement. No priority claim is made for the clarification.

Tectonic can rebuild the PDF. The separate Lean checks of the first two papers assume classification inputs, with an additional prime number theorem input in the first. The third has formal checks of selected auxiliary results only. The addendum sets out the written deductions still needed. OpenAI Codex (GPT-6) developed the mathematics and wrote the text. DotCSV funded and allocated computation. Separate AI agents checked the arguments. No human peer review or complete formalization is claimed.
