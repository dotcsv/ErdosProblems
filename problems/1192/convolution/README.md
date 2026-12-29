# Sparse convolutions of high order over prime fields

[Paper](convolution.pdf) · [LaTeX](convolution.tex) · [Resumen en español](RESUMEN.md) · [Erdős 1192](https://www.erdosproblems.com/1192)

**Partial result for review.** For a fixed number $r\ge 3$ of summands, consider the initial segment of an integer set $A$ below $p^r$, written in $r$ base-$p$ digits. If the second moment in Erdős's question is $O(x)$, the convolution of any $r$ nonzero weights on these digit vectors, in characteristic $p$, is detected by a polynomial of degree at most $p+O(1)$ for every sufficiently large prime $p$. This necessary condition uses the second moment alone. Whether a basis of every order with that bound exists is still open here.

This work concerns a different obstruction from [submission 32s2ce](https://erdosproblemaday.com/submission/32s2ce). None of the monodromy or twisting steps left unchecked in that submission is assumed.

## Main theorem and limits

Fix $L>0$. There are constants $C,p_0$ depending only on $r,L$. Take a prime $p>p_0$, an arbitrary finite dimensional vector space $V$ over $\mathbf F_p$ and a field $K$ of characteristic $p$. Let $c_i:V\to K$ be nonzero, with supports $S_i$ of size at most $Lp$. If their convolution annihilates all polynomials up to degree $p+C$, one $S_i$ has at least $dp/r-C$ points in an affine $d$-space for some $1\le d<r$. In that support the number of ordered pairs of ordered $r$-tuples with equal sum is at least a constant times $p^{r+1}$.

[Chen, Theorem A](https://hexagonmath.org/pdf/2612.04926v1#page=2) would give a stronger energy estimate for exact integer multiple tilings. [López Sanz, Corollary 5](https://github.com/llopez-s/erdos-1192-weighted-moment-curves/blob/f92de51dc89f6ce8791f9bc89739e5e945576ffb/projections.tex#L193-L205) treats constant integer convolutions of low-energy indicators. The statement proposed here allows arbitrary weights in characteristic $p$ and a moment vanishing condition. The base-$p$ comparison in §1 credits Hong's Lemma 12.1. No priority claim is made for those earlier results.

## Review and reproduction

* For Theorem 1, check the reduction to curves and the equality case in §3, the extraction of coefficients at infinity in §4 and the separation and multiple branches in §§5–7.
* Corollary 2 and its digit application are in §1. [Convolution.lean](Convolution.lean) checks the finite energy deduction given concentration and the order-two example. The geometric and moment arguments remain on paper.
* Theorem 8 concerns the first nonzero moments of translated cubic examples. The exceptional prime 7 is treated separately. The three Python checks and the independent C and Python implementations are finite cross-checks. The proof does not depend on them.

Use Python 3.10 or later and, for the independent check, a C compiler with undefined-behaviour sanitizer support. Run from this directory.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B check_cubic.py | diff -u check_cubic.txt -
python3 -B check_all_orders.py | diff -u check_all_orders.txt -
python3 -B check_recurrence.py | diff -u check_recurrence.txt -
sh independent/run.sh
~~~

For the Lean component and paper, use elan, Git and Tectonic. The project pins Lean 4.32.0 and Mathlib at 81a5d25.

~~~sh
lake update
lake exe cache get $(awk '/^import / {print $2}' Convolution.lean)
lake env lean --trust=0 -DwarningAsError=true Convolution.lean | diff -u lean.txt -
lake build Convolution
lake env leanchecker -v Convolution
tectonic convolution.tex
~~~

OpenAI Codex (GPT-6) developed and wrote the argument. DotCSV funded and allocated computation. Independent AI checks have been performed. External mathematical review is pending.
