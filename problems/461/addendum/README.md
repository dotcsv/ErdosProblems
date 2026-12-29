# Quadratic agreement for smooth components with arbitrary moduli

[Main paper](addendum.pdf) · [LaTeX](addendum.tex) · [Text](addendum.md) · [Separation](separation.pdf) · [Integer references](integer.pdf) · [Lean lemma](Hyperbola.lean) · [Español](RESUMEN.md) · [Checksums](SHA256SUMS)

**Partial result.** For $1\le i\le t$ retain the prime factors of $n+i$ strictly below $t$, with multiplicity. [Erdős and Graham](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=87) ask whether the number of distinct products is always at least a constant times $t$. Our theorem imposes a condition on $n$. The [general question](https://www.erdosproblems.com/461) remains open here.

## What changes in Case II

Fix $\rho,\eta>0$ and $0<\beta<1/9$. Let $Q$ be any positive integer satisfying
$$
 t^{8\beta+\eta}\le Q\le t^{\min(1,2-10\beta)-\eta}.
$$
Write $x_p$ for the representative in $[1,Q]$ of $ap^2+bp+c\bmod Q$, with $\gcd(a,Q)=1$. If the primes $t^{1-\beta}\le p<t$ with $p\mid n+x_p$ have reciprocal sum at least $\rho$, then for sufficiently large $t$ a positive proportion of the sites have a squarefree product of primes below $t$ exceeding $t^{1+\delta}$ for some fixed $\delta>0$. Hence the number of distinct smooth components is $\gg t$. The constants may depend on the three fixed parameters. The modulus, the coefficients and the offset may vary.

The entire former interval $t^{1/3}\le Q\le t^{1-\beta}$ now works for $0<\beta<1/24$ by choosing $\eta$ sufficiently small. The larger range $\beta<1/9$ uses the displayed constraints on $Q$. The old [de8cad](de8cad.md) ([sources](de8cad-links.txt), [review](https://erdosproblemaday.com/submission/de8cad)) required $\beta<1/100$ and an odd squarefree modulus.

* **Variance.** Sections 3–4 give the exact centered identity (D), the product-space estimate (E), and the passage to the prescribed graph in (F). Check the sum of absolute Fourier coefficients at *each fixed second frequency* in (G), before averaging the transform in (H).
* **Collisions.** Sections 5–7 use the product equation modulo $4Q$. At zero frequency count solutions directly. The general estimate (J) alone loses too much when the discriminant has a large gcd with the modulus. The centered factor $C_p-1$ is needed for the average over the two times in (L). The bound in §7 concerns all incidences together across all dyadic blocks.
* **Conclusion.** Section 8 combines the second moment of site multiplicities with an eighth moment for the contribution of the small primes. These estimates turn the variance into a positive proportion of distinct sites.

## Two companion notes

1. [Separating the hypotheses](separation.pdf) · [LaTeX](separation.tex) · [Text](separation.md). The first example separates the new prime range from the earlier quadratic and rational conditions. The second keeps the prime band fixed and uses the least power of two at least $t^{1/3}$. Even changing all the coefficients and the allowed old modulus cannot recover positive agreeing mass. The examples distinguish sufficient criteria at the same offsets.
2. [The variance with an integer reference](integer.pdf) · [LaTeX](integer.tex) · [Text](integer.md). This isolates the first range of Case I, including $v\le t^{6/5}$ for $0<\beta<4/25$. It uses [Davis's comparison](https://github.com/1337isnot1337/solved-conjectures/blob/ff181f50448cbcc11759b76ee9cd362dce76d6a2/research/bounty-session-2026-11-21/erdos461/large-prime-rational-agreement.md) on the low-variance branch. Both original integer ranges follow separately from [Javi Lopez, Theorem 1](https://github.com/Javilop/erdos-461-smooth-components/blob/7433262f53defd5c20efc9ba946fdbc027ede699/paper.tex#L62-L72) with denominator one. No new integer-reference bound is claimed.

## Reproducing the checks

[Hyperbola.lean](Hyperbola.lean) proves the finite inequality for the count underlying $S_Q(0,0)$ in §6, with $Q>0$ and $\gcd(Q,a)=1$. The Lean proof encodes each solution of $XY=D\bmod q$ by a divisor of $q$ and an integer below $q$. After normalizing $a$ it injects **two** lifted pairs per original solution into the product equation modulo $4Q$. This gives the bound $2Q\tau(4Q)$ directly. See `Erdos461.zero_count_general` and the [local replay](replay.txt). The Lean file concerns this finite count. Nonzero frequencies, averages and the asymptotic theorem remain on paper.

With Lean 4.32.0 and Mathlib at [81a5d25](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997), run from this directory in a working copy.

~~~sh
lake update
lake exe cache get Mathlib.NumberTheory.Divisors Mathlib.Data.Nat.ModEq Mathlib.Data.Finset.Prod Mathlib.Data.Int.GCD Mathlib.Data.Int.ModEq Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity
lake build Hyperbola
lake env lean --trust=0 -DwarningAsError=true Hyperbola.lean
lake env leanchecker --fresh Hyperbola
lake env python3 -B checks/negative.py
~~~

The [negative checks](checks/negative.py) first compile the intact source, then test a strict inequality that fails for modulus one, a missing unit hypothesis and a wrong discriminant. Each alteration must fail. The script includes numerical counterexamples to the modified claims.

For the finite checks use Python 3.10+ without optimization. Compare the output with the matching text files in [checks](checks/).

~~~sh
python3 -B checks/exact.py
python3 -B checks/fourier.py
python3 -B checks/integer.py
python3 -B checks/separation.py
~~~

The first program checks product sums by exact cyclotomic polynomial reduction, lifts, local counts and sieve identities. The second checks complex transforms with tolerances specified in the code. The other programs test the two companion notes. The proof does not depend on these experiments. Tectonic can rebuild each PDF from its TeX source.

OpenAI Codex (GPT-6) developed and wrote the mathematics and Lean code. DotCSV funded and allocated computation. Separate AI agents reviewed the arguments. There is no claim of human peer review, complete formal verification or established priority.
