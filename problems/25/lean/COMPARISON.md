# Rechecking the four restricted cases of Erdős 25

[Problem](https://www.erdosproblems.com/25) · [Lean sources](README.md) · [Reproduction script](replay.py) · [Erratum to the written proof of 9sdnbe](9sdnbe/erratum.md)

This note supplies formal evidence for four existing submissions. The four written arguments had received UNVERIFIED verdicts. The proof files are unchanged. Each project now includes a separate comparison theorem and a reproducible negative control. No result here settles the unrestricted problem or asserts new priority.

## Compare the statements

Look at [the question](https://github.com/google-deepmind/formal-conjectures/blob/da446a3765f9750a958671ba4df4a0f2499ae8a2/FormalConjectures/ErdosProblems/25.lean#L39-L43) and [the definition of logarithmic density](https://github.com/google-deepmind/formal-conjectures/blob/da446a3765f9750a958671ba4df4a0f2499ae8a2/FormalConjecturesForMathlib/Data/Set/Density.lean#L297-L299). Each Sequence.lean uses the latter definition verbatim. It imports the local Solution module without importing the open conjecture. The theorem `Sequence25.restricted` has the same positive, strictly increasing sequence of moduli, the same integer residues and the same existential conclusion, with the **extra hypotheses** in the middle column.

| Written submission | Extra hypotheses in the sequence theorem | Additional scope or check in the proof project |
|---|---|---|
| [9sdnbe](https://erdosproblemaday.com/submission/9sdnbe) | [A profinite centre and at most a fixed number of exceptional primes per modulus](9sdnbe/Sequence.lean#L69) | [Vanishing tails and finite unions](9sdnbe/Solution.lean#L262). In the tail estimate, first choose the lower cutoff $Y$, then let $X$ grow. See [the induction](9sdnbe/Erdos25Sdnbe/Induct.lean). |
| [4g4rzh](https://erdosproblemaday.com/submission/4g4rzh) | [Pairwise compatibility modulo the gcd](4g4rzh/Sequence.lean#L69) | [Finite tail estimate and compatible systems](4g4rzh/Solution.lean). The qualitative common-centre case also follows from the preceding result. |
| [9kdyj4](https://erdosproblemaday.com/submission/9kdyj4) | [One fixed rule with bounded prime palette, summable power palette and bounded continuations](9kdyj4/Sequence.lean#L69) | [Block estimates](9kdyj4/Erdos25Kdyj4/Blocks.lean#L680) and [the main and varying-rule statements](9kdyj4/Solution.lean#L325). The illustrative example in §7 of the written note is outside the formalization. |
| [agxd3y](https://erdosproblemaday.com/submission/agxd3y) | [Squarefree system with a binary rule depending on larger prime factors](agxd3y/Sequence.lean#L69) | [The moment estimate](agxd3y/Erdos25Agxd3y/Sec6.lean#L1434), [orientation argument](agxd3y/Erdos25Agxd3y/Sec4.lean) and [more general bounded tuples](agxd3y/Solution.lean#L235). |

Strict monotonicity makes the residue assigned to each modulus unambiguous. The lemma `survivors` identifies the complement of the delayed hits with exactly
$$
\{x\in\mathbb N:\ \forall i,\ x<n_i\ \lor\ x\not\equiv a_i\pmod{n_i}\}.
$$
At $x=n_i$ the congruence already applies. The lemma `density_of_logMass` includes the possible zero term in the reference sum, using $0^{-1}=0$ in Lean. In the proof projects the density of the hits is the supremum of the finite periodic prefix masses. Its complement gives the requested density of survivors. The additional lower natural density statement concerns the hits.

## Replay

From this directory use Python 3.9+, Git and elan with Lean 4.37.0. The script checks the manifest, shares a pinned Mathlib checkout and builds separate module trees in `.cache/`. Select a single case first, or omit its identifier to run all four.

~~~sh
python3 -B replay.py 9sdnbe
python3 -B replay.py
~~~

If the Mathlib checkout at b19a33db3379b26e9dd8e640ee93c4f0548fca0a already has the required modules, use `python3 -B replay.py --mathlib /path/to/mathlib`. With an existing Lake build one can also enter a single project and run `lake env lean --trust=0 -DwarningAsError=true Sequence.lean` after building Solution. The default Lake target does not include Sequence.

Expected for the four projects in table order are 24, 16, 19 and 24 original axiom reports, plus one comparison per project. These counts include supporting results. The script checks the expected reports, runs leanchecker on the proof modules and comparison, then changes $x<n_i$ to $x\le n_i$ in a temporary copy of the conclusion. The equality used in the proof must fail to rewrite that target. The original source is left untouched.

The initial Lean formalizations supplied to DotCSV were produced with Gemini, version unspecified. OpenAI Codex (GPT-6) wrote the original mathematical notes, checked the supplied files and added the sequence comparisons and replay script. DotCSV funded and allocated computation. No human peer review is claimed.
