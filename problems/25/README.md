# #25 · Delayed congruences

**December 29.** [Four sequence statements and replay instructions](lean/COMPARISON.md). The verdicts below concern the original written submissions.

[All problems](../../README.md) · [Español](README.es.md) · [Original question](https://www.erdosproblems.com/25) · [EPAD](https://erdosproblemaday.com/problem/25)

Imagine crossing out every number that leaves remainder 1 on division by 3, starting at 3. Add a different rule for each of infinitely many divisors, each starting at its own divisor. If we give a surviving number n weight 1/n, does the surviving fraction of the total weight settle down?

## Where we stand

Four restricted cases checked locally in Lean. The general question remains open in this work.

### Attempts and reviews

| Reviewed | Submission | EPAD verdict |
|---|---|---|
| 2026-12-18 | Binary congruences with arbitrary dependence on larger prime factors · [Lean](lean/agxd3y/Solution.lean) | ⚪ [UNVERIFIED · agxd3y](https://erdosproblemaday.com/submission/agxd3y) |
| 2026-12-18 | Logarithmic density for congruences with memory of previous prime factors · [Lean](lean/9kdyj4/Solution.lean) | ⚪ [UNVERIFIED · 9kdyj4](https://erdosproblemaday.com/submission/9kdyj4) |
| 2026-12-18 | Logarithmic density for delayed congruences with a common profinite center · [Lean](lean/4g4rzh/Solution.lean) | ⚪ [UNVERIFIED · 4g4rzh](https://erdosproblemaday.com/submission/4g4rzh) |
| 2026-12-18 | Logarithmic density with finitely many exceptional primes per congruence · [Lean](lean/9sdnbe/Solution.lean) | ⚪ [UNVERIFIED · 9sdnbe](https://erdosproblemaday.com/submission/9sdnbe) |

[Colour guide](../../README.md#how-to-read-the-colours) · Each verdict covers the linked submission.

## Evidence and scope

**Four restricted cases.** The [Lean projects](lean/README.md) cover compatible residues, boundedly many exceptional primes per modulus, rules with bounded continuations and a class of binary rules. The unrestricted problem remains open in this work.

The original written proof for 9sdnbe has a [dated correction](https://erdosproblemaday.com/submission/stgcnu). Read the [erratum](lean/9sdnbe/erratum.md) alongside it. The example in §7 of 9kdyj4 is outside the formalization. Lean 4.37.0 checks the principal results locally. The four public verdicts refer to the earlier written submissions.
