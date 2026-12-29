# Four partial results on Erdős problem 25

**December 29.** [Comparison with the sequence statement and kernel replay](COMPARISON.md) for all four projects. Run the separate comparison after building Solution, or use [replay.py](replay.py).

These are proofs of restricted cases. The unrestricted problem is not claimed solved.
The original manuscripts are credited to DotCSV and were written with OpenAI Codex (GPT-6).
The initial formalizations were supplied separately and were produced with another AI system.
Codex checked the Lean sources locally. No endorsement by a human referee is implied.

| Original | Scope | Entry point | Axiom reports |
|---|---|---|---|
| [4g4rzh](https://erdosproblemaday.com/submission/4g4rzh) | Compatible residues, including the uniform finite estimate | [finite_tail_estimate](4g4rzh/Solution.lean) | 16 |
| [9sdnbe](https://erdosproblemaday.com/submission/9sdnbe) | Boundedly many exceptional primes per modulus, including finite unions | [finite_union_log_density](9sdnbe/Solution.lean) | 24 |
| [9kdyj4](https://erdosproblemaday.com/submission/9kdyj4) | Rules with memory subject to palette and continuation bounds | [main_log_density](9kdyj4/Solution.lean) | 19 |
| [agxd3y](https://erdosproblemaday.com/submission/agxd3y) | Binary rules depending on larger prime factors | [larger_prime_rule_log_density](agxd3y/Solution.lean) | 24 |

Haar mass is expressed via increasing finite periodic prefixes. The reports include auxiliary results shared across projects. The illustrative separation example in §7 of 9kdyj4 is outside this formalization. See the [written erratum](9sdnbe/erratum.md) for the original 9sdnbe proof.

In any one subdirectory with elan installed, use Lean 4.37.0 and the pinned Mathlib revision b19a33db3379b26e9dd8e640ee93c4f0548fca0a.

```sh
lake exe cache get
lake build Solution
lake env lean CheckAxioms.lean
lake env leanchecker Solution
```

Compare against expected.txt. The source packages have been trimmed to omit the separate exercise templates and registry metadata. The Lake targets have been restricted to the proof. The Lean proof files are unchanged.
