# Checks of the conditional implication

20 December 2026, macOS. The [instructions](../lean/README.md) cover the modular and single-file proofs and the [comparison](Compare1168.lean) with the upstream predicate and target. This is a check of an implication. The hypothesis is not part of the original conjecture.

The [build log](build.txt) records the imports, a rebuild with the pinned Mathlib dependencies already cached, the standalone file, the comparison, a fresh replay and a check of the exported declarations. The inventory accepts exactly `propext`, `Classical.choice` and `Quot.sound`. The [Lake report](kernels.json) records the six local checker results. Lake's Linux sandbox was unavailable on macOS. We used the unsandboxed option for the locally generated export.

```sh
cd ../lean
SKIP_CACHE=1 CHECK_KERNELS=1 TRUST_LOCAL_EXPORT=1 ./verify.sh
```

An initial check against the polymorphic upstream target detected that the first version proved only the universe-zero specialization. The final theorem includes an explicit transfer by a bijection of the vertex types. As a negative control, changing 0 to 1 in the monochromatic large-set clause of the comparison predicate causes both the definitional equality and the theorem type check to fail. The formalization does not establish that every model contains an ultrafilter of the required character, nor does this test establish novelty or scientific acceptance.
