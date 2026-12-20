# Comparing the four statements of Erdős 918(ii)

Run these commands from the Lean project with Mathlib available. The script uses the Python 3 standard library and Lean 4.37.1.

```sh
lake build Solution
lake env python3 compare_fc.py
```

The script downloads [the problem](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/918.lean) and [the chromatic cardinal definition](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean) from Formal Conjectures, revision `eba4bb653e77d345ced35adab1a25d20ca460701`. For an offline run, set `FC_SRC` to the root of that checkout. Both paths verify SHA-256 before extraction.

The challenge contains the original definition and four theorem statements with their original proof holes. It imports Mathlib directly. The solution is built separately. Both exports use Lean 4.37.1 and the same Mathlib. The upstream checkout itself pins Lean 4.34.1. This comparison does not test building the solution in that older checkout.

We provide a [separate test on the upstream toolchain](../checks/compat-4.34.1/) with the original chromatic cardinal module.

The script runs `lake comparator --paranoid` on the two exports. It requires a statement match, the standard axiom allowlist and acceptance by all six bundled checkers. It then requires two rejections. The first changes the induced vertex count from ℵω to ℵ₁. The second permits every palette by adding `∨ True` to the coloring condition. Each rejection must name the relevant theorem or definition. Exports, compilation logs and JSON reports are stored in a new subdirectory of `.lake/build/`.

Lake's default sandbox requires Linux with working bubblewrap. On a machine without that sandbox, only for locally generated exports from trusted sources, use the following command. It disables Lake's sandbox and records that fact in the reports.

```sh
TRUST_LOCAL_EXPORT=1 lake env python3 compare_fc.py
```
